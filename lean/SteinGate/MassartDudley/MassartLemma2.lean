/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 Lemma 2 : the diagonal case and the certified-numerics grid

**Scope (split off `MassartBinomial.lean` 2026-08-02).** `MassartBinomial.lean` proves
Theorem 2 (the sharp Cramér–Chernoff binomial tail bound) via Massart's Lemma 1 alone; that
result does not depend on anything in this file. This file instead formalizes progress towards
Massart's **Theorem 1** (the sharp sup-norm DKW constant), which needs **Lemma 2** (p. 1274):
with `θ = 0.4833` and `T(ν,t) := ν²·φ(t) − ν·t·ψ(t) + θ·t² / (1+2t / 3)`, `T` is positive on
`{(ν,t) : 0 < t ≤ ν}`. Massart's own proof splits into (a) the diagonal case `ν = t`, reduced
to a numeric bound at the irrational critical point `t₀ ≈ 3.7693`, and (b) the general case via
a quadratic-in-`ν` argument reducing to two further numeric sub-lemmas at `t = 3.37`.

**What is proved here.** `massartPsi` (Massart's `ψ`, eq. (2.6)) with derivative and
monotonicity on `[0,∞)`; `massartT_diagonal_pos` (Lemma 2 part (a), the diagonal case, via an
84-interval certified rational grid bracketing the irrational critical point and Mathlib's
`Real.abs_log_sub_add_sum_range_le` remainder bound); and `massart_lemma2`, the fully assembled
positivity result for `0 < t ≤ ν`, combining the diagonal case with the `t ≥ 3.37` / `t < 3.37`
split for the off-diagonal range.

**Consumers.** `MassartProp136AssemblyJGe1.lean`, `MassartProp136Eq1116.lean`,
`MassartProp136JEq0Hmin.lean` — see those files for how `massartPsi`, `massartT`, and
`massart_lemma2` feed into Proposition 1.36's assembly.

**Reference.** P. Massart (1990), *Ann. Probab.* **18**(3), 1269–1283, Lemma 2 (p. 1274);
corpus PDF `references / tight-constant.pdf`.
-/
import Mathlib
import SteinGate.MassartDudley.MassartBinomial

namespace SteinGate

open MeasureTheory ProbabilityTheory Real

/-! ## Towards Massart's Theorem 1 : the diagonal case of Lemma 2

**H1 residual, partial progress.** Massart 1990's Theorem 1 (the sharp sup-norm DKW constant
`P(D_n⁻ > λ) ≤ exp(-2λ²)`) needs Proposition 1 (a Stirling-refined comparison), which in turn
needs **Lemma 2** (p. 1274) : with `θ = 0.4833` and
`T(ν,t) := ν²·φ(t) − ν·t·ψ(t) + θ·t² / (1+2t / 3)`, the function `T` is positive on
`{(ν,t) : 0 < t ≤ ν}`. Massart's own proof splits into (a) the diagonal case `ν = t`, reduced
to a numeric bound `T(t₀,t₀) / t₀² ≥ 5×10⁻⁶` at the irrational critical point
`t₀ = (3+√(9+24θ)) / 2 ≈ 3.7693`, and (b) the general case via a quadratic-in-`ν` argument
reducing to two further numeric sub-lemmas at the rational point `t = 3.37`.

**What is proved here (sorry-free, verified via `#print axioms`):** `massartPsi` (Massart's
`ψ`, eq. (2.6)) with its derivative and monotonicity on `[0,∞)` (mirroring `massartPhi`'s
existing treatment); and **`massartT_diagonal_pos`** — part (a) of Lemma 2's proof, the
genuinely delicate numeric verification at the irrational critical point `t₀`. The technique :
bracket `t₀` between two rationals 1e-6 apart (via `Real.sqrt_le_sqrt` on the explicit rational
`9+24θ = 20.5992`), use that `massartPhi` / `massartPsi` are both increasing to reduce
`T(t₀,t₀) / t₀² = massartPhi(t₀) − massartPsi(t₀) + θ / (1+2t₀ / 3)` to a fully rational lower bound
`massartPhi(a) − massartPsi(b) + θ / (1+2b / 3)` for the bracket endpoints `a ≤ t₀ ≤ b`, then
bound the two remaining `Real.log` evaluations (at the *rational* points `1+a`, `1+b`,
`1+2b / 3`) via `Real.abs_log_sub_add_sum_range_le` (a truncated-series / remainder bound) seeded
by Mathlib's `Real.log_two_gt_d9` / `Real.log_two_lt_d9`.

**Residual.** Part (b) (the general `ν ≥ t` case) needs two further numeric sub-lemmas at
`t = 3.37` (Δ(t) < 0 and `2φ(t) − ψ(t) > 0`), each via its own auxiliary monotonicity chain
(`R₀, R₁, R₂` in Massart's notation). Direct numerical sampling confirms the target facts are
true (`Δ(t) < 0` throughout `(0, 3.37]`), but Massart's own stated derivative relation between
his auxiliary `R₁` and `R₂` does not hold when checked against `R₁`'s printed formula (verified
independently via automatic differentiation against the paper's own scanned page — `φ`, `ψ`,
and `R₂`'s formulas and their claimed derivatives all check out numerically, but `R₁`'s does
not) — likely an errata in the 66-page-typeset auxiliary lemma, not a transcription error on
this side (`φ`, `ψ`, `R₂` were each independently cross-checked). Formalizing part (b) needs
either resolving this discrepancy against the published paper (or a later reference) or
deriving a fresh monotonicity argument for `R(t) := (1+2t / 3)·ψ(t)² / φ(t)` directly. -/

/-- **Massart's `ψ`** (eq. (2.6)) : `ψ(t) = -log(1+t) + (3 / 2)·log(1+2t / 3)`. -/
noncomputable def massartPsi (t : ℝ) : ℝ := -Real.log (1+t) + (3 / 2) * Real.log (1 + 2*t / 3)

theorem massartPsi_hasDerivAt (t : ℝ) (ht : -1 < t) :
    HasDerivAt massartPsi (-(1 / (1+t)) + 1 / (1+2*t / 3)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1+t)) (1 / (1+t)) t := by
    have := h1.log (by linarith); simpa using this
  have h3 : HasDerivAt (fun t : ℝ => (1 : ℝ) + 2*t / 3) (2 / 3) t := by
    have : HasDerivAt (fun t : ℝ => 2*t / 3) (2 / 3) t := by
      have := (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
      simpa [mul_comm, mul_div_assoc] using this
    simpa using this.const_add 1
  have h4 : HasDerivAt (fun t : ℝ => Real.log (1+2*t / 3)) ((2 / 3) / (1+2*t / 3)) t := by
    have := h3.log (by linarith); simpa using this
  have h5 : HasDerivAt (fun t : ℝ => -Real.log (1+t) + (3 / 2)*Real.log (1+2*t / 3))
      (-(1 / (1+t)) + (3 / 2)*((2 / 3) / (1+2*t / 3))) t := (h2.neg).add (h4.const_mul (3 / 2))
  have heq : (-(1 / (1+t)) + 1 / (1+2*t / 3) : ℝ) = -(1 / (1+t)) + (3 / 2)*((2 / 3) / (1+2*t / 3))
    := by ring
  rw [heq]; exact h5

theorem massartPsi_deriv_nonneg (t : ℝ) (ht : 0 ≤ t) : (0 : ℝ) ≤ -(1 / (1+t)) + 1 / (1+2*t / 3) :=
  by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have h2 : (0 : ℝ) < 1 + 2*t / 3 := by linarith
  have key : 1 / (1+2*t / 3) - 1 / (1+t) = (t / 3) / ((1+2*t / 3)*(1+t)) := by field_simp; ring
  have hpos : (0 : ℝ) ≤ (t / 3) / ((1+2*t / 3)*(1+t)) :=
    div_nonneg (by linarith) (le_of_lt (mul_pos h2 h1))
  have hthis := key ▸ hpos
  linarith [hthis]

theorem massartPsi_monotoneOn : MonotoneOn massartPsi (Set.Ici (0 : ℝ)) := by
  have hcont : ContinuousOn massartPsi (Set.Ici (0 : ℝ)) := by
    apply ContinuousOn.add
    · apply ContinuousOn.neg
      apply ContinuousOn.log (by fun_prop)
      intro x hx; simp only [Set.mem_Ici] at hx; linarith
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro x hx; simp only [Set.mem_Ici] at hx; linarith
  have hdiff : DifferentiableOn ℝ massartPsi (Set.Ioi (0 : ℝ)) := by
    intro x hx; simp only [Set.mem_Ioi] at hx
    exact (massartPsi_hasDerivAt x (by linarith)).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv massartPsi x := by
    rw [interior_Ici]; intro x hx; simp only [Set.mem_Ioi] at hx
    have hd := massartPsi_hasDerivAt x (by linarith)
    rw [hd.deriv]; exact massartPsi_deriv_nonneg x hx.le
  exact monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    (by rw [interior_Ici]; exact hdiff) hderiv_nonneg

theorem massartPhi_monotoneOn : MonotoneOn massartPhi (Set.Ici (0 : ℝ)) := by
  have hcont : ContinuousOn massartPhi (Set.Ici (0 : ℝ)) := by
    intro x hx; simp only [Set.mem_Ici] at hx
    exact (massartPhi_hasDerivAt x (by linarith)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ massartPhi (Set.Ioi (0 : ℝ)) := by
    intro x hx; simp only [Set.mem_Ioi] at hx
    exact (massartPhi_hasDerivAt x (by linarith)).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv massartPhi x := by
    rw [interior_Ici]; intro x hx; simp only [Set.mem_Ioi] at hx
    have hd := massartPhi_hasDerivAt x (by linarith)
    rw [hd.deriv]; positivity
  exact monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    (by rw [interior_Ici]; exact hdiff) hderiv_nonneg

/-- Generic reusable helper : bounds `log (c*(1-x))` between two explicit reals, given a bound
on `log c` and a truncated-series bound on `log(1-x)` (`Real.abs_log_sub_add_sum_range_le`). -/
theorem massart_log_near_helper (c x lo hi : ℝ) (hc : 0 < c) (hx : |x| < 1) (n : ℕ)
    (hlo : lo ≤ Real.log c - (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1))
      - |x| ^ (n + 1) / (1 - |x|))
    (hhi : Real.log c + (-(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)))
      + |x| ^ (n + 1) / (1 - |x|) ≤ hi) :
    lo ≤ Real.log (c * (1 - x)) ∧ Real.log (c * (1 - x)) ≤ hi := by
  have hb := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_le] at hb
  have heq : Real.log (c * (1 - x)) = Real.log c + Real.log (1 - x) :=
    Real.log_mul hc.ne' (by linarith [abs_lt.mp hx])
  constructor
  · rw [heq]; linarith [hb.1]
  · rw [heq]; linarith [hb.2]

private theorem massart_log_four_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring

private theorem massart_log_1a_bound : Real.log (4.7693166 : ℝ) ≤ 1.5622031 := by
  have key := massart_log_near_helper 4 (-0.19232915) 1.5622030 1.5622031
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - (-0.19232915)) = 4.7693166 := by norm_num
  rw [hveq] at key; exact key.2

private theorem massart_log_1b_bound : (1.5622032 : ℝ) ≤ Real.log (4.7693176 : ℝ) := by
  have key := massart_log_near_helper 4 (-0.1923294) 1.5622032 1.5622033
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - (-0.1923294)) = 4.7693176 := by norm_num
  rw [hveq] at key; exact key.1

private theorem massart_log_1c_bound : Real.log (3.5128784 : ℝ) ≤ 1.2564358 := by
  have key := massart_log_near_helper 4 (0.1217804) 1.2564357 1.2564358
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - (0.1217804)) = 3.5128784 := by norm_num
  rw [hveq] at key; exact key.2

/-- **Massart's `T`** (Lemma 2, p. 1274) : `T(ν,t) = ν²φ(t) − νtψ(t) + θt² / (1+2t / 3)`, `θ=
  0.4833`. -/
noncomputable def massartT (nu t : ℝ) : ℝ :=
  nu^2 * massartPhi t - nu*t*massartPsi t + (0.4833)*t^2 / (1+2*t / 3)

/-- **Lemma 2, part (a) : the diagonal case.** `T(t₀,t₀) > 0` at the critical point
`t₀ = (3+√(9+24θ)) / 2`. This is the genuinely delicate numeric content of Massart's Lemma 2 —
verified via a tight rational bracket on `t₀` (width `1e-6`) combined with the monotonicity of
`massartPhi` / `massartPsi` and rigorous `Real.log` bounds at the bracket's rational endpoints. -/
theorem massartT_diagonal_pos :
    ∃ t0 : ℝ, t0 = (3 + Real.sqrt (9+24*(0.4833 : ℝ))) / 2 ∧ 0 < massartT t0 t0 := by
  set t0 : ℝ := (3 + Real.sqrt (9+24*(0.4833 : ℝ))) / 2 with ht0def
  refine ⟨t0, rfl, ?_⟩
  have ha : (3.7693166 : ℝ) ≤ t0 := by
    rw [ht0def]
    have hsqrt : (4.5386332 : ℝ) ≤ Real.sqrt (9+24*(0.4833 : ℝ)) := by
      rw [show (9+24*(0.4833 : ℝ)) = 20.5992 by norm_num]
      rw [show (4.5386332 : ℝ) = Real.sqrt (4.5386332^2) by rw [Real.sqrt_sq]; norm_num]
      apply Real.sqrt_le_sqrt; norm_num
    linarith
  have hb : t0 ≤ (3.7693176 : ℝ) := by
    rw [ht0def]
    have hsqrt : Real.sqrt (9+24*(0.4833 : ℝ)) ≤ (4.5386352 : ℝ) := by
      rw [show (9+24*(0.4833 : ℝ)) = 20.5992 by norm_num]
      rw [show (4.5386352 : ℝ) = Real.sqrt (4.5386352^2) by rw [Real.sqrt_sq]; norm_num]
      apply Real.sqrt_le_sqrt; norm_num
    linarith
  have ht0pos : (0 : ℝ) ≤ t0 := by linarith
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3.7693166))
    (Set.mem_Ici.mpr ht0pos) ha
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr ht0pos)
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3.7693176)) hb
  have hTeq : massartT t0 t0 = t0^2 * (massartPhi t0 - massartPsi t0 + (0.4833 : ℝ) / (1+2*t0 / 3))
    := by
    unfold massartT; ring
  rw [hTeq]
  have hfactor_pos : (0 : ℝ) < massartPhi t0 - massartPsi t0 + (0.4833 : ℝ) / (1+2*t0 / 3) := by
    have hphi_ge : massartPhi 3.7693166 ≤ massartPhi t0 := hphimono
    have hpsi_le : massartPsi t0 ≤ massartPsi 3.7693176 := hpsimono
    have hdenom_le : (1 + 2*t0 / 3 : ℝ) ≤ 1 + 2*(3.7693176 : ℝ) / 3 := by linarith
    have hdenom_pos : (0 : ℝ) < 1+2*t0 / 3 := by linarith
    have hdenom_pos' : (0 : ℝ) < 1 + 2*(3.7693176 : ℝ) / 3 := by norm_num
    have hrecip_ge : (0.4833 : ℝ) / (1 + 2*(3.7693176 : ℝ) / 3) ≤ (0.4833 : ℝ) / (1+2*t0 / 3) :=
      div_le_div_of_nonneg_left (by norm_num) hdenom_pos hdenom_le
    have hphi_val : massartPhi (3.7693166 : ℝ)
        = (3.7693166 : ℝ) - 3*(3.7693166 : ℝ)^2 / (2*(3+2*(3.7693166 : ℝ))) - Real.log (1+3.7693166)
          := rfl
    have hpsi_val : massartPsi (3.7693176 : ℝ)
        = -Real.log (1+3.7693176) + (3 / 2)*Real.log (1+2*(3.7693176 : ℝ) / 3) := rfl
    have key1 : Real.log ((1 : ℝ)+3.7693166) ≤ 1.5622031 := by
      have heq : (1 : ℝ)+3.7693166 = 4.7693166 := by norm_num
      rw [heq]; exact massart_log_1a_bound
    have key2 : (1.5622032 : ℝ) ≤ Real.log ((1 : ℝ)+3.7693176) := by
      have heq : (1 : ℝ)+3.7693176 = 4.7693176 := by norm_num
      rw [heq]; exact massart_log_1b_bound
    have key3 : Real.log (1+2*(3.7693176 : ℝ) / 3) ≤ 1.2564358 := by
      have heq : (1 : ℝ)+2*(3.7693176 : ℝ) / 3 = 3.5128784 := by norm_num
      rw [heq]; exact massart_log_1c_bound
    have hphi_lb : (0.1848757 : ℝ) ≤ massartPhi (3.7693166 : ℝ) := by
      rw [hphi_val]
      nlinarith [key1]
    have hpsi_ub : massartPsi (3.7693176 : ℝ) ≤ 0.3224505 := by
      rw [hpsi_val]
      nlinarith [key2, key3]
    have hexact : (0.4833 : ℝ) / (1 + 2*(3.7693176 : ℝ) / 3) = 604125 / 4391098 := by norm_num
    linarith [hphi_ge, hpsi_le, hrecip_ge, hphi_lb, hpsi_ub, hexact]
  positivity

/-! ## Lemma 2, part (b) : the near-zero Taylor-remainder piece

Massart's own monotonicity argument for `R(t) := (1+2t / 3)·ψ(t)² / φ(t)` on `(0,3.37]` breaks
down structurally as `t → 0` (both `φ` and `ψ` vanish, so a crude interval-monotonicity bound
against the endpoints of a bracket loses all precision). This block instead gives a genuine
Taylor-remainder argument, valid on `(0, 0.006]`, via `Real.abs_log_sub_add_sum_range_le`
(truncated power-series bound for `log(1+x)`) applied at orders matching each term's leading
behaviour : `φ(t) = Θ(t⁴)` needs the log expanded to `O(t⁴)` (order 4 truncation with `t⁵`
remainder), while `ψ(t) = Θ(t²)` only needs order-2 / 3 truncations. -/

private theorem massart_log_one_add_bounds4 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    t - t^2 / 2 + t^3 / 3 - t^4 / 4 - t^5 / (1-t) ≤ Real.log (1+t) ∧
    Real.log (1+t) ≤ t - t^2 / 2 + t^3 / 3 - t^4 / 4 + t^5 / (1-t) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rwa [abs_neg, abs_of_pos ht0]) 4
  rw [abs_neg, abs_of_pos ht0] at h
  norm_num at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> nlinarith [h.1, h.2]

private theorem massart_log_one_add_bounds3 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    t - t^2 / 2 + t^3 / 3 - t^4 / (1-t) ≤ Real.log (1+t) ∧
    Real.log (1+t) ≤ t - t^2 / 2 + t^3 / 3 + t^4 / (1-t) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rwa [abs_neg, abs_of_pos ht0]) 3
  rw [abs_neg, abs_of_pos ht0] at h
  norm_num at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> nlinarith [h.1, h.2]

private theorem massart_log_one_add_2t3_bounds (t : ℝ) (ht0 : 0 < t) (ht1 : t < 3 / 2) :
    (2*t / 3) - (2*t / 3)^2 / 2 - (2*t / 3)^3 / (1-2*t / 3) ≤ Real.log (1+2*t / 3) ∧
    Real.log (1+2*t / 3) ≤ (2*t / 3) - (2*t / 3)^2 / 2 + (2*t / 3)^3 / (1-2*t / 3) := by
  have hx : |(-(2*t / 3) : ℝ)| < 1 := by
    rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 2*t / 3)]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le (x := -(2*t / 3)) hx 2
  rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 2*t / 3)] at h
  norm_num at h
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> nlinarith [h.1, h.2]

private theorem massart_A_upper_bound (t : ℝ) (ht0 : 0 < t) :
    3*t^2 / (2*(3+2*t)) ≤ t^2 / 2 - t^3 / 3 + 2*t^4 / 9 := by
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2*(3+2*t))]
  nlinarith [sq_nonneg t, pow_pos ht0 5]

/-- `φ(t) ≥ 0.0216·t⁴` for `0 < t ≤ 0.006` — the Taylor-remainder lower bound on `φ` needed
near `t = 0`, where the crude interval-monotonicity bracket loses all precision. -/
theorem massartPhi_lower_near_zero (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 0.006) :
    (0.0216 : ℝ) * t^4 ≤ massartPhi t := by
  unfold massartPhi
  have h1 := massart_A_upper_bound t ht0
  have h2 := (massart_log_one_add_bounds4 t ht0 (by linarith)).2
  have hpos : (0 : ℝ) < 1 - t := by linarith
  have hbound : t^5 / (1-t) ≤ 0.0061 * t^4 := by
    rw [div_le_iff₀ hpos]
    nlinarith [pow_pos ht0 4]
  nlinarith [h1, h2, hbound]

/-- `ψ(t) ≥ 0` for `0 < t ≤ 0.006` — a Taylor-remainder confirmation of `ψ`'s already-known
sign (via `massartPsi_monotoneOn` and `ψ(0)=0`), stated at explicit series precision since it
feeds directly into the squared upper bound below. -/
theorem massartPsi_nonneg_small (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 0.006) :
    (0 : ℝ) ≤ massartPsi t := by
  unfold massartPsi
  have h1 := (massart_log_one_add_bounds3 t ht0 (by linarith)).2
  have h2 := (massart_log_one_add_2t3_bounds t ht0 (by linarith)).1
  have hpos1 : (0 : ℝ) < 1 - t := by linarith
  have hpos2 : (0 : ℝ) < 1 - 2*t / 3 := by linarith
  have hb1 : t^4 / (1-t) ≤ (0.0061 : ℝ) * t^3 := by
    rw [div_le_iff₀ hpos1]; nlinarith [pow_pos ht0 3]
  have hb2 : (2*t / 3)^3 / (1-2*t / 3) ≤ (0.3 : ℝ) * t^3 := by
    rw [div_le_iff₀ hpos2]; nlinarith [pow_pos ht0 3]
  nlinarith [h1, h2, hb1, hb2]

/-- `ψ(t) ≤ 0.16739·t²` for `0 < t ≤ 0.006` — the Taylor-remainder upper bound on `ψ` needed
near `t = 0`. -/
theorem massartPsi_upper_near_zero (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 0.006) :
    massartPsi t ≤ (0.16739 : ℝ) * t^2 := by
  unfold massartPsi
  have h1 := (massart_log_one_add_bounds3 t ht0 (by linarith)).1
  have h2 := (massart_log_one_add_2t3_bounds t ht0 (by linarith)).2
  have hpos1 : (0 : ℝ) < 1 - t := by linarith
  have hpos2 : (0 : ℝ) < 1 - 2*t / 3 := by linarith
  have hb1 : (4*t^3 / 9) / (1-2*t / 3) ≤ (0.447 : ℝ) * t^3 := by
    rw [div_le_iff₀ hpos2]; nlinarith [pow_pos ht0 3]
  have hb2 : t^4 / (1-t) ≤ (0.0061 : ℝ) * t^3 := by
    rw [div_le_iff₀ hpos1]; nlinarith [pow_pos ht0 3]
  have hcube_eq : (3 / 2 : ℝ) * ((2*t / 3)^3 / (1-2*t / 3)) = (4*t^3 / 9) / (1-2*t / 3) := by ring
  nlinarith [h1, h2, hb1, hb2, hcube_eq]

/-- **The near-zero case of Lemma 2(b)'s discriminant bound** : `(1+2t / 3)ψ(t)² < 4θφ(t)` for
`0 < t ≤ 0.006` (`θ = 0.4833`), i.e. `Δ(t) < 0` in Massart's notation. This is the piece of
Lemma 2(b) that needs Taylor remainders rather than the crude interval-monotonicity bracket
used for the rest of `(0.006, 3.37]`. -/
theorem massartDelta_neg_near_zero (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 0.006) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have hphi := massartPhi_lower_near_zero t ht0 ht1
  have hpsi := massartPsi_upper_near_zero t ht0 ht1
  have hpsi_nonneg := massartPsi_nonneg_small t ht0 ht1
  have hsq : (massartPsi t)^2 ≤ (0.16739 : ℝ)^2 * t^4 := by
    nlinarith [hpsi, hpsi_nonneg, sq_nonneg (massartPsi t - 0.16739*t^2)]
  nlinarith [hphi, hsq, pow_pos ht0 4]

/-! ## Lemma 2, part (b) : case (i), `t ≥ 3.37`

Massart's own route for `2φ(t) - ψ(t) > 0` on `[3.37, ∞)` goes through auxiliary functions
`R₀, R₁, R₂` whose claimed derivative relations do not check out against the paper's own
printed formulas (see the module note above `massartPsi` — `R₁`'s derivative claim fails
independent automatic-differentiation verification). This block instead gives a **direct
derivative-sign argument** : `2φ(t) - ψ(t)` has derivative `t(2t²-2t-3) / ((3+2t)²(1+t))`
(a clean rational identity, confirmed independently by symbolic differentiation), which is
`≥ 0` once `2t²-2t-3 ≥ 0`, i.e. `t ≥ (1+√7) / 2 ≈ 1.823` — comfortably below `3.37`. Monotonicity
on `[3.37,∞)` then reduces the whole range to the single numeric check at `t = 3.37`, done via
the same truncated-series `Real.log` bounds used above. -/

private theorem massart_exprI_hasDerivAt (t : ℝ) (ht : -1 < t) :
    HasDerivAt (fun t => 2*massartPhi t - massartPsi t)
      (2*(t^3 / ((3+2*t)^2*(1+t))) - (-(1 / (1+t)) + 1 / (1+2*t / 3))) t :=
  ((massartPhi_hasDerivAt t ht).const_mul 2).sub (massartPsi_hasDerivAt t ht)

private theorem massart_exprI_deriv_eq (t : ℝ) (ht : -1 < t) :
    2*(t^3 / ((3+2*t)^2*(1+t))) - (-(1 / (1+t)) + 1 / (1+2*t / 3))
      = t*(2*t^2-2*t-3) / ((3+2*t)^2*(1+t)) := by
  have h1 : (3 : ℝ)+2*t ≠ 0 := by intro hc; nlinarith
  have h2 : (1 : ℝ)+t ≠ 0 := by linarith
  have h3 : (1 : ℝ)+2*t / 3 ≠ 0 := by intro hc; nlinarith
  field_simp
  ring

private theorem massart_exprI_deriv_nonneg (t : ℝ) (ht : (3.37 : ℝ) ≤ t) :
    (0 : ℝ) ≤ t*(2*t^2-2*t-3) / ((3+2*t)^2*(1+t)) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hnum : (0 : ℝ) ≤ t*(2*t^2-2*t-3) := by nlinarith [sq_nonneg (t-3.37)]
  have hden : (0 : ℝ) < (3+2*t)^2*(1+t) := by positivity
  exact div_nonneg hnum hden.le

private theorem massart_exprI_monotoneOn :
    MonotoneOn (fun t => 2*massartPhi t - massartPsi t) (Set.Ici (3.37 : ℝ)) := by
  have hcont : ContinuousOn (fun t => 2*massartPhi t - massartPsi t) (Set.Ici (3.37 : ℝ)) := by
    intro x hx; simp only [Set.mem_Ici] at hx
    exact (massart_exprI_hasDerivAt x (by linarith)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t => 2*massartPhi t - massartPsi t)
      (Set.Ioi (3.37 : ℝ)) := by
    intro x hx; simp only [Set.mem_Ioi] at hx
    exact (massart_exprI_hasDerivAt x (by linarith)).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ici (3.37 : ℝ)),
      0 ≤ deriv (fun t => 2*massartPhi t - massartPsi t) x := by
    rw [interior_Ici]; intro x hx; simp only [Set.mem_Ioi] at hx
    have hd := massart_exprI_hasDerivAt x (by linarith)
    rw [hd.deriv, massart_exprI_deriv_eq x (by linarith)]
    exact massart_exprI_deriv_nonneg x hx.le
  exact monotoneOn_of_deriv_nonneg (convex_Ici 3.37) hcont
    (by rw [interior_Ici]; exact hdiff) hderiv_nonneg

private theorem massart_log_i1_bound : Real.log (4.37 : ℝ) ≤ (1.4747693 : ℝ) := by
  have key := massart_log_near_helper 4 (-0.0925) 1.4747542 1.4747693
    (by norm_num) (by norm_num) 4
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - (-0.0925)) = 4.37 := by norm_num
  rw [hveq] at key; exact key.2

private theorem massart_log_i2_bound : Real.log ((487 : ℝ) / 150) ≤ (1.1776927 : ℝ) := by
  have key := massart_log_near_helper 4 ((113 : ℝ) / 600) 1.1775827 1.1776927
    (by norm_num) (by norm_num) 5
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - (113 : ℝ) / 600) = (487 : ℝ) / 150 := by norm_num
  rw [hveq] at key; exact key.2

private theorem massart_exprI_pos_at_337 :
    (0 : ℝ) < 2*massartPhi (3.37 : ℝ) - massartPsi (3.37 : ℝ) := by
  have hphi_val : massartPhi (3.37 : ℝ)
      = (3.37 : ℝ) - 3*(3.37 : ℝ)^2 / (2*(3+2*(3.37 : ℝ))) - Real.log (1+3.37) := rfl
  have hpsi_val : massartPsi (3.37 : ℝ)
      = -Real.log (1+3.37) + (3 / 2)*Real.log (1+2*(3.37 : ℝ) / 3) := rfl
  have hrat : 3*(3.37 : ℝ)^2 / (2*(3+2*(3.37 : ℝ))) = 340707 / 194800 := by norm_num
  have key1 : Real.log ((1 : ℝ)+3.37) ≤ 1.4747693 := by
    have heq : (1 : ℝ)+3.37 = 4.37 := by norm_num
    rw [heq]; exact massart_log_i1_bound
  have key2 : Real.log (1+2*(3.37 : ℝ) / 3) ≤ 1.1776927 := by
    have heq : (1 : ℝ)+2*(3.37 : ℝ) / 3 = (487 : ℝ) / 150 := by norm_num
    rw [heq]; exact massart_log_i2_bound
  rw [hphi_val, hpsi_val, hrat]
  nlinarith [key1, key2]

/-- **Case (i) of Lemma 2(b)'s discriminant argument** : `2φ(t) - ψ(t) > 0` for all `t ≥ 3.37`.
Via `massart_exprI_monotoneOn` (the derivative-sign argument above) reducing to the single
numeric check `massart_exprI_pos_at_337`. -/
theorem massart_two_phi_sub_psi_pos (t : ℝ) (ht : (3.37 : ℝ) ≤ t) :
    (0 : ℝ) < 2*massartPhi t - massartPsi t := by
  have hmono := massart_exprI_monotoneOn (Set.mem_Ici.mpr (le_refl (3.37 : ℝ)))
    (Set.mem_Ici.mpr ht) ht
  have hbase := massart_exprI_pos_at_337
  linarith


/-! ## Lemma 2(b) : the mechanical interval grid, t in [0.006, 3.37]

Massart's own monotonicity argument for the discriminant Delta(t) breaks down as a clean
analytic proof (his own R0 / R1 / R2 auxiliary chain does not check out against the printed
formulas, per the module note above massartPsi). Dudley (2013, Section 1.5) confirms this and
resorts to a numerical grid check himself. This block does the same, but rigorously : for each
adjacent pair of grid points [a,b], monotonicity of massartPhi / massartPsi plus explicit
Real.log Taylor-remainder bounds at the two rational endpoints certify Delta(t) < 0 for the
WHOLE interval via a single crude bound (phi(a) lower, psi(b) upper). The grid itself is
adaptive (not a fixed width) : built by a Python generator that greedily finds the largest safe
step at each point via binary search against the same certificate this file checks in Lean,
before any Lean was written (this project convention of numerical pre-verification). 86
brackets in total, growing from ~0.0007 wide near t=0.006 (where phi(t) is still tiny, of the
same order as the near-zero regime) to the full 0.05 max step by around t=1.1.
-/

private theorem massart_grid_0_a :
    Real.log (1+((3 : ℝ) / 500)) ≤ (0.00598207167754746569 : ℝ) := by
  have key := massart_log_near_helper (1 : ℝ) ((-3 : ℝ) / 500) (0.00598207167754746230 : ℝ)
    (0.00598207167754746569 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-3 : ℝ) / 500)) = 1+((3 : ℝ) / 500) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_0_b1 :
    (0.00704963675195401717 : ℝ) ≤ Real.log (1+((1244566930942396159 : ℝ) / 175921860444160000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1244566930942396159 : ℝ) / 175921860444160000000)
    (0.00704963675195401717 : ℝ) (0.00704963675195402982 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1244566930942396159 : ℝ) / 175921860444160000000)) = 1+
    ((1244566930942396159 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_0_b2 :
    Real.log (1+2*(((1244566930942396159 : ℝ) / 175921860444160000000)) / 3) ≤
      (0.00470527543266741932 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1244566930942396159 : ℝ) / 263882790666240000000)
    (0.00470527543266731500 : ℝ) (0.00470527543266741932 : ℝ)
    (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1244566930942396159 : ℝ) / 263882790666240000000)) = 1+2*
    (((1244566930942396159 : ℝ) / 175921860444160000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_0 (t : ℝ) (ht0 : ((3 : ℝ) / 500) ≤ t) (ht1 : t ≤
    ((1244566930942396159 : ℝ) / 175921860444160000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((3 : ℝ) / 500) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((3 : ℝ) / 500)) = ((3 : ℝ) / 500) - 3*(((3 : ℝ) / 500))^2 / (2*(3+
    2*(((3 : ℝ)/
    500)))) - Real.log (1+((3 : ℝ) / 500)) := rfl
  have hpsi_b_val : massartPsi (((1244566930942396159 : ℝ) / 175921860444160000000)) = -Real.log (1+
    ((1244566930942396159 : ℝ) / 175921860444160000000)) + (3 / 2)*Real.log (1+2*
      (((1244566930942396159 : ℝ) / 175921860444160000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((3 : ℝ) / 500)) ≤ (0.00598207167754746569 : ℝ) := massart_grid_0_a
  have key2 : (0.00704963675195401717 : ℝ) ≤ Real.log ((1 : ℝ)+((1244566930942396159 : ℝ)/
    175921860444160000000)) := massart_grid_0_b1
  have key3 : Real.log (1+2*(((1244566930942396159 : ℝ) / 175921860444160000000) : ℝ) / 3) ≤
    (0.00470527543266741932 : ℝ) := massart_grid_0_b2
  have hrat_a : 3*(((3 : ℝ) / 500) : ℝ)^2 / (2*(3+2*(((3 : ℝ) / 500)))) = ((9 : ℝ) / 502000) := by
    norm_num
  have hphi_a_lo : (3.559994466E-11 : ℝ) ≤ massartPhi (((3 : ℝ) / 500)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((1244566930942396159 : ℝ) / 175921860444160000000)) ≤
    (0.00000827639704711181 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((1244566930942396159 : ℝ) / 175921860444160000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((3 : ℝ) / 500)) ≤ massartPhi t := hphimono
  have h1 : massartPsi t ≤ (0.00000827639704711181 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (3.559994466E-11 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((1244566930942396159 : ℝ) / 175921860444160000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00000827639704711181 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((1244566930942396159 : ℝ) / 175921860444160000000) : ℝ) / 3) *
    (0.00000827639704711181 : ℝ)^2 < 4*(0.4833 : ℝ) * (3.559994466E-11 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((1244566930942396159 : ℝ)/
    175921860444160000000) : ℝ) / 3) * (0.00000827639704711181 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_1_a :
    Real.log (1+((1244566930942396159 : ℝ) / 175921860444160000000)) ≤ (0.00704963675195402982 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1244566930942396159 : ℝ) / 175921860444160000000)
    (0.00704963675195401717 : ℝ) (0.00704963675195402982 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1244566930942396159 : ℝ) / 175921860444160000000)) = 1+
    ((1244566930942396159 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_1_b1 :
    (0.00830685177991836916 : ℝ) ≤ Real.log (1+((1467443298291998811 : ℝ) / 175921860444160000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1467443298291998811 : ℝ) / 175921860444160000000)
    (0.00830685177991836916 : ℝ) (0.00830685177991841644 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1467443298291998811 : ℝ) / 175921860444160000000)) = 1+
    ((1467443298291998811 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_1_b2 :
    Real.log (1+2*(((1467443298291998811 : ℝ) / 175921860444160000000)) / 3) ≤
      (0.00554556118274970201 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-489147766097332937 : ℝ) / 87960930222080000000)
    (0.00554556118274970016 : ℝ) (0.00554556118274970201 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-489147766097332937 : ℝ) / 87960930222080000000)) = 1+2*
    (((1467443298291998811 : ℝ) / 175921860444160000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_1 (t : ℝ) (ht0 : ((1244566930942396159 : ℝ) / 175921860444160000000) ≤ t)
  (ht1 :
  t ≤ ((1467443298291998811 : ℝ) / 175921860444160000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((1244566930942396159 : ℝ) / 175921860444160000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((1244566930942396159 : ℝ) / 175921860444160000000)) =
    ((1244566930942396159 : ℝ) / 175921860444160000000) - 3*(((1244566930942396159 : ℝ)/
      175921860444160000000))^2 / (2*(3+2*(((1244566930942396159 : ℝ) / 175921860444160000000)))) -
        Real.log (1+((1244566930942396159 : ℝ) / 175921860444160000000)) := rfl
  have hpsi_b_val : massartPsi (((1467443298291998811 : ℝ) / 175921860444160000000)) = -Real.log (1+
    ((1467443298291998811 : ℝ) / 175921860444160000000)) + (3 / 2)*Real.log (1+2*
      (((1467443298291998811 : ℝ) / 175921860444160000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((1244566930942396159 : ℝ) / 175921860444160000000)) ≤
    (0.00704963675195402982 : ℝ) := massart_grid_1_a
  have key2 : (0.00830685177991836916 : ℝ) ≤ Real.log ((1 : ℝ)+((1467443298291998811 : ℝ)/
    175921860444160000000)) := massart_grid_1_b1
  have key3 : Real.log (1+2*(((1467443298291998811 : ℝ) / 175921860444160000000) : ℝ) / 3) ≤
    (0.00554556118274970201 : ℝ) := massart_grid_1_b2
  have hrat_a : 3*(((1244566930942396159 : ℝ) / 175921860444160000000) : ℝ)^2 / (2*(3+2*
    (((1244566930942396159 : ℝ) / 175921860444160000000)))) =
      ((4646840536786125269366862781493859843 : ℝ) / 186566792012561700167650675271925760000000) :=
        by
        norm_num
  have hphi_a_lo : (6.867066286E-11 : ℝ) ≤ massartPhi (((1244566930942396159 : ℝ)/
    175921860444160000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((1467443298291998811 : ℝ) / 175921860444160000000)) ≤
    (0.00001148999420618386 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((1467443298291998811 : ℝ) / 175921860444160000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((1244566930942396159 : ℝ) / 175921860444160000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00001148999420618386 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (6.867066286E-11 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((1467443298291998811 : ℝ) / 175921860444160000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00001148999420618386 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((1467443298291998811 : ℝ) / 175921860444160000000) : ℝ) / 3) *
    (0.00001148999420618386 : ℝ)^2 < 4*(0.4833 : ℝ) * (6.867066286E-11 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((1467443298291998811 : ℝ)/
    175921860444160000000) : ℝ) / 3) * (0.00001148999420618386 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_2_a :
    Real.log (1+((1467443298291998811 : ℝ) / 175921860444160000000)) ≤ (0.00830685177991841644 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1467443298291998811 : ℝ) / 175921860444160000000)
    (0.00830685177991836916 : ℝ) (0.00830685177991841644 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1467443298291998811 : ℝ) / 175921860444160000000)) = 1+
    ((1467443298291998811 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_2_b1 :
    (0.00978706977294107715 : ℝ) ≤ Real.log (1+((216276570922892301 : ℝ) / 21990232555520000000)) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-216276570922892301 : ℝ) / 21990232555520000000)
    (0.00978706977294107715 : ℝ) (0.00978706977294125399 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-216276570922892301 : ℝ) / 21990232555520000000)) = 1+
    ((216276570922892301 : ℝ) / 21990232555520000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_2_b2 :
    Real.log (1+2*(((216276570922892301 : ℝ) / 21990232555520000000)) / 3) ≤ (0.00653534455054005334
      : ℝ) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-72092190307630767 : ℝ) / 10995116277760000000)
    (0.00653534455054004646 : ℝ) (0.00653534455054005334 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-72092190307630767 : ℝ) / 10995116277760000000)) = 1+2*
    (((216276570922892301 : ℝ) / 21990232555520000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_2 (t : ℝ) (ht0 : ((1467443298291998811 : ℝ) / 175921860444160000000) ≤ t)
  (ht1 :
  t ≤ ((216276570922892301 : ℝ) / 21990232555520000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((1467443298291998811 : ℝ) / 175921860444160000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((1467443298291998811 : ℝ) / 175921860444160000000)) =
    ((1467443298291998811 : ℝ) / 175921860444160000000) - 3*(((1467443298291998811 : ℝ)/
      175921860444160000000))^2 / (2*(3+2*(((1467443298291998811 : ℝ) / 175921860444160000000)))) -
        Real.log (1+((1467443298291998811 : ℝ) / 175921860444160000000)) := rfl
  have hpsi_b_val : massartPsi (((216276570922892301 : ℝ) / 21990232555520000000)) = -Real.log (1+
    ((216276570922892301 : ℝ) / 21990232555520000000)) + (3 / 2)*Real.log (1+2*(((216276570922892301
      : ℝ)/
      21990232555520000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((1467443298291998811 : ℝ) / 175921860444160000000)) ≤
    (0.00830685177991841644 : ℝ) := massart_grid_2_a
  have key2 : (0.00978706977294107715 : ℝ) ≤ Real.log ((1 : ℝ)+((216276570922892301 : ℝ)/
    21990232555520000000)) := massart_grid_2_b1
  have key3 : Real.log (1+2*(((216276570922892301 : ℝ) / 21990232555520000000) : ℝ) / 3) ≤
    (0.00653534455054005334 : ℝ) := massart_grid_2_b2
  have hrat_a : 3*(((1467443298291998811 : ℝ) / 175921860444160000000) : ℝ)^2 / (2*(3+2*
    (((1467443298291998811 : ℝ) / 175921860444160000000)))) =
      ((2153389833702100200537100661625413721 : ℝ) / 62241209104444804237380588069191680000000) :=
        by
        norm_num
  have hphi_a_lo : (1.3241047566E-10 : ℝ) ≤ massartPhi (((1467443298291998811 : ℝ)/
    175921860444160000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((216276570922892301 : ℝ) / 21990232555520000000)) ≤
    (0.00001594705286900286 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((216276570922892301 : ℝ) / 21990232555520000000)) :=
    hpsimono
  have hphi_t_ge : massartPhi (((1467443298291998811 : ℝ) / 175921860444160000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00001594705286900286 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (1.3241047566E-10 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((216276570922892301 : ℝ) / 21990232555520000000) : ℝ) / 3 := by
    linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00001594705286900286 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((216276570922892301 : ℝ) / 21990232555520000000) : ℝ) / 3) *
    (0.00001594705286900286 : ℝ)^2 < 4*(0.4833 : ℝ) * (1.3241047566E-10 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((216276570922892301 : ℝ)/
    21990232555520000000) : ℝ) / 3) * (0.00001594705286900286 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_3_a :
    Real.log (1+((216276570922892301 : ℝ) / 21990232555520000000)) ≤ (0.00978706977294125399 : ℝ) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-216276570922892301 : ℝ) / 21990232555520000000)
    (0.00978706977294107715 : ℝ) (0.00978706977294125399 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-216276570922892301 : ℝ) / 21990232555520000000)) = 1+
    ((216276570922892301 : ℝ) / 21990232555520000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_3_b1 :
    (0.01152937803429580609 : ℝ) ≤ Real.log (1+((2040007042205678441 : ℝ) / 175921860444160000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-2040007042205678441 : ℝ) / 175921860444160000000)
    (0.01152937803429580609 : ℝ) (0.01152937803429581377 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-2040007042205678441 : ℝ) / 175921860444160000000)) = 1+
    ((2040007042205678441 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_3_b2 :
    Real.log (1+2*(((2040007042205678441 : ℝ) / 175921860444160000000)) / 3) ≤
      (0.00770100266557755575 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-2040007042205678441 : ℝ) / 263882790666240000000)
    (0.00770100266557753003 : ℝ) (0.00770100266557755575 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-2040007042205678441 : ℝ) / 263882790666240000000)) = 1+2*
    (((2040007042205678441 : ℝ) / 175921860444160000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_3 (t : ℝ) (ht0 : ((216276570922892301 : ℝ) / 21990232555520000000) ≤ t) (ht1
  : t
  ≤ ((2040007042205678441 : ℝ) / 175921860444160000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((216276570922892301 : ℝ) / 21990232555520000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((216276570922892301 : ℝ) / 21990232555520000000)) =
    ((216276570922892301 : ℝ) / 21990232555520000000) - 3*(((216276570922892301 : ℝ)/
      21990232555520000000))^2 / (2*(3+2*(((216276570922892301 : ℝ) / 21990232555520000000)))) -
        Real.log
        (1+((216276570922892301 : ℝ) / 21990232555520000000)) := rfl
  have hpsi_b_val : massartPsi (((2040007042205678441 : ℝ) / 175921860444160000000)) = -Real.log (1+
    ((2040007042205678441 : ℝ) / 175921860444160000000)) + (3 / 2)*Real.log (1+2*
      (((2040007042205678441 : ℝ) / 175921860444160000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((216276570922892301 : ℝ) / 21990232555520000000)) ≤
    (0.00978706977294125399 : ℝ) := massart_grid_3_a
  have key2 : (0.01152937803429580609 : ℝ) ≤ Real.log ((1 : ℝ)+((2040007042205678441 : ℝ)/
    175921860444160000000)) := massart_grid_3_b1
  have key3 : Real.log (1+2*(((2040007042205678441 : ℝ) / 175921860444160000000) : ℝ) / 3) ≤
    (0.00770100266557755575 : ℝ) := massart_grid_3_b2
  have hrat_a : 3*(((216276570922892301 : ℝ) / 21990232555520000000) : ℝ)^2 / (2*(3+2*
    (((216276570922892301 : ℝ) / 21990232555520000000)))) = ((46775555130164863531105339245074601 :
      ℝ)/
      973481951812909761750392750735360000000) := by norm_num
  have hphi_a_lo : (2.5519497713E-10 : ℝ) ≤ massartPhi (((216276570922892301 : ℝ) /
    21990232555520000000))
    := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((2040007042205678441 : ℝ) / 175921860444160000000)) ≤
    (0.00002212596407052754 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((2040007042205678441 : ℝ) / 175921860444160000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((216276570922892301 : ℝ) / 21990232555520000000)) ≤ massartPhi t :=
    hphimono
  have h1 : massartPsi t ≤ (0.00002212596407052754 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (2.5519497713E-10 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((2040007042205678441 : ℝ) / 175921860444160000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00002212596407052754 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((2040007042205678441 : ℝ) / 175921860444160000000) : ℝ) / 3) *
    (0.00002212596407052754 : ℝ)^2 < 4*(0.4833 : ℝ) * (2.5519497713E-10 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((2040007042205678441 : ℝ)/
    175921860444160000000) : ℝ) / 3) * (0.00002212596407052754 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_4_a :
    Real.log (1+((2040007042205678441 : ℝ) / 175921860444160000000)) ≤ (0.01152937803429581377 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-2040007042205678441 : ℝ) / 175921860444160000000)
    (0.01152937803429580609 : ℝ) (0.01152937803429581377 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-2040007042205678441 : ℝ) / 175921860444160000000)) = 1+
    ((2040007042205678441 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_4_b1 :
    (0.01357953527921964317 : ℝ) ≤ Real.log (1+((1202615554806405793 : ℝ) / 87960930222080000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1202615554806405793 : ℝ) / 87960930222080000000)
    (0.01357953527921964317 : ℝ) (0.01357953527921967703 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1202615554806405793 : ℝ) / 87960930222080000000)) = 1+
    ((1202615554806405793 : ℝ) / 87960930222080000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_4_b2 :
    Real.log (1+2*(((1202615554806405793 : ℝ) / 87960930222080000000)) / 3) ≤
      (0.00907348180868123840 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1202615554806405793 : ℝ) / 131941395333120000000)
    (0.00907348180868114224 : ℝ) (0.00907348180868123840 : ℝ)
    (by norm_num) (by norm_num) 7
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1202615554806405793 : ℝ) / 131941395333120000000)) = 1+2*
    (((1202615554806405793 : ℝ) / 87960930222080000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_4 (t : ℝ) (ht0 : ((2040007042205678441 : ℝ) / 175921860444160000000) ≤ t)
  (ht1 :
  t ≤ ((1202615554806405793 : ℝ) / 87960930222080000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((2040007042205678441 : ℝ) / 175921860444160000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((2040007042205678441 : ℝ) / 175921860444160000000)) =
    ((2040007042205678441 : ℝ) / 175921860444160000000) - 3*(((2040007042205678441 : ℝ)/
      175921860444160000000))^2 / (2*(3+2*(((2040007042205678441 : ℝ) / 175921860444160000000)))) -
        Real.log (1+((2040007042205678441 : ℝ) / 175921860444160000000)) := rfl
  have hpsi_b_val : massartPsi (((1202615554806405793 : ℝ) / 87960930222080000000)) = -Real.log (1+
    ((1202615554806405793 : ℝ) / 87960930222080000000)) + (3 / 2)*Real.log (1+2*
      (((1202615554806405793 : ℝ)/
      87960930222080000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((2040007042205678441 : ℝ) / 175921860444160000000)) ≤
    (0.01152937803429581377 : ℝ) := massart_grid_4_a
  have key2 : (0.01357953527921964317 : ℝ) ≤ Real.log ((1 : ℝ)+((1202615554806405793 : ℝ)/
    87960930222080000000)) := massart_grid_4_b1
  have key3 : Real.log (1+2*(((1202615554806405793 : ℝ) / 87960930222080000000) : ℝ) / 3) ≤
    (0.00907348180868123840 : ℝ) := massart_grid_4_b2
  have hrat_a : 3*(((2040007042205678441 : ℝ) / 175921860444160000000) : ℝ)^2 / (2*(3+2*
    (((2040007042205678441 : ℝ) / 175921860444160000000)))) =
      ((12484886196746282100292399995276571443 : ℝ) / 187126533229543085161943411185418240000000) :=
        by
        norm_num
  have hphi_a_lo : (4.9156949221E-10 : ℝ) ≤ massartPhi (((2040007042205678441 : ℝ)/
    175921860444160000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((1202615554806405793 : ℝ) / 87960930222080000000)) ≤
    (0.00003068743380221443 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((1202615554806405793 : ℝ) / 87960930222080000000)) :=
    hpsimono
  have hphi_t_ge : massartPhi (((2040007042205678441 : ℝ) / 175921860444160000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00003068743380221443 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (4.9156949221E-10 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((1202615554806405793 : ℝ) / 87960930222080000000) : ℝ) / 3 := by
    linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00003068743380221443 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((1202615554806405793 : ℝ) / 87960930222080000000) : ℝ) / 3) *
    (0.00003068743380221443 : ℝ)^2 < 4*(0.4833 : ℝ) * (4.9156949221E-10 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((1202615554806405793 : ℝ)/
    87960930222080000000) : ℝ) / 3) * (0.00003068743380221443 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_5_a :
    Real.log (1+((1202615554806405793 : ℝ) / 87960930222080000000)) ≤ (0.01357953527921967703 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1202615554806405793 : ℝ) / 87960930222080000000)
    (0.01357953527921964317 : ℝ) (0.01357953527921967703 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1202615554806405793 : ℝ) / 87960930222080000000)) = 1+
    ((1202615554806405793 : ℝ) / 87960930222080000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_5_b1 :
    (0.01599103427808995707 : ℝ) ≤ Real.log (1+((5671571289259996377 : ℝ) / 351843720888320000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-5671571289259996377 : ℝ) / 351843720888320000000)
    (0.01599103427808995707 : ℝ) (0.01599103427809010645 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-5671571289259996377 : ℝ) / 351843720888320000000)) = 1+
    ((5671571289259996377 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_5_b2 :
    Real.log (1+2*(((5671571289259996377 : ℝ) / 351843720888320000000)) / 3) ≤
      (0.01068905141029830397 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1890523763086665459 : ℝ) / 175921860444160000000)
    (0.01068905141029830010 : ℝ) (0.01068905141029830397 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1890523763086665459 : ℝ) / 175921860444160000000)) = 1+2*
    (((5671571289259996377 : ℝ) / 351843720888320000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_5 (t : ℝ) (ht0 : ((1202615554806405793 : ℝ) / 87960930222080000000) ≤ t)
  (ht1 :
  t ≤ ((5671571289259996377 : ℝ) / 351843720888320000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((1202615554806405793 : ℝ) / 87960930222080000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((1202615554806405793 : ℝ) / 87960930222080000000)) =
    ((1202615554806405793 : ℝ) / 87960930222080000000) - 3*(((1202615554806405793 : ℝ)/
      87960930222080000000))^2 / (2*(3+2*(((1202615554806405793 : ℝ) / 87960930222080000000)))) -
        Real.log
        (1+((1202615554806405793 : ℝ) / 87960930222080000000)) := rfl
  have hpsi_b_val : massartPsi (((5671571289259996377 : ℝ) / 351843720888320000000)) = -Real.log (1+
    ((5671571289259996377 : ℝ) / 351843720888320000000)) + (3 / 2)*Real.log (1+2*
      (((5671571289259996377 : ℝ) / 351843720888320000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((1202615554806405793 : ℝ) / 87960930222080000000)) ≤
    (0.01357953527921967703 : ℝ) := massart_grid_5_a
  have key2 : (0.01599103427808995707 : ℝ) ≤ Real.log ((1 : ℝ)+((5671571289259996377 : ℝ)/
    351843720888320000000)) := massart_grid_5_b1
  have key3 : Real.log (1+2*(((5671571289259996377 : ℝ) / 351843720888320000000) : ℝ) / 3) ≤
    (0.01068905141029830397 : ℝ) := massart_grid_5_b2
  have hrat_a : 3*(((1202615554806405793 : ℝ) / 87960930222080000000) : ℝ)^2 / (2*(3+2*
    (((1202615554806405793 : ℝ) / 87960930222080000000)))) = ((4338852517986957646935896840951876547
      : ℝ)/
      46845884204803017452401454754037760000000) := by norm_num
  have hphi_a_lo : (9.4627706117E-10 : ℝ) ≤ massartPhi (((1202615554806405793 : ℝ)/
    87960930222080000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((5671571289259996377 : ℝ) / 351843720888320000000)) ≤
    (0.00004254283735749889 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((5671571289259996377 : ℝ) / 351843720888320000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((1202615554806405793 : ℝ) / 87960930222080000000)) ≤ massartPhi t :=
    hphimono
  have h1 : massartPsi t ≤ (0.00004254283735749889 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (9.4627706117E-10 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((5671571289259996377 : ℝ) / 351843720888320000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00004254283735749889 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((5671571289259996377 : ℝ) / 351843720888320000000) : ℝ) / 3) *
    (0.00004254283735749889 : ℝ)^2 < 4*(0.4833 : ℝ) * (9.4627706117E-10 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((5671571289259996377 : ℝ)/
    351843720888320000000) : ℝ) / 3) * (0.00004254283735749889 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_6_a :
    Real.log (1+((5671571289259996377 : ℝ) / 351843720888320000000)) ≤ (0.01599103427809010645 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-5671571289259996377 : ℝ) / 351843720888320000000)
    (0.01599103427808995707 : ℝ) (0.01599103427809010645 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-5671571289259996377 : ℝ) / 351843720888320000000)) = 1+
    ((5671571289259996377 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_6_b1 :
    (0.01882631550807310957 : ℝ) ≤ Real.log (1+((6686666046144879937 : ℝ) / 351843720888320000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-6686666046144879937 : ℝ) / 351843720888320000000)
    (0.01882631550807310957 : ℝ) (0.01882631550807312211 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-6686666046144879937 : ℝ) / 351843720888320000000)) = 1+
    ((6686666046144879937 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_6_b2 :
    Real.log (1+2*(((6686666046144879937 : ℝ) / 351843720888320000000)) / 3) ≤
      (0.01259017537055160539 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-6686666046144879937 : ℝ) / 527765581332480000000)
    (0.01259017537055158834 : ℝ) (0.01259017537055160539 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-6686666046144879937 : ℝ) / 527765581332480000000)) = 1+2*
    (((6686666046144879937 : ℝ) / 351843720888320000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_6 (t : ℝ) (ht0 : ((5671571289259996377 : ℝ) / 351843720888320000000) ≤ t)
  (ht1 :
  t ≤ ((6686666046144879937 : ℝ) / 351843720888320000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((5671571289259996377 : ℝ) / 351843720888320000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((5671571289259996377 : ℝ) / 351843720888320000000)) =
    ((5671571289259996377 : ℝ) / 351843720888320000000) - 3*(((5671571289259996377 : ℝ)/
      351843720888320000000))^2 / (2*(3+2*(((5671571289259996377 : ℝ) / 351843720888320000000)))) -
        Real.log (1+((5671571289259996377 : ℝ) / 351843720888320000000)) := rfl
  have hpsi_b_val : massartPsi (((6686666046144879937 : ℝ) / 351843720888320000000)) = -Real.log (1+
    ((6686666046144879937 : ℝ) / 351843720888320000000)) + (3 / 2)*Real.log (1+2*
      (((6686666046144879937 : ℝ) / 351843720888320000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((5671571289259996377 : ℝ) / 351843720888320000000)) ≤
    (0.01599103427809010645 : ℝ) := massart_grid_6_a
  have key2 : (0.01882631550807310957 : ℝ) ≤ Real.log ((1 : ℝ)+((6686666046144879937 : ℝ)/
    351843720888320000000)) := massart_grid_6_b1
  have key3 : Real.log (1+2*(((6686666046144879937 : ℝ) / 351843720888320000000) : ℝ) / 3) ≤
    (0.01259017537055160539 : ℝ) := massart_grid_6_b2
  have hrat_a : 3*(((5671571289259996377 : ℝ) / 351843720888320000000) : ℝ)^2 / (2*(3+2*
    (((5671571289259996377 : ℝ) / 351843720888320000000)))) =
      ((32166720889158297495142038022053126129 : ℝ) / 250248683518004859486685701362155520000000) :=
        by
        norm_num
  have hphi_a_lo : (1.82021438873E-9 : ℝ) ≤ massartPhi (((5671571289259996377 : ℝ)/
    351843720888320000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((6686666046144879937 : ℝ) / 351843720888320000000)) ≤
    (0.00005894754775429852 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((6686666046144879937 : ℝ) / 351843720888320000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((5671571289259996377 : ℝ) / 351843720888320000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00005894754775429852 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (1.82021438873E-9 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((6686666046144879937 : ℝ) / 351843720888320000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00005894754775429852 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((6686666046144879937 : ℝ) / 351843720888320000000) : ℝ) / 3) *
    (0.00005894754775429852 : ℝ)^2 < 4*(0.4833 : ℝ) * (1.82021438873E-9 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((6686666046144879937 : ℝ)/
    351843720888320000000) : ℝ) / 3) * (0.00005894754775429852 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_7_a :
    Real.log (1+((6686666046144879937 : ℝ) / 351843720888320000000)) ≤ (0.01882631550807312211 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-6686666046144879937 : ℝ) / 351843720888320000000)
    (0.01882631550807310957 : ℝ) (0.01882631550807312211 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-6686666046144879937 : ℝ) / 351843720888320000000)) = 1+
    ((6686666046144879937 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_7_b1 :
    (0.02215812746550854458 : ℝ) ≤ Real.log (1+((7883214106100431541 : ℝ) / 351843720888320000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-7883214106100431541 : ℝ) / 351843720888320000000)
    (0.02215812746550854458 : ℝ) (0.02215812746550860982 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-7883214106100431541 : ℝ) / 351843720888320000000)) = 1+
    ((7883214106100431541 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_7_b2 :
    Real.log (1+2*(((7883214106100431541 : ℝ) / 351843720888320000000)) / 3) ≤
      (0.01482650355033387296 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-7883214106100431541 : ℝ) / 527765581332480000000)
    (0.01482650355033379780 : ℝ) (0.01482650355033387296 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-7883214106100431541 : ℝ) / 527765581332480000000)) = 1+2*
    (((7883214106100431541 : ℝ) / 351843720888320000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_7 (t : ℝ) (ht0 : ((6686666046144879937 : ℝ) / 351843720888320000000) ≤ t)
  (ht1 :
  t ≤ ((7883214106100431541 : ℝ) / 351843720888320000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((6686666046144879937 : ℝ) / 351843720888320000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((6686666046144879937 : ℝ) / 351843720888320000000)) =
    ((6686666046144879937 : ℝ) / 351843720888320000000) - 3*(((6686666046144879937 : ℝ)/
      351843720888320000000))^2 / (2*(3+2*(((6686666046144879937 : ℝ) / 351843720888320000000)))) -
        Real.log (1+((6686666046144879937 : ℝ) / 351843720888320000000)) := rfl
  have hpsi_b_val : massartPsi (((7883214106100431541 : ℝ) / 351843720888320000000)) = -Real.log (1+
    ((7883214106100431541 : ℝ) / 351843720888320000000)) + (3 / 2)*Real.log (1+2*
      (((7883214106100431541 : ℝ) / 351843720888320000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((6686666046144879937 : ℝ) / 351843720888320000000)) ≤
    (0.01882631550807312211 : ℝ) := massart_grid_7_a
  have key2 : (0.02215812746550854458 : ℝ) ≤ Real.log ((1 : ℝ)+((7883214106100431541 : ℝ)/
    351843720888320000000)) := massart_grid_7_b1
  have key3 : Real.log (1+2*(((7883214106100431541 : ℝ) / 351843720888320000000) : ℝ) / 3) ≤
    (0.01482650355033387296 : ℝ) := massart_grid_7_b2
  have hrat_a : 3*(((6686666046144879937 : ℝ) / 351843720888320000000) : ℝ)^2 / (2*(3+2*
    (((6686666046144879937 : ℝ) / 351843720888320000000)))) =
      ((134134508438000404880970085200435371907 : ℝ) / 752174669419280986531869995942543360000000)
        := by
        norm_num
  have hphi_a_lo : (3.49815544523E-9 : ℝ) ≤ massartPhi (((6686666046144879937 : ℝ)/
    351843720888320000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((7883214106100431541 : ℝ) / 351843720888320000000)) ≤
    (0.00008162785999226486 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((7883214106100431541 : ℝ) / 351843720888320000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((6686666046144879937 : ℝ) / 351843720888320000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00008162785999226486 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (3.49815544523E-9 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((7883214106100431541 : ℝ) / 351843720888320000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00008162785999226486 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((7883214106100431541 : ℝ) / 351843720888320000000) : ℝ) / 3) *
    (0.00008162785999226486 : ℝ)^2 < 4*(0.4833 : ℝ) * (3.49815544523E-9 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((7883214106100431541 : ℝ)/
    351843720888320000000) : ℝ) / 3) * (0.00008162785999226486 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_8_a :
    Real.log (1+((7883214106100431541 : ℝ) / 351843720888320000000)) ≤ (0.02215812746550860982 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-7883214106100431541 : ℝ) / 351843720888320000000)
    (0.02215812746550854458 : ℝ) (0.02215812746550860982 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-7883214106100431541 : ℝ) / 351843720888320000000)) = 1+
    ((7883214106100431541 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_8_b1 :
    (0.02607104031697413293 : ℝ) ≤ Real.log (1+((4646775858840762367 : ℝ) / 175921860444160000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-4646775858840762367 : ℝ) / 175921860444160000000)
    (0.02607104031697413293 : ℝ) (0.02607104031697414191 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-4646775858840762367 : ℝ) / 175921860444160000000)) = 1+
    ((4646775858840762367 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_8_b2 :
    Real.log (1+2*(((4646775858840762367 : ℝ) / 175921860444160000000)) / 3) ≤
      (0.01745599548703318023 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-4646775858840762367 : ℝ) / 263882790666240000000)
    (0.01745599548703317439 : ℝ) (0.01745599548703318023 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-4646775858840762367 : ℝ) / 263882790666240000000)) = 1+2*
    (((4646775858840762367 : ℝ) / 175921860444160000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_8 (t : ℝ) (ht0 : ((7883214106100431541 : ℝ) / 351843720888320000000) ≤ t)
  (ht1 :
  t ≤ ((4646775858840762367 : ℝ) / 175921860444160000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((7883214106100431541 : ℝ) / 351843720888320000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((7883214106100431541 : ℝ) / 351843720888320000000)) =
    ((7883214106100431541 : ℝ) / 351843720888320000000) - 3*(((7883214106100431541 : ℝ)/
      351843720888320000000))^2 / (2*(3+2*(((7883214106100431541 : ℝ) / 351843720888320000000)))) -
        Real.log (1+((7883214106100431541 : ℝ) / 351843720888320000000)) := rfl
  have hpsi_b_val : massartPsi (((4646775858840762367 : ℝ) / 175921860444160000000)) = -Real.log (1+
    ((4646775858840762367 : ℝ) / 175921860444160000000)) + (3 / 2)*Real.log (1+2*
      (((4646775858840762367 : ℝ) / 175921860444160000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((7883214106100431541 : ℝ) / 351843720888320000000)) ≤
    (0.02215812746550860982 : ℝ) := massart_grid_8_a
  have key2 : (0.02607104031697413293 : ℝ) ≤ Real.log ((1 : ℝ)+((4646775858840762367 : ℝ)/
    175921860444160000000)) := massart_grid_8_b1
  have key3 : Real.log (1+2*(((4646775858840762367 : ℝ) / 175921860444160000000) : ℝ) / 3) ≤
    (0.01745599548703318023 : ℝ) := massart_grid_8_b2
  have hrat_a : 3*(((7883214106100431541 : ℝ) / 351843720888320000000) : ℝ)^2 / (2*(3+2*
    (((7883214106100431541 : ℝ) / 351843720888320000000)))) =
      ((186435193927862477752221363559282904043 : ℝ) / 753858661105826834066362165866004480000000)
        := by
        norm_num
  have hphi_a_lo : (6.71582130306E-9 : ℝ) ≤ massartPhi (((7883214106100431541 : ℝ)/
    351843720888320000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((4646775858840762367 : ℝ) / 175921860444160000000)) ≤
    (0.00011295291357563742 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((4646775858840762367 : ℝ) / 175921860444160000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((7883214106100431541 : ℝ) / 351843720888320000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00011295291357563742 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (6.71582130306E-9 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((4646775858840762367 : ℝ) / 175921860444160000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00011295291357563742 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((4646775858840762367 : ℝ) / 175921860444160000000) : ℝ) / 3) *
    (0.00011295291357563742 : ℝ)^2 < 4*(0.4833 : ℝ) * (6.71582130306E-9 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((4646775858840762367 : ℝ)/
    175921860444160000000) : ℝ) / 3) * (0.00011295291357563742 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_9_a :
    Real.log (1+((4646775858840762367 : ℝ) / 175921860444160000000)) ≤ (0.02607104031697414191 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-4646775858840762367 : ℝ) / 175921860444160000000)
    (0.02607104031697413293 : ℝ) (0.02607104031697414191 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-4646775858840762367 : ℝ) / 175921860444160000000)) = 1+
    ((4646775858840762367 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_9_b1 :
    (0.03066310925428195109 : ℝ) ≤ Real.log (1+((342366639773338237 : ℝ) / 10995116277760000000)) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-342366639773338237 : ℝ) / 10995116277760000000)
    (0.03066310925428195109 : ℝ) (0.03066310925428200617 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-342366639773338237 : ℝ) / 10995116277760000000)) = 1+
    ((342366639773338237 : ℝ) / 10995116277760000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_9_b2 :
    Real.log (1+2*(((342366639773338237 : ℝ) / 10995116277760000000)) / 3) ≤ (0.02054618379198088069
      : ℝ) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-342366639773338237 : ℝ) / 16492674416640000000)
    (0.02054618379198085034 : ℝ) (0.02054618379198088069 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-342366639773338237 : ℝ) / 16492674416640000000)) = 1+2*
    (((342366639773338237 : ℝ) / 10995116277760000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_9 (t : ℝ) (ht0 : ((4646775858840762367 : ℝ) / 175921860444160000000) ≤ t)
  (ht1 :
  t ≤ ((342366639773338237 : ℝ) / 10995116277760000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((4646775858840762367 : ℝ) / 175921860444160000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((4646775858840762367 : ℝ) / 175921860444160000000)) =
    ((4646775858840762367 : ℝ) / 175921860444160000000) - 3*(((4646775858840762367 : ℝ)/
      175921860444160000000))^2 / (2*(3+2*(((4646775858840762367 : ℝ) / 175921860444160000000)))) -
        Real.log (1+((4646775858840762367 : ℝ) / 175921860444160000000)) := rfl
  have hpsi_b_val : massartPsi (((342366639773338237 : ℝ) / 10995116277760000000)) = -Real.log (1+
    ((342366639773338237 : ℝ) / 10995116277760000000)) + (3 / 2)*Real.log (1+2*(((342366639773338237
      : ℝ)/
      10995116277760000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((4646775858840762367 : ℝ) / 175921860444160000000)) ≤
    (0.02607104031697414191 : ℝ) := massart_grid_9_a
  have key2 : (0.03066310925428195109 : ℝ) ≤ Real.log ((1 : ℝ)+((342366639773338237 : ℝ)/
    10995116277760000000)) := massart_grid_9_b1
  have key3 : Real.log (1+2*(((342366639773338237 : ℝ) / 10995116277760000000) : ℝ) / 3) ≤
    (0.02054618379198088069 : ℝ) := massart_grid_9_b2
  have hrat_a : 3*(((4646775858840762367 : ℝ) / 175921860444160000000) : ℝ)^2 / (2*(3+2*
    (((4646775858840762367 : ℝ) / 175921860444160000000)))) =
      ((64777577646915914109863859389290328067 : ℝ) / 188960883709424146534402056131706880000000) :=
        by
        norm_num
  have hphi_a_lo : (1.287720747393E-8 : ℝ) ≤ massartPhi (((4646775858840762367 : ℝ)/
    175921860444160000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((342366639773338237 : ℝ) / 10995116277760000000)) ≤
    (0.00015616643368936995 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((342366639773338237 : ℝ) / 10995116277760000000)) :=
    hpsimono
  have hphi_t_ge : massartPhi (((4646775858840762367 : ℝ) / 175921860444160000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00015616643368936995 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (1.287720747393E-8 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((342366639773338237 : ℝ) / 10995116277760000000) : ℝ) / 3 := by
    linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00015616643368936995 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((342366639773338237 : ℝ) / 10995116277760000000) : ℝ) / 3) *
    (0.00015616643368936995 : ℝ)^2 < 4*(0.4833 : ℝ) * (1.287720747393E-8 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((342366639773338237 : ℝ)/
    10995116277760000000) : ℝ) / 3) * (0.00015616643368936995 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_10_a :
    Real.log (1+((342366639773338237 : ℝ) / 10995116277760000000)) ≤ (0.03066310925428200617 : ℝ) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-342366639773338237 : ℝ) / 10995116277760000000)
    (0.03066310925428195109 : ℝ) (0.03066310925428200617 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-342366639773338237 : ℝ) / 10995116277760000000)) = 1+
    ((342366639773338237 : ℝ) / 10995116277760000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_10_b1 :
    (0.03604766805118695071 : ℝ) ≤ Real.log (1+((258290326431934969 : ℝ) / 7036874417766400000)) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-258290326431934969 : ℝ) / 7036874417766400000)
    (0.03604766805118695071 : ℝ) (0.03604766805118696314 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-258290326431934969 : ℝ) / 7036874417766400000)) = 1+
    ((258290326431934969 : ℝ) / 7036874417766400000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_10_b2 :
    Real.log (1+2*(((258290326431934969 : ℝ) / 7036874417766400000)) / 3) ≤ (0.02417557685785370810
      : ℝ) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-258290326431934969 : ℝ) / 10555311626649600000)
    (0.02417557685785355027 : ℝ) (0.02417557685785370810 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-258290326431934969 : ℝ) / 10555311626649600000)) = 1+2*
    (((258290326431934969 : ℝ) / 7036874417766400000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_10 (t : ℝ) (ht0 : ((342366639773338237 : ℝ) / 10995116277760000000) ≤ t)
  (ht1 :
  t ≤ ((258290326431934969 : ℝ) / 7036874417766400000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((342366639773338237 : ℝ) / 10995116277760000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((342366639773338237 : ℝ) / 10995116277760000000)) =
    ((342366639773338237 : ℝ) / 10995116277760000000) - 3*(((342366639773338237 : ℝ)/
      10995116277760000000))^2 / (2*(3+2*(((342366639773338237 : ℝ) / 10995116277760000000)))) -
        Real.log
        (1+((342366639773338237 : ℝ) / 10995116277760000000)) := rfl
  have hpsi_b_val : massartPsi (((258290326431934969 : ℝ) / 7036874417766400000)) = -Real.log (1+
    ((258290326431934969 : ℝ) / 7036874417766400000)) + (3 / 2)*Real.log (1+2*(((258290326431934969
      : ℝ)/
      7036874417766400000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((342366639773338237 : ℝ) / 10995116277760000000)) ≤
    (0.03066310925428200617 : ℝ) := massart_grid_10_a
  have key2 : (0.03604766805118695071 : ℝ) ≤ Real.log ((1 : ℝ)+((258290326431934969 : ℝ)/
    7036874417766400000)) := massart_grid_10_b1
  have key3 : Real.log (1+2*(((258290326431934969 : ℝ) / 7036874417766400000) : ℝ) / 3) ≤
    (0.02417557685785370810 : ℝ) := massart_grid_10_b2
  have hrat_a : 3*(((342366639773338237 : ℝ) / 10995116277760000000) : ℝ)^2 / (2*(3+2*
    (((342366639773338237 : ℝ) / 10995116277760000000)))) = ((351644748089060242865408744418804507 :
      ℝ)/
      740412935824512806769677282836480000000) := by norm_num
  have hphi_a_lo : (2.465537948976E-8 : ℝ) ≤ massartPhi (((342366639773338237 : ℝ)/
    10995116277760000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((258290326431934969 : ℝ) / 7036874417766400000)) ≤
    (0.00021569723559361144 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((258290326431934969 : ℝ) / 7036874417766400000)) :=
    hpsimono
  have hphi_t_ge : massartPhi (((342366639773338237 : ℝ) / 10995116277760000000)) ≤ massartPhi t :=
    hphimono
  have h1 : massartPsi t ≤ (0.00021569723559361144 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (2.465537948976E-8 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((258290326431934969 : ℝ) / 7036874417766400000) : ℝ) / 3 := by
    linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00021569723559361144 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((258290326431934969 : ℝ) / 7036874417766400000) : ℝ) / 3) *
    (0.00021569723559361144 : ℝ)^
    2 < 4*(0.4833 : ℝ) * (2.465537948976E-8 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((258290326431934969 : ℝ)/
    7036874417766400000) : ℝ) / 3) * (0.00021569723559361144 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_11_a :
    Real.log (1+((258290326431934969 : ℝ) / 7036874417766400000)) ≤ (0.03604766805118696314 : ℝ) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-258290326431934969 : ℝ) / 7036874417766400000)
    (0.03604766805118695071 : ℝ) (0.03604766805118696314 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-258290326431934969 : ℝ) / 7036874417766400000)) = 1+
    ((258290326431934969 : ℝ) / 7036874417766400000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_11_b1 :
    (0.04235521934882113342 : ℝ) ≤ Real.log (1+((3044503776857669751 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-3044503776857669751 : ℝ) / 70368744177664000000)
    (0.04235521934882113342 : ℝ) (0.04235521934882122335 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-3044503776857669751 : ℝ) / 70368744177664000000)) = 1+
    ((3044503776857669751 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_11_b2 :
    Real.log (1+2*(((3044503776857669751 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.02843519443635390467 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-1014834592285889917 : ℝ) / 35184372088832000000)
    (0.02843519443635388098 : ℝ) (0.02843519443635390467 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-1014834592285889917 : ℝ) / 35184372088832000000)) = 1+2*
    (((3044503776857669751 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_11 (t : ℝ) (ht0 : ((258290326431934969 : ℝ) / 7036874417766400000) ≤ t) (ht1
  : t
  ≤ ((3044503776857669751 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((258290326431934969 : ℝ) / 7036874417766400000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((258290326431934969 : ℝ) / 7036874417766400000)) =
    ((258290326431934969 : ℝ) / 7036874417766400000) - 3*(((258290326431934969 : ℝ) /
      7036874417766400000))^
      2 / (2*(3+2*(((258290326431934969 : ℝ) / 7036874417766400000)))) - Real.log (1+
        ((258290326431934969 : ℝ) / 7036874417766400000)) := rfl
  have hpsi_b_val : massartPsi (((3044503776857669751 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((3044503776857669751 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((3044503776857669751 : ℝ)/
      70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((258290326431934969 : ℝ) / 7036874417766400000)) ≤
    (0.03604766805118696314 : ℝ) := massart_grid_11_a
  have key2 : (0.04235521934882113342 : ℝ) ≤ Real.log ((1 : ℝ)+((3044503776857669751 : ℝ)/
    70368744177664000000)) := massart_grid_11_b1
  have key3 : Real.log (1+2*(((3044503776857669751 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.02843519443635390467 : ℝ) := massart_grid_11_b2
  have hrat_a : 3*(((258290326431934969 : ℝ) / 7036874417766400000) : ℝ)^2 / (2*(3+2*
    (((258290326431934969 : ℝ) / 7036874417766400000)))) = ((200141678184946572282562816335092883 :
      ℝ)/
      304375835790192929101154705892966400000) := by norm_num
  have hphi_a_lo : (4.712566392112E-8 : ℝ) ≤ massartPhi (((258290326431934969 : ℝ) /
    7036874417766400000))
    := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((3044503776857669751 : ℝ) / 70368744177664000000)) ≤
    (0.00029757230570972359 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((3044503776857669751 : ℝ) / 70368744177664000000)) :=
    hpsimono
  have hphi_t_ge : massartPhi (((258290326431934969 : ℝ) / 7036874417766400000)) ≤ massartPhi t :=
    hphimono
  have h1 : massartPsi t ≤ (0.00029757230570972359 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (4.712566392112E-8 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((3044503776857669751 : ℝ) / 70368744177664000000) : ℝ) / 3 := by
    linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00029757230570972359 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((3044503776857669751 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.00029757230570972359 : ℝ)^2 < 4*(0.4833 : ℝ) * (4.712566392112E-8 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((3044503776857669751 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.00029757230570972359 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_12_a :
    Real.log (1+((3044503776857669751 : ℝ) / 70368744177664000000)) ≤ (0.04235521934882122335 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-3044503776857669751 : ℝ) / 70368744177664000000)
    (0.04235521934882113342 : ℝ) (0.04235521934882122335 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-3044503776857669751 : ℝ) / 70368744177664000000)) = 1+
    ((3044503776857669751 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_12_b1 :
    (0.04973536133623210134 : ℝ) ≤ Real.log (1+((2242692611945175977 : ℝ) / 43980465111040000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-2242692611945175977 : ℝ) / 43980465111040000000)
    (0.04973536133623210134 : ℝ) (0.04973536133623213457 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-2242692611945175977 : ℝ) / 43980465111040000000)) = 1+
    ((2242692611945175977 : ℝ) / 43980465111040000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_12_b2 :
    Real.log (1+2*(((2242692611945175977 : ℝ) / 43980465111040000000)) / 3) ≤
      (0.03343021528069559294 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-2242692611945175977 : ℝ) / 65970697666560000000)
    (0.03343021528069544784 : ℝ) (0.03343021528069559294 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-2242692611945175977 : ℝ) / 65970697666560000000)) = 1+2*
    (((2242692611945175977 : ℝ) / 43980465111040000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_12 (t : ℝ) (ht0 : ((3044503776857669751 : ℝ) / 70368744177664000000) ≤ t)
  (ht1 :
  t ≤ ((2242692611945175977 : ℝ) / 43980465111040000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((3044503776857669751 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((3044503776857669751 : ℝ) / 70368744177664000000)) =
    ((3044503776857669751 : ℝ) / 70368744177664000000) - 3*(((3044503776857669751 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((3044503776857669751 : ℝ) / 70368744177664000000)))) -
        Real.log
        (1+((3044503776857669751 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((2242692611945175977 : ℝ) / 43980465111040000000)) = -Real.log (1+
    ((2242692611945175977 : ℝ) / 43980465111040000000)) + (3 / 2)*Real.log (1+2*
      (((2242692611945175977 : ℝ)/
      43980465111040000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((3044503776857669751 : ℝ) / 70368744177664000000)) ≤
    (0.04235521934882122335 : ℝ) := massart_grid_12_a
  have key2 : (0.04973536133623210134 : ℝ) ≤ Real.log ((1 : ℝ)+((2242692611945175977 : ℝ)/
    43980465111040000000)) := massart_grid_12_b1
  have key3 : Real.log (1+2*(((2242692611945175977 : ℝ) / 43980465111040000000) : ℝ) / 3) ≤
    (0.03343021528069559294 : ℝ) := massart_grid_12_b2
  have hrat_a : 3*(((3044503776857669751 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((3044503776857669751 : ℝ) / 70368744177664000000)))) = ((3089667749100205255898852317926800667
      : ℝ)/
      3396390285837293713578244056285184000000) := by norm_num
  have hphi_a_lo : (8.989346030820E-8 : ℝ) ≤ massartPhi (((3044503776857669751 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((2242692611945175977 : ℝ) / 43980465111040000000)) ≤
    (0.00040996158481128807 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((2242692611945175977 : ℝ) / 43980465111040000000)) :=
    hpsimono
  have hphi_t_ge : massartPhi (((3044503776857669751 : ℝ) / 70368744177664000000)) ≤ massartPhi t :=
    hphimono
  have h1 : massartPsi t ≤ (0.00040996158481128807 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (8.989346030820E-8 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((2242692611945175977 : ℝ) / 43980465111040000000) : ℝ) / 3 := by
    linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00040996158481128807 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((2242692611945175977 : ℝ) / 43980465111040000000) : ℝ) / 3) *
    (0.00040996158481128807 : ℝ)^2 < 4*(0.4833 : ℝ) * (8.989346030820E-8 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((2242692611945175977 : ℝ)/
    43980465111040000000) : ℝ) / 3) * (0.00040996158481128807 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_13_a :
    Real.log (1+((2242692611945175977 : ℝ) / 43980465111040000000)) ≤ (0.04973536133623213457 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-2242692611945175977 : ℝ) / 43980465111040000000)
    (0.04973536133623210134 : ℝ) (0.04973536133623213457 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-2242692611945175977 : ℝ) / 43980465111040000000)) = 1+
    ((2242692611945175977 : ℝ) / 43980465111040000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_13_b1 :
    (0.05835865730778963455 : ℝ) ≤ Real.log (1+((5286024275847159907 : ℝ) / 87960930222080000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-5286024275847159907 : ℝ) / 87960930222080000000)
    (0.05835865730778963455 : ℝ) (0.05835865730778965161 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-5286024275847159907 : ℝ) / 87960930222080000000)) = 1+
    ((5286024275847159907 : ℝ) / 87960930222080000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_13_b2 :
    Real.log (1+2*(((5286024275847159907 : ℝ) / 87960930222080000000)) / 3) ≤
      (0.03928169745016018848 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-5286024275847159907 : ℝ) / 131941395333120000000)
    (0.03928169745016015284 : ℝ) (0.03928169745016018848 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-5286024275847159907 : ℝ) / 131941395333120000000)) = 1+2*
    (((5286024275847159907 : ℝ) / 87960930222080000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_13 (t : ℝ) (ht0 : ((2242692611945175977 : ℝ) / 43980465111040000000) ≤ t)
  (ht1 :
  t ≤ ((5286024275847159907 : ℝ) / 87960930222080000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((2242692611945175977 : ℝ) / 43980465111040000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((2242692611945175977 : ℝ) / 43980465111040000000)) =
    ((2242692611945175977 : ℝ) / 43980465111040000000) - 3*(((2242692611945175977 : ℝ)/
      43980465111040000000))^2 / (2*(3+2*(((2242692611945175977 : ℝ) / 43980465111040000000)))) -
        Real.log
        (1+((2242692611945175977 : ℝ) / 43980465111040000000)) := rfl
  have hpsi_b_val : massartPsi (((5286024275847159907 : ℝ) / 87960930222080000000)) = -Real.log (1+
    ((5286024275847159907 : ℝ) / 87960930222080000000)) + (3 / 2)*Real.log (1+2*
      (((5286024275847159907 : ℝ)/
      87960930222080000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((2242692611945175977 : ℝ) / 43980465111040000000)) ≤
    (0.04973536133623213457 : ℝ) := massart_grid_13_a
  have key2 : (0.05835865730778963455 : ℝ) ≤ Real.log ((1 : ℝ)+((5286024275847159907 : ℝ)/
    87960930222080000000)) := massart_grid_13_b1
  have key3 : Real.log (1+2*(((5286024275847159907 : ℝ) / 87960930222080000000) : ℝ) / 3) ≤
    (0.03928169745016018848 : ℝ) := massart_grid_13_b2
  have hrat_a : 3*(((2242692611945175977 : ℝ) / 43980465111040000000) : ℝ)^2 / (2*(3+2*
    (((2242692611945175977 : ℝ) / 43980465111040000000)))) =
      ((15089010455020427043955708564493713587 : ℝ) / 12000226524998208003602016181944320000000) :=
        by
        norm_num
  have hphi_a_lo : (1.7106851257429E-7 : ℝ) ≤ massartPhi (((2242692611945175977 : ℝ)/
    43980465111040000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((5286024275847159907 : ℝ) / 87960930222080000000)) ≤
    (0.00056388886745064817 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((5286024275847159907 : ℝ) / 87960930222080000000)) :=
    hpsimono
  have hphi_t_ge : massartPhi (((2242692611945175977 : ℝ) / 43980465111040000000)) ≤ massartPhi t :=
    hphimono
  have h1 : massartPsi t ≤ (0.00056388886745064817 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (1.7106851257429E-7 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((5286024275847159907 : ℝ) / 87960930222080000000) : ℝ) / 3 := by
    linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00056388886745064817 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((5286024275847159907 : ℝ) / 87960930222080000000) : ℝ) / 3) *
    (0.00056388886745064817 : ℝ)^2 < 4*(0.4833 : ℝ) * (1.7106851257429E-7 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((5286024275847159907 : ℝ)/
    87960930222080000000) : ℝ) / 3) * (0.00056388886745064817 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_14_a :
    Real.log (1+((5286024275847159907 : ℝ) / 87960930222080000000)) ≤ (0.05835865730778965161 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-5286024275847159907 : ℝ) / 87960930222080000000)
    (0.05835865730778963455 : ℝ) (0.05835865730778965161 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-5286024275847159907 : ℝ) / 87960930222080000000)) = 1+
    ((5286024275847159907 : ℝ) / 87960930222080000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_14_b1 :
    (0.06841830848550722139 : ℝ) ≤ Real.log (1+((24915160435260849317 : ℝ) / 351843720888320000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-24915160435260849317 : ℝ) / 351843720888320000000)
    (0.06841830848550722139 : ℝ) (0.06841830848550739300 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-24915160435260849317 : ℝ) / 351843720888320000000)) = 1+
    ((24915160435260849317 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_14_b2 :
    Real.log (1+2*(((24915160435260849317 : ℝ) / 351843720888320000000)) / 3) ≤
      (0.04612830394515950620 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-24915160435260849317 : ℝ) / 527765581332480000000)
    (0.04612830394515949405 : ℝ) (0.04612830394515950620 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-24915160435260849317 : ℝ) / 527765581332480000000)) = 1+2*
    (((24915160435260849317 : ℝ) / 351843720888320000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_14 (t : ℝ) (ht0 : ((5286024275847159907 : ℝ) / 87960930222080000000) ≤ t)
  (ht1 :
  t ≤ ((24915160435260849317 : ℝ) / 351843720888320000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((5286024275847159907 : ℝ) / 87960930222080000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((5286024275847159907 : ℝ) / 87960930222080000000)) =
    ((5286024275847159907 : ℝ) / 87960930222080000000) - 3*(((5286024275847159907 : ℝ)/
      87960930222080000000))^2 / (2*(3+2*(((5286024275847159907 : ℝ) / 87960930222080000000)))) -
        Real.log
        (1+((5286024275847159907 : ℝ) / 87960930222080000000)) := rfl
  have hpsi_b_val : massartPsi (((24915160435260849317 : ℝ) / 351843720888320000000)) = -Real.log
    (1+
    ((24915160435260849317 : ℝ) / 351843720888320000000)) + (3 / 2)*Real.log (1+2*
      (((24915160435260849317 : ℝ) / 351843720888320000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((5286024275847159907 : ℝ) / 87960930222080000000)) ≤
    (0.05835865730778965161 : ℝ) := massart_grid_14_a
  have key2 : (0.06841830848550722139 : ℝ) ≤ Real.log ((1 : ℝ)+((24915160435260849317 : ℝ)/
    351843720888320000000)) := massart_grid_14_b1
  have key3 : Real.log (1+2*(((24915160435260849317 : ℝ) / 351843720888320000000) : ℝ) / 3) ≤
    (0.04612830394515950620 : ℝ) := massart_grid_14_b2
  have hrat_a : 3*(((5286024275847159907 : ℝ) / 87960930222080000000) : ℝ)^2 / (2*(3+2*
    (((5286024275847159907 : ℝ) / 87960930222080000000)))) =
      ((83826157934536473876405494274084745947 : ℝ) / 48282605923121812286551441528586240000000) :=
        by
        norm_num
  have hphi_a_lo : (3.2464135071225E-7 : ℝ) ≤ massartPhi (((5286024275847159907 : ℝ)/
    87960930222080000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((24915160435260849317 : ℝ) / 351843720888320000000)) ≤
    (0.00077414743223203791 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((24915160435260849317 : ℝ) / 351843720888320000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((5286024275847159907 : ℝ) / 87960930222080000000)) ≤ massartPhi t :=
    hphimono
  have h1 : massartPsi t ≤ (0.00077414743223203791 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (3.2464135071225E-7 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((24915160435260849317 : ℝ) / 351843720888320000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00077414743223203791 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((24915160435260849317 : ℝ) / 351843720888320000000) : ℝ) / 3) *
    (0.00077414743223203791 : ℝ)^2 < 4*(0.4833 : ℝ) * (3.2464135071225E-7 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((24915160435260849317 : ℝ)/
    351843720888320000000) : ℝ) / 3) * (0.00077414743223203791 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_15_a :
    Real.log (1+((24915160435260849317 : ℝ) / 351843720888320000000)) ≤ (0.06841830848550739300 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-24915160435260849317 : ℝ) / 351843720888320000000)
    (0.06841830848550722139 : ℝ) (0.06841830848550739300 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-24915160435260849317 : ℝ) / 351843720888320000000)) = 1+
    ((24915160435260849317 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_15_b1 :
    (0.08013143183954977769 : ℝ) ≤ Real.log (1+((14677065017544925731 : ℝ) / 175921860444160000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-14677065017544925731 : ℝ) / 175921860444160000000)
    (0.08013143183954977769 : ℝ) (0.08013143183954992180 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-14677065017544925731 : ℝ) / 175921860444160000000)) = 1+
    ((14677065017544925731 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_15_b2 :
    Real.log (1+2*(((14677065017544925731 : ℝ) / 175921860444160000000)) / 3) ≤
      (0.05412792812902678339 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-4892355005848308577 : ℝ) / 87960930222080000000)
    (0.05412792812902668014 : ℝ) (0.05412792812902678339 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-4892355005848308577 : ℝ) / 87960930222080000000)) = 1+2*
    (((14677065017544925731 : ℝ) / 175921860444160000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_15 (t : ℝ) (ht0 : ((24915160435260849317 : ℝ) / 351843720888320000000) ≤ t)
  (ht1
  : t ≤ ((14677065017544925731 : ℝ) / 175921860444160000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((24915160435260849317 : ℝ) / 351843720888320000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((24915160435260849317 : ℝ) / 351843720888320000000)) =
    ((24915160435260849317 : ℝ) / 351843720888320000000) - 3*(((24915160435260849317 : ℝ)/
      351843720888320000000))^2 / (2*(3+2*(((24915160435260849317 : ℝ) / 351843720888320000000)))) -
        Real.log (1+((24915160435260849317 : ℝ) / 351843720888320000000)) := rfl
  have hpsi_b_val : massartPsi (((14677065017544925731 : ℝ) / 175921860444160000000)) = -Real.log
    (1+
    ((14677065017544925731 : ℝ) / 175921860444160000000)) + (3 / 2)*Real.log (1+2*
      (((14677065017544925731 : ℝ) / 175921860444160000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((24915160435260849317 : ℝ) / 351843720888320000000)) ≤
    (0.06841830848550739300 : ℝ) := massart_grid_15_a
  have key2 : (0.08013143183954977769 : ℝ) ≤ Real.log ((1 : ℝ)+((14677065017544925731 : ℝ)/
    175921860444160000000)) := massart_grid_15_b1
  have key3 : Real.log (1+2*(((14677065017544925731 : ℝ) / 175921860444160000000) : ℝ) / 3) ≤
    (0.05412792812902678339 : ℝ) := massart_grid_15_b2
  have hrat_a : 3*(((24915160435260849317 : ℝ) / 351843720888320000000) : ℝ)^2 / (2*(3+2*
    (((24915160435260849317 : ℝ) / 351843720888320000000)))) =
      ((1862295658544362783169695164468538099467 : ℝ) / 777828994587514691787089162021109760000000)
        :=
        by norm_num
  have hphi_a_lo : (6.1407235685610E-7 : ℝ) ≤ massartPhi (((24915160435260849317 : ℝ)/
    351843720888320000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((14677065017544925731 : ℝ) / 175921860444160000000)) ≤
    (0.00106046035399039740 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((14677065017544925731 : ℝ) / 175921860444160000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((24915160435260849317 : ℝ) / 351843720888320000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00106046035399039740 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (6.1407235685610E-7 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((14677065017544925731 : ℝ) / 175921860444160000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00106046035399039740 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((14677065017544925731 : ℝ) / 175921860444160000000) : ℝ) / 3) *
    (0.00106046035399039740 : ℝ)^2 < 4*(0.4833 : ℝ) * (6.1407235685610E-7 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((14677065017544925731 : ℝ)/
    175921860444160000000) : ℝ) / 3) * (0.00106046035399039740 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_16_a :
    Real.log (1+((14677065017544925731 : ℝ) / 175921860444160000000)) ≤ (0.08013143183954992180 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-14677065017544925731 : ℝ) / 175921860444160000000)
    (0.08013143183954977769 : ℝ) (0.08013143183954992180 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-14677065017544925731 : ℝ) / 175921860444160000000)) = 1+
    ((14677065017544925731 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_16_b1 :
    (0.09373967078690155774 : ℝ) ≤ Real.log (1+((34577018031163925437 : ℝ) / 351843720888320000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-34577018031163925437 : ℝ) / 351843720888320000000)
    (0.09373967078690155774 : ℝ) (0.09373967078690172561 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-34577018031163925437 : ℝ) / 351843720888320000000)) = 1+
    ((34577018031163925437 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_16_b2 :
    Real.log (1+2*(((34577018031163925437 : ℝ) / 351843720888320000000)) / 3) ≤
      (0.06345906119599292161 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-34577018031163925437 : ℝ) / 527765581332480000000)
    (0.06345906119599286414 : ℝ) (0.06345906119599292161 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-34577018031163925437 : ℝ) / 527765581332480000000)) = 1+2*
    (((34577018031163925437 : ℝ) / 351843720888320000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_16 (t : ℝ) (ht0 : ((14677065017544925731 : ℝ) / 175921860444160000000) ≤ t)
  (ht1
  : t ≤ ((34577018031163925437 : ℝ) / 351843720888320000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((14677065017544925731 : ℝ) / 175921860444160000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((14677065017544925731 : ℝ) / 175921860444160000000)) =
    ((14677065017544925731 : ℝ) / 175921860444160000000) - 3*(((14677065017544925731 : ℝ)/
      175921860444160000000))^2 / (2*(3+2*(((14677065017544925731 : ℝ) / 175921860444160000000)))) -
        Real.log (1+((14677065017544925731 : ℝ) / 175921860444160000000)) := rfl
  have hpsi_b_val : massartPsi (((34577018031163925437 : ℝ) / 351843720888320000000)) = -Real.log
    (1+
    ((34577018031163925437 : ℝ) / 351843720888320000000)) + (3 / 2)*Real.log (1+2*
      (((34577018031163925437 : ℝ) / 351843720888320000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((14677065017544925731 : ℝ) / 175921860444160000000)) ≤
    (0.08013143183954992180 : ℝ) := massart_grid_16_a
  have key2 : (0.09373967078690155774 : ℝ) ≤ Real.log ((1 : ℝ)+((34577018031163925437 : ℝ)/
    351843720888320000000)) := massart_grid_16_b1
  have key3 : Real.log (1+2*(((34577018031163925437 : ℝ) / 351843720888320000000) : ℝ) / 3) ≤
    (0.06345906119599292161 : ℝ) := massart_grid_16_b2
  have hrat_a : 3*(((14677065017544925731 : ℝ) / 175921860444160000000) : ℝ)^2 / (2*(3+2*
    (((14677065017544925731 : ℝ) / 175921860444160000000)))) =
      ((71805412509747010351981149635435294787 : ℝ) / 21779896914199182877808574343413760000000) :=
        by
        norm_num
  have hphi_a_lo : (0.00000115710441790583 : ℝ) ≤ massartPhi (((14677065017544925731 : ℝ)/
    175921860444160000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((34577018031163925437 : ℝ) / 351843720888320000000)) ≤
    (0.00144892100708782468 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((34577018031163925437 : ℝ) / 351843720888320000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((14677065017544925731 : ℝ) / 175921860444160000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00144892100708782468 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00000115710441790583 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((34577018031163925437 : ℝ) / 351843720888320000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00144892100708782468 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((34577018031163925437 : ℝ) / 351843720888320000000) : ℝ) / 3) *
    (0.00144892100708782468 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00000115710441790583 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((34577018031163925437 : ℝ)/
    351843720888320000000) : ℝ) / 3) * (0.00144892100708782468 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_17_a :
    Real.log (1+((34577018031163925437 : ℝ) / 351843720888320000000)) ≤ (0.09373967078690172561 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-34577018031163925437 : ℝ) / 351843720888320000000)
    (0.09373967078690155774 : ℝ) (0.09373967078690172561 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-34577018031163925437 : ℝ) / 351843720888320000000)) = 1+
    ((34577018031163925437 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_17_b1 :
    (0.10950877876749034106 : ℝ) ≤ Real.log (1+((10179706634871324807 : ℝ) / 87960930222080000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-10179706634871324807 : ℝ) / 87960930222080000000)
    (0.10950877876749034106 : ℝ) (0.10950877876749037243 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-10179706634871324807 : ℝ) / 87960930222080000000)) = 1+
    ((10179706634871324807 : ℝ) / 87960930222080000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_17_b2 :
    Real.log (1+2*(((10179706634871324807 : ℝ) / 87960930222080000000)) / 3) ≤
      (0.07432167565692806486 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-3393235544957108269 : ℝ) / 43980465111040000000)
    (0.07432167565692802057 : ℝ) (0.07432167565692806486 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-3393235544957108269 : ℝ) / 43980465111040000000)) = 1+2*
    (((10179706634871324807 : ℝ) / 87960930222080000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_17 (t : ℝ) (ht0 : ((34577018031163925437 : ℝ) / 351843720888320000000) ≤ t)
  (ht1
  : t ≤ ((10179706634871324807 : ℝ) / 87960930222080000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((34577018031163925437 : ℝ) / 351843720888320000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((34577018031163925437 : ℝ) / 351843720888320000000)) =
    ((34577018031163925437 : ℝ) / 351843720888320000000) - 3*(((34577018031163925437 : ℝ)/
      351843720888320000000))^2 / (2*(3+2*(((34577018031163925437 : ℝ) / 351843720888320000000)))) -
        Real.log (1+((34577018031163925437 : ℝ) / 351843720888320000000)) := rfl
  have hpsi_b_val : massartPsi (((10179706634871324807 : ℝ) / 87960930222080000000)) = -Real.log (1+
    ((10179706634871324807 : ℝ) / 87960930222080000000)) + (3 / 2)*Real.log (1+2*
      (((10179706634871324807 : ℝ) / 87960930222080000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((34577018031163925437 : ℝ) / 351843720888320000000)) ≤
    (0.09373967078690172561 : ℝ) := massart_grid_17_a
  have key2 : (0.10950877876749034106 : ℝ) ≤ Real.log ((1 : ℝ)+((10179706634871324807 : ℝ)/
    87960930222080000000)) := massart_grid_17_b1
  have key3 : Real.log (1+2*(((10179706634871324807 : ℝ) / 87960930222080000000) : ℝ) / 3) ≤
    (0.07432167565692806486 : ℝ) := massart_grid_17_b2
  have hrat_a : 3*(((34577018031163925437 : ℝ) / 351843720888320000000) : ℝ)^2 / (2*(3+2*
    (((34577018031163925437 : ℝ) / 351843720888320000000)))) =
      ((3586710527782305667628411941928686922907 : ℝ) / 791426850296457157391475509936783360000000)
        :=
        by norm_num
  have hphi_a_lo : (0.00000217059234953946 : ℝ) ≤ massartPhi (((34577018031163925437 : ℝ)/
    351843720888320000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((10179706634871324807 : ℝ) / 87960930222080000000)) ≤
    (0.00197373471790175623 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((10179706634871324807 : ℝ) / 87960930222080000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((34577018031163925437 : ℝ) / 351843720888320000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00197373471790175623 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00000217059234953946 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((10179706634871324807 : ℝ) / 87960930222080000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00197373471790175623 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((10179706634871324807 : ℝ) / 87960930222080000000) : ℝ) / 3) *
    (0.00197373471790175623 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00000217059234953946 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((10179706634871324807 : ℝ)/
    87960930222080000000) : ℝ) / 3) * (0.00197373471790175623 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_18_a :
    Real.log (1+((10179706634871324807 : ℝ) / 87960930222080000000)) ≤ (0.10950877876749037243 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-10179706634871324807 : ℝ) / 87960930222080000000)
    (0.10950877876749034106 : ℝ) (0.10950877876749037243 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-10179706634871324807 : ℝ) / 87960930222080000000)) = 1+
    ((10179706634871324807 : ℝ) / 87960930222080000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_18_b1 :
    (0.12772671718581900108 : ℝ) ≤ Real.log (1+((47936048697086072797 : ℝ) / 351843720888320000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-47936048697086072797 : ℝ) / 351843720888320000000)
    (0.12772671718581900108 : ℝ) (0.12772671718581908362 : ℝ)
    (by norm_num) (by norm_num) 18
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-47936048697086072797 : ℝ) / 351843720888320000000)) = 1+
    ((47936048697086072797 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_18_b2 :
    Real.log (1+2*(((47936048697086072797 : ℝ) / 351843720888320000000)) / 3) ≤
      (0.08693731269367668386 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-47936048697086072797 : ℝ) / 527765581332480000000)
    (0.08693731269367663665 : ℝ) (0.08693731269367668386 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-47936048697086072797 : ℝ) / 527765581332480000000)) = 1+2*
    (((47936048697086072797 : ℝ) / 351843720888320000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_18 (t : ℝ) (ht0 : ((10179706634871324807 : ℝ) / 87960930222080000000) ≤ t)
  (ht1
  : t ≤ ((47936048697086072797 : ℝ) / 351843720888320000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((10179706634871324807 : ℝ) / 87960930222080000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((10179706634871324807 : ℝ) / 87960930222080000000)) =
    ((10179706634871324807 : ℝ) / 87960930222080000000) - 3*(((10179706634871324807 : ℝ)/
      87960930222080000000))^2 / (2*(3+2*(((10179706634871324807 : ℝ) / 87960930222080000000)))) -
        Real.log (1+((10179706634871324807 : ℝ) / 87960930222080000000)) := rfl
  have hpsi_b_val : massartPsi (((47936048697086072797 : ℝ) / 351843720888320000000)) = -Real.log
    (1+
    ((47936048697086072797 : ℝ) / 351843720888320000000)) + (3 / 2)*Real.log (1+2*
      (((47936048697086072797 : ℝ) / 351843720888320000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((10179706634871324807 : ℝ) / 87960930222080000000)) ≤
    (0.10950877876749037243 : ℝ) := massart_grid_18_a
  have key2 : (0.12772671718581900108 : ℝ) ≤ Real.log ((1 : ℝ)+((47936048697086072797 : ℝ)/
    351843720888320000000)) := massart_grid_18_b1
  have key3 : Real.log (1+2*(((47936048697086072797 : ℝ) / 351843720888320000000) : ℝ) / 3) ≤
    (0.08693731269367668386 : ℝ) := massart_grid_18_b2
  have hrat_a : 3*(((10179706634871324807 : ℝ) / 87960930222080000000) : ℝ)^2 / (2*(3+2*
    (((10179706634871324807 : ℝ) / 87960930222080000000)))) =
      ((103626427172043271793132546195293587249 : ℝ) / 16668139111055468649343071897518080000000) :=
        by
        norm_num
  have hphi_a_lo : (0.00000405048183406234 : ℝ) ≤ massartPhi (((10179706634871324807 : ℝ)/
    87960930222080000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((47936048697086072797 : ℝ) / 351843720888320000000)) ≤
    (0.00267925185469602471 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((47936048697086072797 : ℝ) / 351843720888320000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((10179706634871324807 : ℝ) / 87960930222080000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00267925185469602471 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00000405048183406234 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((47936048697086072797 : ℝ) / 351843720888320000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00267925185469602471 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((47936048697086072797 : ℝ) / 351843720888320000000) : ℝ) / 3) *
    (0.00267925185469602471 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00000405048183406234 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((47936048697086072797 : ℝ)/
    351843720888320000000) : ℝ) / 3) * (0.00267925185469602471 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_19_a :
    Real.log (1+((47936048697086072797 : ℝ) / 351843720888320000000)) ≤ (0.12772671718581908362 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-47936048697086072797 : ℝ) / 351843720888320000000)
    (0.12772671718581900108 : ℝ) (0.12772671718581908362 : ℝ)
    (by norm_num) (by norm_num) 18
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-47936048697086072797 : ℝ) / 351843720888320000000)) = 1+
    ((47936048697086072797 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_19_b1 :
    (0.14869970897812631559 : ℝ) ≤ Real.log (1+((564091692831179659 : ℝ) / 3518437208883200000)) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-564091692831179659 : ℝ) / 3518437208883200000)
    (0.14869970897812631559 : ℝ) (0.14869970897812636368 : ℝ)
    (by norm_num) (by norm_num) 20
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-564091692831179659 : ℝ) / 3518437208883200000)) = 1+
    ((564091692831179659 : ℝ) / 3518437208883200000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_19_b2 :
    Real.log (1+2*(((564091692831179659 : ℝ) / 3518437208883200000)) / 3) ≤ (0.10154795820266821993
      : ℝ) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-564091692831179659 : ℝ) / 5277655813324800000)
    (0.10154795820266815048 : ℝ) (0.10154795820266821993 : ℝ)
    (by norm_num) (by norm_num) 16
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-564091692831179659 : ℝ) / 5277655813324800000)) = 1+2*
    (((564091692831179659 : ℝ) / 3518437208883200000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_19 (t : ℝ) (ht0 : ((47936048697086072797 : ℝ) / 351843720888320000000) ≤ t)
  (ht1
  : t ≤ ((564091692831179659 : ℝ) / 3518437208883200000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((47936048697086072797 : ℝ) / 351843720888320000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((47936048697086072797 : ℝ) / 351843720888320000000)) =
    ((47936048697086072797 : ℝ) / 351843720888320000000) - 3*(((47936048697086072797 : ℝ)/
      351843720888320000000))^2 / (2*(3+2*(((47936048697086072797 : ℝ) / 351843720888320000000)))) -
        Real.log (1+((47936048697086072797 : ℝ) / 351843720888320000000)) := rfl
  have hpsi_b_val : massartPsi (((564091692831179659 : ℝ) / 3518437208883200000)) = -Real.log (1+
    ((564091692831179659 : ℝ) / 3518437208883200000)) + (3 / 2)*Real.log (1+2*(((564091692831179659
      : ℝ)/
      3518437208883200000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((47936048697086072797 : ℝ) / 351843720888320000000)) ≤
    (0.12772671718581908362 : ℝ) := massart_grid_19_a
  have key2 : (0.14869970897812631559 : ℝ) ≤ Real.log ((1 : ℝ)+((564091692831179659 : ℝ)/
    3518437208883200000)) := massart_grid_19_b1
  have key3 : Real.log (1+2*(((564091692831179659 : ℝ) / 3518437208883200000) : ℝ) / 3) ≤
    (0.10154795820266821993 : ℝ) := massart_grid_19_b2
  have hrat_a : 3*(((47936048697086072797 : ℝ) / 351843720888320000000) : ℝ)^2 / (2*(3+2*
    (((47936048697086072797 : ℝ) / 351843720888320000000)))) =
      ((6893594294068222132157896198633150209627 : ℝ) / 810228014524294036106205674508124160000000)
        :=
        by norm_num
  have hphi_a_lo : (0.00000751236319515148 : ℝ) ≤ massartPhi (((47936048697086072797 : ℝ)/
    351843720888320000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((564091692831179659 : ℝ) / 3518437208883200000)) ≤
    (0.00362222832587601431 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((564091692831179659 : ℝ) / 3518437208883200000)) :=
    hpsimono
  have hphi_t_ge : massartPhi (((47936048697086072797 : ℝ) / 351843720888320000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00362222832587601431 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00000751236319515148 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((564091692831179659 : ℝ) / 3518437208883200000) : ℝ) / 3 := by
    linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00362222832587601431 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((564091692831179659 : ℝ) / 3518437208883200000) : ℝ) / 3) *
    (0.00362222832587601431 : ℝ)^
    2 < 4*(0.4833 : ℝ) * (0.00000751236319515148 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((564091692831179659 : ℝ)/
    3518437208883200000) : ℝ) / 3) * (0.00362222832587601431 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_20_a :
    Real.log (1+((564091692831179659 : ℝ) / 3518437208883200000)) ≤ (0.14869970897812636368 : ℝ) :=
      by
  have key := massart_log_near_helper (1 : ℝ) ((-564091692831179659 : ℝ) / 3518437208883200000)
    (0.14869970897812631559 : ℝ) (0.14869970897812636368 : ℝ)
    (by norm_num) (by norm_num) 20
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-564091692831179659 : ℝ) / 3518437208883200000)) = 1+
    ((564091692831179659 : ℝ) / 3518437208883200000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_20_b1 :
    (0.17274560461037049950 : ℝ) ≤ Real.log (1+((33172477179181764953 : ℝ) / 175921860444160000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-33172477179181764953 : ℝ) / 175921860444160000000)
    (0.17274560461037049950 : ℝ) (0.17274560461037055289 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-33172477179181764953 : ℝ) / 175921860444160000000)) = 1+
    ((33172477179181764953 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_20_b2 :
    Real.log (1+2*(((33172477179181764953 : ℝ) / 175921860444160000000)) / 3) ≤
      (0.11841317870102417986 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-33172477179181764953 : ℝ) / 263882790666240000000)
    (0.11841317870102403926 : ℝ) (0.11841317870102417986 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-33172477179181764953 : ℝ) / 263882790666240000000)) = 1+2*
    (((33172477179181764953 : ℝ) / 175921860444160000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_20 (t : ℝ) (ht0 : ((564091692831179659 : ℝ) / 3518437208883200000) ≤ t) (ht1
  : t
  ≤ ((33172477179181764953 : ℝ) / 175921860444160000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((564091692831179659 : ℝ) / 3518437208883200000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((564091692831179659 : ℝ) / 3518437208883200000)) =
    ((564091692831179659 : ℝ) / 3518437208883200000) - 3*(((564091692831179659 : ℝ) /
      3518437208883200000))^
      2 / (2*(3+2*(((564091692831179659 : ℝ) / 3518437208883200000)))) - Real.log (1+
        ((564091692831179659 : ℝ) / 3518437208883200000)) := rfl
  have hpsi_b_val : massartPsi (((33172477179181764953 : ℝ) / 175921860444160000000)) = -Real.log
    (1+
    ((33172477179181764953 : ℝ) / 175921860444160000000)) + (3 / 2)*Real.log (1+2*
      (((33172477179181764953 : ℝ) / 175921860444160000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((564091692831179659 : ℝ) / 3518437208883200000)) ≤
    (0.14869970897812636368 : ℝ) := massart_grid_20_a
  have key2 : (0.17274560461037049950 : ℝ) ≤ Real.log ((1 : ℝ)+((33172477179181764953 : ℝ)/
    175921860444160000000)) := massart_grid_20_b1
  have key3 : Real.log (1+2*(((33172477179181764953 : ℝ) / 175921860444160000000) : ℝ) / 3) ≤
    (0.11841317870102417986 : ℝ) := massart_grid_20_b2
  have hrat_a : 3*(((564091692831179659 : ℝ) / 3518437208883200000) : ℝ)^2 / (2*(3+2*
    (((564091692831179659 : ℝ) / 3518437208883200000)))) = ((954598313763437835280337044606068843 :
      ℝ)/
      82215287162239357125414853227315200000) := by norm_num
  have hphi_a_lo : (0.00001383405759602301 : ℝ) ≤ massartPhi (((564091692831179659 : ℝ)/
    3518437208883200000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((33172477179181764953 : ℝ) / 175921860444160000000)) ≤
    (0.00487416344116577029 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((33172477179181764953 : ℝ) / 175921860444160000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((564091692831179659 : ℝ) / 3518437208883200000)) ≤ massartPhi t :=
    hphimono
  have h1 : massartPsi t ≤ (0.00487416344116577029 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00001383405759602301 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((33172477179181764953 : ℝ) / 175921860444160000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00487416344116577029 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((33172477179181764953 : ℝ) / 175921860444160000000) : ℝ) / 3) *
    (0.00487416344116577029 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00001383405759602301 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((33172477179181764953 : ℝ)/
    175921860444160000000) : ℝ) / 3) * (0.00487416344116577029 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_21_a :
    Real.log (1+((33172477179181764953 : ℝ) / 175921860444160000000)) ≤ (0.17274560461037055289 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-33172477179181764953 : ℝ) / 175921860444160000000)
    (0.17274560461037049950 : ℝ) (0.17274560461037055289 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-33172477179181764953 : ℝ) / 175921860444160000000)) = 1+
    ((33172477179181764953 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_21_b1 :
    (0.20018387713172071322 : ℝ) ≤ Real.log (1+((77978197401630868023 : ℝ) / 351843720888320000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-77978197401630868023 : ℝ) / 351843720888320000000)
    (0.20018387713172071322 : ℝ) (0.20018387713172082554 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-77978197401630868023 : ℝ) / 351843720888320000000)) = 1+
    ((77978197401630868023 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_21_b2 :
    Real.log (1+2*(((77978197401630868023 : ℝ) / 351843720888320000000)) / 3) ≤
      (0.13780487892042132506 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-25992732467210289341 : ℝ) / 175921860444160000000)
    (0.13780487892042126736 : ℝ) (0.13780487892042132506 : ℝ)
    (by norm_num) (by norm_num) 19
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-25992732467210289341 : ℝ) / 175921860444160000000)) = 1+2*
    (((77978197401630868023 : ℝ) / 351843720888320000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_21 (t : ℝ) (ht0 : ((33172477179181764953 : ℝ) / 175921860444160000000) ≤ t)
  (ht1
  : t ≤ ((77978197401630868023 : ℝ) / 351843720888320000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((33172477179181764953 : ℝ) / 175921860444160000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((33172477179181764953 : ℝ) / 175921860444160000000)) =
    ((33172477179181764953 : ℝ) / 175921860444160000000) - 3*(((33172477179181764953 : ℝ)/
      175921860444160000000))^2 / (2*(3+2*(((33172477179181764953 : ℝ) / 175921860444160000000)))) -
        Real.log (1+((33172477179181764953 : ℝ) / 175921860444160000000)) := rfl
  have hpsi_b_val : massartPsi (((77978197401630868023 : ℝ) / 351843720888320000000)) = -Real.log
    (1+
    ((77978197401630868023 : ℝ) / 351843720888320000000)) + (3 / 2)*Real.log (1+2*
      (((77978197401630868023 : ℝ) / 351843720888320000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((33172477179181764953 : ℝ) / 175921860444160000000)) ≤
    (0.17274560461037055289 : ℝ) := massart_grid_21_a
  have key2 : (0.20018387713172071322 : ℝ) ≤ Real.log ((1 : ℝ)+((77978197401630868023 : ℝ)/
    351843720888320000000)) := massart_grid_21_b1
  have key3 : Real.log (1+2*(((77978197401630868023 : ℝ) / 351843720888320000000) : ℝ) / 3) ≤
    (0.13780487892042132506 : ℝ) := massart_grid_21_b2
  have hrat_a : 3*(((33172477179181764953 : ℝ) / 175921860444160000000) : ℝ)^2 / (2*(3+2*
    (((33172477179181764953 : ℝ) / 175921860444160000000)))) =
      ((3301239726610004956655106161016417276627 : ℝ) / 209034061496419428564948414806097920000000)
        :=
        by norm_num
  have hphi_a_lo : (0.00002526530950867417 : ℝ) ≤ massartPhi (((33172477179181764953 : ℝ)/
    175921860444160000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((77978197401630868023 : ℝ) / 351843720888320000000)) ≤
    (0.00652344124891127437 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((77978197401630868023 : ℝ) / 351843720888320000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((33172477179181764953 : ℝ) / 175921860444160000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00652344124891127437 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00002526530950867417 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((77978197401630868023 : ℝ) / 351843720888320000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00652344124891127437 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((77978197401630868023 : ℝ) / 351843720888320000000) : ℝ) / 3) *
    (0.00652344124891127437 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00002526530950867417 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((77978197401630868023 : ℝ)/
    351843720888320000000) : ℝ) / 3) * (0.00652344124891127437 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_22_a :
    Real.log (1+((77978197401630868023 : ℝ) / 351843720888320000000)) ≤ (0.20018387713172082554 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-77978197401630868023 : ℝ) / 351843720888320000000)
    (0.20018387713172071322 : ℝ) (0.20018387713172082554 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-77978197401630868023 : ℝ) / 351843720888320000000)) = 1+
    ((77978197401630868023 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_22_b1 :
    (0.23132160970280218869 : ℝ) ≤ Real.log (1+((91572425720726310527 : ℝ) / 351843720888320000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-91572425720726310527 : ℝ) / 351843720888320000000)
    (0.23132160970280218869 : ℝ) (0.23132160970280230446 : ℝ)
    (by norm_num) (by norm_num) 27
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-91572425720726310527 : ℝ) / 351843720888320000000)) = 1+
    ((91572425720726310527 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_22_b2 :
    Real.log (1+2*(((91572425720726310527 : ℝ) / 351843720888320000000)) / 3) ≤
      (0.15999896667823804462 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-91572425720726310527 : ℝ) / 527765581332480000000)
    (0.15999896667823800005 : ℝ) (0.15999896667823804462 : ℝ)
    (by norm_num) (by norm_num) 21
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-91572425720726310527 : ℝ) / 527765581332480000000)) = 1+2*
    (((91572425720726310527 : ℝ) / 351843720888320000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_22 (t : ℝ) (ht0 : ((77978197401630868023 : ℝ) / 351843720888320000000) ≤ t)
  (ht1
  : t ≤ ((91572425720726310527 : ℝ) / 351843720888320000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((77978197401630868023 : ℝ) / 351843720888320000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((77978197401630868023 : ℝ) / 351843720888320000000)) =
    ((77978197401630868023 : ℝ) / 351843720888320000000) - 3*(((77978197401630868023 : ℝ)/
      351843720888320000000))^2 / (2*(3+2*(((77978197401630868023 : ℝ) / 351843720888320000000)))) -
        Real.log (1+((77978197401630868023 : ℝ) / 351843720888320000000)) := rfl
  have hpsi_b_val : massartPsi (((91572425720726310527 : ℝ) / 351843720888320000000)) = -Real.log
    (1+
    ((91572425720726310527 : ℝ) / 351843720888320000000)) + (3 / 2)*Real.log (1+2*
      (((91572425720726310527 : ℝ) / 351843720888320000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((77978197401630868023 : ℝ) / 351843720888320000000)) ≤
    (0.20018387713172082554 : ℝ) := massart_grid_22_a
  have key2 : (0.23132160970280218869 : ℝ) ≤ Real.log ((1 : ℝ)+((91572425720726310527 : ℝ)/
    351843720888320000000)) := massart_grid_22_b1
  have key3 : Real.log (1+2*(((91572425720726310527 : ℝ) / 351843720888320000000) : ℝ) / 3) ≤
    (0.15999896667823804462 : ℝ) := massart_grid_22_b2
  have hrat_a : 3*(((77978197401630868023 : ℝ) / 351843720888320000000) : ℝ)^2 / (2*(3+2*
    (((77978197401630868023 : ℝ) / 351843720888320000000)))) =
      ((675622141111967895251593690100938214281 : ℝ) / 31574391854038632921885441754398720000000) :=
        by
        norm_num
  have hphi_a_lo : (0.00004570177751188172 : ℝ) ≤ massartPhi (((77978197401630868023 : ℝ)/
    351843720888320000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((91572425720726310527 : ℝ) / 351843720888320000000)) ≤
    (0.00867684031455487824 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((91572425720726310527 : ℝ) / 351843720888320000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((77978197401630868023 : ℝ) / 351843720888320000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.00867684031455487824 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00004570177751188172 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((91572425720726310527 : ℝ) / 351843720888320000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.00867684031455487824 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((91572425720726310527 : ℝ) / 351843720888320000000) : ℝ) / 3) *
    (0.00867684031455487824 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00004570177751188172 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((91572425720726310527 : ℝ)/
    351843720888320000000) : ℝ) / 3) * (0.00867684031455487824 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_23_a :
    Real.log (1+((91572425720726310527 : ℝ) / 351843720888320000000)) ≤ (0.23132160970280230446 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-91572425720726310527 : ℝ) / 351843720888320000000)
    (0.23132160970280218869 : ℝ) (0.23132160970280230446 : ℝ)
    (by norm_num) (by norm_num) 27
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-91572425720726310527 : ℝ) / 351843720888320000000)) = 1+
    ((91572425720726310527 : ℝ) / 351843720888320000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_23_b1 :
    (0.26643502901936562467 : ℝ) ≤ Real.log (1+((21483773206974350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-21483773206974350813 : ℝ) / 70368744177664000000)
    (0.26643502901936562467 : ℝ) (0.26643502901936571814 : ℝ)
    (by norm_num) (by norm_num) 31
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-21483773206974350813 : ℝ) / 70368744177664000000)) = 1+
    ((21483773206974350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_23_b2 :
    Real.log (1+2*(((21483773206974350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.18526321463878515378 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-21483773206974350813 : ℝ) / 105553116266496000000)
    (0.18526321463878508962 : ℝ) (0.18526321463878515378 : ℝ)
    (by norm_num) (by norm_num) 23
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-21483773206974350813 : ℝ) / 105553116266496000000)) = 1+2*
    (((21483773206974350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_23 (t : ℝ) (ht0 : ((91572425720726310527 : ℝ) / 351843720888320000000) ≤ t)
  (ht1
  : t ≤ ((21483773206974350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((91572425720726310527 : ℝ) / 351843720888320000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((91572425720726310527 : ℝ) / 351843720888320000000)) =
    ((91572425720726310527 : ℝ) / 351843720888320000000) - 3*(((91572425720726310527 : ℝ)/
      351843720888320000000))^2 / (2*(3+2*(((91572425720726310527 : ℝ) / 351843720888320000000)))) -
        Real.log (1+((91572425720726310527 : ℝ) / 351843720888320000000)) := rfl
  have hpsi_b_val : massartPsi (((21483773206974350813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((21483773206974350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((21483773206974350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((91572425720726310527 : ℝ) / 351843720888320000000)) ≤
    (0.23132160970280230446 : ℝ) := massart_grid_23_a
  have key2 : (0.26643502901936562467 : ℝ) ≤ Real.log ((1 : ℝ)+((21483773206974350813 : ℝ)/
    70368744177664000000)) := massart_grid_23_b1
  have key3 : Real.log (1+2*(((21483773206974350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.18526321463878515378 : ℝ) := massart_grid_23_b2
  have hrat_a : 3*(((91572425720726310527 : ℝ) / 351843720888320000000) : ℝ)^2 / (2*(3+2*
    (((91572425720726310527 : ℝ) / 351843720888320000000)))) =
      ((25156527457133812655901751907584893053187 : ℝ) / 871640755556626738595196280829378560000000)
        :=
        by norm_num
  have hphi_a_lo : (0.00008175899542991119 : ℝ) ≤ massartPhi (((91572425720726310527 : ℝ)/
    351843720888320000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((21483773206974350813 : ℝ) / 70368744177664000000)) ≤
    (0.01145979293881210600 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((21483773206974350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((91572425720726310527 : ℝ) / 351843720888320000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.01145979293881210600 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00008175899542991119 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((21483773206974350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.01145979293881210600 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((21483773206974350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.01145979293881210600 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00008175899542991119 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((21483773206974350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.01145979293881210600 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_24_a :
    Real.log (1+((21483773206974350813 : ℝ) / 70368744177664000000)) ≤ (0.26643502901936571814 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-21483773206974350813 : ℝ) / 70368744177664000000)
    (0.26643502901936562467 : ℝ) (0.26643502901936571814 : ℝ)
    (by norm_num) (by norm_num) 31
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-21483773206974350813 : ℝ) / 70368744177664000000)) = 1+
    ((21483773206974350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_24_b1 :
    (0.30402488282084642691 : ℝ) ≤ Real.log (1+((25002210415857550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((45366533761806449187 : ℝ) / 140737488355328000000)
    (0.30402488282084642691 : ℝ) (0.30402488332084660262 : ℝ)
    (by norm_num) (by norm_num) 32
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((45366533761806449187 : ℝ) / 140737488355328000000)) = 1+
    ((25002210415857550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_24_b2 :
    Real.log (1+2*(((25002210415857550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.21258279823206848378 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-25002210415857550813 : ℝ) / 105553116266496000000)
    (0.21258279823206834068 : ℝ) (0.21258279823206848378 : ℝ)
    (by norm_num) (by norm_num) 25
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-25002210415857550813 : ℝ) / 105553116266496000000)) = 1+2*
    (((25002210415857550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_24 (t : ℝ) (ht0 : ((21483773206974350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((25002210415857550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((21483773206974350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((21483773206974350813 : ℝ) / 70368744177664000000)) =
    ((21483773206974350813 : ℝ) / 70368744177664000000) - 3*(((21483773206974350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((21483773206974350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((21483773206974350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((25002210415857550813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((25002210415857550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((25002210415857550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((21483773206974350813 : ℝ) / 70368744177664000000)) ≤
    (0.26643502901936571814 : ℝ) := massart_grid_24_a
  have key2 : (0.30402488282084642691 : ℝ) ≤ Real.log ((1 : ℝ)+((25002210415857550813 : ℝ)/
    70368744177664000000)) := massart_grid_24_b1
  have key3 : Real.log (1+2*(((25002210415857550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.21258279823206848378 : ℝ) := massart_grid_24_b2
  have hrat_a : 3*(((21483773206974350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((21483773206974350813 : ℝ) / 70368744177664000000)))) =
      ((1384657533626126946648290377388381282907 : ℝ) / 35757705505939247357459301115363328000000)
        := by
        norm_num
  have hphi_a_lo : (0.00014441787105651117 : ℝ) ≤ massartPhi (((21483773206974350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((25002210415857550813 : ℝ) / 70368744177664000000)) ≤
    (0.01484931452725629876 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((25002210415857550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((21483773206974350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.01484931452725629876 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00014441787105651117 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((25002210415857550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.01484931452725629876 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((25002210415857550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.01484931452725629876 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00014441787105651117 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((25002210415857550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.01484931452725629876 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_25_a :
    Real.log (1+((25002210415857550813 : ℝ) / 70368744177664000000)) ≤ (0.30402488332084660262 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((45366533761806449187 : ℝ) / 140737488355328000000)
    (0.30402488282084642691 : ℝ) (0.30402488332084660262 : ℝ)
    (by norm_num) (by norm_num) 32
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((45366533761806449187 : ℝ) / 140737488355328000000)) = 1+
    ((25002210415857550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_25_b1 :
    (0.34025278093044813852 : ℝ) ≤ Real.log (1+((28520647624740750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((41848096552923249187 : ℝ) / 140737488355328000000)
    (0.34025278093044813852 : ℝ) (0.34025278143044827205 : ℝ)
    (by norm_num) (by norm_num) 30
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((41848096552923249187 : ℝ) / 140737488355328000000)) = 1+
    ((28520647624740750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_25_b2 :
    Real.log (1+2*(((28520647624740750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.23917582735731119080 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-9506882541580250271 : ℝ) / 35184372088832000000)
    (0.23917582735731110026 : ℝ) (0.23917582735731119080 : ℝ)
    (by norm_num) (by norm_num) 28
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-9506882541580250271 : ℝ) / 35184372088832000000)) = 1+2*
    (((28520647624740750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_25 (t : ℝ) (ht0 : ((25002210415857550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((28520647624740750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((25002210415857550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((25002210415857550813 : ℝ) / 70368744177664000000)) =
    ((25002210415857550813 : ℝ) / 70368744177664000000) - 3*(((25002210415857550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((25002210415857550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((25002210415857550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((28520647624740750813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((28520647624740750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((28520647624740750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((25002210415857550813 : ℝ) / 70368744177664000000)) ≤
    (0.30402488332084660262 : ℝ) := massart_grid_25_a
  have key2 : (0.34025278093044813852 : ℝ) ≤ Real.log ((1 : ℝ)+((28520647624740750813 : ℝ)/
    70368744177664000000)) := massart_grid_25_b1
  have key3 : Real.log (1+2*(((28520647624740750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.23917582735731119080 : ℝ) := massart_grid_25_b2
  have hrat_a : 3*(((25002210415857550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((25002210415857550813 : ℝ) / 70368744177664000000)))) =
      ((1875331577036447411886288084560630882907 : ℝ) / 36748057537367551577378600494563328000000)
        := by
        norm_num
  have hphi_a_lo : (0.00024576842956507562 : ℝ) ≤ massartPhi (((25002210415857550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((28520647624740750813 : ℝ) / 70368744177664000000)) ≤
    (0.01851096010551864768 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((28520647624740750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((25002210415857550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.01851096010551864768 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00024576842956507562 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((28520647624740750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.01851096010551864768 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((28520647624740750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.01851096010551864768 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00024576842956507562 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((28520647624740750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.01851096010551864768 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_26_a :
    Real.log (1+((28520647624740750813 : ℝ) / 70368744177664000000)) ≤ (0.34025278143044827205 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((41848096552923249187 : ℝ) / 140737488355328000000)
    (0.34025278093044813852 : ℝ) (0.34025278143044827205 : ℝ)
    (by norm_num) (by norm_num) 30
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((41848096552923249187 : ℝ) / 140737488355328000000)) = 1+
    ((28520647624740750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_26_b1 :
    (0.37521397478233596349 : ℝ) ≤ Real.log (1+((32039084833623950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((38329659344040049187 : ℝ) / 140737488355328000000)
    (0.37521397478233596349 : ℝ) (0.37521397528233607772 : ℝ)
    (by norm_num) (by norm_num) 28
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((38329659344040049187 : ℝ) / 140737488355328000000)) = 1+
    ((32039084833623950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_26_b2 :
    Real.log (1+2*(((32039084833623950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.26507994790442762134 : ℝ)
      := by
  have key := massart_log_near_helper (1 : ℝ) ((-32039084833623950813 : ℝ) / 105553116266496000000)
    (0.26507994790442754392 : ℝ) (0.26507994790442762134 : ℝ)
    (by norm_num) (by norm_num) 31
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have hveq : (1 : ℝ) * (1 - ((-32039084833623950813 : ℝ) / 105553116266496000000)) = 1+2*
    (((32039084833623950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_26 (t : ℝ) (ht0 : ((28520647624740750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((32039084833623950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((28520647624740750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((28520647624740750813 : ℝ) / 70368744177664000000)) =
    ((28520647624740750813 : ℝ) / 70368744177664000000) - 3*(((28520647624740750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((28520647624740750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((28520647624740750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((32039084833623950813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((32039084833623950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((32039084833623950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((28520647624740750813 : ℝ) / 70368744177664000000)) ≤
    (0.34025278143044827205 : ℝ) := massart_grid_26_a
  have key2 : (0.37521397478233596349 : ℝ) ≤ Real.log ((1 : ℝ)+((32039084833623950813 : ℝ)/
    70368744177664000000)) := massart_grid_26_b1
  have key3 : Real.log (1+2*(((32039084833623950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.26507994790442762134 : ℝ) := massart_grid_26_b2
  have hrat_a : 3*(((28520647624740750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((28520647624740750813 : ℝ) / 70368744177664000000)))) =
      ((813427340934630231206077748390960160969 : ℝ) / 12579469856265285265765966624587776000000) :=
        by
        norm_num
  have hphi_a_lo : (0.00038691236534152607 : ℝ) ≤ massartPhi (((28520647624740750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((32039084833623950813 : ℝ) / 70368744177664000000)) ≤
    (0.02240594707430546852 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((32039084833623950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((28520647624740750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.02240594707430546852 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00038691236534152607 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((32039084833623950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.02240594707430546852 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((32039084833623950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.02240594707430546852 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00038691236534152607 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((32039084833623950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.02240594707430546852 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_27_a :
    Real.log (1+((32039084833623950813 : ℝ) / 70368744177664000000)) ≤ (0.37521397528233607772 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((38329659344040049187 : ℝ) / 140737488355328000000)
    (0.37521397478233596349 : ℝ) (0.37521397528233607772 : ℝ)
    (by norm_num) (by norm_num) 28
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((38329659344040049187 : ℝ) / 140737488355328000000)) = 1+
    ((32039084833623950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_27_b1 :
    (0.40899406028357685186 : ℝ) ≤ Real.log (1+((35557522042507150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((34811222135156849187 : ℝ) / 140737488355328000000)
    (0.40899406028357685186 : ℝ) (0.40899406078357696248 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((34811222135156849187 : ℝ) / 140737488355328000000)) = 1+
    ((35557522042507150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_27_b2 :
    Real.log (1+2*(((35557522042507150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.29032995384763937206 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((69995594223988849187 : ℝ) / 211106232532992000000)
    (0.29032995334763922231 : ℝ) (0.29032995384763937206 : ℝ)
    (by norm_num) (by norm_num) 33
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((69995594223988849187 : ℝ) / 211106232532992000000)) = 1+2*
    (((35557522042507150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_27 (t : ℝ) (ht0 : ((32039084833623950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((35557522042507150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((32039084833623950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((32039084833623950813 : ℝ) / 70368744177664000000)) =
    ((32039084833623950813 : ℝ) / 70368744177664000000) - 3*(((32039084833623950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((32039084833623950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((32039084833623950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((35557522042507150813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((35557522042507150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((35557522042507150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((32039084833623950813 : ℝ) / 70368744177664000000)) ≤
    (0.37521397528233607772 : ℝ) := massart_grid_27_a
  have key2 : (0.40899406028357685186 : ℝ) ≤ Real.log ((1 : ℝ)+((35557522042507150813 : ℝ)/
    70368744177664000000)) := massart_grid_27_b1
  have key3 : Real.log (1+2*(((35557522042507150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.29032995384763937206 : ℝ) := massart_grid_27_b2
  have hrat_a : 3*(((32039084833623950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((32039084833623950813 : ℝ) / 70368744177664000000)))) =
      ((3079508870928456791844125859225130082907 : ℝ) / 38728761600224160017217199252963328000000)
        := by
        norm_num
  have hphi_a_lo : (0.00057402675268034140 : ℝ) ≤ massartPhi (((32039084833623950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((35557522042507150813 : ℝ) / 70368744177664000000)) ≤
    (0.02650087048788220623 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((35557522042507150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((32039084833623950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.02650087048788220623 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00057402675268034140 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((35557522042507150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.02650087048788220623 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((35557522042507150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.02650087048788220623 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00057402675268034140 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((35557522042507150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.02650087048788220623 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_28_a :
    Real.log (1+((35557522042507150813 : ℝ) / 70368744177664000000)) ≤ (0.40899406078357696248 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((34811222135156849187 : ℝ) / 140737488355328000000)
    (0.40899406028357685186 : ℝ) (0.40899406078357696248 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((34811222135156849187 : ℝ) / 140737488355328000000)) = 1+
    ((35557522042507150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_28_b1 :
    (0.44167024010103007178 : ℝ) ≤ Real.log (1+((39075959251390350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((31292784926273649187 : ℝ) / 140737488355328000000)
    (0.44167024010103007178 : ℝ) (0.44167024060103019372 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((31292784926273649187 : ℝ) / 140737488355328000000)) = 1+
    ((39075959251390350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_28_b2 :
    Real.log (1+2*(((39075959251390350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.31495806731870396663 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((22159052338368549729 : ℝ) / 70368744177664000000)
    (0.31495806681870388628 : ℝ) (0.31495806731870396663 : ℝ)
    (by norm_num) (by norm_num) 32
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((22159052338368549729 : ℝ) / 70368744177664000000)) = 1+2*
    (((39075959251390350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_28 (t : ℝ) (ht0 : ((35557522042507150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((39075959251390350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((35557522042507150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((35557522042507150813 : ℝ) / 70368744177664000000)) =
    ((35557522042507150813 : ℝ) / 70368744177664000000) - 3*(((35557522042507150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((35557522042507150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((35557522042507150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((39075959251390350813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((39075959251390350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((39075959251390350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((35557522042507150813 : ℝ) / 70368744177664000000)) ≤
    (0.40899406078357696248 : ℝ) := massart_grid_28_a
  have key2 : (0.44167024010103007178 : ℝ) ≤ Real.log ((1 : ℝ)+((39075959251390350813 : ℝ)/
    70368744177664000000)) := massart_grid_28_b1
  have key3 : Real.log (1+2*(((39075959251390350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.31495806731870396663 : ℝ) := massart_grid_28_b2
  have hrat_a : 3*(((35557522042507150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((35557522042507150813 : ℝ) / 70368744177664000000)))) =
      ((3793012121410145706563965926717379682907 : ℝ) / 39719113631652464237136498632163328000000)
        := by
        norm_num
  have hphi_a_lo : (0.00081282861379847267 : ℝ) ≤ massartPhi (((35557522042507150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((39075959251390350813 : ℝ) / 70368744177664000000)) ≤
    (0.03076686087702587817 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((39075959251390350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((35557522042507150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.03076686087702587817 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00081282861379847267 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((39075959251390350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.03076686087702587817 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((39075959251390350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.03076686087702587817 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00081282861379847267 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((39075959251390350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.03076686087702587817 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_29_a :
    Real.log (1+((39075959251390350813 : ℝ) / 70368744177664000000)) ≤ (0.44167024060103019372 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((31292784926273649187 : ℝ) / 140737488355328000000)
    (0.44167024010103007178 : ℝ) (0.44167024060103019372 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((31292784926273649187 : ℝ) / 140737488355328000000)) = 1+
    ((39075959251390350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_29_b1 :
    (0.47331238636744065923 : ℝ) ≤ Real.log (1+((42594396460273550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((27774347717390449187 : ℝ) / 140737488355328000000)
    (0.47331238636744065923 : ℝ) (0.47331238686744081301 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((27774347717390449187 : ℝ) / 140737488355328000000)) = 1+
    ((42594396460273550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_29_b2 :
    Real.log (1+2*(((42594396460273550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.33899418729714923266 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((62958719806222449187 : ℝ) / 211106232532992000000)
    (0.33899418679714908608 : ℝ) (0.33899418729714923266 : ℝ)
    (by norm_num) (by norm_num) 30
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((62958719806222449187 : ℝ) / 211106232532992000000)) = 1+2*
    (((42594396460273550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_29 (t : ℝ) (ht0 : ((39075959251390350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((42594396460273550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((39075959251390350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((39075959251390350813 : ℝ) / 70368744177664000000)) =
    ((39075959251390350813 : ℝ) / 70368744177664000000) - 3*(((39075959251390350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((39075959251390350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((39075959251390350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((42594396460273550813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((42594396460273550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((42594396460273550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((39075959251390350813 : ℝ) / 70368744177664000000)) ≤
    (0.44167024060103019372 : ℝ) := massart_grid_29_a
  have key2 : (0.47331238636744065923 : ℝ) ≤ Real.log ((1 : ℝ)+((42594396460273550813 : ℝ)/
    70368744177664000000)) := massart_grid_29_b1
  have key3 : Real.log (1+2*(((42594396460273550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.33899418729714923266 : ℝ) := massart_grid_29_b2
  have hrat_a : 3*(((39075959251390350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((39075959251390350813 : ℝ) / 70368744177664000000)))) =
      ((1526930591416319145925917815883209760969 : ℝ) / 13569821887693589485685266003787776000000)
        := by
        norm_num
  have hphi_a_lo : (0.00110854261721367419 : ℝ) ≤ massartPhi (((39075959251390350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((42594396460273550813 : ℝ) / 70368744177664000000)) ≤
    (0.03517889457828318976 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((42594396460273550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((39075959251390350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.03517889457828318976 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00110854261721367419 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((42594396460273550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.03517889457828318976 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((42594396460273550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.03517889457828318976 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00110854261721367419 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((42594396460273550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.03517889457828318976 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_30_a :
    Real.log (1+((42594396460273550813 : ℝ) / 70368744177664000000)) ≤ (0.47331238686744081301 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((27774347717390449187 : ℝ) / 140737488355328000000)
    (0.47331238636744065923 : ℝ) (0.47331238686744081301 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((27774347717390449187 : ℝ) / 140737488355328000000)) = 1+
    ((42594396460273550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_30_b1 :
    (0.50398394034278802687 : ℝ) ≤ Real.log (1+((46112833669156750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((24255910508507249187 : ℝ) / 140737488355328000000)
    (0.50398394034278802687 : ℝ) (0.50398394084278806526 : ℝ)
    (by norm_num) (by norm_num) 21
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((24255910508507249187 : ℝ) / 140737488355328000000)) = 1+
    ((46112833669156750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_30_b2 :
    Real.log (1+2*(((46112833669156750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.36246610687563604972 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((59440282597339249187 : ℝ) / 211106232532992000000)
    (0.36246610637563596419 : ℝ) (0.36246610687563604972 : ℝ)
    (by norm_num) (by norm_num) 29
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((59440282597339249187 : ℝ) / 211106232532992000000)) = 1+2*
    (((46112833669156750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_30 (t : ℝ) (ht0 : ((42594396460273550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((46112833669156750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((42594396460273550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((42594396460273550813 : ℝ) / 70368744177664000000)) =
    ((42594396460273550813 : ℝ) / 70368744177664000000) - 3*(((42594396460273550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((42594396460273550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((42594396460273550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((46112833669156750813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((46112833669156750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((46112833669156750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((42594396460273550813 : ℝ) / 70368744177664000000)) ≤
    (0.47331238686744081301 : ℝ) := massart_grid_30_a
  have key2 : (0.50398394034278802687 : ℝ) ≤ Real.log ((1 : ℝ)+((46112833669156750813 : ℝ)/
    70368744177664000000)) := massart_grid_30_b1
  have key3 : Real.log (1+2*(((46112833669156750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.36246610687563604972 : ℝ) := massart_grid_30_b2
  have hrat_a : 3*(((42594396460273550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((42594396460273550813 : ℝ) / 70368744177664000000)))) =
      ((5442847829444891985485488422021878882907 : ℝ) / 41699817694509072676975097390563328000000)
        := by
        norm_num
  have hphi_a_lo : (0.00146589351606926037 : ℝ) ≤ massartPhi (((42594396460273550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((46112833669156750813 : ℝ) / 70368744177664000000)) ≤
    (0.03971521997066604771 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((46112833669156750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((42594396460273550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.03971521997066604771 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00146589351606926037 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((46112833669156750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.03971521997066604771 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((46112833669156750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.03971521997066604771 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00146589351606926037 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((46112833669156750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.03971521997066604771 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_31_a :
    Real.log (1+((46112833669156750813 : ℝ) / 70368744177664000000)) ≤ (0.50398394084278806526 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((24255910508507249187 : ℝ) / 140737488355328000000)
    (0.50398394034278802687 : ℝ) (0.50398394084278806526 : ℝ)
    (by norm_num) (by norm_num) 21
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((24255910508507249187 : ℝ) / 140737488355328000000)) = 1+
    ((46112833669156750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_31_b1 :
    (0.53374267815735635338 : ℝ) ≤ Real.log (1+((49631270878039950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((20737473299624049187 : ℝ) / 140737488355328000000)
    (0.53374267815735635338 : ℝ) (0.53374267865735640799 : ℝ)
    (by norm_num) (by norm_num) 19
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((20737473299624049187 : ℝ) / 140737488355328000000)) = 1+
    ((49631270878039950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_31_b2 :
    Real.log (1+2*(((49631270878039950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.38539970669620906930 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((18640615129485349729 : ℝ) / 70368744177664000000)
    (0.38539970619620887834 : ℝ) (0.38539970669620906930 : ℝ)
    (by norm_num) (by norm_num) 27
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((18640615129485349729 : ℝ) / 70368744177664000000)) = 1+2*
    (((49631270878039950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_31 (t : ℝ) (ht0 : ((46112833669156750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((49631270878039950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((46112833669156750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((46112833669156750813 : ℝ) / 70368744177664000000)) =
    ((46112833669156750813 : ℝ) / 70368744177664000000) - 3*(((46112833669156750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((46112833669156750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((46112833669156750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((49631270878039950813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((49631270878039950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((49631270878039950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((46112833669156750813 : ℝ) / 70368744177664000000)) ≤
    (0.50398394084278806526 : ℝ) := massart_grid_31_a
  have key2 : (0.53374267815735635338 : ℝ) ≤ Real.log ((1 : ℝ)+((49631270878039950813 : ℝ)/
    70368744177664000000)) := massart_grid_31_b1
  have key3 : Real.log (1+2*(((49631270878039950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.38539970669620906930 : ℝ) := massart_grid_31_b2
  have hrat_a : 3*(((46112833669156750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((46112833669156750813 : ℝ) / 70368744177664000000)))) =
      ((6379180286997949349687170849834128482907 : ℝ) / 42690169725937376896894396769763328000000)
        := by
        norm_num
  have hphi_a_lo : (0.00188911476398483996 : ℝ) ≤ massartPhi (((46112833669156750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((49631270878039950813 : ℝ) / 70368744177664000000)) ≤
    (0.04435688188695725057 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((49631270878039950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((46112833669156750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.04435688188695725057 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00188911476398483996 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((49631270878039950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.04435688188695725057 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((49631270878039950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.04435688188695725057 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00188911476398483996 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((49631270878039950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.04435688188695725057 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_32_a :
    Real.log (1+((49631270878039950813 : ℝ) / 70368744177664000000)) ≤ (0.53374267865735640799 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((20737473299624049187 : ℝ) / 140737488355328000000)
    (0.53374267815735635338 : ℝ) (0.53374267865735640799 : ℝ)
    (by norm_num) (by norm_num) 19
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((20737473299624049187 : ℝ) / 140737488355328000000)) = 1+
    ((49631270878039950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_32_b1 :
    (0.56264136586772003340 : ℝ) ≤ Real.log (1+((53149708086923150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((17219036090740849187 : ℝ) / 140737488355328000000)
    (0.56264136586772003340 : ℝ) (0.56264136636772011941 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((17219036090740849187 : ℝ) / 140737488355328000000)) = 1+
    ((53149708086923150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_32_b2 :
    Real.log (1+2*(((53149708086923150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.40781912648489058599 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((52403408179572849187 : ℝ) / 211106232532992000000)
    (0.40781912598489046405 : ℝ) (0.40781912648489058599 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((52403408179572849187 : ℝ) / 211106232532992000000)) = 1+2*
    (((53149708086923150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_32 (t : ℝ) (ht0 : ((49631270878039950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((53149708086923150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((49631270878039950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((49631270878039950813 : ℝ) / 70368744177664000000)) =
    ((49631270878039950813 : ℝ) / 70368744177664000000) - 3*(((49631270878039950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((49631270878039950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((49631270878039950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((53149708086923150813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((53149708086923150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((53149708086923150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((49631270878039950813 : ℝ) / 70368744177664000000)) ≤
    (0.53374267865735640799 : ℝ) := massart_grid_32_a
  have key2 : (0.56264136586772003340 : ℝ) ≤ Real.log ((1 : ℝ)+((53149708086923150813 : ℝ)/
    70368744177664000000)) := massart_grid_32_b1
  have key3 : Real.log (1+2*(((53149708086923150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.40781912648489058599 : ℝ) := massart_grid_32_b2
  have hrat_a : 3*(((49631270878039950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((49631270878039950813 : ℝ) / 70368744177664000000)))) =
      ((821087682989792170042533414565153120323 : ℝ) / 4853391306373964568534855127662592000000) :=
        by
        norm_num
  have hphi_a_lo : (0.00238196749102173281 : ℝ) ≤ massartPhi (((49631270878039950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((53149708086923150813 : ℝ) / 70368744177664000000)) ≤
    (0.04908732385961584559 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((53149708086923150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((49631270878039950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.04908732385961584559 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00238196749102173281 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((53149708086923150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.04908732385961584559 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((53149708086923150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.04908732385961584559 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00238196749102173281 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((53149708086923150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.04908732385961584559 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_33_a :
    Real.log (1+((53149708086923150813 : ℝ) / 70368744177664000000)) ≤ (0.56264136636772011941 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((17219036090740849187 : ℝ) / 140737488355328000000)
    (0.56264136586772003340 : ℝ) (0.56264136636772011941 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((17219036090740849187 : ℝ) / 140737488355328000000)) = 1+
    ((53149708086923150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_33_b1 :
    (0.59072832248700412577 : ℝ) ≤ Real.log (1+((56668145295806350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((13700598881857649187 : ℝ) / 140737488355328000000)
    (0.59072832248700412577 : ℝ) (0.59072832298700426992 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((13700598881857649187 : ℝ) / 140737488355328000000)) = 1+
    ((56668145295806350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_33_b2 :
    Real.log (1+2*(((56668145295806350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.42974691777536430071 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((48884970970689649187 : ℝ) / 211106232532992000000)
    (0.42974691727536422182 : ℝ) (0.42974691777536430071 : ℝ)
    (by norm_num) (by norm_num) 25
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((48884970970689649187 : ℝ) / 211106232532992000000)) = 1+2*
    (((56668145295806350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_33 (t : ℝ) (ht0 : ((53149708086923150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((56668145295806350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((53149708086923150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((53149708086923150813 : ℝ) / 70368744177664000000)) =
    ((53149708086923150813 : ℝ) / 70368744177664000000) - 3*(((53149708086923150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((53149708086923150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((53149708086923150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((56668145295806350813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((56668145295806350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((56668145295806350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((53149708086923150813 : ℝ) / 70368744177664000000)) ≤
    (0.56264136636772011941 : ℝ) := massart_grid_33_a
  have key2 : (0.59072832248700412577 : ℝ) ≤ Real.log ((1 : ℝ)+((56668145295806350813 : ℝ)/
    70368744177664000000)) := massart_grid_33_b1
  have key3 : Real.log (1+2*(((56668145295806350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.42974691777536430071 : ℝ) := massart_grid_33_b2
  have hrat_a : 3*(((53149708086923150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((53149708086923150813 : ℝ) / 70368744177664000000)))) =
      ((8474674409175432527572378065778627682907 : ℝ) / 44670873788793985336732995528163328000000)
        := by
        norm_num
  have hphi_a_lo : (0.00294776578353930799 : ℝ) ≤ massartPhi (((53149708086923150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((56668145295806350813 : ℝ) / 70368744177664000000)) ≤
    (0.05389205417604232530 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((56668145295806350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((53149708086923150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.05389205417604232530 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00294776578353930799 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((56668145295806350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.05389205417604232530 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((56668145295806350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.05389205417604232530 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00294776578353930799 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((56668145295806350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.05389205417604232530 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_34_a :
    Real.log (1+((56668145295806350813 : ℝ) / 70368744177664000000)) ≤ (0.59072832298700426992 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((13700598881857649187 : ℝ) / 140737488355328000000)
    (0.59072832248700412577 : ℝ) (0.59072832298700426992 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((13700598881857649187 : ℝ) / 140737488355328000000)) = 1+
    ((56668145295806350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_34_b1 :
    (0.61804790608028747524 : ℝ) ≤ Real.log (1+((60186582504689550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((10182161672974449187 : ℝ) / 140737488355328000000)
    (0.61804790608028747524 : ℝ) (0.61804790658028749204 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((10182161672974449187 : ℝ) / 140737488355328000000)) = 1+
    ((60186582504689550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_34_b2 :
    Real.log (1+2*(((60186582504689550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.45120418024413438089 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((15122177920602149729 : ℝ) / 70368744177664000000)
    (0.45120417974413432936 : ℝ) (0.45120418024413438089 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((15122177920602149729 : ℝ) / 70368744177664000000)) = 1+2*
    (((60186582504689550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_34 (t : ℝ) (ht0 : ((56668145295806350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((60186582504689550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((56668145295806350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((56668145295806350813 : ℝ) / 70368744177664000000)) =
    ((56668145295806350813 : ℝ) / 70368744177664000000) - 3*(((56668145295806350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((56668145295806350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((56668145295806350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((60186582504689550813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((60186582504689550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((60186582504689550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((56668145295806350813 : ℝ) / 70368744177664000000)) ≤
    (0.59072832298700426992 : ℝ) := massart_grid_34_a
  have key2 : (0.61804790608028747524 : ℝ) ≤ Real.log ((1 : ℝ)+((60186582504689550813 : ℝ)/
    70368744177664000000)) := massart_grid_34_b1
  have key3 : Real.log (1+2*(((60186582504689550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.45120418024413438089 : ℝ) := massart_grid_34_b2
  have hrat_a : 3*(((56668145295806350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((56668145295806350813 : ℝ) / 70368744177664000000)))) =
      ((9633836073799858341255902853910877282907 : ℝ) / 45661225820222289556652294907363328000000)
        := by
        norm_num
  have hphi_a_lo : (0.00358940545444065275 : ℝ) ≤ massartPhi (((56668145295806350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((60186582504689550813 : ℝ) / 70368744177664000000)) ≤
    (0.05875836428591409610 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((60186582504689550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((56668145295806350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.05875836428591409610 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00358940545444065275 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((60186582504689550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.05875836428591409610 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((60186582504689550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.05875836428591409610 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00358940545444065275 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((60186582504689550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.05875836428591409610 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_35_a :
    Real.log (1+((60186582504689550813 : ℝ) / 70368744177664000000)) ≤ (0.61804790658028749204 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((10182161672974449187 : ℝ) / 140737488355328000000)
    (0.61804790608028747524 : ℝ) (0.61804790658028749204 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((10182161672974449187 : ℝ) / 140737488355328000000)) = 1+
    ((60186582504689550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_35_b1 :
    (0.64464093520553021317 : ℝ) ≤ Real.log (1+((63705019713572750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((6663724464091249187 : ℝ) / 140737488355328000000)
    (0.64464093520553021317 : ℝ) (0.64464093570553022580 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((6663724464091249187 : ℝ) / 140737488355328000000)) = 1+
    ((63705019713572750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_35_b2 :
    Real.log (1+2*(((63705019713572750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.47221068372324746292 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((41848096552923249187 : ℝ) / 211106232532992000000)
    (0.47221068322324729231 : ℝ) (0.47221068372324746292 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((41848096552923249187 : ℝ) / 211106232532992000000)) = 1+2*
    (((63705019713572750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_35 (t : ℝ) (ht0 : ((60186582504689550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((63705019713572750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((60186582504689550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((60186582504689550813 : ℝ) / 70368744177664000000)) =
    ((60186582504689550813 : ℝ) / 70368744177664000000) - 3*(((60186582504689550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((60186582504689550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((60186582504689550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((63705019713572750813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((63705019713572750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((63705019713572750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((60186582504689550813 : ℝ) / 70368744177664000000)) ≤
    (0.61804790658028749204 : ℝ) := massart_grid_35_a
  have key2 : (0.64464093520553021317 : ℝ) ≤ Real.log ((1 : ℝ)+((63705019713572750813 : ℝ)/
    70368744177664000000)) := massart_grid_35_b1
  have key3 : Real.log (1+2*(((63705019713572750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.47221068372324746292 : ℝ) := massart_grid_35_b2
  have hrat_a : 3*(((60186582504689550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((60186582504689550813 : ℝ) / 70368744177664000000)))) =
      ((3622424713593802323811125031827708960969 : ℝ) / 15550525950550197925523864762187776000000)
        := by
        norm_num
  have hphi_a_lo : (0.00430939436936825480 : ℝ) ≤ massartPhi (((60186582504689550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((63705019713572750813 : ℝ) / 70368744177664000000)) ≤
    (0.06367509037934098121 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((63705019713572750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((60186582504689550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.06367509037934098121 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00430939436936825480 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((63705019713572750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.06367509037934098121 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((63705019713572750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.06367509037934098121 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00430939436936825480 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((63705019713572750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.06367509037934098121 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_36_a :
    Real.log (1+((63705019713572750813 : ℝ) / 70368744177664000000)) ≤ (0.64464093570553022580 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((6663724464091249187 : ℝ) / 140737488355328000000)
    (0.64464093520553021317 : ℝ) (0.64464093570553022580 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((6663724464091249187 : ℝ) / 140737488355328000000)) = 1+
    ((63705019713572750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_36_b1 :
    (0.67054505575264662592 : ℝ) ≤ Real.log (1+((67223456922455950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((3145287255208049187 : ℝ) / 140737488355328000000)
    (0.67054505575264662592 : ℝ) (0.67054505625264668951 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((3145287255208049187 : ℝ) / 140737488355328000000)) = 1+
    ((67223456922455950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_36_b2 :
    Real.log (1+2*(((67223456922455950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.49278497765902456771 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((38329659344040049187 : ℝ) / 211106232532992000000)
    (0.49278497715902444557 : ℝ) (0.49278497765902456771 : ℝ)
    (by norm_num) (by norm_num) 21
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((38329659344040049187 : ℝ) / 211106232532992000000)) = 1+2*
    (((67223456922455950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_36 (t : ℝ) (ht0 : ((63705019713572750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((67223456922455950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((63705019713572750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((63705019713572750813 : ℝ) / 70368744177664000000)) =
    ((63705019713572750813 : ℝ) / 70368744177664000000) - 3*(((63705019713572750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((63705019713572750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((63705019713572750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((67223456922455950813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((67223456922455950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((67223456922455950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((63705019713572750813 : ℝ) / 70368744177664000000)) ≤
    (0.64464093570553022580 : ℝ) := massart_grid_36_a
  have key2 : (0.67054505575264662592 : ℝ) ≤ Real.log ((1 : ℝ)+((67223456922455950813 : ℝ)/
    70368744177664000000)) := massart_grid_36_b1
  have key3 : Real.log (1+2*(((67223456922455950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.49278497765902456771 : ℝ) := massart_grid_36_b2
  have hrat_a : 3*(((63705019713572750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((63705019713572750813 : ℝ) / 70368744177664000000)))) =
      ((12174988610120078418104794790495376482907 : ℝ) / 47641929883078897996490893665763328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.00510988301698860702 : ℝ) ≤ massartPhi (((63705019713572750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((67223456922455950813 : ℝ) / 70368744177664000000)) ≤
    (0.06863241073589022565 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((67223456922455950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((63705019713572750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.06863241073589022565 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00510988301698860702 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((67223456922455950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.06863241073589022565 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((67223456922455950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.06863241073589022565 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00510988301698860702 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((67223456922455950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.06863241073589022565 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_37_a :
    Real.log (1+((67223456922455950813 : ℝ) / 70368744177664000000)) ≤ (0.67054505625264668951 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((3145287255208049187 : ℝ) / 140737488355328000000)
    (0.67054505575264662592 : ℝ) (0.67054505625264668951 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((3145287255208049187 : ℝ) / 140737488355328000000)) = 1+
    ((67223456922455950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_37_b1 :
    (0.69579506145580367594 : ℝ) ≤ Real.log (1+((70741894131339150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-373149953675150813 : ℝ) / 140737488355328000000)
    (0.69579506145580367594 : ℝ) (0.69579506195580367779 : ℝ)
    (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-373149953675150813 : ℝ) / 140737488355328000000)) = 1+
    ((70741894131339150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_37_b2 :
    Real.log (1+2*(((70741894131339150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.51294448953563043553 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((11603740711718949729 : ℝ) / 70368744177664000000)
    (0.51294448903563034825 : ℝ) (0.51294448953563043553 : ℝ)
    (by norm_num) (by norm_num) 20
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((11603740711718949729 : ℝ) / 70368744177664000000)) = 1+2*
    (((70741894131339150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_37 (t : ℝ) (ht0 : ((67223456922455950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((70741894131339150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((67223456922455950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((67223456922455950813 : ℝ) / 70368744177664000000)) =
    ((67223456922455950813 : ℝ) / 70368744177664000000) - 3*(((67223456922455950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((67223456922455950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((67223456922455950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((70741894131339150813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((70741894131339150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((70741894131339150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((67223456922455950813 : ℝ) / 70368744177664000000)) ≤
    (0.67054505625264668951 : ℝ) := massart_grid_37_a
  have key2 : (0.69579506145580367594 : ℝ) ≤ Real.log ((1 : ℝ)+((70741894131339150813 : ℝ)/
    70368744177664000000)) := massart_grid_37_b1
  have key3 : Real.log (1+2*(((70741894131339150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.51294448953563043553 : ℝ) := massart_grid_37_b2
  have hrat_a : 3*(((67223456922455950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((67223456922455950813 : ℝ) / 70368744177664000000)))) =
      ((13556979481815872681270161938947626082907 : ℝ) / 48632281914507202216410193044963328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.00599269445235846398 : ℝ) ≤ massartPhi (((67223456922455950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((70741894131339150813 : ℝ) / 70368744177664000000)) ≤
    (0.07362167284764197736 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((70741894131339150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((67223456922455950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.07362167284764197736 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00599269445235846398 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((70741894131339150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.07362167284764197736 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((70741894131339150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.07362167284764197736 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00599269445235846398 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((70741894131339150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.07362167284764197736 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_38_a :
    Real.log (1+((70741894131339150813 : ℝ) / 70368744177664000000)) ≤ (0.69579506195580367779 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-373149953675150813 : ℝ) / 140737488355328000000)
    (0.69579506145580367594 : ℝ) (0.69579506195580367779 : ℝ)
    (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-373149953675150813 : ℝ) / 140737488355328000000)) = 1+
    ((70741894131339150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_38_b1 :
    (0.72042317492686829916 : ℝ) ≤ Real.log (1+((74260331340222350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-3891587162558350813 : ℝ) / 140737488355328000000)
    (0.72042317492686829916 : ℝ) (0.72042317542686831403 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-3891587162558350813 : ℝ) / 140737488355328000000)) = 1+
    ((74260331340222350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_38_b2 :
    Real.log (1+2*(((74260331340222350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.53270561357215681615 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((31292784926273649187 : ℝ) / 211106232532992000000)
    (0.53270561307215675454 : ℝ) (0.53270561357215681615 : ℝ)
    (by norm_num) (by norm_num) 19
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((31292784926273649187 : ℝ) / 211106232532992000000)) = 1+2*
    (((74260331340222350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_38 (t : ℝ) (ht0 : ((70741894131339150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((74260331340222350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((70741894131339150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((70741894131339150813 : ℝ) / 70368744177664000000)) =
    ((70741894131339150813 : ℝ) / 70368744177664000000) - 3*(((70741894131339150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((70741894131339150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((70741894131339150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((74260331340222350813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((74260331340222350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((74260331340222350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((70741894131339150813 : ℝ) / 70368744177664000000)) ≤
    (0.69579506195580367779 : ℝ) := massart_grid_38_a
  have key2 : (0.72042317492686829916 : ℝ) ≤ Real.log ((1 : ℝ)+((74260331340222350813 : ℝ)/
    70368744177664000000)) := massart_grid_38_b1
  have key3 : Real.log (1+2*(((74260331340222350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.53270561357215681615 : ℝ) := massart_grid_38_b2
  have hrat_a : 3*(((70741894131339150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((70741894131339150813 : ℝ) / 70368744177664000000)))) =
      ((5004415585289596586976492180279958560969 : ℝ) / 16540877981978502145443164141387776000000)
        := by
        norm_num
  have hphi_a_lo : (0.00695935305395231162 : ℝ) ≤ massartPhi (((70741894131339150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((74260331340222350813 : ℝ) / 70368744177664000000)) ≤
    (0.07863524543136692507 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((74260331340222350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((70741894131339150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.07863524543136692507 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00695935305395231162 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((74260331340222350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.07863524543136692507 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((74260331340222350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.07863524543136692507 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00695935305395231162 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((74260331340222350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.07863524543136692507 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_39_a :
    Real.log (1+((74260331340222350813 : ℝ) / 70368744177664000000)) ≤ (0.72042317542686831403 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-3891587162558350813 : ℝ) / 140737488355328000000)
    (0.72042317492686829916 : ℝ) (0.72042317542686831403 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-3891587162558350813 : ℝ) / 140737488355328000000)) = 1+
    ((74260331340222350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_39_b1 :
    (0.74445929490531351203 : ℝ) ≤ Real.log (1+((77778768549105550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-7410024371441550813 : ℝ) / 140737488355328000000)
    (0.74445929490531351203 : ℝ) (0.74445929540531356249 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-7410024371441550813 : ℝ) / 140737488355328000000)) = 1+
    ((77778768549105550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_39_b2 :
    Real.log (1+2*(((77778768549105550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.55208379082433838351 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((27774347717390449187 : ℝ) / 211106232532992000000)
    (0.55208379032433834123 : ℝ) (0.55208379082433838351 : ℝ)
    (by norm_num) (by norm_num) 18
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((27774347717390449187 : ℝ) / 211106232532992000000)) = 1+2*
    (((77778768549105550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_39 (t : ℝ) (ht0 : ((74260331340222350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((77778768549105550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((74260331340222350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((74260331340222350813 : ℝ) / 70368744177664000000)) =
    ((74260331340222350813 : ℝ) / 70368744177664000000) - 3*(((74260331340222350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((74260331340222350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((74260331340222350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((77778768549105550813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((77778768549105550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((77778768549105550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((74260331340222350813 : ℝ) / 70368744177664000000)) ≤
    (0.72042317542686831403 : ℝ) := massart_grid_39_a
  have key2 : (0.74445929490531351203 : ℝ) ≤ Real.log ((1 : ℝ)+((77778768549105550813 : ℝ)/
    70368744177664000000)) := massart_grid_39_b1
  have key3 : Real.log (1+2*(((77778768549105550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.55208379082433838351 : ℝ) := massart_grid_39_b2
  have hrat_a : 3*(((74260331340222350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((74260331340222350813 : ℝ) / 70368744177664000000)))) =
      ((16543790432278829657082738596172125282907 : ℝ) / 50612985977363810656248791803363328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.00801111175430318260 : ℝ) ≤ massartPhi (((74260331340222350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((77778768549105550813 : ℝ) / 70368744177664000000)) ≤
    (0.08366639133119406324 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((77778768549105550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((74260331340222350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.08366639133119406324 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00801111175430318260 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((77778768549105550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.08366639133119406324 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((77778768549105550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.08366639133119406324 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00801111175430318260 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((77778768549105550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.08366639133119406324 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_40_a :
    Real.log (1+((77778768549105550813 : ℝ) / 70368744177664000000)) ≤ (0.74445929540531356249 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-7410024371441550813 : ℝ) / 140737488355328000000)
    (0.74445929490531351203 : ℝ) (0.74445929540531356249 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-7410024371441550813 : ℝ) / 140737488355328000000)) = 1+
    ((77778768549105550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_40_b1 :
    (0.76793121448380036172 : ℝ) ≤ Real.log (1+((81297205757988750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-10928461580324750813 : ℝ) / 140737488355328000000)
    (0.76793121448380036172 : ℝ) (0.76793121498380041053 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-10928461580324750813 : ℝ) / 140737488355328000000)) = 1+
    ((81297205757988750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_40_b2 :
    Real.log (1+2*(((81297205757988750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.57109358167146757157 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((8085303502835749729 : ℝ) / 70368744177664000000)
    (0.57109358117146754404 : ℝ) (0.57109358167146757157 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((8085303502835749729 : ℝ) / 70368744177664000000)) = 1+2*
    (((81297205757988750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_40 (t : ℝ) (ht0 : ((77778768549105550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((81297205757988750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((77778768549105550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((77778768549105550813 : ℝ) / 70368744177664000000)) =
    ((77778768549105550813 : ℝ) / 70368744177664000000) - 3*(((77778768549105550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((77778768549105550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((77778768549105550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((81297205757988750813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((81297205757988750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((81297205757988750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((77778768549105550813 : ℝ) / 70368744177664000000)) ≤
    (0.74445929540531356249 : ℝ) := massart_grid_40_a
  have key2 : (0.76793121448380036172 : ℝ) ≤ Real.log ((1 : ℝ)+((81297205757988750813 : ℝ)/
    70368744177664000000)) := massart_grid_40_b1
  have key3 : Real.log (1+2*(((81297205757988750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.57109358167146757157 : ℝ) := massart_grid_40_b2
  have hrat_a : 3*(((77778768549105550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((77778768549105550813 : ℝ) / 70368744177664000000)))) =
      ((18148610511045992369729948104944374882907 : ℝ) / 51603338008792114876168091182563328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.00914897755764869201 : ℝ) ≤ massartPhi (((77778768549105550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((81297205757988750813 : ℝ) / 70368744177664000000)) ≤
    (0.08870915802340099564 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((81297205757988750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((77778768549105550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.08870915802340099564 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.00914897755764869201 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((81297205757988750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.08870915802340099564 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((81297205757988750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.08870915802340099564 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.00914897755764869201 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((81297205757988750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.08870915802340099564 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_41_a :
    Real.log (1+((81297205757988750813 : ℝ) / 70368744177664000000)) ≤ (0.76793121498380041053 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-10928461580324750813 : ℝ) / 140737488355328000000)
    (0.76793121448380036172 : ℝ) (0.76793121498380041053 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-10928461580324750813 : ℝ) / 140737488355328000000)) = 1+
    ((81297205757988750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_41_b1 :
    (0.79086481430437333420 : ℝ) ≤ Real.log (1+((84815642966871950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-14446898789207950813 : ℝ) / 140737488355328000000)
    (0.79086481430437333420 : ℝ) (0.79086481480437336898 : ℝ)
    (by norm_num) (by norm_num) 16
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-14446898789207950813 : ℝ) / 140737488355328000000)) = 1+
    ((84815642966871950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_41_b2 :
    Real.log (1+2*(((84815642966871950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.58974873154099887293 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((20737473299624049187 : ℝ) / 211106232532992000000)
    (0.58974873104099870619 : ℝ) (0.58974873154099887293 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((20737473299624049187 : ℝ) / 211106232532992000000)) = 1+2*
    (((84815642966871950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_41 (t : ℝ) (ht0 : ((81297205757988750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((84815642966871950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((81297205757988750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((81297205757988750813 : ℝ) / 70368744177664000000)) =
    ((81297205757988750813 : ℝ) / 70368744177664000000) - 3*(((81297205757988750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((81297205757988750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((81297205757988750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((84815642966871950813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((84815642966871950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((84815642966871950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((81297205757988750813 : ℝ) / 70368744177664000000)) ≤
    (0.76793121498380041053 : ℝ) := massart_grid_41_a
  have key2 : (0.79086481430437333420 : ℝ) ≤ Real.log ((1 : ℝ)+((84815642966871950813 : ℝ)/
    70368744177664000000)) := massart_grid_41_b1
  have key3 : Real.log (1+2*(((84815642966871950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.58974873154099887293 : ℝ) := massart_grid_41_b2
  have hrat_a : 3*(((81297205757988750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((81297205757988750813 : ℝ) / 70368744177664000000)))) =
      ((734359518228528811069300187672467573441 : ℝ) / 1947914445934089596151384835620864000000) :=
        by
        norm_num
  have hphi_a_lo : (0.01037373526422262728 : ℝ) ≤ massartPhi (((81297205757988750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((84815642966871950813 : ℝ) / 70368744177664000000)) ≤
    (0.09375828300712497520 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((84815642966871950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((81297205757988750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.09375828300712497520 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.01037373526422262728 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((84815642966871950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.09375828300712497520 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((84815642966871950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.09375828300712497520 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.01037373526422262728 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((84815642966871950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.09375828300712497520 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_42_a :
    Real.log (1+((84815642966871950813 : ℝ) / 70368744177664000000)) ≤ (0.79086481480437336898 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-14446898789207950813 : ℝ) / 140737488355328000000)
    (0.79086481430437333420 : ℝ) (0.79086481480437336898 : ℝ)
    (by norm_num) (by norm_num) 16
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-14446898789207950813 : ℝ) / 140737488355328000000)) = 1+
    ((84815642966871950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_42_b1 :
    (0.81328423409305481593 : ℝ) ≤ Real.log (1+((88334080175755150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-17965335998091150813 : ℝ) / 140737488355328000000)
    (0.81328423409305481593 : ℝ) (0.81328423459305500163 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-17965335998091150813 : ℝ) / 140737488355328000000)) = 1+
    ((88334080175755150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_42_b2 :
    Real.log (1+2*(((88334080175755150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.60806223061402478119 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((17219036090740849187 : ℝ) / 211106232532992000000)
    (0.60806223011402467871 : ℝ) (0.60806223061402478119 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((17219036090740849187 : ℝ) / 211106232532992000000)) = 1+2*
    (((88334080175755150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_42 (t : ℝ) (ht0 : ((84815642966871950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((88334080175755150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((84815642966871950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((84815642966871950813 : ℝ) / 70368744177664000000)) =
    ((84815642966871950813 : ℝ) / 70368744177664000000) - 3*(((84815642966871950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((84815642966871950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((84815642966871950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((88334080175755150813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((88334080175755150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((88334080175755150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((84815642966871950813 : ℝ) / 70368744177664000000)) ≤
    (0.79086481480437336898 : ℝ) := massart_grid_42_a
  have key2 : (0.81328423409305481593 : ℝ) ≤ Real.log ((1 : ℝ)+((88334080175755150813 : ℝ)/
    70368744177664000000)) := massart_grid_42_b1
  have key3 : Real.log (1+2*(((88334080175755150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.60806223061402478119 : ℝ) := massart_grid_42_b2
  have hrat_a : 3*(((84815642966871950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((84815642966871950813 : ℝ) / 70368744177664000000)))) =
      ((21581079875651686244506209482808874082907 : ℝ) / 53584042071648723316006689940963328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.01168596939330905685 : ℝ) ≤ massartPhi (((84815642966871950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((88334080175755150813 : ℝ) / 70368744177664000000)) ≤
    (0.09880911182798235586 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((88334080175755150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((84815642966871950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.09880911182798235586 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.01168596939330905685 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((88334080175755150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.09880911182798235586 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((88334080175755150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.09880911182798235586 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.01168596939330905685 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((88334080175755150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.09880911182798235586 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_43_a :
    Real.log (1+((88334080175755150813 : ℝ) / 70368744177664000000)) ≤ (0.81328423459305500163 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-17965335998091150813 : ℝ) / 140737488355328000000)
    (0.81328423409305481593 : ℝ) (0.81328423459305500163 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-17965335998091150813 : ℝ) / 140737488355328000000)) = 1+
    ((88334080175755150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_43_b1 :
    (0.83521202538352858809 : ℝ) ≤ Real.log (1+((91852517384638350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-21483773206974350813 : ℝ) / 140737488355328000000)
    (0.83521202538352858809 : ℝ) (0.83521202588352869952 : ℝ)
    (by norm_num) (by norm_num) 19
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-21483773206974350813 : ℝ) / 140737488355328000000)) = 1+
    ((91852517384638350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_43_b2 :
    Real.log (1+2*(((91852517384638350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.62604636816122987486 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((4566866293952549729 : ℝ) / 70368744177664000000)
    (0.62604636766122982456 : ℝ) (0.62604636816122987486 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((4566866293952549729 : ℝ) / 70368744177664000000)) = 1+2*
    (((91852517384638350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_43 (t : ℝ) (ht0 : ((88334080175755150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((91852517384638350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((88334080175755150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((88334080175755150813 : ℝ) / 70368744177664000000)) =
    ((88334080175755150813 : ℝ) / 70368744177664000000) - 3*(((88334080175755150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((88334080175755150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((88334080175755150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((91852517384638350813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((91852517384638350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((91852517384638350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((88334080175755150813 : ℝ) / 70368744177664000000)) ≤
    (0.81328423459305500163 : ℝ) := massart_grid_43_a
  have key2 : (0.83521202538352858809 : ℝ) ≤ Real.log ((1 : ℝ)+((91852517384638350813 : ℝ)/
    70368744177664000000)) := massart_grid_43_b1
  have key3 : Real.log (1+2*(((91852517384638350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.62604636816122987486 : ℝ) := massart_grid_43_b2
  have hrat_a : 3*(((88334080175755150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((88334080175755150813 : ℝ) / 70368744177664000000)))) =
      ((23408729161490217406635261351901123682907 : ℝ) / 54574394103077027535925989320163328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.01308608434550791531 : ℝ) ≤ massartPhi (((88334080175755150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((91852517384638350813 : ℝ) / 70368744177664000000)) ≤
    (0.10385752685831622420 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((91852517384638350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((88334080175755150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.10385752685831622420 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.01308608434550791531 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((91852517384638350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.10385752685831622420 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((91852517384638350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.10385752685831622420 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.01308608434550791531 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((91852517384638350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.10385752685831622420 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_44_a :
    Real.log (1+((91852517384638350813 : ℝ) / 70368744177664000000)) ≤ (0.83521202588352869952 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-21483773206974350813 : ℝ) / 140737488355328000000)
    (0.83521202538352858809 : ℝ) (0.83521202588352869952 : ℝ)
    (by norm_num) (by norm_num) 19
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-21483773206974350813 : ℝ) / 140737488355328000000)) = 1+
    ((91852517384638350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_44_b1 :
    (0.85666928785229869965 : ℝ) ≤ Real.log (1+((95370954593521550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-25002210415857550813 : ℝ) / 140737488355328000000)
    (0.85666928785229869965 : ℝ) (0.85666928835229877491 : ℝ)
    (by norm_num) (by norm_num) 21
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-25002210415857550813 : ℝ) / 140737488355328000000)) = 1+
    ((95370954593521550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_44_b2 :
    Real.log (1+2*(((95370954593521550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.64371278207857716753 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((10182161672974449187 : ℝ) / 211106232532992000000)
    (0.64371278157857715145 : ℝ) (0.64371278207857716753 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((10182161672974449187 : ℝ) / 211106232532992000000)) = 1+2*
    (((95370954593521550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_44 (t : ℝ) (ht0 : ((91852517384638350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((95370954593521550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((91852517384638350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((91852517384638350813 : ℝ) / 70368744177664000000)) =
    ((91852517384638350813 : ℝ) / 70368744177664000000) - 3*(((91852517384638350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((91852517384638350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((91852517384638350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((95370954593521550813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((95370954593521550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((95370954593521550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((91852517384638350813 : ℝ) / 70368744177664000000)) ≤
    (0.83521202588352869952 : ℝ) := massart_grid_44_a
  have key2 : (0.85666928785229869965 : ℝ) ≤ Real.log ((1 : ℝ)+((95370954593521550813 : ℝ)/
    70368744177664000000)) := massart_grid_44_b1
  have key3 : Real.log (1+2*(((95370954593521550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.64371278207857716753 : ℝ) := massart_grid_44_b2
  have hrat_a : 3*(((91852517384638350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((91852517384638350813 : ℝ) / 70368744177664000000)))) =
      ((8436884949895290461752753558144457760969 : ℝ) / 18521582044835110585281762899787776000000)
        := by
        norm_num
  have hphi_a_lo : (0.01457432287578720624 : ℝ) ≤ massartPhi (((91852517384638350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((95370954593521550813 : ℝ) / 70368744177664000000)) ≤
    (0.10889988526556705165 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((95370954593521550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((91852517384638350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.10889988526556705165 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.01457432287578720624 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((95370954593521550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.10889988526556705165 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((95370954593521550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.10889988526556705165 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.01457432287578720624 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((95370954593521550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.10889988526556705165 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_45_a :
    Real.log (1+((95370954593521550813 : ℝ) / 70368744177664000000)) ≤ (0.85666928835229877491 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-25002210415857550813 : ℝ) / 140737488355328000000)
    (0.85666928785229869965 : ℝ) (0.85666928835229877491 : ℝ)
    (by norm_num) (by norm_num) 21
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-25002210415857550813 : ℝ) / 140737488355328000000)) = 1+
    ((95370954593521550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_45_b1 :
    (0.87767579133141172786 : ℝ) ≤ Real.log (1+((98889391802404750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-28520647624740750813 : ℝ) / 140737488355328000000)
    (0.87767579133141172786 : ℝ) (0.87767579183141178559 : ℝ)
    (by norm_num) (by norm_num) 23
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-28520647624740750813 : ℝ) / 140737488355328000000)) = 1+
    ((98889391802404750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_45_b2 :
    Real.log (1+2*(((98889391802404750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.66107250412279633383 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((6663724464091249187 : ℝ) / 211106232532992000000)
    (0.66107250362279626980 : ℝ) (0.66107250412279633383 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((6663724464091249187 : ℝ) / 211106232532992000000)) = 1+2*
    (((98889391802404750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_45 (t : ℝ) (ht0 : ((95370954593521550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((98889391802404750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((95370954593521550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((95370954593521550813 : ℝ) / 70368744177664000000)) =
    ((95370954593521550813 : ℝ) / 70368744177664000000) - 3*(((95370954593521550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((95370954593521550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((95370954593521550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((98889391802404750813 : ℝ) / 70368744177664000000)) = -Real.log (1+
    ((98889391802404750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((98889391802404750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((95370954593521550813 : ℝ) / 70368744177664000000)) ≤
    (0.85666928835229877491 : ℝ) := massart_grid_45_a
  have key2 : (0.87767579133141172786 : ℝ) ≤ Real.log ((1 : ℝ)+((98889391802404750813 : ℝ)/
    70368744177664000000)) := massart_grid_45_b1
  have key3 : Real.log (1+2*(((98889391802404750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.66107250412279633383 : ℝ) := massart_grid_45_b2
  have hrat_a : 3*(((95370954593521550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((95370954593521550813 : ℝ) / 70368744177664000000)))) =
      ((27286856940238648180375207450405622882907 : ℝ) / 56555098165933635975764588078563328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.01615078296781644218 : ℝ) ≤ massartPhi (((95370954593521550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((98889391802404750813 : ℝ) / 70368744177664000000)) ≤
    (0.11393296485278277289 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((98889391802404750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((95370954593521550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.11393296485278277289 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.01615078296781644218 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((98889391802404750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.11393296485278277289 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((98889391802404750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.11393296485278277289 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.01615078296781644218 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((98889391802404750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.11393296485278277289 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_46_a :
    Real.log (1+((98889391802404750813 : ℝ) / 70368744177664000000)) ≤ (0.87767579183141178559 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-28520647624740750813 : ℝ) / 140737488355328000000)
    (0.87767579133141172786 : ℝ) (0.87767579183141178559 : ℝ)
    (by norm_num) (by norm_num) 23
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-28520647624740750813 : ℝ) / 140737488355328000000)) = 1+
    ((98889391802404750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_46_b1 :
    (0.89825008526718886129 : ℝ) ≤ Real.log (1+((102407829011287950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-32039084833623950813 : ℝ) / 140737488355328000000)
    (0.89825008526718886129 : ℝ) (0.89825008576718891168 : ℝ)
    (by norm_num) (by norm_num) 25
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-32039084833623950813 : ℝ) / 140737488355328000000)) = 1+
    ((102407829011287950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_46_b2 :
    Real.log (1+2*(((102407829011287950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.67813600128699977179 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((1048429085069349729 : ℝ) / 70368744177664000000)
    (0.67813600078699969833 : ℝ) (0.67813600128699977179 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((1048429085069349729 : ℝ) / 70368744177664000000)) = 1+2*
    (((102407829011287950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_46 (t : ℝ) (ht0 : ((98889391802404750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((102407829011287950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((98889391802404750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((98889391802404750813 : ℝ) / 70368744177664000000)) =
    ((98889391802404750813 : ℝ) / 70368744177664000000) - 3*(((98889391802404750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((98889391802404750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((98889391802404750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((102407829011287950813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((102407829011287950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((102407829011287950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((98889391802404750813 : ℝ) / 70368744177664000000)) ≤
    (0.87767579183141178559 : ℝ) := massart_grid_46_a
  have key2 : (0.89825008526718886129 : ℝ) ≤ Real.log ((1 : ℝ)+((102407829011287950813 : ℝ)/
    70368744177664000000)) := massart_grid_46_b1
  have key3 : Real.log (1+2*(((102407829011287950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.67813600128699977179 : ℝ) := massart_grid_46_b2
  have hrat_a : 3*(((98889391802404750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((98889391802404750813 : ℝ) / 70368744177664000000)))) =
      ((29337335433148547791986101679817872482907 : ℝ) / 57545450197361940195683887457763328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.01781543321040908339 : ℝ) ≤ massartPhi (((98889391802404750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((102407829011287950813 : ℝ) / 70368744177664000000)) ≤
    (0.11895391666331079640 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((102407829011287950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((98889391802404750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.11895391666331079640 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.01781543321040908339 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((102407829011287950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.11895391666331079640 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((102407829011287950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.11895391666331079640 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.01781543321040908339 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((102407829011287950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.11895391666331079640 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_47_a :
    Real.log (1+((102407829011287950813 : ℝ) / 70368744177664000000)) ≤ (0.89825008576718891168 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-32039084833623950813 : ℝ) / 140737488355328000000)
    (0.89825008526718886129 : ℝ) (0.89825008576718891168 : ℝ)
    (by norm_num) (by norm_num) 25
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-32039084833623950813 : ℝ) / 140737488355328000000)) = 1+
    ((102407829011287950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_47_b1 :
    (0.91840959714379467085 : ℝ) ≤ Real.log (1+((105926266220171150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-35557522042507150813 : ℝ) / 140737488355328000000)
    (0.91840959714379467085 : ℝ) (0.91840959764379486837 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-35557522042507150813 : ℝ) / 140737488355328000000)) = 1+
    ((105926266220171150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_47_b2 :
    Real.log (1+2*(((105926266220171150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.69491321370503257050 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-373149953675150813 : ℝ) / 211106232532992000000)
    (0.69491321320503250938 : ℝ) (0.69491321370503257050 : ℝ)
    (by norm_num) (by norm_num) 5
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-373149953675150813 : ℝ) / 211106232532992000000)) = 1+2*
    (((105926266220171150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_47 (t : ℝ) (ht0 : ((102407829011287950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((105926266220171150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((102407829011287950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((102407829011287950813 : ℝ) / 70368744177664000000)) =
    ((102407829011287950813 : ℝ) / 70368744177664000000) - 3*(((102407829011287950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((102407829011287950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((102407829011287950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((105926266220171150813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((105926266220171150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((105926266220171150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((102407829011287950813 : ℝ) / 70368744177664000000)) ≤
    (0.89825008576718891168 : ℝ) := massart_grid_47_a
  have key2 : (0.91840959714379467085 : ℝ) ≤ Real.log ((1 : ℝ)+((105926266220171150813 : ℝ)/
    70368744177664000000)) := massart_grid_47_b1
  have key3 : Real.log (1+2*(((105926266220171150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.69491321370503257050 : ℝ) := massart_grid_47_b2
  have hrat_a : 3*(((102407829011287950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((102407829011287950813 : ℝ) / 70368744177664000000)))) =
      ((10487363442805190073363647787556707360969 : ℝ) / 19511934076263414805201062278987776000000)
        :=
        by norm_num
  have hphi_a_lo : (0.01956812678124450044 : ℝ) ≤ massartPhi (((102407829011287950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((105926266220171150813 : ℝ) / 70368744177664000000)) ≤
    (0.12396022341375418490 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((105926266220171150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((102407829011287950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.12396022341375418490 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.01956812678124450044 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((105926266220171150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.12396022341375418490 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((105926266220171150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.12396022341375418490 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.01956812678124450044 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((105926266220171150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.12396022341375418490 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_48_a :
    Real.log (1+((105926266220171150813 : ℝ) / 70368744177664000000)) ≤ (0.91840959764379486837 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-35557522042507150813 : ℝ) / 140737488355328000000)
    (0.91840959714379467085 : ℝ) (0.91840959764379486837 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-35557522042507150813 : ℝ) / 140737488355328000000)) = 1+
    ((105926266220171150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_48_b1 :
    (0.93817072118032113838 : ℝ) ≤ Real.log (1+((109444703429054350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-39075959251390350813 : ℝ) / 140737488355328000000)
    (0.93817072118032113838 : ℝ) (0.93817072168032119427 : ℝ)
    (by norm_num) (by norm_num) 29
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-39075959251390350813 : ℝ) / 140737488355328000000)) = 1+
    ((109444703429054350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_48_b2 :
    Real.log (1+2*(((109444703429054350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.71141358942826869540 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-3891587162558350813 : ℝ) / 211106232532992000000)
    (0.71141358892826868616 : ℝ) (0.71141358942826869540 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-3891587162558350813 : ℝ) / 211106232532992000000)) = 1+2*
    (((109444703429054350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_48 (t : ℝ) (ht0 : ((105926266220171150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((109444703429054350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((105926266220171150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((105926266220171150813 : ℝ) / 70368744177664000000)) =
    ((105926266220171150813 : ℝ) / 70368744177664000000) - 3*(((105926266220171150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((105926266220171150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((105926266220171150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((109444703429054350813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((109444703429054350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((109444703429054350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((105926266220171150813 : ℝ) / 70368744177664000000)) ≤
    (0.91840959764379486837 : ℝ) := massart_grid_48_a
  have key2 : (0.93817072118032113838 : ℝ) ≤ Real.log ((1 : ℝ)+((109444703429054350813 : ℝ)/
    70368744177664000000)) := massart_grid_48_b1
  have key3 : Real.log (1+2*(((109444703429054350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.71141358942826869540 : ℝ) := massart_grid_48_b2
  have hrat_a : 3*(((105926266220171150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((105926266220171150813 : ℝ) / 70368744177664000000)))) =
      ((33661121626039715464689732498962371682907 : ℝ) / 59526154260218548635522486216163328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.02140861414328907167 : ℝ) ≤ massartPhi (((105926266220171150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((109444703429054350813 : ℝ) / 70368744177664000000)) ≤
    (0.12894966296208190472 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((109444703429054350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((105926266220171150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.12894966296208190472 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.02140861414328907167 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((109444703429054350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.12894966296208190472 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((109444703429054350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.12894966296208190472 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.02140861414328907167 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((109444703429054350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.12894966296208190472 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_49_a :
    Real.log (1+((109444703429054350813 : ℝ) / 70368744177664000000)) ≤ (0.93817072168032119427 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-39075959251390350813 : ℝ) / 140737488355328000000)
    (0.93817072118032113838 : ℝ) (0.93817072168032119427 : ℝ)
    (by norm_num) (by norm_num) 29
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-39075959251390350813 : ℝ) / 140737488355328000000)) = 1+
    ((109444703429054350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_49_b1 :
    (0.95754889843250270861 : ℝ) ≤ Real.log (1+((112963140637937550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-42594396460273550813 : ℝ) / 140737488355328000000)
    (0.95754889843250270861 : ℝ) (0.95754889893250277905 : ℝ)
    (by norm_num) (by norm_num) 31
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-42594396460273550813 : ℝ) / 140737488355328000000)) = 1+
    ((112963140637937550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_49_b2 :
    Real.log (1+2*(((112963140637937550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.72764611637950501682 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-2470008123813850271 : ℝ) / 70368744177664000000)
    (0.72764611587950500956 : ℝ) (0.72764611637950501682 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-2470008123813850271 : ℝ) / 70368744177664000000)) = 1+2*
    (((112963140637937550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_49 (t : ℝ) (ht0 : ((109444703429054350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((112963140637937550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((109444703429054350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((109444703429054350813 : ℝ) / 70368744177664000000)) =
    ((109444703429054350813 : ℝ) / 70368744177664000000) - 3*(((109444703429054350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((109444703429054350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((109444703429054350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((112963140637937550813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((112963140637937550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((112963140637937550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((109444703429054350813 : ℝ) / 70368744177664000000)) ≤
    (0.93817072168032119427 : ℝ) := massart_grid_49_a
  have key2 : (0.95754889843250270861 : ℝ) ≤ Real.log ((1 : ℝ)+((112963140637937550813 : ℝ)/
    70368744177664000000)) := massart_grid_49_b1
  have key3 : Real.log (1+2*(((112963140637937550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.72764611637950501682 : ℝ) := massart_grid_49_b2
  have hrat_a : 3*(((109444703429054350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((109444703429054350813 : ℝ) / 70368744177664000000)))) =
      ((35934429326020983525782469088694621282907 : ℝ) / 60516506291646852855441785595363328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.02333655455683763062 : ℝ) ≤ massartPhi (((109444703429054350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((112963140637937550813 : ℝ) / 70368744177664000000)) ≤
    (0.13392027613675481662 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((112963140637937550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((109444703429054350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.13392027613675481662 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.02333655455683763062 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((112963140637937550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.13392027613675481662 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((112963140637937550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.13392027613675481662 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.02333655455683763062 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((112963140637937550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.13392027613675481662 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_50_a :
    Real.log (1+((112963140637937550813 : ℝ) / 70368744177664000000)) ≤ (0.95754889893250277905 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-42594396460273550813 : ℝ) / 140737488355328000000)
    (0.95754889843250270861 : ℝ) (0.95754889893250277905 : ℝ)
    (by norm_num) (by norm_num) 31
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-42594396460273550813 : ℝ) / 140737488355328000000)) = 1+
    ((112963140637937550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_50_b1 :
    (0.97655868927963189006 : ℝ) ≤ Real.log (1+((116481577846820750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-46112833669156750813 : ℝ) / 140737488355328000000)
    (0.97655868927963189006 : ℝ) (0.97655868977963198948 : ℝ)
    (by norm_num) (by norm_num) 33
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-46112833669156750813 : ℝ) / 140737488355328000000)) = 1+
    ((116481577846820750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_50_b2 :
    Real.log (1+2*(((116481577846820750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.74361935175453464876 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-10928461580324750813 : ℝ) / 211106232532992000000)
    (0.74361935125453460830 : ℝ) (0.74361935175453464876 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-10928461580324750813 : ℝ) / 211106232532992000000)) = 1+2*
    (((116481577846820750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_50 (t : ℝ) (ht0 : ((112963140637937550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((116481577846820750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((112963140637937550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((112963140637937550813 : ℝ) / 70368744177664000000)) =
    ((112963140637937550813 : ℝ) / 70368744177664000000) - 3*(((112963140637937550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((112963140637937550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((112963140637937550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((116481577846820750813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((116481577846820750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((116481577846820750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((112963140637937550813 : ℝ) / 70368744177664000000)) ≤
    (0.95754889893250277905 : ℝ) := massart_grid_50_a
  have key2 : (0.97655868927963189006 : ℝ) ≤ Real.log ((1 : ℝ)+((116481577846820750813 : ℝ)/
    70368744177664000000)) := massart_grid_50_b1
  have key3 : Real.log (1+2*(((116481577846820750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.74361935175453464876 : ℝ) := massart_grid_50_b2
  have hrat_a : 3*(((112963140637937550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((112963140637937550813 : ℝ) / 70368744177664000000)))) =
      ((4253557047595486044818794792429652320323 : ℝ) / 6834095369230573008373453886062592000000) :=
        by
        norm_num
  have hphi_a_lo : (0.02535152650582467564 : ℝ) ≤ massartPhi (((112963140637937550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((116481577846820750813 : ℝ) / 70368744177664000000)) ≤
    (0.13887033835217008308 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((116481577846820750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((112963140637937550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.13887033835217008308 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.02535152650582467564 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((116481577846820750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.13887033835217008308 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((116481577846820750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.13887033835217008308 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.02535152650582467564 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((116481577846820750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.13887033835217008308 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_51_a :
    Real.log (1+((116481577846820750813 : ℝ) / 70368744177664000000)) ≤ (0.97655868977963198948 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-46112833669156750813 : ℝ) / 140737488355328000000)
    (0.97655868927963189006 : ℝ) (0.97655868977963198948 : ℝ)
    (by norm_num) (by norm_num) 33
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-46112833669156750813 : ℝ) / 140737488355328000000)) = 1+
    ((116481577846820750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_51_b1 :
    (0.99521383888921782527 : ℝ) ≤ Real.log (1+((120000015055703950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((91106217477288049187 : ℝ) / 281474976710656000000)
    (0.99521383888921782527 : ℝ) (0.99521383988921789052 : ℝ)
    (by norm_num) (by norm_num) 33
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((91106217477288049187 : ℝ) / 281474976710656000000)) = 1+
    ((120000015055703950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_51_b2 :
    Real.log (1+2*(((120000015055703950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.75934144911219855123 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-14446898789207950813 : ℝ) / 211106232532992000000)
    (0.75934144861219844514 : ℝ) (0.75934144911219855123 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-14446898789207950813 : ℝ) / 211106232532992000000)) = 1+2*
    (((120000015055703950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_51 (t : ℝ) (ht0 : ((116481577846820750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((120000015055703950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((116481577846820750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((116481577846820750813 : ℝ) / 70368744177664000000)) =
    ((116481577846820750813 : ℝ) / 70368744177664000000) - 3*(((116481577846820750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((116481577846820750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((116481577846820750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((120000015055703950813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((120000015055703950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((120000015055703950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((116481577846820750813 : ℝ) / 70368744177664000000)) ≤
    (0.97655868977963198948 : ℝ) := massart_grid_51_a
  have key2 : (0.99521383888921782527 : ℝ) ≤ Real.log ((1 : ℝ)+((120000015055703950813 : ℝ)/
    70368744177664000000)) := massart_grid_51_b1
  have key3 : Real.log (1+2*(((120000015055703950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.75934144911219855123 : ℝ) := massart_grid_51_b2
  have hrat_a : 3*(((116481577846820750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((116481577846820750813 : ℝ) / 70368744177664000000)))) =
      ((40703873933054888097449784628479120482907 : ℝ) / 62497210354503461295280384353763328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.02745303713171065084 : ℝ) ≤ massartPhi (((116481577846820750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((120000015055703950813 : ℝ) / 70368744177664000000)) ≤
    (0.14379833477908000158 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((120000015055703950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((116481577846820750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.14379833477908000158 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.02745303713171065084 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((120000015055703950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.14379833477908000158 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((120000015055703950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.14379833477908000158 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.02745303713171065084 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((120000015055703950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.14379833477908000158 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_52_a :
    Real.log (1+((120000015055703950813 : ℝ) / 70368744177664000000)) ≤ (0.99521383988921789052 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((91106217477288049187 : ℝ) / 281474976710656000000)
    (0.99521383888921782527 : ℝ) (0.99521383988921789052 : ℝ)
    (by norm_num) (by norm_num) 33
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((91106217477288049187 : ℝ) / 281474976710656000000)) = 1+
    ((120000015055703950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_52_b1 :
    (1.01352733796224371508 : ℝ) ≤ Real.log (1+((123518452264587150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((87587780268404849187 : ℝ) / 281474976710656000000)
    (1.01352733796224371508 : ℝ) (1.01352733896224388849 : ℝ)
    (by norm_num) (by norm_num) 31
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((87587780268404849187 : ℝ) / 281474976710656000000)) = 1+
    ((123518452264587150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_52_b2 :
    Real.log (1+2*(((123518452264587150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.77482018336761884635 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-5988445332697050271 : ℝ) / 70368744177664000000)
    (0.77482018286761865195 : ℝ) (0.77482018336761884635 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-5988445332697050271 : ℝ) / 70368744177664000000)) = 1+2*
    (((123518452264587150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_52 (t : ℝ) (ht0 : ((120000015055703950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((123518452264587150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((120000015055703950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((120000015055703950813 : ℝ) / 70368744177664000000)) =
    ((120000015055703950813 : ℝ) / 70368744177664000000) - 3*(((120000015055703950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((120000015055703950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((120000015055703950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((123518452264587150813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((123518452264587150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((123518452264587150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((120000015055703950813 : ℝ) / 70368744177664000000)) ≤
    (0.99521383988921789052 : ℝ) := massart_grid_52_a
  have key2 : (1.01352733796224371508 : ℝ) ≤ Real.log ((1 : ℝ)+((123518452264587150813 : ℝ)/
    70368744177664000000)) := massart_grid_52_b1
  have key3 : Real.log (1+2*(((123518452264587150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.77482018336761884635 : ℝ) := massart_grid_52_b2
  have hrat_a : 3*(((120000015055703950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((120000015055703950813 : ℝ) / 70368744177664000000)))) =
      ((43200010840107524608024363578531370082907 : ℝ) / 63487562385931765515199683732963328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.02964053052225383486 : ℝ) ≤ massartPhi (((120000015055703950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((123518452264587150813 : ℝ) / 70368744177664000000)) ≤
    (0.14870293708918455445 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((123518452264587150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((120000015055703950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.14870293708918455445 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.02964053052225383486 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((123518452264587150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.14870293708918455445 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((123518452264587150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.14870293708918455445 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.02964053052225383486 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((123518452264587150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.14870293708918455445 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_53_a :
    Real.log (1+((123518452264587150813 : ℝ) / 70368744177664000000)) ≤ (1.01352733896224388849 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((87587780268404849187 : ℝ) / 281474976710656000000)
    (1.01352733796224371508 : ℝ) (1.01352733896224388849 : ℝ)
    (by norm_num) (by norm_num) 31
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((87587780268404849187 : ℝ) / 281474976710656000000)) = 1+
    ((123518452264587150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_53_b1 :
    (1.03151147550944884615 : ℝ) ≤ Real.log (1+((127036889473470350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((84069343059521649187 : ℝ) / 281474976710656000000)
    (1.03151147550944884615 : ℝ) (1.03151147650944899970 : ℝ)
    (by norm_num) (by norm_num) 30
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((84069343059521649187 : ℝ) / 281474976710656000000)) = 1+
    ((127036889473470350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_53_b2 :
    Real.log (1+2*(((127036889473470350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.79006297388040569311 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-21483773206974350813 : ℝ) / 211106232532992000000)
    (0.79006297338040566311 : ℝ) (0.79006297388040569311 : ℝ)
    (by norm_num) (by norm_num) 16
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-21483773206974350813 : ℝ) / 211106232532992000000)) = 1+2*
    (((127036889473470350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_53 (t : ℝ) (ht0 : ((123518452264587150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((127036889473470350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((123518452264587150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((123518452264587150813 : ℝ) / 70368744177664000000)) =
    ((123518452264587150813 : ℝ) / 70368744177664000000) - 3*(((123518452264587150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((123518452264587150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((123518452264587150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((127036889473470350813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((127036889473470350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((127036889473470350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((123518452264587150813 : ℝ) / 70368744177664000000)) ≤
    (1.01352733896224388849 : ℝ) := massart_grid_53_a
  have key2 : (1.03151147550944884615 : ℝ) ≤ Real.log ((1 : ℝ)+((127036889473470350813 : ℝ)/
    70368744177664000000)) := massart_grid_53_b1
  have key3 : Real.log (1+2*(((127036889473470350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.79006297388040569311 : ℝ) := massart_grid_53_b2
  have hrat_a : 3*(((123518452264587150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((123518452264587150813 : ℝ) / 70368744177664000000)))) =
      ((15256808049839094645030963327341206560969 : ℝ) / 21492638139120023245039661037387776000000)
        :=
        by norm_num
  have hphi_a_lo : (0.03191339637668613871 : ℝ) ≤ massartPhi (((123518452264587150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((127036889473470350813 : ℝ) / 70368744177664000000)) ≤
    (0.15358298531115969352 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((127036889473470350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((123518452264587150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.15358298531115969352 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.03191339637668613871 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((127036889473470350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.15358298531115969352 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((127036889473470350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.15358298531115969352 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.03191339637668613871 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((127036889473470350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.15358298531115969352 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_54_a :
    Real.log (1+((127036889473470350813 : ℝ) / 70368744177664000000)) ≤ (1.03151147650944899970 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((84069343059521649187 : ℝ) / 281474976710656000000)
    (1.03151147550944884615 : ℝ) (1.03151147650944899970 : ℝ)
    (by norm_num) (by norm_num) 30
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((84069343059521649187 : ℝ) / 281474976710656000000)) = 1+
    ((127036889473470350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_54_b1 :
    (1.04917788942679616370 : ℝ) ≤ Real.log (1+((130555326682353550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((80550905850638449187 : ℝ) / 281474976710656000000)
    (1.04917788942679616370 : ℝ) (1.04917789042679630378 : ℝ)
    (by norm_num) (by norm_num) 29
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((80550905850638449187 : ℝ) / 281474976710656000000)) = 1+
    ((130555326682353550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_54_b2 :
    Real.log (1+2*(((130555326682353550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.80507690580947022763 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-25002210415857550813 : ℝ) / 211106232532992000000)
    (0.80507690530947017994 : ℝ) (0.80507690580947022763 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-25002210415857550813 : ℝ) / 211106232532992000000)) = 1+2*
    (((130555326682353550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_54 (t : ℝ) (ht0 : ((127036889473470350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((130555326682353550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((127036889473470350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((127036889473470350813 : ℝ) / 70368744177664000000)) =
    ((127036889473470350813 : ℝ) / 70368744177664000000) - 3*(((127036889473470350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((127036889473470350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((127036889473470350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((130555326682353550813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((130555326682353550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((130555326682353550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((127036889473470350813 : ℝ) / 70368744177664000000)) ≤
    (1.03151147650944899970 : ℝ) := massart_grid_54_a
  have key2 : (1.04917788942679616370 : ℝ) ≤ Real.log ((1 : ℝ)+((130555326682353550813 : ℝ)/
    70368744177664000000)) := massart_grid_54_b1
  have key3 : Real.log (1+2*(((130555326682353550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.80507690580947022763 : ℝ) := massart_grid_54_b2
  have hrat_a : 3*(((127036889473470350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((127036889473470350813 : ℝ) / 70368744177664000000)))) =
      ((48415113861284166078655363838955869282907 : ℝ) / 65468266448788373955038282491363328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.03427097552147571465 : ℝ) ≤ massartPhi (((127036889473470350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((130555326682353550813 : ℝ) / 70368744177664000000)) ≤
    (0.15843746928740917775 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((130555326682353550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((127036889473470350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.15843746928740917775 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.03427097552147571465 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((130555326682353550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.15843746928740917775 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((130555326682353550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.15843746928740917775 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.03427097552147571465 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((130555326682353550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.15843746928740917775 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_55_a :
    Real.log (1+((130555326682353550813 : ℝ) / 70368744177664000000)) ≤ (1.04917789042679630378 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((80550905850638449187 : ℝ) / 281474976710656000000)
    (1.04917788942679616370 : ℝ) (1.04917789042679630378 : ℝ)
    (by norm_num) (by norm_num) 29
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((80550905850638449187 : ℝ) / 281474976710656000000)) = 1+
    ((130555326682353550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_55_b1 :
    (1.06653761147101530784 : ℝ) ≤ Real.log (1+((134073763891236750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((77032468641755249187 : ℝ) / 281474976710656000000)
    (1.06653761147101530784 : ℝ) (1.06653761247101543958 : ℝ)
    (by norm_num) (by norm_num) 28
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((77032468641755249187 : ℝ) / 281474976710656000000)) = 1+
    ((134073763891236750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_55_b2 :
    Real.log (1+2*(((134073763891236750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.81986874988830047580 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-9506882541580250271 : ℝ) / 70368744177664000000)
    (0.81986874938830040555 : ℝ) (0.81986874988830047580 : ℝ)
    (by norm_num) (by norm_num) 18
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-9506882541580250271 : ℝ) / 70368744177664000000)) = 1+2*
    (((134073763891236750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_55 (t : ℝ) (ht0 : ((130555326682353550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((134073763891236750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((130555326682353550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((130555326682353550813 : ℝ) / 70368744177664000000)) =
    ((130555326682353550813 : ℝ) / 70368744177664000000) - 3*(((130555326682353550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((130555326682353550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((130555326682353550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((134073763891236750813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((134073763891236750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((134073763891236750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((130555326682353550813 : ℝ) / 70368744177664000000)) ≤
    (1.04917789042679630378 : ℝ) := massart_grid_55_a
  have key2 : (1.06653761147101530784 : ℝ) ≤ Real.log ((1 : ℝ)+((134073763891236750813 : ℝ)/
    70368744177664000000)) := massart_grid_55_b1
  have key3 : Real.log (1+2*(((134073763891236750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.81986874988830047580 : ℝ) := massart_grid_55_b2
  have hrat_a : 3*(((130555326682353550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((130555326682353550813 : ℝ) / 70368744177664000000)))) =
      ((51134079975408171038711785149328118882907 : ℝ) / 66458618480216678174957581870563328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.03671256714673728942 : ℝ) ≤ massartPhi (((130555326682353550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((134073763891236750813 : ℝ) / 70368744177664000000)) ≤
    (0.16326551336143540586 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((134073763891236750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((130555326682353550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.16326551336143540586 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.03671256714673728942 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((134073763891236750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.16326551336143540586 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((134073763891236750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.16326551336143540586 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.03671256714673728942 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((134073763891236750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.16326551336143540586 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_56_a :
    Real.log (1+((134073763891236750813 : ℝ) / 70368744177664000000)) ≤ (1.06653761247101543958 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((77032468641755249187 : ℝ) / 281474976710656000000)
    (1.06653761147101530784 : ℝ) (1.06653761247101543958 : ℝ)
    (by norm_num) (by norm_num) 28
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((77032468641755249187 : ℝ) / 281474976710656000000)) = 1+
    ((134073763891236750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_56_b1 :
    (1.08360110863521874190 : ℝ) ≤ Real.log (1+((137592201100119950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((73514031432872049187 : ℝ) / 281474976710656000000)
    (1.08360110863521874190 : ℝ) (1.08360110963521886971 : ℝ)
    (by norm_num) (by norm_num) 27
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((73514031432872049187 : ℝ) / 281474976710656000000)) = 1+
    ((137592201100119950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_56_b2 :
    Real.log (1+2*(((137592201100119950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.83444498075885979568 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-32039084833623950813 : ℝ) / 211106232532992000000)
    (0.83444498025885969657 : ℝ) (0.83444498075885979568 : ℝ)
    (by norm_num) (by norm_num) 19
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-32039084833623950813 : ℝ) / 211106232532992000000)) = 1+2*
    (((137592201100119950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_56 (t : ℝ) (ht0 : ((134073763891236750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((137592201100119950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((134073763891236750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((134073763891236750813 : ℝ) / 70368744177664000000)) =
    ((134073763891236750813 : ℝ) / 70368744177664000000) - 3*(((134073763891236750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((134073763891236750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((134073763891236750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((137592201100119950813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((137592201100119950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((137592201100119950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((134073763891236750813 : ℝ) / 70368744177664000000)) ≤
    (1.06653761247101543958 : ℝ) := massart_grid_56_a
  have key2 : (1.08360110863521874190 : ℝ) ≤ Real.log ((1 : ℝ)+((137592201100119950813 : ℝ)/
    70368744177664000000)) := massart_grid_56_b1
  have key3 : Real.log (1+2*(((137592201100119950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.83444498075885979568 : ℝ) := massart_grid_56_b2
  have hrat_a : 3*(((134073763891236750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((134073763891236750813 : ℝ) / 70368744177664000000)))) =
      ((17975774163963099605087384637713456160969 : ℝ) / 22482990170548327464958960416587776000000)
        :=
        by norm_num
  have hphi_a_lo : (0.03923743422565952819 : ℝ) ≤ massartPhi (((134073763891236750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((137592201100119950813 : ℝ) / 70368744177664000000)) ≤
    (0.16806636250307095162 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((137592201100119950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((134073763891236750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.16806636250307095162 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.03923743422565952819 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((137592201100119950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.16806636250307095162 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((137592201100119950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.16806636250307095162 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.03923743422565952819 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((137592201100119950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.16806636250307095162 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_57_a :
    Real.log (1+((137592201100119950813 : ℝ) / 70368744177664000000)) ≤ (1.08360110963521886971 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((73514031432872049187 : ℝ) / 281474976710656000000)
    (1.08360110863521874190 : ℝ) (1.08360110963521886971 : ℝ)
    (by norm_num) (by norm_num) 27
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((73514031432872049187 : ℝ) / 281474976710656000000)) = 1+
    ((137592201100119950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_57_b1 :
    (1.10037832105325154576 : ℝ) ≤ Real.log (1+((141110638309003150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((69995594223988849187 : ℝ) / 281474976710656000000)
    (1.10037832105325154576 : ℝ) (1.10037832205325167378 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((69995594223988849187 : ℝ) / 281474976710656000000)) = 1+
    ((141110638309003150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_57_b2 :
    Real.log (1+2*(((141110638309003150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.84881179398836794327 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-35557522042507150813 : ℝ) / 211106232532992000000)
    (0.84881179348836780643 : ℝ) (0.84881179398836794327 : ℝ)
    (by norm_num) (by norm_num) 20
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-35557522042507150813 : ℝ) / 211106232532992000000)) = 1+2*
    (((141110638309003150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_57 (t : ℝ) (ht0 : ((137592201100119950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((141110638309003150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((137592201100119950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((137592201100119950813 : ℝ) / 70368744177664000000)) =
    ((137592201100119950813 : ℝ) / 70368744177664000000) - 3*(((137592201100119950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((137592201100119950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((137592201100119950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((141110638309003150813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((141110638309003150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((141110638309003150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((137592201100119950813 : ℝ) / 70368744177664000000)) ≤
    (1.08360110963521886971 : ℝ) := massart_grid_57_a
  have key2 : (1.10037832105325154576 : ℝ) ≤ Real.log ((1 : ℝ)+((141110638309003150813 : ℝ)/
    70368744177664000000)) := massart_grid_57_b1
  have key3 : Real.log (1+2*(((141110638309003150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.84881179398836794327 : ℝ) := massart_grid_57_b2
  have hrat_a : 3*(((137592201100119950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((137592201100119950813 : ℝ) / 70368744177664000000)))) =
      ((56794841410727549408306470130392618082907 : ℝ) / 68439322543073286614796180628963328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.04184480861500102722 : ℝ) ≤ massartPhi (((137592201100119950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((141110638309003150813 : ℝ) / 70368744177664000000)) ≤
    (0.17283936992930036915 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((141110638309003150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((137592201100119950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.17283936992930036915 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.04184480861500102722 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((141110638309003150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.17283936992930036915 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((141110638309003150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.17283936992930036915 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.04184480861500102722 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((141110638309003150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.17283936992930036915 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_58_a :
    Real.log (1+((141110638309003150813 : ℝ) / 70368744177664000000)) ≤ (1.10037832205325167378 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((69995594223988849187 : ℝ) / 281474976710656000000)
    (1.10037832105325154576 : ℝ) (1.10037832205325167378 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((69995594223988849187 : ℝ) / 281474976710656000000)) = 1+
    ((141110638309003150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_58_b1 :
    (1.11687869677648769918 : ℝ) ≤ Real.log (1+((144629075517886350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((66477157015105649187 : ℝ) / 281474976710656000000)
    (1.11687869677648769918 : ℝ) (1.11687869777648783165 : ℝ)
    (by norm_num) (by norm_num) 25
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((66477157015105649187 : ℝ) / 281474976710656000000)) = 1+
    ((144629075517886350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_58_b2 :
    Real.log (1+2*(((144629075517886350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.86297512188090581912 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-13025319750463450271 : ℝ) / 70368744177664000000)
    (0.86297512138090563165 : ℝ) (0.86297512188090581912 : ℝ)
    (by norm_num) (by norm_num) 21
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-13025319750463450271 : ℝ) / 70368744177664000000)) = 1+2*
    (((144629075517886350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_58 (t : ℝ) (ht0 : ((141110638309003150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((144629075517886350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((141110638309003150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((141110638309003150813 : ℝ) / 70368744177664000000)) =
    ((141110638309003150813 : ℝ) / 70368744177664000000) - 3*(((141110638309003150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((141110638309003150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((141110638309003150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((144629075517886350813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((144629075517886350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((144629075517886350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((141110638309003150813 : ℝ) / 70368744177664000000)) ≤
    (1.10037832205325167378 : ℝ) := massart_grid_58_a
  have key2 : (1.11687869677648769918 : ℝ) ≤ Real.log ((1 : ℝ)+((144629075517886350813 : ℝ)/
    70368744177664000000)) := massart_grid_58_b1
  have key3 : Real.log (1+2*(((144629075517886350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.86297512188090581912 : ℝ) := massart_grid_58_b2
  have hrat_a : 3*(((141110638309003150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((141110638309003150813 : ℝ) / 70368744177664000000)))) =
      ((59736636731922922817844733801084867682907 : ℝ) / 69429674574501590834715480008163328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.04453389564921245597 : ℝ) ≤ massartPhi (((141110638309003150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((144629075517886350813 : ℝ) / 70368744177664000000)) ≤
    (0.17758398604487102950 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((144629075517886350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((141110638309003150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.17758398604487102950 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.04453389564921245597 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((144629075517886350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.17758398604487102950 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((144629075517886350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.17758398604487102950 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.04453389564921245597 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((144629075517886350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.17758398604487102950 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_59_a :
    Real.log (1+((144629075517886350813 : ℝ) / 70368744177664000000)) ≤ (1.11687869777648783165 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((66477157015105649187 : ℝ) / 281474976710656000000)
    (1.11687869677648769918 : ℝ) (1.11687869777648783165 : ℝ)
    (by norm_num) (by norm_num) 25
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((66477157015105649187 : ℝ) / 281474976710656000000)) = 1+
    ((144629075517886350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_59_b1 :
    (1.13311122372772401741 : ℝ) ≤ Real.log (1+((148147512726769550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((62958719806222449187 : ℝ) / 281474976710656000000)
    (1.13311122372772401741 : ℝ) (1.13311122472772415913 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((62958719806222449187 : ℝ) / 281474976710656000000)) = 1+
    ((148147512726769550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_59_b2 :
    Real.log (1+2*(((148147512726769550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.87694064818483940452 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-42594396460273550813 : ℝ) / 211106232532992000000)
    (0.87694064768483935259 : ℝ) (0.87694064818483940452 : ℝ)
    (by norm_num) (by norm_num) 23
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-42594396460273550813 : ℝ) / 211106232532992000000)) = 1+2*
    (((148147512726769550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_59 (t : ℝ) (ht0 : ((144629075517886350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((148147512726769550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((144629075517886350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((144629075517886350813 : ℝ) / 70368744177664000000)) =
    ((144629075517886350813 : ℝ) / 70368744177664000000) - 3*(((144629075517886350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((144629075517886350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((144629075517886350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((148147512726769550813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((148147512726769550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((148147512726769550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((144629075517886350813 : ℝ) / 70368744177664000000)) ≤
    (1.11687869777648783165 : ℝ) := massart_grid_59_a
  have key2 : (1.13311122372772401741 : ℝ) ≤ Real.log ((1 : ℝ)+((148147512726769550813 : ℝ)/
    70368744177664000000)) := massart_grid_59_b1
  have key3 : Real.log (1+2*(((148147512726769550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.87694064818483940452 : ℝ) := massart_grid_59_b2
  have hrat_a : 3*(((144629075517886350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((144629075517886350813 : ℝ) / 70368744177664000000)))) =
      ((6972523161719491004875216102801901920323 : ℝ) / 7824447400658877228292753265262592000000) :=
        by
        norm_num
  have hphi_a_lo : (0.04730387827604869493 : ℝ) ≤ massartPhi (((144629075517886350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((148147512726769550813 : ℝ) / 70368744177664000000)) ≤
    (0.18229974854953508937 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((148147512726769550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((144629075517886350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.18229974854953508937 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.04730387827604869493 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((148147512726769550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.18229974854953508937 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((148147512726769550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.18229974854953508937 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.04730387827604869493 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((148147512726769550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.18229974854953508937 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_60_a :
    Real.log (1+((148147512726769550813 : ℝ) / 70368744177664000000)) ≤ (1.13311122472772415913 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((62958719806222449187 : ℝ) / 281474976710656000000)
    (1.13311122372772401741 : ℝ) (1.13311122472772415913 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((62958719806222449187 : ℝ) / 281474976710656000000)) = 1+
    ((148147512726769550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_60_b1 :
    (1.14908445910275362731 : ℝ) ≤ Real.log (1+((151665949935652750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((59440282597339249187 : ℝ) / 281474976710656000000)
    (1.14908445910275362731 : ℝ) (1.14908446010275378415 : ℝ)
    (by norm_num) (by norm_num) 23
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((59440282597339249187 : ℝ) / 281474976710656000000)) = 1+
    ((151665949935652750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_60_b2 :
    Real.log (1+2*(((151665949935652750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.89071382178732123055 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-46112833669156750813 : ℝ) / 211106232532992000000)
    (0.89071382128732115272 : ℝ) (0.89071382178732123055 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-46112833669156750813 : ℝ) / 211106232532992000000)) = 1+2*
    (((151665949935652750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_60 (t : ℝ) (ht0 : ((148147512726769550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((151665949935652750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((148147512726769550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((148147512726769550813 : ℝ) / 70368744177664000000)) =
    ((148147512726769550813 : ℝ) / 70368744177664000000) - 3*(((148147512726769550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((148147512726769550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((148147512726769550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((151665949935652750813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((151665949935652750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((151665949935652750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((148147512726769550813 : ℝ) / 70368744177664000000)) ≤
    (1.13311122472772415913 : ℝ) := massart_grid_60_a
  have key2 : (1.14908445910275362731 : ℝ) ≤ Real.log ((1 : ℝ)+((151665949935652750813 : ℝ)/
    70368744177664000000)) := massart_grid_60_b1
  have key3 : Real.log (1+2*(((151665949935652750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.89071382178732123055 : ℝ) := massart_grid_60_b2
  have hrat_a : 3*(((148147512726769550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((148147512726769550813 : ℝ) / 70368744177664000000)))) =
      ((65843056581385038086403103502789366882907 : ℝ) / 71410378637358199274554078766563328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.05015392077715207385 : ℝ) ≤ massartPhi (((148147512726769550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((151665949935652750813 : ℝ) / 70368744177664000000)) ≤
    (0.18698627357822821852 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((151665949935652750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((148147512726769550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.18698627357822821852 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.05015392077715207385 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((151665949935652750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.18698627357822821852 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((151665949935652750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.18698627357822821852 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.05015392077715207385 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((151665949935652750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.18698627357822821852 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_61_a :
    Real.log (1+((151665949935652750813 : ℝ) / 70368744177664000000)) ≤ (1.14908446010275378415 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((59440282597339249187 : ℝ) / 281474976710656000000)
    (1.14908445910275362731 : ℝ) (1.14908446010275378415 : ℝ)
    (by norm_num) (by norm_num) 23
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((59440282597339249187 : ℝ) / 281474976710656000000)) = 1+
    ((151665949935652750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_61_b1 :
    (1.16480655646041748145 : ℝ) ≤ Real.log (1+((155184387144535950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((55921845388456049187 : ℝ) / 281474976710656000000)
    (1.16480655646041748145 : ℝ) (1.16480655746041766113 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((55921845388456049187 : ℝ) / 281474976710656000000)) = 1+
    ((155184387144535950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_61_b2 :
    Real.log (1+2*(((155184387144535950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.90429986947844552814 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-16543756959346650271 : ℝ) / 70368744177664000000)
    (0.90429986897844541063 : ℝ) (0.90429986947844552814 : ℝ)
    (by norm_num) (by norm_num) 25
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-16543756959346650271 : ℝ) / 70368744177664000000)) = 1+2*
    (((155184387144535950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_61 (t : ℝ) (ht0 : ((151665949935652750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((155184387144535950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((151665949935652750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((151665949935652750813 : ℝ) / 70368744177664000000)) =
    ((151665949935652750813 : ℝ) / 70368744177664000000) - 3*(((151665949935652750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((151665949935652750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((151665949935652750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((155184387144535950813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((155184387144535950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((155184387144535950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((151665949935652750813 : ℝ) / 70368744177664000000)) ≤
    (1.14908446010275378415 : ℝ) := massart_grid_61_a
  have key2 : (1.16480655646041748145 : ℝ) ≤ Real.log ((1 : ℝ)+((155184387144535950813 : ℝ)/
    70368744177664000000)) := massart_grid_61_b1
  have key3 : Real.log (1+2*(((155184387144535950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.90429986947844552814 : ℝ) := massart_grid_61_b2
  have hrat_a : 3*(((151665949935652750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((151665949935652750813 : ℝ) / 70368744177664000000)))) =
      ((69007681109651779945423209533801616482907 : ℝ) / 72400730668786503494473378145763328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.05308317211306095459 : ℝ) ≤ massartPhi (((151665949935652750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((155184387144535950813 : ℝ) / 70368744177664000000)) ≤
    (0.19164324775725081076 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((155184387144535950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((151665949935652750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.19164324775725081076 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.05308317211306095459 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((155184387144535950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.19164324775725081076 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((155184387144535950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.19164324775725081076 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.05308317211306095459 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((155184387144535950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.19164324775725081076 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_62_a :
    Real.log (1+((155184387144535950813 : ℝ) / 70368744177664000000)) ≤ (1.16480655746041766113 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((55921845388456049187 : ℝ) / 281474976710656000000)
    (1.16480655646041748145 : ℝ) (1.16480655746041766113 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((55921845388456049187 : ℝ) / 281474976710656000000)) = 1+
    ((155184387144535950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_62_b1 :
    (1.18028529071583780821 : ℝ) ≤ Real.log (1+((158702824353419150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((52403408179572849187 : ℝ) / 281474976710656000000)
    (1.18028529071583780821 : ℝ) (1.18028529171583784791 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((52403408179572849187 : ℝ) / 281474976710656000000)) = 1+
    ((158702824353419150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_62_b2 :
    Real.log (1+2*(((158702824353419150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.91770380785988771509 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-53149708086923150813 : ℝ) / 211106232532992000000)
    (0.91770380735988753561 : ℝ) (0.91770380785988771509 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-53149708086923150813 : ℝ) / 211106232532992000000)) = 1+2*
    (((158702824353419150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_62 (t : ℝ) (ht0 : ((155184387144535950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((158702824353419150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((155184387144535950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((155184387144535950813 : ℝ) / 70368744177664000000)) =
    ((155184387144535950813 : ℝ) / 70368744177664000000) - 3*(((155184387144535950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((155184387144535950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((155184387144535950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((158702824353419150813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((158702824353419150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((158702824353419150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((155184387144535950813 : ℝ) / 70368744177664000000)) ≤
    (1.16480655746041766113 : ℝ) := massart_grid_62_a
  have key2 : (1.18028529071583780821 : ℝ) ≤ Real.log ((1 : ℝ)+((158702824353419150813 : ℝ)/
    70368744177664000000)) := massart_grid_62_b1
  have key3 : Real.log (1+2*(((158702824353419150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.91770380785988771509 : ℝ) := massart_grid_62_b2
  have hrat_a : 3*(((155184387144535950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((155184387144535950813 : ℝ) / 70368744177664000000)))) =
      ((24082194013425214873645754339417955360969 : ℝ) / 24463694233404935904797559174987776000000)
        :=
        by norm_num
  have hphi_a_lo : (0.05609076892841184151 : ℝ) ≤ massartPhi (((155184387144535950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((158702824353419150813 : ℝ) / 70368744177664000000)) ≤
    (0.19627042107399376443 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((158702824353419150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((155184387144535950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.19627042107399376443 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.05609076892841184151 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((158702824353419150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.19627042107399376443 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((158702824353419150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.19627042107399376443 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.05609076892841184151 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((158702824353419150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.19627042107399376443 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_63_a :
    Real.log (1+((158702824353419150813 : ℝ) / 70368744177664000000)) ≤ (1.18028529171583784791 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((52403408179572849187 : ℝ) / 281474976710656000000)
    (1.18028529071583780821 : ℝ) (1.18028529171583784791 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((52403408179572849187 : ℝ) / 281474976710656000000)) = 1+
    ((158702824353419150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_63_b1 :
    (1.19552808122862472966 : ℝ) ≤ Real.log (1+((162221261562302350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((48884970970689649187 : ℝ) / 281474976710656000000)
    (1.19552808122862472966 : ℝ) (1.19552808222862477517 : ℝ)
    (by norm_num) (by norm_num) 21
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((48884970970689649187 : ℝ) / 281474976710656000000)) = 1+
    ((162221261562302350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_63_b2 :
    Real.log (1+2*(((162221261562302350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.93093045446592681321 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-56668145295806350813 : ℝ) / 211106232532992000000)
    (0.93093045396592673854 : ℝ) (0.93093045446592681321 : ℝ)
    (by norm_num) (by norm_num) 28
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-56668145295806350813 : ℝ) / 211106232532992000000)) = 1+2*
    (((162221261562302350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_63 (t : ℝ) (ht0 : ((158702824353419150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((162221261562302350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((158702824353419150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((158702824353419150813 : ℝ) / 70368744177664000000)) =
    ((158702824353419150813 : ℝ) / 70368744177664000000) - 3*(((158702824353419150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((158702824353419150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((158702824353419150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((162221261562302350813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((162221261562302350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((162221261562302350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((158702824353419150813 : ℝ) / 70368744177664000000)) ≤
    (1.18028529171583784791 : ℝ) := massart_grid_63_a
  have key2 : (1.19552808122862472966 : ℝ) ≤ Real.log ((1 : ℝ)+((162221261562302350813 : ℝ)/
    70368744177664000000)) := massart_grid_63_b1
  have key3 : Real.log (1+2*(((162221261562302350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.93093045446592681321 : ℝ) := massart_grid_63_b2
  have hrat_a : 3*(((158702824353419150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((158702824353419150813 : ℝ) / 70368744177664000000)))) =
      ((75559759373256632112945263956146115682907 : ℝ) / 74381434731643111934311976904163328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.05917583824973918653 : ℝ) ≤ massartPhi (((158702824353419150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((162221261562302350813 : ℝ) / 70368744177664000000)) ≤
    (0.20086760047026549016 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((162221261562302350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((158702824353419150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.20086760047026549016 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.05917583824973918653 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((162221261562302350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.20086760047026549016 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((162221261562302350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.20086760047026549016 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.05917583824973918653 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((162221261562302350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.20086760047026549016 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_64_a :
    Real.log (1+((162221261562302350813 : ℝ) / 70368744177664000000)) ≤ (1.19552808222862477517 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((48884970970689649187 : ℝ) / 281474976710656000000)
    (1.19552808122862472966 : ℝ) (1.19552808222862477517 : ℝ)
    (by norm_num) (by norm_num) 21
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((48884970970689649187 : ℝ) / 281474976710656000000)) = 1+
    ((162221261562302350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_64_b1 :
    (1.21054201315768924967 : ℝ) ≤ Real.log (1+((165739698771185550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((45366533761806449187 : ℝ) / 281474976710656000000)
    (1.21054201315768924967 : ℝ) (1.21054201415768930345 : ℝ)
    (by norm_num) (by norm_num) 20
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((45366533761806449187 : ℝ) / 281474976710656000000)) = 1+
    ((165739698771185550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_64_b2 :
    Real.log (1+2*(((165739698771185550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.94398443815854643384 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-20062194168229850271 : ℝ) / 70368744177664000000)
    (0.94398443765854630888 : ℝ) (0.94398443815854643384 : ℝ)
    (by norm_num) (by norm_num) 29
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-20062194168229850271 : ℝ) / 70368744177664000000)) = 1+2*
    (((165739698771185550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_64 (t : ℝ) (ht0 : ((162221261562302350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((165739698771185550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((162221261562302350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((162221261562302350813 : ℝ) / 70368744177664000000)) =
    ((162221261562302350813 : ℝ) / 70368744177664000000) - 3*(((162221261562302350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((162221261562302350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((162221261562302350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((165739698771185550813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((165739698771185550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((165739698771185550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((162221261562302350813 : ℝ) / 70368744177664000000)) ≤
    (1.19552808222862477517 : ℝ) := massart_grid_64_a
  have key2 : (1.21054201315768924967 : ℝ) ≤ Real.log ((1 : ℝ)+((165739698771185550813 : ℝ)/
    70368744177664000000)) := massart_grid_64_b1
  have key3 : Real.log (1+2*(((165739698771185550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.94398443815854643384 : ℝ) := massart_grid_64_b2
  have hrat_a : 3*(((162221261562302350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((162221261562302350813 : ℝ) / 70368744177664000000)))) =
      ((78947213108594742421447212347478365282907 : ℝ) / 75371786763071416154231276283363328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.06233749990521344096 : ℝ) ≤ massartPhi (((162221261562302350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((165739698771185550813 : ℝ) / 70368744177664000000)) ≤
    (0.20543464408013040109 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((165739698771185550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((162221261562302350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.20543464408013040109 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.06233749990521344096 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((165739698771185550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.20543464408013040109 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((165739698771185550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.20543464408013040109 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.06233749990521344096 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((165739698771185550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.20543464408013040109 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_65_a :
    Real.log (1+((165739698771185550813 : ℝ) / 70368744177664000000)) ≤ (1.21054201415768930345 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((45366533761806449187 : ℝ) / 281474976710656000000)
    (1.21054201315768924967 : ℝ) (1.21054201415768930345 : ℝ)
    (by norm_num) (by norm_num) 20
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((45366533761806449187 : ℝ) / 281474976710656000000)) = 1+
    ((165739698771185550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_65_b1 :
    (1.22533385723651948356 : ℝ) ≤ Real.log (1+((169258135980068750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((41848096552923249187 : ℝ) / 281474976710656000000)
    (1.22533385723651948356 : ℝ) (1.22533385823651954898 : ℝ)
    (by norm_num) (by norm_num) 19
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((41848096552923249187 : ℝ) / 281474976710656000000)) = 1+
    ((169258135980068750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_65_b2 :
    Real.log (1+2*(((169258135980068750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.95687020885274227652 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-63705019713572750813 : ℝ) / 211106232532992000000)
    (0.95687020835274221245 : ℝ) (0.95687020885274227652 : ℝ)
    (by norm_num) (by norm_num) 31
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-63705019713572750813 : ℝ) / 211106232532992000000)) = 1+2*
    (((169258135980068750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_65 (t : ℝ) (ht0 : ((165739698771185550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((169258135980068750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((165739698771185550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((165739698771185550813 : ℝ) / 70368744177664000000)) =
    ((165739698771185550813 : ℝ) / 70368744177664000000) - 3*(((165739698771185550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((165739698771185550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((165739698771185550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((169258135980068750813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((169258135980068750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((169258135980068750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((165739698771185550813 : ℝ) / 70368744177664000000)) ≤
    (1.21054201415768930345 : ℝ) := massart_grid_65_a
  have key2 : (1.22533385723651948356 : ℝ) ≤ Real.log ((1 : ℝ)+((169258135980068750813 : ℝ)/
    70368744177664000000)) := massart_grid_65_b1
  have key3 : Real.log (1+2*(((169258135980068750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.95687020885274227652 : ℝ) := massart_grid_65_b2
  have hrat_a : 3*(((165739698771185550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((165739698771185550813 : ℝ) / 70368744177664000000)))) =
      ((27469647748763325182147702730750204960969 : ℝ) / 25454046264833240124716858554187776000000)
        :=
        by norm_num
  have hphi_a_lo : (0.06557486869287610708 : ℝ) ≤ massartPhi (((165739698771185550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((169258135980068750813 : ℝ) / 70368744177664000000)) ≤
    (0.20997145604259393122 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((169258135980068750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((165739698771185550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.20997145604259393122 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.06557486869287610708 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((169258135980068750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.20997145604259393122 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((169258135980068750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.20997145604259393122 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.06557486869287610708 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((169258135980068750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.20997145604259393122 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_66_a :
    Real.log (1+((169258135980068750813 : ℝ) / 70368744177664000000)) ≤ (1.22533385823651954898 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((41848096552923249187 : ℝ) / 281474976710656000000)
    (1.22533385723651948356 : ℝ) (1.22533385823651954898 : ℝ)
    (by norm_num) (by norm_num) 19
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((41848096552923249187 : ℝ) / 281474976710656000000)) = 1+
    ((169258135980068750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_66_b1 :
    (1.23991008810707877811 : ℝ) ≤ Real.log (1+((172776573188951950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((38329659344040049187 : ℝ) / 281474976710656000000)
    (1.23991008810707877811 : ℝ) (1.23991008910707885986 : ℝ)
    (by norm_num) (by norm_num) 18
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((38329659344040049187 : ℝ) / 281474976710656000000)) = 1+
    ((172776573188951950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_66_b2 :
    Real.log (1+2*(((172776573188951950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.96959204662316836359 : ℝ)
      := by
  have key := massart_log_near_helper (2 : ℝ) ((-67223456922455950813 : ℝ) / 211106232532992000000)
    (0.96959204612316824686 : ℝ) (0.96959204662316836359 : ℝ)
    (by norm_num) (by norm_num) 32
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have hveq : (2 : ℝ) * (1 - ((-67223456922455950813 : ℝ) / 211106232532992000000)) = 1+2*
    (((172776573188951950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_66 (t : ℝ) (ht0 : ((169258135980068750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((172776573188951950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((169258135980068750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((169258135980068750813 : ℝ) / 70368744177664000000)) =
    ((169258135980068750813 : ℝ) / 70368744177664000000) - 3*(((169258135980068750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((169258135980068750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((169258135980068750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((172776573188951950813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((172776573188951950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((172776573188951950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((169258135980068750813 : ℝ) / 70368744177664000000)) ≤
    (1.22533385823651954898 : ℝ) := massart_grid_66_a
  have key2 : (1.23991008810707877811 : ℝ) ≤ Real.log ((1 : ℝ)+((172776573188951950813 : ℝ)/
    70368744177664000000)) := massart_grid_66_b1
  have key3 : Real.log (1+2*(((172776573188951950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.96959204662316836359 : ℝ) := massart_grid_66_b2
  have hrat_a : 3*(((169258135980068750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((169258135980068750813 : ℝ) / 70368744177664000000)))) =
      ((85944949786342331487932951490462864482907 : ℝ) / 77352490825928024594069875041763328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.06888705632140182465 : ℝ) ≤ massartPhi (((169258135980068750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((172776573188951950813 : ℝ) / 70368744177664000000)) ≤
    (0.21447798182767376728 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((172776573188951950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((169258135980068750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.21447798182767376728 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.06888705632140182465 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((172776573188951950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.21447798182767376728 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((172776573188951950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.21447798182767376728 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.06888705632140182465 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((172776573188951950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.21447798182767376728 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_67_a :
    Real.log (1+((172776573188951950813 : ℝ) / 70368744177664000000)) ≤ (1.23991008910707885986 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((38329659344040049187 : ℝ) / 281474976710656000000)
    (1.23991008810707877811 : ℝ) (1.23991008910707885986 : ℝ)
    (by norm_num) (by norm_num) 18
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((38329659344040049187 : ℝ) / 281474976710656000000)) = 1+
    ((172776573188951950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_67_b1 :
    (1.25427690133658690034 : ℝ) ≤ Real.log (1+((176295010397835150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((34811222135156849187 : ℝ) / 281474976710656000000)
    (1.25427690133658690034 : ℝ) (1.25427690233658700492 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((34811222135156849187 : ℝ) / 281474976710656000000)) = 1+
    ((176295010397835150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_67_b2 :
    Real.log (1+2*(((176295010397835150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.98215407047880841752 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((46788112800550949729 : ℝ) / 140737488355328000000)
    (0.98215406947880825337 : ℝ) (0.98215407047880841752 : ℝ)
    (by norm_num) (by norm_num) 33
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((46788112800550949729 : ℝ) / 140737488355328000000)) = 1+2*
    (((176295010397835150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_67 (t : ℝ) (ht0 : ((172776573188951950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((176295010397835150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((172776573188951950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((172776573188951950813 : ℝ) / 70368744177664000000)) =
    ((172776573188951950813 : ℝ) / 70368744177664000000) - 3*(((172776573188951950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((172776573188951950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((172776573188951950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((176295010397835150813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((176295010397835150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((176295010397835150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((172776573188951950813 : ℝ) / 70368744177664000000)) ≤
    (1.23991008910707885986 : ℝ) := massart_grid_67_a
  have key2 : (1.25427690133658690034 : ℝ) ≤ Real.log ((1 : ℝ)+((176295010397835150813 : ℝ)/
    70368744177664000000)) := massart_grid_67_b1
  have key3 : Real.log (1+2*(((176295010397835150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.98215407047880841752 : ℝ) := massart_grid_67_b2
  have hrat_a : 3*(((172776573188951950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((172776573188951950813 : ℝ) / 70368744177664000000)))) =
      ((89555232728751810245916742242115114082907 : ℝ) / 78342842857356328813989174420963328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.07227317314513109891 : ℝ) ≤ massartPhi (((172776573188951950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((176295010397835150813 : ℝ) / 70368744177664000000)) ≤
    (0.21895420438162572594 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((176295010397835150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((172776573188951950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.21895420438162572594 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.07227317314513109891 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((176295010397835150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.21895420438162572594 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((176295010397835150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.21895420438162572594 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.07227317314513109891 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((176295010397835150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.21895420438162572594 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_68_a :
    Real.log (1+((176295010397835150813 : ℝ) / 70368744177664000000)) ≤ (1.25427690233658700492 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((34811222135156849187 : ℝ) / 281474976710656000000)
    (1.25427690133658690034 : ℝ) (1.25427690233658700492 : ℝ)
    (by norm_num) (by norm_num) 17
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((34811222135156849187 : ℝ) / 281474976710656000000)) = 1+
    ((176295010397835150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_68_b1 :
    (1.26844022922912473085 : ℝ) ≤ Real.log (1+((179813447606718350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((31292784926273649187 : ℝ) / 281474976710656000000)
    (1.26844022922912473085 : ℝ) (1.26844023022912486710 : ℝ)
    (by norm_num) (by norm_num) 16
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((31292784926273649187 : ℝ) / 281474976710656000000)) = 1+
    ((179813447606718350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_68_b2 :
    Real.log (1+2*(((179813447606718350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (0.99456024540792930809 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((136845901192769649187 : ℝ) / 422212465065984000000)
    (0.99456024440792923969 : ℝ) (0.99456024540792930809 : ℝ)
    (by norm_num) (by norm_num) 33
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((136845901192769649187 : ℝ) / 422212465065984000000)) = 1+2*
    (((179813447606718350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_68 (t : ℝ) (ht0 : ((176295010397835150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((179813447606718350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((176295010397835150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((176295010397835150813 : ℝ) / 70368744177664000000)) =
    ((176295010397835150813 : ℝ) / 70368744177664000000) - 3*(((176295010397835150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((176295010397835150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((176295010397835150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((179813447606718350813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((179813447606718350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((179813447606718350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((176295010397835150813 : ℝ) / 70368744177664000000)) ≤
    (1.25427690233658700492 : ℝ) := massart_grid_68_a
  have key2 : (1.26844022922912473085 : ℝ) ≤ Real.log ((1 : ℝ)+((179813447606718350813 : ℝ)/
    70368744177664000000)) := massart_grid_68_b1
  have key3 : Real.log (1+2*(((179813447606718350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (0.99456024540792930809 : ℝ) := massart_grid_68_b2
  have hrat_a : 3*(((176295010397835150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((176295010397835150813 : ℝ) / 70368744177664000000)))) =
      ((3453325632352533771125721498044717173441 : ℝ) / 2938266477362393816070684214820864000000) :=
        by
        norm_num
  have hphi_a_lo : (0.07573232971304276740 : ℝ) ≤ massartPhi (((176295010397835150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((179813447606718350813 : ℝ) / 70368744177664000000)) ≤
    (0.22340013888276923129 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((179813447606718350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((176295010397835150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.22340013888276923129 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.07573232971304276740 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((179813447606718350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.22340013888276923129 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((179813447606718350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.22340013888276923129 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.07573232971304276740 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((179813447606718350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.22340013888276923129 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_69_a :
    Real.log (1+((179813447606718350813 : ℝ) / 70368744177664000000)) ≤ (1.26844023022912486710 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((31292784926273649187 : ℝ) / 281474976710656000000)
    (1.26844022922912473085 : ℝ) (1.26844023022912486710 : ℝ)
    (by norm_num) (by norm_num) 16
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((31292784926273649187 : ℝ) / 281474976710656000000)) = 1+
    ((179813447606718350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_69_b1 :
    (1.28240575553305836633 : ℝ) ≤ Real.log (1+((183331884815601550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((27774347717390449187 : ℝ) / 281474976710656000000)
    (1.28240575553305836633 : ℝ) (1.28240575653305854557 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((27774347717390449187 : ℝ) / 281474976710656000000)) = 1+
    ((183331884815601550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_69_b2 :
    Real.log (1+2*(((183331884815601550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.00681439133306689801 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((133327463983886449187 : ℝ) / 422212465065984000000)
    (1.00681439033306680976 : ℝ) (1.00681439133306689801 : ℝ)
    (by norm_num) (by norm_num) 32
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((133327463983886449187 : ℝ) / 422212465065984000000)) = 1+2*
    (((183331884815601550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_69 (t : ℝ) (ht0 : ((179813447606718350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((183331884815601550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((179813447606718350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((179813447606718350813 : ℝ) / 70368744177664000000)) =
    ((179813447606718350813 : ℝ) / 70368744177664000000) - 3*(((179813447606718350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((179813447606718350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((179813447606718350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((183331884815601550813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((183331884815601550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((183331884815601550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((179813447606718350813 : ℝ) / 70368744177664000000)) ≤
    (1.26844023022912486710 : ℝ) := massart_grid_69_a
  have key2 : (1.28240575553305836633 : ℝ) ≤ Real.log ((1 : ℝ)+((183331884815601550813 : ℝ)/
    70368744177664000000)) := massart_grid_69_b1
  have key3 : Real.log (1+2*(((183331884815601550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.00681439133306689801 : ℝ) := massart_grid_69_b2
  have hrat_a : 3*(((179813447606718350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((179813447606718350813 : ℝ) / 70368744177664000000)))) =
      ((96998627820642136211366166105739613282907 : ℝ) / 80323546920212937253827773179363328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.07926363814946023818 : ℝ) ≤ massartPhi (((179813447606718350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((183331884815601550813 : ℝ) / 70368744177664000000)) ≤
    (0.22781583146654198069 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((183331884815601550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((179813447606718350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.22781583146654198069 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.07926363814946023818 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((183331884815601550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.22781583146654198069 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((183331884815601550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.22781583146654198069 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.07926363814946023818 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((183331884815601550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.22781583146654198069 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_70_a :
    Real.log (1+((183331884815601550813 : ℝ) / 70368744177664000000)) ≤ (1.28240575653305854557 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((27774347717390449187 : ℝ) / 281474976710656000000)
    (1.28240575553305836633 : ℝ) (1.28240575653305854557 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((27774347717390449187 : ℝ) / 281474976710656000000)) = 1+
    ((183331884815601550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_70_b1 :
    (1.29617892913554025570 : ℝ) ≤ Real.log (1+((186850322024484750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((24255910508507249187 : ℝ) / 281474976710656000000)
    (1.29617892913554025570 : ℝ) (1.29617893013554027595 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((24255910508507249187 : ℝ) / 281474976710656000000)) = 1+
    ((186850322024484750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_70_b2 :
    Real.log (1+2*(((186850322024484750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.01892018921058088731 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((43269675591667749729 : ℝ) / 140737488355328000000)
    (1.01892018821058076999 : ℝ) (1.01892018921058088731 : ℝ)
    (by norm_num) (by norm_num) 31
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((43269675591667749729 : ℝ) / 140737488355328000000)) = 1+2*
    (((186850322024484750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_70 (t : ℝ) (ht0 : ((183331884815601550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((186850322024484750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((183331884815601550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((183331884815601550813 : ℝ) / 70368744177664000000)) =
    ((183331884815601550813 : ℝ) / 70368744177664000000) - 3*(((183331884815601550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((183331884815601550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((183331884815601550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((186850322024484750813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((186850322024484750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((186850322024484750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((183331884815601550813 : ℝ) / 70368744177664000000)) ≤
    (1.28240575653305854557 : ℝ) := massart_grid_70_a
  have key2 : (1.29617892913554025570 : ℝ) ≤ Real.log ((1 : ℝ)+((186850322024484750813 : ℝ)/
    70368744177664000000)) := massart_grid_70_b1
  have key3 : Real.log (1+2*(((186850322024484750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.01892018921058088731 : ℝ) := massart_grid_70_b2
  have hrat_a : 3*(((183331884815601550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((183331884815601550813 : ℝ) / 70368744177664000000)))) =
      ((100831739970122983418831799217711862882907 : ℝ) / 81313898951641241473747072558563328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.08286621338258926149 : ℝ) ≤ massartPhi (((183331884815601550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((186850322024484750813 : ℝ) / 70368744177664000000)) ≤
    (0.23220135468033107527 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((186850322024484750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((183331884815601550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.23220135468033107527 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.08286621338258926149 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((186850322024484750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.23220135468033107527 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((186850322024484750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.23220135468033107527 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.08286621338258926149 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((186850322024484750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.23220135468033107527 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_71_a :
    Real.log (1+((186850322024484750813 : ℝ) / 70368744177664000000)) ≤ (1.29617893013554027595 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((24255910508507249187 : ℝ) / 281474976710656000000)
    (1.29617892913554025570 : ℝ) (1.29617893013554027595 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((24255910508507249187 : ℝ) / 281474976710656000000)) = 1+
    ((186850322024484750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_71_b1 :
    (1.30976497682666453022 : ℝ) ≤ Real.log (1+((190368759233367950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((20737473299624049187 : ℝ) / 281474976710656000000)
    (1.30976497682666453022 : ℝ) (1.30976497782666455231 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((20737473299624049187 : ℝ) / 281474976710656000000)) = 1+
    ((190368759233367950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_71_b2 :
    Real.log (1+2*(((190368759233367950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.03088118790824791202 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((126290589566120049187 : ℝ) / 422212465065984000000)
    (1.03088118690824775116 : ℝ) (1.03088118790824791202 : ℝ)
    (by norm_num) (by norm_num) 30
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((126290589566120049187 : ℝ) / 422212465065984000000)) = 1+2*
    (((190368759233367950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_71 (t : ℝ) (ht0 : ((186850322024484750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((190368759233367950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((186850322024484750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((186850322024484750813 : ℝ) / 70368744177664000000)) =
    ((186850322024484750813 : ℝ) / 70368744177664000000) - 3*(((186850322024484750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((186850322024484750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((186850322024484750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((190368759233367950813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((190368759233367950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((190368759233367950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((186850322024484750813 : ℝ) / 70368744177664000000)) ≤
    (1.29617893013554027595 : ℝ) := massart_grid_71_a
  have key2 : (1.30976497682666453022 : ℝ) ≤ Real.log ((1 : ℝ)+((190368759233367950813 : ℝ)/
    70368744177664000000)) := massart_grid_71_b1
  have key3 : Real.log (1+2*(((190368759233367950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.03088118790824791202 : ℝ) := massart_grid_71_b2
  have hrat_a : 3*(((186850322024484750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((186850322024484750813 : ℝ) / 70368744177664000000)))) =
      ((34913042840653651147597126594374704160969 : ℝ) / 27434750327689848564555457312587776000000)
        :=
        by norm_num
  have hphi_a_lo : (0.08653917423545175794 : ℝ) ≤ massartPhi (((186850322024484750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((190368759233367950813 : ℝ) / 70368744177664000000)) ≤
    (0.23655680503570733781 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((190368759233367950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((186850322024484750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.23655680503570733781 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.08653917423545175794 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((190368759233367950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.23655680503570733781 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((190368759233367950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.23655680503570733781 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.08653917423545175794 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((190368759233367950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.23655680503570733781 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_72_a :
    Real.log (1+((190368759233367950813 : ℝ) / 70368744177664000000)) ≤ (1.30976497782666455231 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((20737473299624049187 : ℝ) / 281474976710656000000)
    (1.30976497682666453022 : ℝ) (1.30976497782666455231 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((20737473299624049187 : ℝ) / 281474976710656000000)) = 1+
    ((190368759233367950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_72_b1 :
    (1.32316891520810668974 : ℝ) ≤ Real.log (1+((193887196442251150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((17219036090740849187 : ℝ) / 281474976710656000000)
    (1.32316891520810668974 : ℝ) (1.32316891620810671165 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((17219036090740849187 : ℝ) / 281474976710656000000)) = 1+
    ((193887196442251150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_72_b2 :
    Real.log (1+2*(((193887196442251150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.04270081045050990713 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((122772152357236849187 : ℝ) / 422212465065984000000)
    (1.04270080945050984092 : ℝ) (1.04270081045050990713 : ℝ)
    (by norm_num) (by norm_num) 30
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((122772152357236849187 : ℝ) / 422212465065984000000)) = 1+2*
    (((193887196442251150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_72 (t : ℝ) (ht0 : ((190368759233367950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((193887196442251150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((190368759233367950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((190368759233367950813 : ℝ) / 70368744177664000000)) =
    ((190368759233367950813 : ℝ) / 70368744177664000000) - 3*(((190368759233367950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((190368759233367950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((190368759233367950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((193887196442251150813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((193887196442251150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((193887196442251150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((190368759233367950813 : ℝ) / 70368744177664000000)) ≤
    (1.30976497782666455231 : ℝ) := massart_grid_72_a
  have key2 : (1.32316891520810668974 : ℝ) ≤ Real.log ((1 : ℝ)+((193887196442251150813 : ℝ)/
    70368744177664000000)) := massart_grid_72_b1
  have key3 : Real.log (1+2*(((193887196442251150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.04270081045050990713 : ℝ) := massart_grid_72_b2
  have hrat_a : 3*(((190368759233367950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((190368759233367950813 : ℝ) / 70368744177664000000)))) =
      ((108720793476156046283244907801976362082907 : ℝ) / 83294603014497849913585671316963328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.09028164439239368128 : ℝ) ≤ massartPhi (((190368759233367950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((193887196442251150813 : ℝ) / 70368744177664000000)) ≤
    (0.24088230046765817096 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((193887196442251150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((190368759233367950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.24088230046765817096 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.09028164439239368128 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((193887196442251150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.24088230046765817096 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((193887196442251150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.24088230046765817096 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.09028164439239368128 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((193887196442251150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.24088230046765817096 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_73_a :
    Real.log (1+((193887196442251150813 : ℝ) / 70368744177664000000)) ≤ (1.32316891620810671165 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((17219036090740849187 : ℝ) / 281474976710656000000)
    (1.32316891520810668974 : ℝ) (1.32316891620810671165 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((17219036090740849187 : ℝ) / 281474976710656000000)) = 1+
    ((193887196442251150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_73_b1 :
    (1.33639556181414584082 : ℝ) ≤ Real.log (1+((197405633651134350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((13700598881857649187 : ℝ) / 281474976710656000000)
    (1.33639556181414584082 : ℝ) (1.33639556281414585893 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((13700598881857649187 : ℝ) / 281474976710656000000)) = 1+
    ((197405633651134350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_73_b2 :
    Real.log (1+2*(((197405633651134350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.05438235989893050828 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((39751238382784549729 : ℝ) / 140737488355328000000)
    (1.05438235889893041421 : ℝ) (1.05438235989893050828 : ℝ)
    (by norm_num) (by norm_num) 29
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((39751238382784549729 : ℝ) / 140737488355328000000)) = 1+2*
    (((197405633651134350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_73 (t : ℝ) (ht0 : ((193887196442251150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((197405633651134350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((193887196442251150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((193887196442251150813 : ℝ) / 70368744177664000000)) =
    ((193887196442251150813 : ℝ) / 70368744177664000000) - 3*(((193887196442251150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((193887196442251150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((193887196442251150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((197405633651134350813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((197405633651134350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((197405633651134350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((193887196442251150813 : ℝ) / 70368744177664000000)) ≤
    (1.32316891620810671165 : ℝ) := massart_grid_73_a
  have key2 : (1.33639556181414584082 : ℝ) ≤ Real.log ((1 : ℝ)+((197405633651134350813 : ℝ)/
    70368744177664000000)) := massart_grid_73_b1
  have key3 : Real.log (1+2*(((197405633651134350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.05438235989893050828 : ℝ) := massart_grid_73_b2
  have hrat_a : 3*(((193887196442251150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((193887196442251150813 : ℝ) / 70368744177664000000)))) =
      ((112776734832708261940192383274268611682907 : ℝ) / 84284955045926154133504970696163328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.09409275325309488403 : ℝ) ≤ massartPhi (((193887196442251150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((197405633651134350813 : ℝ) / 70368744177664000000)) ≤
    (0.24517797803424992160 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((197405633651134350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((193887196442251150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.24517797803424992160 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.09409275325309488403 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((197405633651134350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.24517797803424992160 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((197405633651134350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.24517797803424992160 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.09409275325309488403 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((197405633651134350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.24517797803424992160 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_74_a :
    Real.log (1+((197405633651134350813 : ℝ) / 70368744177664000000)) ≤ (1.33639556281414585893 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((13700598881857649187 : ℝ) / 281474976710656000000)
    (1.33639556181414584082 : ℝ) (1.33639556281414585893 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((13700598881857649187 : ℝ) / 281474976710656000000)) = 1+
    ((197405633651134350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_74_b1 :
    (1.34944954550676543798 : ℝ) ≤ Real.log (1+((200924070860017550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((10182161672974449187 : ℝ) / 281474976710656000000)
    (1.34944954550676543798 : ℝ) (1.34944954650676544840 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((10182161672974449187 : ℝ) / 281474976710656000000)) = 1+
    ((200924070860017550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_74_b2 :
    Real.log (1+2*(((200924070860017550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.06592902489313293026 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((115735277939470449187 : ℝ) / 422212465065984000000)
    (1.06592902389313279213 : ℝ) (1.06592902489313293026 : ℝ)
    (by norm_num) (by norm_num) 28
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((115735277939470449187 : ℝ) / 422212465065984000000)) = 1+2*
    (((200924070860017550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_74 (t : ℝ) (ht0 : ((197405633651134350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((200924070860017550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((197405633651134350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((197405633651134350813 : ℝ) / 70368744177664000000)) =
    ((197405633651134350813 : ℝ) / 70368744177664000000) - 3*(((197405633651134350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((197405633651134350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((197405633651134350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((200924070860017550813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((200924070860017550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((200924070860017550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((197405633651134350813 : ℝ) / 70368744177664000000)) ≤
    (1.33639556281414585893 : ℝ) := massart_grid_74_a
  have key2 : (1.34944954550676543798 : ℝ) ≤ Real.log ((1 : ℝ)+((200924070860017550813 : ℝ)/
    70368744177664000000)) := massart_grid_74_b1
  have key3 : Real.log (1+2*(((200924070860017550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.06592902489313293026 : ℝ) := massart_grid_74_b2
  have hrat_a : 3*(((197405633651134350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((197405633651134350813 : ℝ) / 70368744177664000000)))) =
      ((38968984197205866804544602066666953760969 : ℝ) / 28425102359118152784474756691787776000000)
        :=
        by norm_num
  have hphi_a_lo : (0.09797163668487402312 : ℝ) ≤ massartPhi (((197405633651134350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((200924070860017550813 : ℝ) / 70368744177664000000)) ≤
    (0.24944399183293395741 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((200924070860017550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((197405633651134350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.24944399183293395741 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.09797163668487402312 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((200924070860017550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.24944399183293395741 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((200924070860017550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.24944399183293395741 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.09797163668487402312 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((200924070860017550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.24944399183293395741 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_75_a :
    Real.log (1+((200924070860017550813 : ℝ) / 70368744177664000000)) ≤ (1.34944954650676544840 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((10182161672974449187 : ℝ) / 281474976710656000000)
    (1.34944954550676543798 : ℝ) (1.34944954650676544840 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((10182161672974449187 : ℝ) / 281474976710656000000)) = 1+
    ((200924070860017550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_75_b1 :
    (1.36233531620096126551 : ℝ) ≤ Real.log (1+((204442508068900750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((6663724464091249187 : ℝ) / 281474976710656000000)
    (1.36233531620096126551 : ℝ) (1.36233531720096137881 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((6663724464091249187 : ℝ) / 281474976710656000000)) = 1+
    ((204442508068900750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_75_b2 :
    Real.log (1+2*(((204442508068900750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.07734388487547546273 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((112216840730587249187 : ℝ) / 422212465065984000000)
    (1.07734388387547540694 : ℝ) (1.07734388487547546273 : ℝ)
    (by norm_num) (by norm_num) 28
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((112216840730587249187 : ℝ) / 422212465065984000000)) = 1+2*
    (((204442508068900750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_75 (t : ℝ) (ht0 : ((200924070860017550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((204442508068900750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((200924070860017550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((200924070860017550813 : ℝ) / 70368744177664000000)) =
    ((200924070860017550813 : ℝ) / 70368744177664000000) - 3*(((200924070860017550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((200924070860017550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((200924070860017550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((204442508068900750813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((204442508068900750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((204442508068900750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((200924070860017550813 : ℝ) / 70368744177664000000)) ≤
    (1.34944954650676544840 : ℝ) := massart_grid_75_a
  have key2 : (1.36233531620096126551 : ℝ) ≤ Real.log ((1 : ℝ)+((204442508068900750813 : ℝ)/
    70368744177664000000)) := massart_grid_75_b1
  have key3 : Real.log (1+2*(((204442508068900750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.07734388487547546273 : ℝ) := massart_grid_75_b2
  have hrat_a : 3*(((200924070860017550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((200924070860017550813 : ℝ) / 70368744177664000000)))) =
      ((121111446752884061703569176579173110882907 : ℝ) / 86265659108782762573343569454563328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.10191743768306260144 : ℝ) ≤ massartPhi (((200924070860017550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((204442508068900750813 : ℝ) / 70368744177664000000)) ≤
    (0.25368051111225192859 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((204442508068900750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((200924070860017550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.25368051111225192859 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.10191743768306260144 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((204442508068900750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.25368051111225192859 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((204442508068900750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.25368051111225192859 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.10191743768306260144 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((204442508068900750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.25368051111225192859 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_76_a :
    Real.log (1+((204442508068900750813 : ℝ) / 70368744177664000000)) ≤ (1.36233531720096137881 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((6663724464091249187 : ℝ) / 281474976710656000000)
    (1.36233531620096126551 : ℝ) (1.36233531720096137881 : ℝ)
    (by norm_num) (by norm_num) 9
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((6663724464091249187 : ℝ) / 281474976710656000000)) = 1+
    ((204442508068900750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_76_b1 :
    (1.37505715397138737626 : ℝ) ≤ Real.log (1+((207960945277783950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((3145287255208049187 : ℝ) / 281474976710656000000)
    (1.37505715397138737626 : ℝ) (1.37505715497138738176 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((3145287255208049187 : ℝ) / 281474976710656000000)) = 1+
    ((207960945277783950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_76_b2 :
    Real.log (1+2*(((207960945277783950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.08862991502088159535 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((36232801173901349729 : ℝ) / 140737488355328000000)
    (1.08862991402088151029 : ℝ) (1.08862991502088159535 : ℝ)
    (by norm_num) (by norm_num) 27
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((36232801173901349729 : ℝ) / 140737488355328000000)) = 1+2*
    (((207960945277783950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_76 (t : ℝ) (ht0 : ((204442508068900750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((207960945277783950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((204442508068900750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((204442508068900750813 : ℝ) / 70368744177664000000)) =
    ((204442508068900750813 : ℝ) / 70368744177664000000) - 3*(((204442508068900750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((204442508068900750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((204442508068900750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((207960945277783950813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((207960945277783950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((207960945277783950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((204442508068900750813 : ℝ) / 70368744177664000000)) ≤
    (1.36233531720096137881 : ℝ) := massart_grid_76_a
  have key2 : (1.37505715397138737626 : ℝ) ≤ Real.log ((1 : ℝ)+((207960945277783950813 : ℝ)/
    70368744177664000000)) := massart_grid_76_b1
  have key3 : Real.log (1+2*(((207960945277783950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.08862991502088159535 : ℝ) := massart_grid_76_b2
  have hrat_a : 3*(((204442508068900750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((204442508068900750813 : ℝ) / 70368744177664000000)))) =
      ((125390217316507645809998494411785360482907 : ℝ) / 87256011140211066793262868833763328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.10592930694829648274 : ℝ) ≤ massartPhi (((204442508068900750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((207960945277783950813 : ℝ) / 70368744177664000000)) ≤
    (0.25788771855993501677 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((207960945277783950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((204442508068900750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.25788771855993501677 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.10592930694829648274 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((207960945277783950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.25788771855993501677 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((207960945277783950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.25788771855993501677 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.10592930694829648274 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((207960945277783950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.25788771855993501677 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_77_a :
    Real.log (1+((207960945277783950813 : ℝ) / 70368744177664000000)) ≤ (1.37505715497138738176 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((3145287255208049187 : ℝ) / 281474976710656000000)
    (1.37505715397138737626 : ℝ) (1.37505715497138738176 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((3145287255208049187 : ℝ) / 281474976710656000000)) = 1+
    ((207960945277783950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_77_b1 :
    (1.38761917758697271050 : ℝ) ≤ Real.log (1+((211479382486667150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-373149953675150813 : ℝ) / 281474976710656000000)
    (1.38761917758697271050 : ℝ) (1.38761917858697272139 : ℝ)
    (by norm_num) (by norm_num) 5
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-373149953675150813 : ℝ) / 281474976710656000000)) = 1+
    ((211479382486667150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_77_b2 :
    Real.log (1+2*(((211479382486667150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.09978999089156840669 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((105179966312820849187 : ℝ) / 422212465065984000000)
    (1.09978998989156827230 : ℝ) (1.09978999089156840669 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((105179966312820849187 : ℝ) / 422212465065984000000)) = 1+2*
    (((211479382486667150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_77 (t : ℝ) (ht0 : ((207960945277783950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((211479382486667150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((207960945277783950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((207960945277783950813 : ℝ) / 70368744177664000000)) =
    ((207960945277783950813 : ℝ) / 70368744177664000000) - 3*(((207960945277783950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((207960945277783950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((207960945277783950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((211479382486667150813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((211479382486667150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((211479382486667150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((207960945277783950813 : ℝ) / 70368744177664000000)) ≤
    (1.37505715497138738176 : ℝ) := massart_grid_77_a
  have key2 : (1.38761917758697271050 : ℝ) ≤ Real.log ((1 : ℝ)+((211479382486667150813 : ℝ)/
    70368744177664000000)) := massart_grid_77_b1
  have key3 : Real.log (1+2*(((211479382486667150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.09978999089156840669 : ℝ) := massart_grid_77_b2
  have hrat_a : 3*(((207960945277783950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((207960945277783950813 : ℝ) / 70368744177664000000)))) =
      ((14415918253609816970324639966426401120323 : ℝ) / 9805151463515485668131352023662592000000)
        := by
        norm_num
  have hphi_a_lo : (0.11000640338873951052 : ℝ) ≤ massartPhi (((207960945277783950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((211479382486667150813 : ℝ) / 70368744177664000000)) ≤
    (0.26206580875037989954 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((211479382486667150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((207960945277783950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.26206580875037989954 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.11000640338873951052 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((211479382486667150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.26206580875037989954 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((211479382486667150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.26206580875037989954 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.11000640338873951052 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((211479382486667150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.26206580875037989954 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_78_a :
    Real.log (1+((211479382486667150813 : ℝ) / 70368744177664000000)) ≤ (1.38761917858697272139 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-373149953675150813 : ℝ) / 281474976710656000000)
    (1.38761917758697271050 : ℝ) (1.38761917858697272139 : ℝ)
    (by norm_num) (by norm_num) 5
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-373149953675150813 : ℝ) / 281474976710656000000)) = 1+
    ((211479382486667150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_78_b1 :
    (1.40002535251609363413 : ℝ) ≤ Real.log (1+((214997819695550350813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-3891587162558350813 : ℝ) / 281474976710656000000)
    (1.40002535251609363413 : ℝ) (1.40002535351609367157 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-3891587162558350813 : ℝ) / 281474976710656000000)) = 1+
    ((214997819695550350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_78_b2 :
    Real.log (1+2*(((214997819695550350813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.11082689283489304857 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((101661529103937649187 : ℝ) / 422212465065984000000)
    (1.11082689183489299553 : ℝ) (1.11082689283489304857 : ℝ)
    (by norm_num) (by norm_num) 26
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((101661529103937649187 : ℝ) / 422212465065984000000)) = 1+2*
    (((214997819695550350813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_78 (t : ℝ) (ht0 : ((211479382486667150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((214997819695550350813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((211479382486667150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((211479382486667150813 : ℝ) / 70368744177664000000)) =
    ((211479382486667150813 : ℝ) / 70368744177664000000) - 3*(((211479382486667150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((211479382486667150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((211479382486667150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((214997819695550350813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((214997819695550350813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((214997819695550350813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((211479382486667150813 : ℝ) / 70368744177664000000)) ≤
    (1.38761917858697272139 : ℝ) := massart_grid_78_a
  have key2 : (1.40002535251609363413 : ℝ) ≤ Real.log ((1 : ℝ)+((214997819695550350813 : ℝ)/
    70368744177664000000)) := massart_grid_78_b1
  have key3 : Real.log (1+2*(((214997819695550350813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.11082689283489304857 : ℝ) := massart_grid_78_b2
  have hrat_a : 3*(((211479382486667150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((211479382486667150813 : ℝ) / 70368744177664000000)))) =
      ((134170587650826182472338972437329859682907 : ℝ) / 89236715203067675233101467592163328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.11414789455449752987 : ℝ) ≤ massartPhi (((211479382486667150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((214997819695550350813 : ℝ) / 70368744177664000000)) ≤
    (0.26621498673624593873 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((214997819695550350813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((211479382486667150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.26621498673624593873 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.11414789455449752987 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((214997819695550350813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.26621498673624593873 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((214997819695550350813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.26621498673624593873 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.11414789455449752987 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((214997819695550350813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.26621498673624593873 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_79_a :
    Real.log (1+((214997819695550350813 : ℝ) / 70368744177664000000)) ≤ (1.40002535351609367157 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-3891587162558350813 : ℝ) / 281474976710656000000)
    (1.40002535251609363413 : ℝ) (1.40002535351609367157 : ℝ)
    (by norm_num) (by norm_num) 8
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-3891587162558350813 : ℝ) / 281474976710656000000)) = 1+
    ((214997819695550350813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_79_b1 :
    (1.41227949844123122985 : ℝ) ≤ Real.log (1+((218516256904433550813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-7410024371441550813 : ℝ) / 281474976710656000000)
    (1.41227949844123122985 : ℝ) (1.41227949944123123850 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-7410024371441550813 : ℝ) / 281474976710656000000)) = 1+
    ((218516256904433550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_79_b2 :
    Real.log (1+2*(((218516256904433550813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.12174331014114337240 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((32714363965018149729 : ℝ) / 140737488355328000000)
    (1.12174330914114328520 : ℝ) (1.12174331014114337240 : ℝ)
    (by norm_num) (by norm_num) 25
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((32714363965018149729 : ℝ) / 140737488355328000000)) = 1+2*
    (((218516256904433550813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_79 (t : ℝ) (ht0 : ((214997819695550350813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((218516256904433550813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((214997819695550350813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((214997819695550350813 : ℝ) / 70368744177664000000)) =
    ((214997819695550350813 : ℝ) / 70368744177664000000) - 3*(((214997819695550350813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((214997819695550350813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((214997819695550350813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((218516256904433550813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((218516256904433550813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((218516256904433550813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((214997819695550350813 : ℝ) / 70368744177664000000)) ≤
    (1.40002535351609367157 : ℝ) := massart_grid_79_a
  have key2 : (1.41227949844123122985 : ℝ) ≤ Real.log ((1 : ℝ)+((218516256904433550813 : ℝ)/
    70368744177664000000)) := massart_grid_79_b1
  have key3 : Real.log (1+2*(((218516256904433550813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.12174331014114337240 : ℝ) := massart_grid_79_b2
  have hrat_a : 3*(((214997819695550350813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((214997819695550350813 : ℝ) / 70368744177664000000)))) =
      ((138672187421521135028250132630262109282907 : ℝ) / 90227067234495979453020766971363328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.11835295701080230432 : ℝ) ≤ massartPhi (((214997819695550350813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((218516256904433550813 : ℝ) / 70368744177664000000)) ≤
    (0.27033546677048382875 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((218516256904433550813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((214997819695550350813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.27033546677048382875 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.11835295701080230432 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((218516256904433550813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.27033546677048382875 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((218516256904433550813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.27033546677048382875 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.11835295701080230432 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((218516256904433550813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.27033546677048382875 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_80_a :
    Real.log (1+((218516256904433550813 : ℝ) / 70368744177664000000)) ≤ (1.41227949944123123850 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-7410024371441550813 : ℝ) / 281474976710656000000)
    (1.41227949844123122985 : ℝ) (1.41227949944123123850 : ℝ)
    (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-7410024371441550813 : ℝ) / 281474976710656000000)) = 1+
    ((218516256904433550813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_80_b1 :
    (1.42438529631874519755 : ℝ) ≤ Real.log (1+((222034694113316750813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-10928461580324750813 : ℝ) / 281474976710656000000)
    (1.42438529631874519755 : ℝ) (1.42438529731874522197 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-10928461580324750813 : ℝ) / 281474976710656000000)) = 1+
    ((222034694113316750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_80_b2 :
    Real.log (1+2*(((222034694113316750813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.13254184497682644261 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((94624654686171249187 : ℝ) / 422212465065984000000)
    (1.13254184397682629364 : ℝ) (1.13254184497682644261 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((94624654686171249187 : ℝ) / 422212465065984000000)) = 1+2*
    (((222034694113316750813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_80 (t : ℝ) (ht0 : ((218516256904433550813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((222034694113316750813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((218516256904433550813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((218516256904433550813 : ℝ) / 70368744177664000000)) =
    ((218516256904433550813 : ℝ) / 70368744177664000000) - 3*(((218516256904433550813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((218516256904433550813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((218516256904433550813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((222034694113316750813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((222034694113316750813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((222034694113316750813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((218516256904433550813 : ℝ) / 70368744177664000000)) ≤
    (1.41227949944123123850 : ℝ) := massart_grid_80_a
  have key2 : (1.42438529631874519755 : ℝ) ≤ Real.log ((1 : ℝ)+((222034694113316750813 : ℝ)/
    70368744177664000000)) := massart_grid_80_b1
  have key3 : Real.log (1+2*(((222034694113316750813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.13254184497682644261 : ℝ) := massart_grid_80_b2
  have hrat_a : 3*(((218516256904433550813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((218516256904433550813 : ℝ) / 70368744177664000000)))) =
      ((47749354531524403466885080092211452960969 : ℝ) / 30405806421974761224313355450187776000000)
        :=
        by norm_num
  have hphi_a_lo : (0.12262077665592387448 : ℝ) ≤ massartPhi (((218516256904433550813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((222034694113316750813 : ℝ) / 70368744177664000000)) ≤
    (0.27442747114649446637 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((222034694113316750813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((218516256904433550813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.27442747114649446637 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.12262077665592387448 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((222034694113316750813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.27442747114649446637 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((222034694113316750813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.27442747114649446637 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.12262077665592387448 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((222034694113316750813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.27442747114649446637 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_81_a :
    Real.log (1+((222034694113316750813 : ℝ) / 70368744177664000000)) ≤ (1.42438529731874522197 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-10928461580324750813 : ℝ) / 281474976710656000000)
    (1.42438529631874519755 : ℝ) (1.42438529731874522197 : ℝ)
    (by norm_num) (by norm_num) 11
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-10928461580324750813 : ℝ) / 281474976710656000000)) = 1+
    ((222034694113316750813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_81_b1 :
    (1.43634629501641219166 : ℝ) ≤ Real.log (1+((225553131322199950813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-14446898789207950813 : ℝ) / 281474976710656000000)
    (1.43634629501641219166 : ℝ) (1.43634629601641222784 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-14446898789207950813 : ℝ) / 281474976710656000000)) = 1+
    ((225553131322199950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_81_b2 :
    Real.log (1+2*(((225553131322199950813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.14322501610784723759 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((91106217477288049187 : ℝ) / 422212465065984000000)
    (1.14322501510784718043 : ℝ) (1.14322501610784723759 : ℝ)
    (by norm_num) (by norm_num) 24
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((91106217477288049187 : ℝ) / 422212465065984000000)) = 1+2*
    (((225553131322199950813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_81 (t : ℝ) (ht0 : ((222034694113316750813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((225553131322199950813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((222034694113316750813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((222034694113316750813 : ℝ) / 70368744177664000000)) =
    ((222034694113316750813 : ℝ) / 70368744177664000000) - 3*(((222034694113316750813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((222034694113316750813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((222034694113316750813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((225553131322199950813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((225553131322199950813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((225553131322199950813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((222034694113316750813 : ℝ) / 70368744177664000000)) ≤
    (1.42438529731874522197 : ℝ) := massart_grid_81_a
  have key2 : (1.43634629501641219166 : ℝ) ≤ Real.log ((1 : ℝ)+((225553131322199950813 : ℝ)/
    70368744177664000000)) := massart_grid_81_b1
  have key3 : Real.log (1+2*(((225553131322199950813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.14322501610784723759 : ℝ) := massart_grid_81_b2
  have hrat_a : 3*(((222034694113316750813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((222034694113316750813 : ℝ) / 70368744177664000000)))) =
      ((147898216169982408589554295376446608482907 : ℝ) / 92207771297352587892859365729763328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.12695054898921508593 : ℝ) ≤ massartPhi (((222034694113316750813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((225553131322199950813 : ℝ) / 70368744177664000000)) ≤
    (0.27849122914535866473 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((225553131322199950813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((222034694113316750813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.27849122914535866473 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.12695054898921508593 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((225553131322199950813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.27849122914535866473 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((225553131322199950813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.27849122914535866473 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.12695054898921508593 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((225553131322199950813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.27849122914535866473 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_82_a :
    Real.log (1+((225553131322199950813 : ℝ) / 70368744177664000000)) ≤ (1.43634629601641222784 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-14446898789207950813 : ℝ) / 281474976710656000000)
    (1.43634629501641219166 : ℝ) (1.43634629601641222784 : ℝ)
    (by norm_num) (by norm_num) 12
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-14446898789207950813 : ℝ) / 281474976710656000000)) = 1+
    ((225553131322199950813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_82_b1 :
    (1.44816591755867423631 : ℝ) ≤ Real.log (1+((229071568531083150813 : ℝ) / 70368744177664000000))
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-17965335998091150813 : ℝ) / 281474976710656000000)
    (1.44816591755867423631 : ℝ) (1.44816591855867427609 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-17965335998091150813 : ℝ) / 281474976710656000000)) = 1+
    ((229071568531083150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_82_b2 :
    Real.log (1+2*(((229071568531083150813 : ℝ) / 70368744177664000000)) / 3) ≤
      (1.15379526242590348421 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((29195926756134949729 : ℝ) / 140737488355328000000)
    (1.15379526142590338237 : ℝ) (1.15379526242590348421 : ℝ)
    (by norm_num) (by norm_num) 23
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((29195926756134949729 : ℝ) / 140737488355328000000)) = 1+2*
    (((229071568531083150813 : ℝ) / 70368744177664000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_82 (t : ℝ) (ht0 : ((225553131322199950813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((229071568531083150813 : ℝ) / 70368744177664000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((225553131322199950813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((225553131322199950813 : ℝ) / 70368744177664000000)) =
    ((225553131322199950813 : ℝ) / 70368744177664000000) - 3*(((225553131322199950813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((225553131322199950813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((225553131322199950813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((229071568531083150813 : ℝ) / 70368744177664000000)) = -Real.log
    (1+
    ((229071568531083150813 : ℝ) / 70368744177664000000)) + (3 / 2)*Real.log (1+2*
      (((229071568531083150813 : ℝ) / 70368744177664000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((225553131322199950813 : ℝ) / 70368744177664000000)) ≤
    (1.43634629601641222784 : ℝ) := massart_grid_82_a
  have key2 : (1.44816591755867423631 : ℝ) ≤ Real.log ((1 : ℝ)+((229071568531083150813 : ℝ)/
    70368744177664000000)) := massart_grid_82_b1
  have key3 : Real.log (1+2*(((229071568531083150813 : ℝ) / 70368744177664000000) : ℝ) / 3) ≤
    (1.15379526242590348421 : ℝ) := massart_grid_82_b2
  have hrat_a : 3*(((225553131322199950813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((225553131322199950813 : ℝ) / 70368744177664000000)))) =
      ((152622645147748729594947297929698858082907 : ℝ) / 93198123328780892112778665108963328000000)
        :=
        by norm_num
  have hphi_a_lo : (0.13134147933418619000 : ℝ) ≤ massartPhi (((225553131322199950813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((229071568531083150813 : ℝ) / 70368744177664000000)) ≤
    (0.28252697608018099001 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((229071568531083150813 : ℝ) / 70368744177664000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((225553131322199950813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.28252697608018099001 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.13134147933418619000 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((229071568531083150813 : ℝ) / 70368744177664000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.28252697608018099001 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((229071568531083150813 : ℝ) / 70368744177664000000) : ℝ) / 3) *
    (0.28252697608018099001 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.13134147933418619000 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((229071568531083150813 : ℝ)/
    70368744177664000000) : ℝ) / 3) * (0.28252697608018099001 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_83_a :
    Real.log (1+((229071568531083150813 : ℝ) / 70368744177664000000)) ≤ (1.44816591855867427609 : ℝ)
      := by
  have key := massart_log_near_helper (4 : ℝ) ((-17965335998091150813 : ℝ) / 281474976710656000000)
    (1.44816591755867423631 : ℝ) (1.44816591855867427609 : ℝ)
    (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-17965335998091150813 : ℝ) / 281474976710656000000)) = 1+
    ((229071568531083150813 : ℝ) / 70368744177664000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_83_b1 :
    (1.45926694873408102087 : ℝ) ≤ Real.log (1+((581035459221410642267 : ℝ) /
      175921860444160000000)) :=
      by
  have key := massart_log_near_helper (4 : ℝ) ((-53269877888930642267 : ℝ) / 703687441776640000000)
    (1.45926694873408102087 : ℝ) (1.45926694973408105413 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-53269877888930642267 : ℝ) / 703687441776640000000)) = 1+
    ((581035459221410642267 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_83_b2 :
    Real.log (1+2*(((581035459221410642267 : ℝ) / 175921860444160000000)) / 3) ≤
      (1.16373484765077324322 : ℝ) := by
  have key := massart_log_near_helper (4 : ℝ) ((210612912777309357733 : ℝ) / 1055531162664960000000)
    (1.16373484665077304460 : ℝ) (1.16373484765077324322 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((210612912777309357733 : ℝ) / 1055531162664960000000)) = 1+2*
    (((581035459221410642267 : ℝ) / 175921860444160000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_83 (t : ℝ) (ht0 : ((229071568531083150813 : ℝ) / 70368744177664000000) ≤ t)
  (ht1
  : t ≤ ((581035459221410642267 : ℝ) / 175921860444160000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((229071568531083150813 : ℝ) / 70368744177664000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((229071568531083150813 : ℝ) / 70368744177664000000)) =
    ((229071568531083150813 : ℝ) / 70368744177664000000) - 3*(((229071568531083150813 : ℝ)/
      70368744177664000000))^2 / (2*(3+2*(((229071568531083150813 : ℝ) / 70368744177664000000)))) -
        Real.log (1+((229071568531083150813 : ℝ) / 70368744177664000000)) := rfl
  have hpsi_b_val : massartPsi (((581035459221410642267 : ℝ) / 175921860444160000000)) = -Real.log
    (1+
    ((581035459221410642267 : ℝ) / 175921860444160000000)) + (3 / 2)*Real.log (1+2*
      (((581035459221410642267 : ℝ) / 175921860444160000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((229071568531083150813 : ℝ) / 70368744177664000000)) ≤
    (1.44816591855867427609 : ℝ) := massart_grid_83_a
  have key2 : (1.45926694873408102087 : ℝ) ≤ Real.log ((1 : ℝ)+((581035459221410642267 : ℝ)/
    175921860444160000000)) := massart_grid_83_b1
  have key3 : Real.log (1+2*(((581035459221410642267 : ℝ) / 175921860444160000000) : ℝ) / 3) ≤
    (1.16373484765077324322 : ℝ) := massart_grid_83_b2
  have hrat_a : 3*(((229071568531083150813 : ℝ) / 70368744177664000000) : ℝ)^2 / (2*(3+2*
    (((229071568531083150813 : ℝ) / 70368744177664000000)))) =
      ((52473783509290724472278082645463702560969 : ℝ) / 31396158453403065444232654829387776000000)
        :=
        by norm_num
  have hphi_a_lo : (0.13579278302105018759 : ℝ) ≤ massartPhi (((229071568531083150813 : ℝ)/
    70368744177664000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((581035459221410642267 : ℝ) / 175921860444160000000)) ≤
    (0.28633532274207884396 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((581035459221410642267 : ℝ) / 175921860444160000000))
    :=
    hpsimono
  have hphi_t_ge : massartPhi (((229071568531083150813 : ℝ) / 70368744177664000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.28633532274207884396 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.13579278302105018759 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((581035459221410642267 : ℝ) / 175921860444160000000) : ℝ) / 3 :=
    by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.28633532274207884396 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((581035459221410642267 : ℝ) / 175921860444160000000) : ℝ) / 3) *
    (0.28633532274207884396 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.13579278302105018759 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((581035459221410642267 : ℝ)/
    175921860444160000000) : ℝ) / 3) * (0.28633532274207884396 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_84_a :
    Real.log (1+((581035459221410642267 : ℝ) / 175921860444160000000)) ≤ (1.45926694973408105413 :
      ℝ) :=
      by
  have key := massart_log_near_helper (4 : ℝ) ((-53269877888930642267 : ℝ) / 703687441776640000000)
    (1.45926694873408102087 : ℝ) (1.45926694973408105413 : ℝ)
    (by norm_num) (by norm_num) 14
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-53269877888930642267 : ℝ) / 703687441776640000000)) = 1+
    ((581035459221410642267 : ℝ) / 175921860444160000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_84_b1 :
    (1.46871082045078361223 : ℝ) ≤ Real.log (1+((4595452568925417493 : ℝ) / 1374389534720000000)) :=
      by
  have key := massart_log_near_helper (4 : ℝ) ((-472283964765417493 : ℝ) / 5497558138880000000)
    (1.46871082045078361223 : ℝ) (1.46871082145078363150 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-472283964765417493 : ℝ) / 5497558138880000000)) = 1+
    ((4595452568925417493 : ℝ) / 1374389534720000000) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_84_b2 :
    Real.log (1+2*(((4595452568925417493 : ℝ) / 1374389534720000000)) / 3) ≤ (1.17219970587360061883
      : ℝ) :=
      by
  have key := massart_log_near_helper (4 : ℝ) ((1589300337314582507 : ℝ) / 8246337208320000000)
    (1.17219970487360053015 : ℝ) (1.17219970587360061883 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((1589300337314582507 : ℝ) / 8246337208320000000)) = 1+2*
    (((4595452568925417493 : ℝ) / 1374389534720000000)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_84 (t : ℝ) (ht0 : ((581035459221410642267 : ℝ) / 175921860444160000000) ≤ t)
  (ht1 : t ≤ ((4595452568925417493 : ℝ) / 1374389534720000000)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((581035459221410642267 : ℝ) / 175921860444160000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((581035459221410642267 : ℝ) / 175921860444160000000)) =
    ((581035459221410642267 : ℝ) / 175921860444160000000) - 3*(((581035459221410642267 : ℝ)/
      175921860444160000000))^2 / (2*(3+2*(((581035459221410642267 : ℝ) / 175921860444160000000))))
        -
        Real.log (1+((581035459221410642267 : ℝ) / 175921860444160000000)) := rfl
  have hpsi_b_val : massartPsi (((4595452568925417493 : ℝ) / 1374389534720000000)) = -Real.log (1+
    ((4595452568925417493 : ℝ) / 1374389534720000000)) + (3 / 2)*Real.log (1+2*
      (((4595452568925417493 : ℝ)/
      1374389534720000000)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((581035459221410642267 : ℝ) / 175921860444160000000)) ≤
    (1.45926694973408105413 : ℝ) := massart_grid_84_a
  have key2 : (1.46871082045078361223 : ℝ) ≤ Real.log ((1 : ℝ)+((4595452568925417493 : ℝ)/
    1374389534720000000)) := massart_grid_84_b1
  have key3 : Real.log (1+2*(((4595452568925417493 : ℝ) / 1374389534720000000) : ℝ) / 3) ≤
    (1.17219970587360061883 : ℝ) := massart_grid_84_b2
  have hrat_a : 3*(((581035459221410642267 : ℝ) / 175921860444160000000) : ℝ)^2 / (2*(3+2*
    (((581035459221410642267 : ℝ) / 175921860444160000000)))) =
      ((1012806614617906648089614890845256340697867 : ℝ) /
        594558361773836727551616663557242880000000)
        := by norm_num
  have hphi_a_lo : (0.14007686549240954539 : ℝ) ≤ massartPhi (((581035459221410642267 : ℝ)/
    175921860444160000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((4595452568925417493 : ℝ) / 1374389534720000000)) ≤
    (0.28958873835961731602 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((4595452568925417493 : ℝ) / 1374389534720000000)) :=
    hpsimono
  have hphi_t_ge : massartPhi (((581035459221410642267 : ℝ) / 175921860444160000000)) ≤ massartPhi t
    :=
    hphimono
  have h1 : massartPsi t ≤ (0.28958873835961731602 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.14007686549240954539 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((4595452568925417493 : ℝ) / 1374389534720000000) : ℝ) / 3 := by
    linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.28958873835961731602 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((4595452568925417493 : ℝ) / 1374389534720000000) : ℝ) / 3) *
    (0.28958873835961731602 : ℝ)^2 < 4*(0.4833 : ℝ) * (0.14007686549240954539 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((4595452568925417493 : ℝ)/
    1374389534720000000) : ℝ) / 3) * (0.28958873835961731602 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]

private theorem massart_grid_85_a :
    Real.log (1+((4595452568925417493 : ℝ) / 1374389534720000000)) ≤ (1.46871082145078363150 : ℝ) :=
      by
  have key := massart_log_near_helper (4 : ℝ) ((-472283964765417493 : ℝ) / 5497558138880000000)
    (1.46871082045078361223 : ℝ) (1.46871082145078363150 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-472283964765417493 : ℝ) / 5497558138880000000)) = 1+
    ((4595452568925417493 : ℝ) / 1374389534720000000) := by norm_num
  rw [hveq] at key
  exact key.2

private theorem massart_grid_85_b1 :
    (1.47476300858760813394 : ℝ) ≤ Real.log (1+((337 : ℝ) / 100)) := by
  have key := massart_log_near_helper (4 : ℝ) ((-37 : ℝ) / 400) (1.47476300858760813394 : ℝ)
    (1.47476300958760819726 : ℝ)
    (by norm_num) (by norm_num) 15
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((-37 : ℝ) / 400)) = 1+((337 : ℝ) / 100) := by norm_num
  rw [hveq] at key
  exact key.1

private theorem massart_grid_85_b2 :
    Real.log (1+2*(((337 : ℝ) / 100)) / 3) ≤ (1.17762882946644344894 : ℝ) := by
  have key := massart_log_near_helper (4 : ℝ) ((113 : ℝ) / 600) (1.17762882846644339705 : ℝ)
    (1.17762882946644344894 : ℝ)
    (by norm_num) (by norm_num) 22
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massart_log_four_eq]; nlinarith [Real.log_two_lt_d9])
  have hveq : (4 : ℝ) * (1 - ((113 : ℝ) / 600)) = 1+2*(((337 : ℝ) / 100)) / 3 := by norm_num
  rw [hveq] at key
  exact key.2

theorem massart_bracket_85 (t : ℝ) (ht0 : ((4595452568925417493 : ℝ) / 1374389534720000000) ≤ t)
  (ht1 :
  t ≤ ((337 : ℝ) / 100)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  have haux0 : (0 : ℝ) ≤ ((4595452568925417493 : ℝ) / 1374389534720000000) := by norm_num
  have hphimono := massartPhi_monotoneOn (Set.mem_Ici.mpr haux0) (Set.mem_Ici.mpr (le_trans haux0
    ht0)) ht0
  have hpsimono := massartPsi_monotoneOn (Set.mem_Ici.mpr (le_trans haux0 ht0)) (Set.mem_Ici.mpr
    (le_trans haux0 (le_trans ht0 ht1))) ht1
  have hphi_a_val : massartPhi (((4595452568925417493 : ℝ) / 1374389534720000000)) =
    ((4595452568925417493 : ℝ) / 1374389534720000000) - 3*(((4595452568925417493 : ℝ)/
      1374389534720000000))^2 / (2*(3+2*(((4595452568925417493 : ℝ) / 1374389534720000000)))) -
        Real.log
        (1+((4595452568925417493 : ℝ) / 1374389534720000000)) := rfl
  have hpsi_b_val : massartPsi (((337 : ℝ) / 100)) = -Real.log (1+((337 : ℝ) / 100)) + (3 / 2)*
    Real.log (1+2*
    (((337 : ℝ) / 100)) / 3) := rfl
  have key1 : Real.log ((1 : ℝ)+((4595452568925417493 : ℝ) / 1374389534720000000)) ≤
    (1.46871082145078363150 : ℝ) := massart_grid_85_a
  have key2 : (1.47476300858760813394 : ℝ) ≤ Real.log ((1 : ℝ)+((337 : ℝ) / 100)) :=
    massart_grid_85_b1
  have key3 : Real.log (1+2*(((337 : ℝ) / 100) : ℝ) / 3) ≤ (1.17762882946644344894 : ℝ) :=
    massart_grid_85_b2
  have hrat_a : 3*(((4595452568925417493 : ℝ) / 1374389534720000000) : ℝ)^2 / (2*(3+2*
    (((4595452568925417493 : ℝ) / 1374389534720000000)))) = ((63354552939729657042643024753051215147
      : ℝ)/
      36597447231020081627214475427840000000) := by norm_num
  have hphi_a_lo : (0.14380153354818344970 : ℝ) ≤ massartPhi (((4595452568925417493 : ℝ)/
    1374389534720000000)) := by
    rw [hphi_a_val, hrat_a]; linarith [key1]
  have hpsi_b_hi : massartPsi (((337 : ℝ) / 100)) ≤ (0.29168023561205703947 : ℝ) := by
    rw [hpsi_b_val]
    linarith [key2, key3]
  have hpsi_t_le : massartPsi t ≤ massartPsi (((337 : ℝ) / 100)) := hpsimono
  have hphi_t_ge : massartPhi (((4595452568925417493 : ℝ) / 1374389534720000000)) ≤ massartPhi t :=
    hphimono
  have h1 : massartPsi t ≤ (0.29168023561205703947 : ℝ) := le_trans hpsi_t_le hpsi_b_hi
  have h2 : (0.14380153354818344970 : ℝ) ≤ massartPhi t := le_trans hphi_a_lo hphi_t_ge
  have h3 : (1+2*t / 3 : ℝ) ≤ 1+2*(((337 : ℝ) / 100) : ℝ) / 3 := by linarith
  have h4 : (0 : ℝ) ≤ 1+2*t / 3 := by linarith [haux0]
  have hpsi_t_nonneg : (0 : ℝ) ≤ massartPsi t := by
    have h0 : massartPsi (0 : ℝ) = 0 := by norm_num [massartPsi]
    have := massartPsi_monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_trans haux0 ht0)) (le_trans haux0 ht0)
    linarith [h0, this]
  have h5 : massartPsi t ^ 2 ≤ (0.29168023561205703947 : ℝ)^2 := pow_le_pow_left₀ hpsi_t_nonneg h1 2
  have hnum : (1+2*(((337 : ℝ) / 100) : ℝ) / 3) * (0.29168023561205703947 : ℝ)^2 < 4*(0.4833 : ℝ) *
    (0.14380153354818344970 : ℝ) := by norm_num
  have hstep1 : (1+2*t / 3) * (massartPsi t)^2 ≤ (1+2*(((337 : ℝ) / 100) : ℝ) / 3) *
    (0.29168023561205703947 : ℝ)^2 :=
    mul_le_mul h3 h5 (sq_nonneg _) (by linarith)
  linarith [hstep1, hnum, h2]


theorem massartDelta_neg_grid (t : ℝ) (ht0 : ((3 : ℝ) / 500) ≤ t) (ht1 : t ≤ ((337 : ℝ) / 100)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  rcases le_total t ((1244566930942396159 : ℝ) / 175921860444160000000) with hcase0 | hcase0
  · exact massart_bracket_0 t ht0 hcase0
  rcases le_total t ((1467443298291998811 : ℝ) / 175921860444160000000) with hcase1 | hcase1
  · exact massart_bracket_1 t hcase0 hcase1
  rcases le_total t ((216276570922892301 : ℝ) / 21990232555520000000) with hcase2 | hcase2
  · exact massart_bracket_2 t hcase1 hcase2
  rcases le_total t ((2040007042205678441 : ℝ) / 175921860444160000000) with hcase3 | hcase3
  · exact massart_bracket_3 t hcase2 hcase3
  rcases le_total t ((1202615554806405793 : ℝ) / 87960930222080000000) with hcase4 | hcase4
  · exact massart_bracket_4 t hcase3 hcase4
  rcases le_total t ((5671571289259996377 : ℝ) / 351843720888320000000) with hcase5 | hcase5
  · exact massart_bracket_5 t hcase4 hcase5
  rcases le_total t ((6686666046144879937 : ℝ) / 351843720888320000000) with hcase6 | hcase6
  · exact massart_bracket_6 t hcase5 hcase6
  rcases le_total t ((7883214106100431541 : ℝ) / 351843720888320000000) with hcase7 | hcase7
  · exact massart_bracket_7 t hcase6 hcase7
  rcases le_total t ((4646775858840762367 : ℝ) / 175921860444160000000) with hcase8 | hcase8
  · exact massart_bracket_8 t hcase7 hcase8
  rcases le_total t ((342366639773338237 : ℝ) / 10995116277760000000) with hcase9 | hcase9
  · exact massart_bracket_9 t hcase8 hcase9
  rcases le_total t ((258290326431934969 : ℝ) / 7036874417766400000) with hcase10 | hcase10
  · exact massart_bracket_10 t hcase9 hcase10
  rcases le_total t ((3044503776857669751 : ℝ) / 70368744177664000000) with hcase11 | hcase11
  · exact massart_bracket_11 t hcase10 hcase11
  rcases le_total t ((2242692611945175977 : ℝ) / 43980465111040000000) with hcase12 | hcase12
  · exact massart_bracket_12 t hcase11 hcase12
  rcases le_total t ((5286024275847159907 : ℝ) / 87960930222080000000) with hcase13 | hcase13
  · exact massart_bracket_13 t hcase12 hcase13
  rcases le_total t ((24915160435260849317 : ℝ) / 351843720888320000000) with hcase14 | hcase14
  · exact massart_bracket_14 t hcase13 hcase14
  rcases le_total t ((14677065017544925731 : ℝ) / 175921860444160000000) with hcase15 | hcase15
  · exact massart_bracket_15 t hcase14 hcase15
  rcases le_total t ((34577018031163925437 : ℝ) / 351843720888320000000) with hcase16 | hcase16
  · exact massart_bracket_16 t hcase15 hcase16
  rcases le_total t ((10179706634871324807 : ℝ) / 87960930222080000000) with hcase17 | hcase17
  · exact massart_bracket_17 t hcase16 hcase17
  rcases le_total t ((47936048697086072797 : ℝ) / 351843720888320000000) with hcase18 | hcase18
  · exact massart_bracket_18 t hcase17 hcase18
  rcases le_total t ((564091692831179659 : ℝ) / 3518437208883200000) with hcase19 | hcase19
  · exact massart_bracket_19 t hcase18 hcase19
  rcases le_total t ((33172477179181764953 : ℝ) / 175921860444160000000) with hcase20 | hcase20
  · exact massart_bracket_20 t hcase19 hcase20
  rcases le_total t ((77978197401630868023 : ℝ) / 351843720888320000000) with hcase21 | hcase21
  · exact massart_bracket_21 t hcase20 hcase21
  rcases le_total t ((91572425720726310527 : ℝ) / 351843720888320000000) with hcase22 | hcase22
  · exact massart_bracket_22 t hcase21 hcase22
  rcases le_total t ((21483773206974350813 : ℝ) / 70368744177664000000) with hcase23 | hcase23
  · exact massart_bracket_23 t hcase22 hcase23
  rcases le_total t ((25002210415857550813 : ℝ) / 70368744177664000000) with hcase24 | hcase24
  · exact massart_bracket_24 t hcase23 hcase24
  rcases le_total t ((28520647624740750813 : ℝ) / 70368744177664000000) with hcase25 | hcase25
  · exact massart_bracket_25 t hcase24 hcase25
  rcases le_total t ((32039084833623950813 : ℝ) / 70368744177664000000) with hcase26 | hcase26
  · exact massart_bracket_26 t hcase25 hcase26
  rcases le_total t ((35557522042507150813 : ℝ) / 70368744177664000000) with hcase27 | hcase27
  · exact massart_bracket_27 t hcase26 hcase27
  rcases le_total t ((39075959251390350813 : ℝ) / 70368744177664000000) with hcase28 | hcase28
  · exact massart_bracket_28 t hcase27 hcase28
  rcases le_total t ((42594396460273550813 : ℝ) / 70368744177664000000) with hcase29 | hcase29
  · exact massart_bracket_29 t hcase28 hcase29
  rcases le_total t ((46112833669156750813 : ℝ) / 70368744177664000000) with hcase30 | hcase30
  · exact massart_bracket_30 t hcase29 hcase30
  rcases le_total t ((49631270878039950813 : ℝ) / 70368744177664000000) with hcase31 | hcase31
  · exact massart_bracket_31 t hcase30 hcase31
  rcases le_total t ((53149708086923150813 : ℝ) / 70368744177664000000) with hcase32 | hcase32
  · exact massart_bracket_32 t hcase31 hcase32
  rcases le_total t ((56668145295806350813 : ℝ) / 70368744177664000000) with hcase33 | hcase33
  · exact massart_bracket_33 t hcase32 hcase33
  rcases le_total t ((60186582504689550813 : ℝ) / 70368744177664000000) with hcase34 | hcase34
  · exact massart_bracket_34 t hcase33 hcase34
  rcases le_total t ((63705019713572750813 : ℝ) / 70368744177664000000) with hcase35 | hcase35
  · exact massart_bracket_35 t hcase34 hcase35
  rcases le_total t ((67223456922455950813 : ℝ) / 70368744177664000000) with hcase36 | hcase36
  · exact massart_bracket_36 t hcase35 hcase36
  rcases le_total t ((70741894131339150813 : ℝ) / 70368744177664000000) with hcase37 | hcase37
  · exact massart_bracket_37 t hcase36 hcase37
  rcases le_total t ((74260331340222350813 : ℝ) / 70368744177664000000) with hcase38 | hcase38
  · exact massart_bracket_38 t hcase37 hcase38
  rcases le_total t ((77778768549105550813 : ℝ) / 70368744177664000000) with hcase39 | hcase39
  · exact massart_bracket_39 t hcase38 hcase39
  rcases le_total t ((81297205757988750813 : ℝ) / 70368744177664000000) with hcase40 | hcase40
  · exact massart_bracket_40 t hcase39 hcase40
  rcases le_total t ((84815642966871950813 : ℝ) / 70368744177664000000) with hcase41 | hcase41
  · exact massart_bracket_41 t hcase40 hcase41
  rcases le_total t ((88334080175755150813 : ℝ) / 70368744177664000000) with hcase42 | hcase42
  · exact massart_bracket_42 t hcase41 hcase42
  rcases le_total t ((91852517384638350813 : ℝ) / 70368744177664000000) with hcase43 | hcase43
  · exact massart_bracket_43 t hcase42 hcase43
  rcases le_total t ((95370954593521550813 : ℝ) / 70368744177664000000) with hcase44 | hcase44
  · exact massart_bracket_44 t hcase43 hcase44
  rcases le_total t ((98889391802404750813 : ℝ) / 70368744177664000000) with hcase45 | hcase45
  · exact massart_bracket_45 t hcase44 hcase45
  rcases le_total t ((102407829011287950813 : ℝ) / 70368744177664000000) with hcase46 | hcase46
  · exact massart_bracket_46 t hcase45 hcase46
  rcases le_total t ((105926266220171150813 : ℝ) / 70368744177664000000) with hcase47 | hcase47
  · exact massart_bracket_47 t hcase46 hcase47
  rcases le_total t ((109444703429054350813 : ℝ) / 70368744177664000000) with hcase48 | hcase48
  · exact massart_bracket_48 t hcase47 hcase48
  rcases le_total t ((112963140637937550813 : ℝ) / 70368744177664000000) with hcase49 | hcase49
  · exact massart_bracket_49 t hcase48 hcase49
  rcases le_total t ((116481577846820750813 : ℝ) / 70368744177664000000) with hcase50 | hcase50
  · exact massart_bracket_50 t hcase49 hcase50
  rcases le_total t ((120000015055703950813 : ℝ) / 70368744177664000000) with hcase51 | hcase51
  · exact massart_bracket_51 t hcase50 hcase51
  rcases le_total t ((123518452264587150813 : ℝ) / 70368744177664000000) with hcase52 | hcase52
  · exact massart_bracket_52 t hcase51 hcase52
  rcases le_total t ((127036889473470350813 : ℝ) / 70368744177664000000) with hcase53 | hcase53
  · exact massart_bracket_53 t hcase52 hcase53
  rcases le_total t ((130555326682353550813 : ℝ) / 70368744177664000000) with hcase54 | hcase54
  · exact massart_bracket_54 t hcase53 hcase54
  rcases le_total t ((134073763891236750813 : ℝ) / 70368744177664000000) with hcase55 | hcase55
  · exact massart_bracket_55 t hcase54 hcase55
  rcases le_total t ((137592201100119950813 : ℝ) / 70368744177664000000) with hcase56 | hcase56
  · exact massart_bracket_56 t hcase55 hcase56
  rcases le_total t ((141110638309003150813 : ℝ) / 70368744177664000000) with hcase57 | hcase57
  · exact massart_bracket_57 t hcase56 hcase57
  rcases le_total t ((144629075517886350813 : ℝ) / 70368744177664000000) with hcase58 | hcase58
  · exact massart_bracket_58 t hcase57 hcase58
  rcases le_total t ((148147512726769550813 : ℝ) / 70368744177664000000) with hcase59 | hcase59
  · exact massart_bracket_59 t hcase58 hcase59
  rcases le_total t ((151665949935652750813 : ℝ) / 70368744177664000000) with hcase60 | hcase60
  · exact massart_bracket_60 t hcase59 hcase60
  rcases le_total t ((155184387144535950813 : ℝ) / 70368744177664000000) with hcase61 | hcase61
  · exact massart_bracket_61 t hcase60 hcase61
  rcases le_total t ((158702824353419150813 : ℝ) / 70368744177664000000) with hcase62 | hcase62
  · exact massart_bracket_62 t hcase61 hcase62
  rcases le_total t ((162221261562302350813 : ℝ) / 70368744177664000000) with hcase63 | hcase63
  · exact massart_bracket_63 t hcase62 hcase63
  rcases le_total t ((165739698771185550813 : ℝ) / 70368744177664000000) with hcase64 | hcase64
  · exact massart_bracket_64 t hcase63 hcase64
  rcases le_total t ((169258135980068750813 : ℝ) / 70368744177664000000) with hcase65 | hcase65
  · exact massart_bracket_65 t hcase64 hcase65
  rcases le_total t ((172776573188951950813 : ℝ) / 70368744177664000000) with hcase66 | hcase66
  · exact massart_bracket_66 t hcase65 hcase66
  rcases le_total t ((176295010397835150813 : ℝ) / 70368744177664000000) with hcase67 | hcase67
  · exact massart_bracket_67 t hcase66 hcase67
  rcases le_total t ((179813447606718350813 : ℝ) / 70368744177664000000) with hcase68 | hcase68
  · exact massart_bracket_68 t hcase67 hcase68
  rcases le_total t ((183331884815601550813 : ℝ) / 70368744177664000000) with hcase69 | hcase69
  · exact massart_bracket_69 t hcase68 hcase69
  rcases le_total t ((186850322024484750813 : ℝ) / 70368744177664000000) with hcase70 | hcase70
  · exact massart_bracket_70 t hcase69 hcase70
  rcases le_total t ((190368759233367950813 : ℝ) / 70368744177664000000) with hcase71 | hcase71
  · exact massart_bracket_71 t hcase70 hcase71
  rcases le_total t ((193887196442251150813 : ℝ) / 70368744177664000000) with hcase72 | hcase72
  · exact massart_bracket_72 t hcase71 hcase72
  rcases le_total t ((197405633651134350813 : ℝ) / 70368744177664000000) with hcase73 | hcase73
  · exact massart_bracket_73 t hcase72 hcase73
  rcases le_total t ((200924070860017550813 : ℝ) / 70368744177664000000) with hcase74 | hcase74
  · exact massart_bracket_74 t hcase73 hcase74
  rcases le_total t ((204442508068900750813 : ℝ) / 70368744177664000000) with hcase75 | hcase75
  · exact massart_bracket_75 t hcase74 hcase75
  rcases le_total t ((207960945277783950813 : ℝ) / 70368744177664000000) with hcase76 | hcase76
  · exact massart_bracket_76 t hcase75 hcase76
  rcases le_total t ((211479382486667150813 : ℝ) / 70368744177664000000) with hcase77 | hcase77
  · exact massart_bracket_77 t hcase76 hcase77
  rcases le_total t ((214997819695550350813 : ℝ) / 70368744177664000000) with hcase78 | hcase78
  · exact massart_bracket_78 t hcase77 hcase78
  rcases le_total t ((218516256904433550813 : ℝ) / 70368744177664000000) with hcase79 | hcase79
  · exact massart_bracket_79 t hcase78 hcase79
  rcases le_total t ((222034694113316750813 : ℝ) / 70368744177664000000) with hcase80 | hcase80
  · exact massart_bracket_80 t hcase79 hcase80
  rcases le_total t ((225553131322199950813 : ℝ) / 70368744177664000000) with hcase81 | hcase81
  · exact massart_bracket_81 t hcase80 hcase81
  rcases le_total t ((229071568531083150813 : ℝ) / 70368744177664000000) with hcase82 | hcase82
  · exact massart_bracket_82 t hcase81 hcase82
  rcases le_total t ((581035459221410642267 : ℝ) / 175921860444160000000) with hcase83 | hcase83
  · exact massart_bracket_83 t hcase82 hcase83
  rcases le_total t ((4595452568925417493 : ℝ) / 1374389534720000000) with hcase84 | hcase84
  · exact massart_bracket_84 t hcase83 hcase84
  exact massart_bracket_85 t hcase84 ht1


theorem massartDelta_neg_on_range (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ (3.37 : ℝ)) :
    (1+2*t / 3) * (massartPsi t)^2 < 4*(0.4833 : ℝ) * massartPhi t := by
  rcases le_total t (0.006 : ℝ) with h | h
  · exact massartDelta_neg_near_zero t ht0 h
  · have h' : ((3 : ℝ) / 500) ≤ t := by linarith
    have ht1' : t ≤ ((337 : ℝ) / 100) := by linarith
    exact massartDelta_neg_grid t h' ht1'



/-! ## Lemma 2, fully assembled : T(nu,t) > 0 for 0 < t <= nu

Combines the discriminant-negativity route (t <= 3.37, via massartDelta_neg_on_range +
completing the square in nu) with the case-(i) / general-diagonal route (t >= 3.37, via
massart_two_phi_sub_psi_pos locating the quadratic's vertex below t, plus a genuine
monotonicity extension of massartT_diagonal_pos's single-point diagonal bound to ALL
t >= 3.37 -- the derivative of phi(t)-psi(t)+theta / (1+2t / 3) turns out to be the clean
rational function (5000t^2-15000t-14499) / (5000(2t+3)^2), whose positive root is exactly
t0 = (3+sqrt(9+24*theta)) / 2, giving a decreasing-then-increasing shape with global minimum
at t0 -- matching massartT_diagonal_pos's own critical point exactly.
-/

private theorem massart_diag_hasDerivAt (t : ℝ) (ht : -1 < t) :
    HasDerivAt (fun t => massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t / 3))
      ((5000*t^2 - 15000*t - 14499) / (5000*(2*t+3)^2)) t := by
  have h3 : (1 : ℝ)+2*t / 3 ≠ 0 := by intro hc; nlinarith
  have h4 : (1 : ℝ)+t ≠ 0 := by linarith
  have hb3 : HasDerivAt (fun x : ℝ => (1 : ℝ)+2*x / 3) (2 / 3 : ℝ) t := by
    have : HasDerivAt (fun x : ℝ => 2*x / 3) (2 / 3 : ℝ) t := by
      have := (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
      simpa [mul_comm, mul_div_assoc] using this
    simpa using this.const_add 1
  have hc0 : HasDerivAt (fun _ : ℝ => (0.4833 : ℝ)) (0 : ℝ) t := hasDerivAt_const t (0.4833 : ℝ)
  have hderiv4 := hc0.div hb3 h3
  have hraw := ((massartPhi_hasDerivAt t ht).sub (massartPsi_hasDerivAt t ht)).add hderiv4
  have hne1 : (3 : ℝ)+2*t ≠ 0 := by intro hc; nlinarith
  have hne1' : (2 : ℝ)*t+3 ≠ 0 := by intro hc; nlinarith
  have heq : (t^3 / ((3+2*t)^2*(1+t)) - (-(1 / (1+t)) + 1 / (1+2*t / 3))
      + (0 * (1+2*t / 3) - 0.4833*(2 / 3)) / (1+2*t / 3)^2)
      = (5000*t^2 - 15000*t - 14499) / (5000*(2*t+3)^2) := by
    have h2t3 : (1 : ℝ) + 2*t / 3 = (2*t+3) / 3 := by ring
    have h32t : ((3 : ℝ)+2*t)^2 = (2*t+3)^2 := by ring
    rw [h2t3, h32t]
    set D := (2 : ℝ)*t + 3 with hDdef
    have hDne : D ≠ 0 := by rw [hDdef]; intro hc; apply hne1; linarith
    have hDsqne : D^2 ≠ 0 := pow_ne_zero 2 hDne
    have key : (t^3 / (D^2*(1+t)) - (-(1 / (1+t)) + 1 / (D / 3))
        + (0 * (D / 3) - 0.4833*(2 / 3)) / (D / 3)^2) * (5000*D^2*(1+t))
        = ((5000*t^2 - 15000*t - 14499) / (5000*D^2)) * (5000*D^2*(1+t)) := by
      have hD3 : (D / 3 : ℝ) ≠ 0 := by
        intro hc; apply hDne; linarith [(div_eq_zero_iff.mp hc)]
      field_simp
      rw [hDdef]
      ring
    have hcommon : (5000*D^2*(1+t) : ℝ) ≠ 0 := by positivity
    exact mul_right_cancel₀ hcommon key
  rw [heq] at hraw
  exact hraw


private theorem massartPhi_strictMonoOn : StrictMonoOn massartPhi (Set.Ici (0 : ℝ)) := by
  have hcont : ContinuousOn massartPhi (Set.Ici (0 : ℝ)) := by
    intro x hx; simp only [Set.mem_Ici] at hx
    exact (massartPhi_hasDerivAt x (by linarith)).continuousAt.continuousWithinAt
  have hderiv_pos : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv massartPhi x := by
    rw [interior_Ici]; intro x hx; simp only [Set.mem_Ioi] at hx
    have hd := massartPhi_hasDerivAt x (by linarith)
    rw [hd.deriv]; positivity
  exact strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hderiv_pos

theorem massartPhi_pos (t : ℝ) (ht : 0 < t) : 0 < massartPhi t := by
  have h0 : massartPhi 0 = 0 := by simp [massartPhi]
  have := massartPhi_strictMonoOn (Set.self_mem_Ici) (Set.mem_Ici.mpr ht.le) ht
  linarith [h0]

private noncomputable def massartT0 : ℝ := (3 + Real.sqrt (9+24*(0.4833 : ℝ))) / 2

private theorem massartT0_pos : (0 : ℝ) < massartT0 := by
  unfold massartT0
  have : (0 : ℝ) ≤ Real.sqrt (9+24*(0.4833 : ℝ)) := Real.sqrt_nonneg _
  linarith

private theorem massartT0_eq : (5000 : ℝ)*massartT0^2 - 15000*massartT0 - 14499 = 0 := by
  unfold massartT0
  have hnn : (0 : ℝ) ≤ 9+24*(0.4833 : ℝ) := by norm_num
  have hsq : (Real.sqrt (9+24*(0.4833 : ℝ)))^2 = 9+24*(0.4833 : ℝ) := Real.sq_sqrt hnn
  nlinarith [hsq]

private theorem massartT0_gt_337 : (3.37 : ℝ) < massartT0 := by
  unfold massartT0
  have hsqrt : (4.5386332 : ℝ) ≤ Real.sqrt (9+24*(0.4833 : ℝ)) := by
    rw [show (9+24*(0.4833 : ℝ)) = 20.5992 by norm_num]
    rw [show (4.5386332 : ℝ) = Real.sqrt (4.5386332^2) by rw [Real.sqrt_sq]; norm_num]
    apply Real.sqrt_le_sqrt; norm_num
  linarith

private theorem massart_diag_deriv_sign (t : ℝ) (_ht : (3.37 : ℝ) ≤ t) :
    (5000*t^2 - 15000*t - 14499 : ℝ) = (t - massartT0) * (5000*(t+massartT0) - 15000) := by
  have h := massartT0_eq
  nlinarith [h]

private theorem massart_diag_deriv_nonpos_of_le (t : ℝ) (ht0 : (3.37 : ℝ) ≤ t) (ht1 : t ≤ massartT0)
  :
    (5000*t^2 - 15000*t - 14499 : ℝ) ≤ 0 := by
  rw [massart_diag_deriv_sign t ht0]
  have h1 : t - massartT0 ≤ 0 := by linarith
  have h2 : (0 : ℝ) ≤ 5000*(t+massartT0) - 15000 := by
    nlinarith [massartT0_gt_337]
  nlinarith [mul_nonneg (neg_nonneg.mpr h1) h2]

private theorem massart_diag_deriv_nonneg_of_ge (t : ℝ) (ht0 : massartT0 ≤ t) :
    (0 : ℝ) ≤ 5000*t^2 - 15000*t - 14499 := by
  have ht0' : (3.37 : ℝ) ≤ t := le_trans massartT0_gt_337.le ht0
  rw [massart_diag_deriv_sign t ht0']
  have h1 : (0 : ℝ) ≤ t - massartT0 := by linarith
  have h2 : (0 : ℝ) ≤ 5000*(t+massartT0) - 15000 := by
    nlinarith [massartT0_gt_337]
  exact mul_nonneg h1 h2


private theorem massart_diag_antitoneOn :
    AntitoneOn (fun t => massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t / 3))
      (Set.Icc (3.37 : ℝ) massartT0) := by
  have hcont : ContinuousOn (fun t => massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t / 3))
      (Set.Icc (3.37 : ℝ) massartT0) := by
    intro x hx; simp only [Set.mem_Icc] at hx
    exact (massart_diag_hasDerivAt x (by linarith)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t => massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t /
    3))
      (Set.Ioo (3.37 : ℝ) massartT0) := by
    intro x hx; simp only [Set.mem_Ioo] at hx
    exact (massart_diag_hasDerivAt x (by linarith)).differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ x ∈ interior (Set.Icc (3.37 : ℝ) massartT0),
      deriv (fun t => massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t / 3)) x ≤ 0 := by
    rw [interior_Icc]; intro x hx; simp only [Set.mem_Ioo] at hx
    have hd := massart_diag_hasDerivAt x (by linarith)
    rw [hd.deriv]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact massart_diag_deriv_nonpos_of_le x hx.1.le hx.2.le
    · positivity
  exact antitoneOn_of_deriv_nonpos (convex_Icc (3.37 : ℝ) massartT0) hcont
    (by rw [interior_Icc]; exact hdiff) hderiv_nonpos

private theorem massart_diag_monotoneOn :
    MonotoneOn (fun t => massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t / 3))
      (Set.Ici massartT0) := by
  have hcont : ContinuousOn (fun t => massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t / 3))
      (Set.Ici massartT0) := by
    intro x hx; simp only [Set.mem_Ici] at hx
    exact (massart_diag_hasDerivAt x (by linarith [massartT0_pos])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t => massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t /
    3))
      (Set.Ioi massartT0) := by
    intro x hx; simp only [Set.mem_Ioi] at hx
    exact (massart_diag_hasDerivAt x (by linarith
      [massartT0_pos])).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ici massartT0),
      0 ≤ deriv (fun t => massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t / 3)) x := by
    rw [interior_Ici]; intro x hx; simp only [Set.mem_Ioi] at hx
    have hd := massart_diag_hasDerivAt x (by linarith [massartT0_pos])
    rw [hd.deriv]
    apply div_nonneg
    · exact massart_diag_deriv_nonneg_of_ge x hx.le
    · positivity
  exact monotoneOn_of_deriv_nonneg (convex_Ici massartT0) hcont
    (by rw [interior_Ici]; exact hdiff) hderiv_nonneg

private theorem massart_diag_t0_pos :
    (0 : ℝ) < massartPhi massartT0 - massartPsi massartT0 + (0.4833 : ℝ) / (1+2*massartT0 / 3) := by
  obtain ⟨t0', ht0'eq, ht0'pos⟩ := massartT_diagonal_pos
  have heq : t0' = massartT0 := by rw [ht0'eq]; unfold massartT0; rfl
  rw [heq] at ht0'pos
  have hTeq : massartT massartT0 massartT0
      = massartT0^2 * (massartPhi massartT0 - massartPsi massartT0
        + (0.4833 : ℝ) / (1+2*massartT0 / 3)) := by unfold massartT; ring
  rw [hTeq] at ht0'pos
  have hpos : (0 : ℝ) < massartT0^2 := by nlinarith [massartT0_pos]
  exact (mul_pos_iff_of_pos_left hpos).mp ht0'pos

theorem massart_T_diag_pos_general (t : ℝ) (ht : (3.37 : ℝ) ≤ t) :
    (0 : ℝ) < massartT t t := by
  have hdiag : (0 : ℝ) < massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t / 3) := by
    rcases le_total t massartT0 with h | h
    · have := massart_diag_antitoneOn (Set.mem_Icc.mpr ⟨ht, h⟩) (Set.mem_Icc.mpr
      ⟨massartT0_gt_337.le, le_refl _⟩) h
      linarith [massart_diag_t0_pos, this]
    · have := massart_diag_monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
      linarith [massart_diag_t0_pos, this]
  have hTeq : massartT t t = t^2 * (massartPhi t - massartPsi t + (0.4833 : ℝ) / (1+2*t / 3)) := by
    unfold massartT; ring
  rw [hTeq]
  have ht2 : (0 : ℝ) < t^2 := by nlinarith
  exact mul_pos ht2 hdiag

theorem massart_lemma2b_ge337 (nu t : ℝ) (ht0 : (3.37 : ℝ) ≤ t) (htnu : t ≤ nu) :
    (0 : ℝ) < massartT nu t := by
  have hphi_pos : (0 : ℝ) < massartPhi t := by
    have h337 : (0 : ℝ) < (3.37 : ℝ) := by norm_num
    exact massartPhi_pos t (lt_of_lt_of_le h337 ht0)
  have hTtt_pos := massart_T_diag_pos_general t ht0
  have hcasei := massart_two_phi_sub_psi_pos t ht0
  have hdiff_eq : massartT nu t - massartT t t = (nu - t) * (massartPhi t * (nu+t) - massartPsi t *
    t) := by
    unfold massartT; ring
  have hnnu : (0 : ℝ) ≤ nu - t := by linarith
  have hfactor2 : (0 : ℝ) < massartPhi t * (nu+t) - massartPsi t * t := by
    have h1 : massartPhi t * (2*t) ≤ massartPhi t * (nu+t) := by nlinarith [hphi_pos]
    have h2 : massartPsi t * t < massartPhi t * (2*t) := by nlinarith [hcasei]
    linarith
  have hnn : (0 : ℝ) ≤ (nu - t) * (massartPhi t * (nu+t) - massartPsi t * t) :=
    mul_nonneg hnnu hfactor2.le
  linarith [hdiff_eq, hnn, hTtt_pos]

theorem massart_lemma2b_le337 (nu t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ (3.37 : ℝ)) :
    (0 : ℝ) < massartT nu t := by
  have hphi_pos := massartPhi_pos t ht0
  have hdelta := massartDelta_neg_on_range t ht0 ht1
  have h23 : (0 : ℝ) < 1 + 2*t / 3 := by linarith
  have hTeq : massartT nu t = massartPhi t * (nu - t*massartPsi t / (2*massartPhi t))^2
      + (t^2*(4*(0.4833 : ℝ)*massartPhi t - (1+2*t / 3)*(massartPsi t)^2))
        / (4*massartPhi t*(1+2*t / 3)) := by
    unfold massartT
    field_simp
    ring
  rw [hTeq]
  have hsq : (0 : ℝ) ≤ massartPhi t * (nu - t*massartPsi t / (2*massartPhi t))^2 := by positivity
  have hrem : (0 : ℝ) < (t^2*(4*(0.4833 : ℝ)*massartPhi t - (1+2*t / 3)*(massartPsi t)^2))
      / (4*massartPhi t*(1+2*t / 3)) := by
    apply div_pos
    · have ht2 : (0 : ℝ) < t^2 := by positivity
      nlinarith [hdelta, ht2]
    · positivity
  linarith [hsq, hrem]


/-- **Massart's Lemma 2**, fully assembled : `T(ν,t) > 0` for all `0 < t ≤ ν`. Combines the
discriminant-negativity route (`t ≤ 3.37`, via `massartDelta_neg_on_range` + completing the
square in `ν`) with the case-(i) / general-diagonal route (`t ≥ 3.37`, via
`massart_two_phi_sub_psi_pos` locating the quadratic's vertex below `t`, plus
`massart_T_diag_pos_general` for the diagonal value). -/
theorem massart_lemma2 (nu t : ℝ) (ht0 : 0 < t) (htnu : t ≤ nu) :
    (0 : ℝ) < massartT nu t := by
  rcases le_total t (3.37 : ℝ) with h | h
  · exact massart_lemma2b_le337 nu t ht0 h
  · exact massart_lemma2b_ge337 nu t h htnu

end SteinGate

