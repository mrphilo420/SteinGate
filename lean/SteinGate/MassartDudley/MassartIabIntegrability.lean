/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart/Dudley Lemma 1.41's integrals: integrability, and `MassartIabDerivHyp` proved

**Continues `MassartLemma141.lean` directly.** That file's own docstring names the two genuine
analytic facts it left as hypotheses rather than proving from scratch: (1) `IntervalIntegrable`
for `massartIabIntegrand a b lam` on `(0,1)` (used as an explicit hypothesis by
`massartIab_succ`/`massartIab_claim_i`/`massartIab_claim_ii'`/`massartIab_claim_iii`), and (2) the
differentiation-under-the-integral-sign fact `MassartIabDerivHyp` itself (`F_{a,b}'(λ) =
-λ·F_{a+1,b+1}(λ)`, used by `massartIab_claim_ii`/`massartIab_claim_iii`). This file closes both,
for any `a b : ℕ` and any `lam ≠ 0`.

**Why `lam ≠ 0` is essential, not just convenient.** At `lam = 0` the integrand's exponential
factor is identically `1`, leaving the bare singular weight `u^{-a-1/2}(1-u)^{-b-1/2}`, which is
**not** Lebesgue-integrable on `(0,1)` for `a ≥ 1` or `b ≥ 1` (e.g. `u^{-3/2}` diverges at `0`).
The whole convergence argument below rests on the exponential's decay beating the polynomial
singularity, which needs a genuine `-λ²/(2u(1-u)) → -∞` term, i.e. `λ ≠ 0`.

**The integrability argument** (`massartIabIntegrand_intervalIntegrable`). The integrand, evaluated
literally at `u = 0` or `u = 1`, is already `0` by `Real.rpow`'s own junk-value convention
(`0^{negative} = 0`, and the relevant exponents `-(a:ℝ)-1/2` etc. are never `0`) — this was already
observed and used in `massartIabIntegrand_succ`'s endpoint cases. So it suffices to show the
integrand is *continuous* on the closed interval `[0,1]` (with its own literal endpoint values),
then invoke `ContinuousOn.intervalIntegrable`. Continuity on the open interval `(0,1)` is routine
(rpow/exp composition, away from the singular points). The genuine content is continuity *at* the
endpoints, i.e. `Tendsto (massartIabIntegrand a b lam) (𝓝[>] 0) (𝓝 0)` (and the mirror statement at
`1`, via the existing reflection symmetry `massartIabIntegrand_reflect`): a classical
"exponential beats polynomial" squeeze argument. Substituting `t := u⁻¹` turns the claim into
Mathlib's own `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` (`x^s · exp(-b·x) → 0` as `x → ∞`),
giving a general reusable fact (`tendsto_rpow_mul_exp_neg_div_nhdsGT_zero`) not specific to this
integrand's exact shape. Splitting `(0,1)` at `1/2`, a global pointwise bound
(`massartIabIntegrand_le_of_lt_half`, valid for `u ≤ 1/2`) squeezes the integrand between `0` and
this decaying majorant, closing the tendsto-to-zero claim at `u = 0` via the ordinary squeeze
theorem; the `u = 1` case follows by composing with the reflection identity rather than repeating
the argument.

**The differentiation argument** (`massartIabDerivHyp_holds`). Mathlib's
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` differentiates a parametrized
interval integral given: the base point's integrability (closed above), a genuine pointwise
derivative formula valid on a parameter-neighborhood `s`, and a uniform integrable bound on that
neighborhood. The pointwise derivative
(`massartIabIntegrand_hasDerivAt_lam`: `∂/∂λ [massartIabIntegrand a b λ u] = -λ ·
massartIabIntegrand (a+1) (b+1) λ u`, for `u ∈ (0,1)`) is ordinary product/chain-rule calculus on
`exp(-λ²/(2u(1-u)))`. The uniform bound needs `s` to stay bounded away from `0` (else the
integrability argument above breaks down exactly as noted); taking `s` to be an interval of radius
`|lam|/2` around `lam` keeps every `x ∈ s` satisfying `|lam|/2 ≤ |x| ≤ 3|lam|/2`, and since
`exp(-x²/(2u(1-u)))` is monotone *decreasing* in `x²` for fixed `u`
(`massartIabIntegrand_le_of_ge_abs`), the majorant `Λ · massartIabIntegrand (a+1) (b+1) (|lam|/2)
u` (itself integrable by the same lemma, instantiated at the nonzero parameter `|lam|/2`) dominates
`‖F' x u‖` uniformly across `s`. At the single endpoint `u = 1` inside the domination bound's own
domain `Ioc 0 1`, both sides of the bound are exactly `0` (the junk-convention fact again), so no
separate a.e.-exclusion is needed there; the differentiability hypothesis, in contrast, genuinely
only holds for `u < 1` (the algebraic identity divides by `u(1-u)`), so it is stated as an a.e.
fact excluding the single (measure-zero) point `u = 1`.

**Downstream effect**: `massartIab_claim_ii`/`massartIab_claim_iii` in `MassartLemma141.lean` no
longer need `MassartIabDerivHyp`/`IntervalIntegrable` as *named hypotheses* — every non-`heq`
hypothesis those two theorems still took is now a citable, kernel-proved fact rather than an
assumption. `massartIab_claim_i`/`massartIab_claim_ii'` still take their `IntervalIntegrable`
hypotheses explicitly (a caller can now discharge them via
`massartIabIntegrand_intervalIntegrable` given `lam ≠ 0`, but the theorems themselves were left
unchanged to avoid adding a new `lam ≠ 0` hypothesis that wasn't there before).

**Reference.** Same source as `MassartLemma141.lean`: R.M. Dudley, *Uniform Central Limit
Theorems* (2nd ed.), §1.5, Lemma 1.41.
-/
import Mathlib
import SteinGate.MassartDudley.MassartLemma141

namespace SteinGate

open Real Filter Topology Set MeasureTheory intervalIntegral

/-- **General decay fact**: `u^s · exp(-c/u) → 0` as `u → 0⁺`, for any real exponent `s` and any
`c > 0` — the classical "exponential beats any power" fact, obtained from Mathlib's
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` via the substitution `t := u⁻¹`. -/
theorem tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (s c : ℝ) (hc : 0 < c) :
    Tendsto (fun u : ℝ => u ^ s * Real.exp (-c / u)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun u : ℝ => u⁻¹) (𝓝[>] (0:ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hkey := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s) c hc
  have hcomp := hkey.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Set.mem_Ioi] at hu
  simp only [Function.comp_apply]
  rw [Real.inv_rpow hu.le, Real.rpow_neg hu.le]
  congr 1
  rw [inv_inv]

/-- **Pointwise majorant valid for `u ≤ 1/2`**: bounding `(1-u)^{-b-1/2}` by its value at `u = 1/2`
and `exp(-λ²/(2u(1-u)))` by `exp(-λ²/(2u))` (since `2u(1-u) ≤ 2u`), the integrand is dominated by a
function whose only `u`-dependence through the singularity is the classical
`u^s · exp(-c/u)` shape. -/
theorem massartIabIntegrand_le_of_lt_half (a b : ℕ) (lam : ℝ) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u ≤ 1/2) :
    massartIabIntegrand a b lam u
      ≤ (1/2 : ℝ) ^ (-(b:ℝ) - 1/2) * (u ^ (-(a:ℝ) - 1/2) * Real.exp (-(lam^2/2) / u)) := by
  unfold massartIabIntegrand
  have h1u_mem : (1:ℝ) - u ∈ Set.Icc (1/2 : ℝ) 1 := by constructor <;> linarith
  have hbound2 : (1 - u) ^ (-(b:ℝ) - 1/2) ≤ (1/2 : ℝ) ^ (-(b:ℝ) - 1/2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h1u_mem.1
      (by linarith [Nat.cast_nonneg (α := ℝ) b] : -(b:ℝ) - 1/2 ≤ 0)
  have h2u1u_pos : 0 < 2 * u * (1 - u) := by nlinarith
  have h2u1u_le : 2 * u * (1 - u) ≤ 2 * u := by nlinarith
  have hlam2_nonneg : (0:ℝ) ≤ lam ^ 2 := sq_nonneg lam
  have hdiv : lam ^ 2 / (2 * u) ≤ lam ^ 2 / (2 * u * (1 - u)) :=
    div_le_div_of_nonneg_left hlam2_nonneg h2u1u_pos h2u1u_le
  have hexp_bound : Real.exp (-(lam^2) / (2 * u * (1-u))) ≤ Real.exp (-(lam^2/2)/u) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    apply neg_le_neg
    have heq1 : lam ^ 2 / 2 / u = lam ^ 2 / (2 * u) := by ring
    rw [heq1]
    exact hdiv
  have hpow_nonneg : (0:ℝ) ≤ u ^ (-(a:ℝ) - 1/2) := Real.rpow_nonneg hu0.le _
  calc u ^ (-(a:ℝ) - 1/2) * (1 - u) ^ (-(b:ℝ) - 1/2) * Real.exp (-(lam ^ 2) / (2 * u * (1 - u)))
      ≤ u ^ (-(a:ℝ) - 1/2) * (1/2:ℝ) ^ (-(b:ℝ) - 1/2) * Real.exp (-(lam^2/2)/u) := by
        gcongr
  _ = (1/2:ℝ) ^ (-(b:ℝ) - 1/2) * (u ^ (-(a:ℝ) - 1/2) * Real.exp (-(lam^2/2)/u)) := by ring

theorem massartIabIntegrand_nonneg (a b : ℕ) (lam : ℝ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    0 ≤ massartIabIntegrand a b lam u := by
  unfold massartIabIntegrand
  have h1 : (0:ℝ) ≤ u ^ (-(a:ℝ) - 1/2) := Real.rpow_nonneg hu0.le _
  have h2 : (0:ℝ) ≤ (1 - u) ^ (-(b:ℝ) - 1/2) := Real.rpow_nonneg (by linarith) _
  have h3 : (0:ℝ) ≤ Real.exp (-(lam ^ 2) / (2 * u * (1 - u))) := (Real.exp_pos _).le
  positivity

/-- **The integrand vanishes at `u → 0⁺`.** Squeeze between `0` and the decaying majorant
`massartIabIntegrand_le_of_lt_half` supplies. -/
theorem massartIabIntegrand_tendsto_zero_right (a b : ℕ) (lam : ℝ) (hlam : lam ≠ 0) :
    Tendsto (massartIabIntegrand a b lam) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : (0:ℝ) < lam ^ 2 / 2 := by positivity
  have hg : Tendsto (fun u : ℝ => (1/2 : ℝ) ^ (-(b:ℝ) - 1/2) *
      (u ^ (-(a:ℝ) - 1/2) * Real.exp (-(lam^2/2) / u))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hbase := tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (-(a:ℝ) - 1/2) (lam^2/2) hc
    have := hbase.const_mul ((1/2 : ℝ) ^ (-(b:ℝ) - 1/2))
    simpa using this
  have hlt_half : ∀ᶠ u in 𝓝[>] (0:ℝ), u < 1/2 :=
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
  · filter_upwards [self_mem_nhdsWithin, hlt_half] with u hu hu2
    simp only [Set.mem_Ioi] at hu
    exact massartIabIntegrand_nonneg a b lam u hu (by linarith)
  · filter_upwards [self_mem_nhdsWithin, hlt_half] with u hu hu2
    simp only [Set.mem_Ioi] at hu
    exact massartIabIntegrand_le_of_lt_half a b lam u hu (by linarith)

theorem tendsto_one_sub_nhdsWithin_Iio_one :
    Tendsto (fun w : ℝ => (1:ℝ) - w) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous (fun w : ℝ => (1:ℝ) - w) := continuous_const.sub continuous_id
    have := hc.tendsto (1:ℝ)
    simp only [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [Set.mem_Iio] at hw
    simp only [Set.mem_Ioi]
    linarith

/-- **The integrand vanishes at `u → 1⁻`**, via reflection rather than repeating the squeeze. -/
theorem massartIabIntegrand_tendsto_zero_left (a b : ℕ) (lam : ℝ) (hlam : lam ≠ 0) :
    Tendsto (massartIabIntegrand a b lam) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hcongr : (massartIabIntegrand a b lam) =ᶠ[𝓝[<] (1:ℝ)]
      (fun w => massartIabIntegrand b a lam (1 - w)) := by
    filter_upwards with w
    exact (massartIabIntegrand_reflect b a lam w).symm
  rw [Filter.tendsto_congr' hcongr]
  exact (massartIabIntegrand_tendsto_zero_right b a lam hlam).comp
    tendsto_one_sub_nhdsWithin_Iio_one

/-- The integrand's literal value at `u = 0` is `0`, by `Real.rpow`'s junk-value convention
(`0^{negative} = 0`), not a redefinition — already implicit in `massartIabIntegrand_succ`'s
endpoint case, stated here as its own reusable fact. -/
theorem massartIabIntegrand_eq_zero_at_zero (a b : ℕ) (lam : ℝ) :
    massartIabIntegrand a b lam 0 = 0 := by
  unfold massartIabIntegrand
  have hexp : -((a:ℝ)) - 1/2 ≠ 0 := by
    have := Nat.cast_nonneg (α := ℝ) a; intro h; linarith
  rw [Real.zero_rpow hexp]; ring

theorem massartIabIntegrand_eq_zero_at_one (a b : ℕ) (lam : ℝ) :
    massartIabIntegrand a b lam 1 = 0 := by
  have h := massartIabIntegrand_reflect a b lam 0
  simp only [sub_zero] at h
  rw [h]
  exact massartIabIntegrand_eq_zero_at_zero b a lam

theorem massartIabIntegrand_continuousOn_openInterval (a b : ℕ) (lam : ℝ) :
    ContinuousOn (massartIabIntegrand a b lam) (Set.Ioo (0:ℝ) 1) := by
  unfold massartIabIntegrand
  apply ContinuousOn.mul
  apply ContinuousOn.mul
  · intro u hu
    exact (Real.continuousAt_rpow_const u _ (Or.inl hu.1.ne')).continuousWithinAt
  · have hc : ContinuousOn (fun u : ℝ => (1:ℝ) - u) (Set.Ioo (0:ℝ) 1) :=
      (continuous_const.sub continuous_id).continuousOn
    intro u hu
    have h1u : (1:ℝ) - u ≠ 0 := by
      simp only [Set.mem_Ioo] at hu; linarith [hu.2]
    exact (Real.continuousAt_rpow_const (1 - u) _ (Or.inl h1u)).continuousWithinAt.comp
      (hc u hu) (Set.mapsTo_univ _ _)
  · apply Real.continuous_exp.comp_continuousOn
    have hnum : ContinuousOn (fun _ : ℝ => -(lam ^ 2)) (Set.Ioo (0:ℝ) 1) := continuousOn_const
    have hden : ContinuousOn (fun u : ℝ => 2 * u * (1 - u)) (Set.Ioo (0:ℝ) 1) :=
      (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id) |>.continuousOn
    apply hnum.div hden
    intro u hu
    simp only [Set.mem_Ioo] at hu
    have : (0:ℝ) < 2 * u * (1 - u) := by nlinarith [hu.1, hu.2]
    exact this.ne'

theorem massartIabIntegrand_continuousWithinAt_zero (a b : ℕ) (lam : ℝ) (hlam : lam ≠ 0) :
    ContinuousWithinAt (massartIabIntegrand a b lam) (Set.Icc (0:ℝ) 1) 0 := by
  have h1 : ContinuousWithinAt (massartIabIntegrand a b lam) (Set.Ioi (0:ℝ)) 0 := by
    unfold ContinuousWithinAt
    rw [massartIabIntegrand_eq_zero_at_zero]
    exact massartIabIntegrand_tendsto_zero_right a b lam hlam
  have h2 : ContinuousWithinAt (massartIabIntegrand a b lam) (Set.Ici (0:ℝ)) 0 :=
    continuousWithinAt_Ioi_iff_Ici.mp h1
  exact h2.mono (fun y hy => hy.1)

theorem massartIabIntegrand_continuousWithinAt_one (a b : ℕ) (lam : ℝ) (hlam : lam ≠ 0) :
    ContinuousWithinAt (massartIabIntegrand a b lam) (Set.Icc (0:ℝ) 1) 1 := by
  have h1 : ContinuousWithinAt (massartIabIntegrand a b lam) (Set.Iio (1:ℝ)) 1 := by
    unfold ContinuousWithinAt
    rw [massartIabIntegrand_eq_zero_at_one]
    exact massartIabIntegrand_tendsto_zero_left a b lam hlam
  have h2 : ContinuousWithinAt (massartIabIntegrand a b lam) (Set.Iic (1:ℝ)) 1 :=
    continuousWithinAt_Iio_iff_Iic.mp h1
  exact h2.mono (fun y hy => hy.2)

/-- **The integrand is continuous on the whole closed interval `[0,1]`**, its own literal
endpoint values (junk-convention `0`) included. -/
theorem massartIabIntegrand_continuousOn_Icc (a b : ℕ) (lam : ℝ) (hlam : lam ≠ 0) :
    ContinuousOn (massartIabIntegrand a b lam) (Set.Icc (0:ℝ) 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0]
    exact massartIabIntegrand_continuousWithinAt_zero a b lam hlam
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1
  · rw [hx1]
    exact massartIabIntegrand_continuousWithinAt_one a b lam hlam
  · have hxIoo : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx0, hx1⟩
    have hcont : ContinuousAt (massartIabIntegrand a b lam) x :=
      (massartIabIntegrand_continuousOn_openInterval a b lam).continuousAt
        (isOpen_Ioo.mem_nhds hxIoo)
    exact hcont.continuousWithinAt

/-- **The genuine analytic fact this file was built for, half one**: `massartIabIntegrand a b lam`
is `IntervalIntegrable` on `(0,1)` for any `a b : ℕ` and any `lam ≠ 0`. This discharges every
`IntervalIntegrable` hypothesis `MassartLemma141.lean`'s recursion/claims carry. -/
theorem massartIabIntegrand_intervalIntegrable (a b : ℕ) (lam : ℝ) (hlam : lam ≠ 0) :
    IntervalIntegrable (massartIabIntegrand a b lam) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact massartIabIntegrand_continuousOn_Icc a b lam hlam

/-- **The pointwise derivative in `lam`, for `u` strictly inside `(0,1)`**: ordinary product/chain
rule differentiation of `exp(-λ²/(2u(1-u)))`, which shifts the singular exponents by `+1,+1` in the
result — exactly the `massartIabIntegrand (a+1) (b+1)` shape. -/
theorem massartIabIntegrand_hasDerivAt_lam (a b : ℕ) (u lam : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun l => massartIabIntegrand a b l u)
      (-lam * massartIabIntegrand (a+1) (b+1) lam u) lam := by
  have hc : (0:ℝ) < u * (1 - u) := by nlinarith
  have h1 : HasDerivAt (fun l : ℝ => -(l^2) / (2 * u * (1-u)))
      (-(2*lam) / (2 * u * (1-u))) lam := by
    have hp := (hasDerivAt_pow 2 lam).neg.div_const (2 * u * (1-u))
    simpa using hp
  have h2 : HasDerivAt (fun l : ℝ => Real.exp (-(l^2) / (2*u*(1-u))))
      (Real.exp (-(lam^2) / (2*u*(1-u))) * (-(2*lam) / (2*u*(1-u)))) lam := h1.exp
  have h3 := h2.const_mul (u ^ (-(a:ℝ) - 1/2) * (1-u) ^ (-(b:ℝ) - 1/2))
  have heq : u ^ (-(a:ℝ) - 1/2) * (1-u) ^ (-(b:ℝ) - 1/2) *
      (Real.exp (-(lam^2) / (2*u*(1-u))) * (-(2*lam) / (2*u*(1-u))))
      = -lam * massartIabIntegrand (a+1) (b+1) lam u := by
    unfold massartIabIntegrand
    push_cast
    have hu_ne : u ≠ 0 := hu0.ne'
    have h1u_ne : (1:ℝ) - u ≠ 0 := by linarith
    have hpow_a : u ^ (-(a:ℝ) - 1/2) = u ^ (-((a:ℝ)+1) - 1/2) * u := by
      have hexp_eq : -(a:ℝ) - 1/2 = (-((a:ℝ)+1) - 1/2) + 1 := by ring
      rw [hexp_eq, Real.rpow_add hu0, Real.rpow_one]
    have hpow_b : (1-u) ^ (-(b:ℝ) - 1/2) = (1-u) ^ (-((b:ℝ)+1) - 1/2) * (1-u) := by
      have hexp_eq : -(b:ℝ) - 1/2 = (-((b:ℝ)+1) - 1/2) + 1 := by ring
      rw [hexp_eq, Real.rpow_add (by linarith : (0:ℝ) < 1 - u), Real.rpow_one]
    rw [hpow_a, hpow_b]
    field_simp
  rw [← heq]
  exact h3

/-- **Monotonicity in `|lam|`**: `exp(-λ²/(2u(1-u)))` decreases as `λ²` increases, for fixed
`u ∈ (0,1)` — the fact turning "stay bounded away from `0`" into a genuine uniform domination
bound over a whole neighborhood of parameters. -/
theorem massartIabIntegrand_le_of_ge_abs (a b : ℕ) (lam lam0 : ℝ) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (hlam0 : 0 < lam0) (hge : lam0 ≤ |lam|) :
    massartIabIntegrand a b lam u ≤ massartIabIntegrand a b lam0 u := by
  unfold massartIabIntegrand
  have hc : (0:ℝ) < 2 * u * (1-u) := by nlinarith
  have hsq : lam0 ^ 2 ≤ lam ^ 2 := by
    rw [← sq_abs lam]
    exact pow_le_pow_left₀ hlam0.le hge 2
  gcongr

/-- **The genuine analytic fact this file was built for, half two**: `MassartIabDerivHyp` holds
unconditionally for `lam ≠ 0` — differentiation under the integral sign, via Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, using the pointwise derivative and the
integrability lemma above (the latter twice: once at `lam` itself, once at the domination
neighborhood's nearest-to-zero point `|lam|/2`). -/
theorem massartIabDerivHyp_holds (a b : ℕ) (lam : ℝ) (hlam : lam ≠ 0) :
    MassartIabDerivHyp a b lam := by
  unfold MassartIabDerivHyp
  have hlamabs_pos : 0 < |lam| := abs_pos.mpr hlam
  set lam0 : ℝ := |lam| / 2 with hlam0_def
  have hlam0_pos : 0 < lam0 := by positivity
  set Λ : ℝ := 3 * |lam| / 2 with hΛ_def
  set s : Set ℝ := Set.Ioo (lam - lam0) (lam + lam0) with hs_def
  have hlam_mem : lam ∈ s := by
    constructor <;> nlinarith
  have hs_nhds : s ∈ 𝓝 lam := isOpen_Ioo.mem_nhds hlam_mem
  have hx_bounds : ∀ x ∈ s, lam0 ≤ |x| ∧ |x| ≤ Λ := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hdist : |x - lam| < lam0 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    constructor
    · have hkey := abs_sub_abs_le_abs_sub lam x
      have habs_eq : |lam - x| = |x - lam| := abs_sub_comm lam x
      rw [habs_eq] at hkey
      linarith
    · have hkey := abs_sub_abs_le_abs_sub x lam
      linarith
  have hx_ne : ∀ x ∈ s, x ≠ 0 := by
    intro x hx hx0
    have hbound := (hx_bounds x hx).1
    rw [hx0, abs_zero] at hbound
    linarith
  set F : ℝ → ℝ → ℝ := fun x u => massartIabIntegrand a b x u with hF_def
  set F' : ℝ → ℝ → ℝ := fun x u => -x * massartIabIntegrand (a+1) (b+1) x u with hF'_def
  set bound : ℝ → ℝ := fun u => Λ * massartIabIntegrand (a+1) (b+1) lam0 u with hbound_def
  have huIoc : Set.uIoc (0:ℝ) 1 = Set.Ioc (0:ℝ) 1 := Set.uIoc_of_le (by norm_num)
  have hF_meas : ∀ᶠ x in 𝓝 lam, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc (0:ℝ) 1)) := by
    filter_upwards [hs_nhds] with x hx
    rw [huIoc]
    exact ((massartIabIntegrand_continuousOn_Icc a b x (hx_ne x hx)).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F lam) volume 0 1 :=
    massartIabIntegrand_intervalIntegrable a b lam hlam
  have hF'_meas : AEStronglyMeasurable (F' lam) (volume.restrict (Set.uIoc (0:ℝ) 1)) := by
    rw [huIoc]
    have hcont : ContinuousOn (F' lam) (Set.Icc (0:ℝ) 1) := by
      apply ContinuousOn.mul continuousOn_const
      exact massartIabIntegrand_continuousOn_Icc (a+1) (b+1) lam hlam
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound_integrable : IntervalIntegrable bound volume 0 1 :=
    (massartIabIntegrand_intervalIntegrable (a+1) (b+1) lam0 hlam0_pos.ne').const_mul Λ
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0:ℝ) 1 → ∀ x ∈ s, ‖F' x t‖ ≤ bound t := by
    rw [huIoc]
    filter_upwards with t
    rintro ⟨ht0, ht1⟩ x hx
    obtain ⟨hxlam0, hxΛ⟩ := hx_bounds x hx
    rcases eq_or_lt_of_le ht1 with ht1eq | ht1lt
    · have hz1 : massartIabIntegrand (a+1) (b+1) x t = 0 := by
        rw [ht1eq]; exact massartIabIntegrand_eq_zero_at_one (a+1) (b+1) x
      have hz2 : massartIabIntegrand (a+1) (b+1) lam0 t = 0 := by
        rw [ht1eq]; exact massartIabIntegrand_eq_zero_at_one (a+1) (b+1) lam0
      simp [hF'_def, hbound_def, hz1, hz2]
    · have hnn : 0 ≤ massartIabIntegrand (a+1) (b+1) x t :=
        massartIabIntegrand_nonneg (a+1) (b+1) x t ht0 ht1lt
      have hle : massartIabIntegrand (a+1) (b+1) x t ≤ massartIabIntegrand (a+1) (b+1) lam0 t :=
        massartIabIntegrand_le_of_ge_abs (a+1) (b+1) x lam0 t ht0 ht1lt hlam0_pos hxlam0
      show ‖-x * massartIabIntegrand (a+1) (b+1) x t‖ ≤ Λ * massartIabIntegrand (a+1) (b+1) lam0 t
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
      calc |x| * massartIabIntegrand (a+1) (b+1) x t
          ≤ Λ * massartIabIntegrand (a+1) (b+1) x t := by
            apply mul_le_mul_of_nonneg_right hxΛ hnn
        _ ≤ Λ * massartIabIntegrand (a+1) (b+1) lam0 t := by
            apply mul_le_mul_of_nonneg_left hle (by positivity)
  have h_diff :
      ∀ᵐ t ∂volume, t ∈ Set.uIoc (0:ℝ) 1 → ∀ x ∈ s, HasDerivAt (fun x => F x t) (F' x t) x := by
    rw [huIoc]
    have hne1 : ∀ᵐ t ∂volume, t ≠ (1:ℝ) := by
      have hsingle : volume ({(1:ℝ)} : Set ℝ) = 0 := by simp
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hsingle] with t ht
      simpa using ht
    filter_upwards [hne1] with t ht1
    rintro ⟨ht0, ht1'⟩ x _
    have ht1lt : t < 1 := lt_of_le_of_ne ht1' ht1
    exact massartIabIntegrand_hasDerivAt_lam a b t x ht0 ht1lt
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (F := F) (F' := F')
    (x₀ := lam) (s := s) hs_nhds hF_meas hF_int hF'_meas h_bound hbound_integrable h_diff
  have hfinal := hmain.2
  have heq_deriv : (∫ t in (0:ℝ)..1, F' lam t) = -lam * massartIabBare (a+1) (b+1) lam := by
    simp only [hF'_def]
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [heq_deriv] at hfinal
  exact hfinal

/-! ## Fully unconditional forms of Lemma 1.41's claims

`MassartLemma141.lean`'s `massartIab_claim_i`/`massartIab_claim_ii`/`massartIab_claim_ii'`/
`massartIab_claim_iii` were stated *conditional on* `IntervalIntegrable`/`MassartIabDerivHyp`
hypotheses this file now discharges unconditionally for `lam ≠ 0`. These corollaries chain that
discharge through, leaving `lam ≠ 0` and Dudley's own cited eq. (1.112) (`MassartEq1112` — a
genuine external citation, not a Mathlib gap) as the only hypotheses. -/

theorem massartIab_claim_i_unconditional (lam : ℝ) (hlam : lam ≠ 0) (heq : MassartEq1112 lam) :
    massartIab 1 1 lam / 2 = massartIab 1 0 lam ∧ massartIab 1 0 lam = 1 :=
  massartIab_claim_i lam heq
    (massartIabIntegrand_intervalIntegrable 0 1 lam hlam)
    (massartIabIntegrand_intervalIntegrable 1 0 lam hlam)

theorem massartIab_claim_ii_unconditional (lam : ℝ) (hlam : lam ≠ 0)
    (heq : ∀ l, MassartEq1112 l) :
    massartIab 2 1 lam = 4 + lam⁻¹ ^ 2 :=
  massartIab_claim_ii lam hlam heq (massartIabDerivHyp_holds 1 0 lam hlam)

theorem massartIab_claim_ii'_unconditional (lam : ℝ) (hlam : lam ≠ 0) :
    massartIab 2 2 lam / 2 = massartIab 2 1 lam :=
  massartIab_claim_ii' lam
    (massartIabIntegrand_intervalIntegrable 1 2 lam hlam)
    (massartIabIntegrand_intervalIntegrable 2 1 lam hlam)

theorem massartIab_claim_iii_unconditional (lam : ℝ) (hlam : lam ≠ 0)
    (heq : ∀ l, MassartEq1112 l) :
    massartIab 2 0 lam = 2 + lam⁻¹ ^ 2 := by
  have hi := massartIab_claim_i_unconditional lam hlam (heq lam)
  have h11 : massartIab 1 1 lam = 2 := by
    have h := hi.1
    rw [hi.2] at h
    linarith
  exact massartIab_claim_iii lam hlam heq (massartIabDerivHyp_holds 1 0 lam hlam) h11
    (massartIabIntegrand_intervalIntegrable 1 1 lam hlam)
    (massartIabIntegrand_intervalIntegrable 2 0 lam hlam)

end SteinGate
