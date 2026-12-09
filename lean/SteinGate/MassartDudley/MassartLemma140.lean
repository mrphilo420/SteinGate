/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Lemma 1.40 (Riemann-sum comparison lemma)

**Source.** R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), §1.5 "The DKW Inequality
in Massart's Form", Lemma 1.40, printed p. 50-51 / PDF p. 63-64 of
`Dudley_2013_Uniform Central Limit Theorems (2nd Edition).pdf`, transcribed directly from a
high-resolution page render (not from OCR, which mangles this book's Greek letters).

**Exact statement (Dudley's own wording).** *Let `0 < δ ≤ s ≤ 1 − δ` and `s' = 1 − s`. If `G`
is a continuous function with `G(x) > 0` for `s − δ ≤ x ≤ s + δ` and `log(G)` is convex, then
for any `λ > 0`,*
```
  (1/(2δ)) ∫_{s-δ}^{s+δ} G(u) exp(-λ²/(2u(1-u))) du
    ≥ G(s) exp(-λ²/(2ss')) exp(-(λ²δ²/6)·((s(s²-δ²))⁻¹ + (s'(s'²-δ²))⁻¹)).
```
Dudley's own proof applies Jensen's inequality twice (RAP 10.2.6: `η(EX) ≤ Eη(X)` for `η`
convex), both times with `X` uniform on `[s-δ,s+δ]` — first with `η = exp` applied to
`h(u) := log(G(u)) - λ²/(2u(1-u))`, giving `(1/2δ)∫exp(h) ≥ exp((1/2δ)∫h)`; second with
`η = log∘G` (using its assumed convexity and `s` = the mean of `U[s-δ,s+δ]`), giving
`log(G(s)) ≤ (1/2δ)∫log(G(u))du`. The remaining piece, bounding `(1/2δ)∫u⁻¹du` and
`(1/2δ)∫(1-u)⁻¹du`, Dudley does via **Simpson's rule with remainder** (Davis–Polonsky 1972,
25.4.5): since `d⁴/du⁴(1/u) ≥ 0`, Simpson's rule over-estimates, giving
`(1/2δ)∫_{s-δ}^{s+δ} u⁻¹ du ≤ 1/s + δ²/(3s(s²-δ²))`.

**This file's route (avoiding Simpson's rule, which Mathlib does not have).** `∫u⁻¹du` has a
*closed form* (`log`), so Dudley's Simpson-rule step is unnecessary here: the exact identity
`(1/2δ)∫_{s-δ}^{s+δ} u⁻¹ du = log((s+δ)/(s-δ))/(2δ)` (elementary FTC, `intervalIntegral.
integral_inv_of_pos`) reduces the *same* target bound to the elementary, calculus-only claim
`log((s+δ)/(s-δ)) ≤ 2δ/s + 2δ³/(3s(s²-δ²))`, which — substituting `x := δ/s` — becomes
`log((1+x)/(1-x)) ≤ 2x + 2x³/(3(1-x²))`. This is proved by `massart140F(x) := 2x +
2x³/(3(1-x²)) - (log(1+x) - log(1-x))`, `massart140F(0) = 0`, and the derivative identity
`massart140F'(x) = (4/3)x⁴/(1-x²)² ≥ 0` (re-derived independently below: quotient rule on the
rational part gives `(2x² - (2/3)x⁴)/(1-x²)²`, `d/dx[-log(1+x)+log(1-x)] = -2/(1-x²)
= -2(1-x²)/(1-x²)²`, and summing with the constant term `2 = 2(1-x²)²/(1-x²)²` collapses to
`(4/3)x⁴/(1-x²)²` — every lower-order term cancels exactly, structurally analogous to the
`j = 0` case's `φ'(ε) = ε³/((1-ε)(3-2ε)²)` in `lean/SteinGate/MassartProp136JEq0Core.lean`), giving
`massart140F ≥ 0` on `[0,1)` via `monotoneOn_of_deriv_nonneg`.

The genuinely irreplaceable measure-theoretic ingredient is Jensen's inequality for
`log(G)` (the *second* Jensen application above): this is formalized via Mathlib's
`ConvexOn.map_set_average_le` (`Mathlib.Analysis.Convex.Integral`), applied to the identity
function `f = id` and `g = log∘G` on the closed interval `t = Set.Icc (s-δ) (s+δ)` with
Lebesgue measure, using `⨍ x in t, x ∂volume = s` (elementary: the mean of `Uniform[s-δ,s+δ]`
is `s`, computed via `intervalIntegral.integral_id`). The *first* Jensen application (for
`exp`, applied to `h`, not requiring any convexity hypothesis on `h` itself) is instead proved
by the elementary tangent-line bound `exp(x) ≥ exp(c) + exp(c)(x-c)` (from
`Real.add_one_le_exp`) integrated over `[s-δ,s+δ]` with `c := (1/2δ)∫h` — this sidesteps
`ConvexOn.map_set_average_le` a second time and needs only interval-integral linearity and
monotonicity.

**Honest scope / narrowing.** Dudley's own hypothesis allows the boundary case `δ = s` (where
`s - δ = 0`); there `log((s+δ)/(s-δ))` and the average of `u⁻¹` both diverge to `+∞`, and
Dudley's displayed bound `1/s + δ²/(3s(s²-δ²))` diverges too (denominator `s²-δ²→0`), so the
inequality degenerates to a vacuous `+∞ ≤ +∞`-type statement at that single boundary point.
This file states the hypothesis as `0 < δ < s` and `δ < 1 - s` (strict), the meaningful open
range where every quantity here is finite and well-defined; `δ = s` or `δ = 1-s` is excluded as
a genuine (but degenerate/vacuous) edge case, not a hidden gap in the mathematical content.
-/

import Mathlib

namespace SteinGate

open Real Set MeasureTheory intervalIntegral

/-! ## Part 1: the elementary log-integral bound (replaces Dudley's Simpson's-rule step)

`massart140F(x) := 2x + 2x³/(3(1-x²)) - (log(1+x) - log(1-x))`, whose nonnegativity on `[0,1)`
is exactly `log((1+x)/(1-x)) ≤ 2x + 2x³/(3(1-x²))`. -/

/-- The auxiliary function; written with `log(1+x) - log(1-x)` rather than the equivalent
`log((1+x)/(1-x))` purely to keep the derivative computation elementary (no `log`-of-quotient
chain rule needed). `massart140F_eq_log_div` below converts back to the quotient form. -/
noncomputable def massart140F (x : ℝ) : ℝ :=
  2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) - (Real.log (1 + x) - Real.log (1 - x))

theorem massart140F_eq_log_div (x : ℝ) (hx1 : x < 1) (hxm1 : -1 < x) :
    massart140F x = 2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) - Real.log ((1 + x) / (1 - x)) := by
  have h1 : (0:ℝ) < 1 + x := by linarith
  have h2 : (0:ℝ) < 1 - x := by linarith
  unfold massart140F
  rw [Real.log_div h1.ne' h2.ne']

theorem massart140F_hasDerivAt (x : ℝ) (hx1 : x < 1) (hxm1 : -1 < x) :
    HasDerivAt massart140F ((4/3) * x ^ 4 / (1 - x ^ 2) ^ 2) x := by
  have h1 : (0:ℝ) < 1 + x := by linarith
  have h2 : (0:ℝ) < 1 - x := by linarith
  have hDne : (1:ℝ) - x ^ 2 ≠ 0 := by nlinarith
  have hD3ne : (3:ℝ) * (1 - x ^ 2) ≠ 0 := by
    have : (3:ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero this hDne
  -- rational term: 2*t^3 / (3*(1-t^2))
  have hnum : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (6 * x ^ 2) x := by
    have h := (hasDerivAt_pow 3 x).const_mul (2:ℝ)
    simpa using h.congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => 3 * (1 - t ^ 2)) (-(6 * x)) x := by
    have h := ((hasDerivAt_pow 2 x).const_sub (1:ℝ)).const_mul (3:ℝ)
    exact h.congr_deriv (by ring)
  have hrat : HasDerivAt (fun t : ℝ => 2 * t ^ 3 / (3 * (1 - t ^ 2)))
      ((6 * x ^ 2 * (3 * (1 - x ^ 2)) - 2 * x ^ 3 * (-(6 * x))) / (3 * (1 - x ^ 2)) ^ 2) x :=
    hnum.div hden hD3ne
  have hlin : HasDerivAt (fun t : ℝ => 2 * t) (2:ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (2:ℝ)
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    have h := ((hasDerivAt_id x).const_add (1:ℝ)).log h1.ne'
    simpa using h
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 / (1 - x))) x := by
    have h := ((hasDerivAt_id x).const_sub (1:ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x)
    have h2'' := h.log h2.ne'
    simp only [id_eq] at h2''
    convert h2'' using 1
    ring
  have hlogdiff : HasDerivAt (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t))
      (1 / (1 + x) - (-(1 / (1 - x)))) x := hlog1.sub hlog2
  have hcombine : HasDerivAt massart140F
      ((2 + (6 * x ^ 2 * (3 * (1 - x ^ 2)) - 2 * x ^ 3 * (-(6 * x))) / (3 * (1 - x ^ 2)) ^ 2)
        - (1 / (1 + x) - (-(1 / (1 - x))))) x := (hlin.add hrat).sub hlogdiff
  refine hcombine.congr_deriv ?_
  have h1' : (1:ℝ) + x ≠ 0 := h1.ne'
  have h2' : (1:ℝ) - x ≠ 0 := h2.ne'
  have hne1 : (1 - x ^ 2 : ℝ) ≠ 0 := hDne
  field_simp
  ring

theorem massart140F_zero : massart140F 0 = 0 := by unfold massart140F; norm_num

theorem massart140F_monotoneOn : MonotoneOn massart140F (Set.Ico (0:ℝ) 1) := by
  have hcont : ContinuousOn massart140F (Set.Ico (0:ℝ) 1) := by
    intro x hx
    exact (massart140F_hasDerivAt x hx.2 (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ massart140F (Set.Ioo (0:ℝ) 1) := by
    intro x hx
    exact (massart140F_hasDerivAt x hx.2
      (by linarith [hx.1])).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ico (0:ℝ) 1), 0 ≤ deriv massart140F x := by
    rw [interior_Ico]
    intro x hx
    have hd := massart140F_hasDerivAt x hx.2 (by linarith [hx.1])
    rw [hd.deriv]
    have hxpos : (0:ℝ) < x := hx.1
    have h1mx2 : (0:ℝ) < 1 - x ^ 2 := by nlinarith [hx.2]
    positivity
  exact monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont
    (by rw [interior_Ico]; exact hdiff) hderiv_nonneg

/-- `massart140F ≥ 0` on `[0,1)`: the elementary calculus core of Lemma 1.40's `u⁻¹`/`(1-u)⁻¹`
average bound (Part 2 below), obtained via `massart140F(0) = 0` and `massart140F' ≥ 0`. -/
theorem massart140F_nonneg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ massart140F x := by
  have h0mem : (0:ℝ) ∈ Set.Ico (0:ℝ) 1 := Set.left_mem_Ico.mpr (by norm_num)
  have h := massart140F_monotoneOn h0mem (Set.mem_Ico.mpr ⟨hx0, hx1⟩) hx0
  rw [massart140F_zero] at h
  linarith [h]

/-- **The elementary log-integral bound** (replaces Dudley's Simpson's-rule step): for
`0 < δ < s`, `log((s+δ)/(s-δ)) ≤ 2δ/s + 2δ³/(3s(s²-δ²))`. Proved by substituting `x := δ/s ∈
[0,1)` into `massart140F_nonneg`. -/
theorem massart_log_bound (s δ : ℝ) (hs : 0 < s) (hδ0 : 0 < δ) (hδs : δ < s) :
    Real.log ((s + δ) / (s - δ)) ≤ 2 * δ / s + 2 * δ ^ 3 / (3 * s * (s ^ 2 - δ ^ 2)) := by
  set x := δ / s with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [hxdef, div_lt_one hs]; exact hδs
  have hxm1 : -1 < x := by linarith
  have hkey := massart140F_nonneg x hx0 hx1
  rw [massart140F_eq_log_div x hx1 hxm1] at hkey
  have hsdmne : (s:ℝ) - δ ≠ 0 := by nlinarith
  have hspos : (0:ℝ) < s - δ := by linarith
  have hxeq1 : (1 + x) / (1 - x) = (s + δ) / (s - δ) := by
    rw [hxdef, ← mul_div_mul_left (1 + δ / s) (1 - δ / s) hs.ne']
    congr 1 <;> field_simp
  rw [hxeq1] at hkey
  have hxeq2 : 2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2))
      = 2 * δ / s + 2 * δ ^ 3 / (3 * s * (s ^ 2 - δ ^ 2)) := by
    have hs2d2 : s ^ 2 - δ ^ 2 ≠ 0 := by nlinarith
    rw [hxdef]
    field_simp
  rw [hxeq2] at hkey
  linarith [hkey]

/-! ## Part 2: average-of-reciprocal bounds via the fundamental theorem of calculus

Dudley bounds `(1/2δ)∫_{s-δ}^{s+δ} u⁻¹ du` via Simpson's rule with remainder (Mathlib has no
such lemma). Since `u⁻¹` has a closed-form antiderivative, `intervalIntegral.
integral_inv_of_pos` computes this average *exactly* as `log((s+δ)/(s-δ))/(2δ)`, and
`massart_log_bound` above bounds that quantity directly — Simpson's rule is never needed. -/

/-- The average of `u⁻¹` over `[s-δ,s+δ]`, bounded via `massart_log_bound` (replacing Dudley's
Simpson's-rule step, Davis–Polonsky 1972, 25.4.5). -/
theorem massart_avg_inv_le (s δ : ℝ) (hs : 0 < s) (hδ0 : 0 < δ) (hδs : δ < s) :
    (1 / (2 * δ)) * (∫ u in (s - δ)..(s + δ), u⁻¹) ≤ 1 / s + δ ^ 2 / (3 * s * (s ^ 2 - δ ^ 2)) := by
  have hspos : (0:ℝ) < s - δ := by linarith
  have hsdpos : (0:ℝ) < s + δ := by linarith
  rw [integral_inv_of_pos hspos hsdpos]
  have hlog := massart_log_bound s δ hs hδ0 hδs
  have hstep : (1 / (2 * δ)) * Real.log ((s + δ) / (s - δ))
      ≤ (1 / (2 * δ)) * (2 * δ / s + 2 * δ ^ 3 / (3 * s * (s ^ 2 - δ ^ 2))) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  refine le_trans hstep (le_of_eq ?_)
  have hs2d2 : s ^ 2 - δ ^ 2 ≠ 0 := by nlinarith
  field_simp

/-- The average of `(1-u)⁻¹` over `[s-δ,s+δ]`: via the substitution `v = 1-u`
(`intervalIntegral.integral_comp_sub_left`), this reduces to `massart_avg_inv_le` applied at
`s' := 1-s`. -/
theorem massart_avg_inv_one_sub_le (s δ : ℝ) (_hs1 : s < 1) (hδ0 : 0 < δ) (hδs' : δ < 1 - s) :
    (1 / (2 * δ)) * (∫ u in (s - δ)..(s + δ), (1 - u)⁻¹)
      ≤ 1 / (1 - s) + δ ^ 2 / (3 * (1 - s) * ((1 - s) ^ 2 - δ ^ 2)) := by
  have hsub : (∫ u in (s - δ)..(s + δ), (1 - u)⁻¹)
      = ∫ v in (1 - (s + δ))..(1 - (s - δ)), v⁻¹ :=
    intervalIntegral.integral_comp_sub_left (fun v => v⁻¹) 1
  rw [hsub]
  have heq1 : (1:ℝ) - (s + δ) = (1 - s) - δ := by ring
  have heq2 : (1:ℝ) - (s - δ) = (1 - s) + δ := by ring
  rw [heq1, heq2]
  exact massart_avg_inv_le (1 - s) δ (by linarith) hδ0 hδs'

/-! ## Part 3: Jensen's inequality for `log(G)` (the genuine measure-theoretic ingredient)

This is the one piece of Lemma 1.40 that cannot be reduced to elementary one-variable calculus:
Dudley's own proof invokes Jensen's inequality (RAP 10.2.6) for the convex function `log(G)`
against the uniform distribution on `[s-δ,s+δ]`. Formalized here via Mathlib's
`ConvexOn.map_set_average_le` (`Mathlib.Analysis.Convex.Integral`). -/

/-- Bridge: for `a ≤ b`, the Lebesgue set-integral over `Set.Icc a b` equals the interval
integral over `a..b` (the two differ only on the null set `{a}`). -/
theorem massart_setIntegral_Icc_eq_intervalIntegral (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in Set.Icc a b, f x) = ∫ x in a..b, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- The mean of `Uniform[a,b]` (i.e. `id` averaged w.r.t. Lebesgue measure restricted to
`Set.Icc a b`) is `(a+b)/2`. -/
theorem massart_setAverage_id_Icc (a b : ℝ) (hab : a < b) :
    (⨍ x in Set.Icc a b, x) = (a + b) / 2 := by
  rw [MeasureTheory.setAverage_eq,
    massart_setIntegral_Icc_eq_intervalIntegral (fun x => x) a b hab.le,
    integral_id]
  have hreal : (volume.real (Set.Icc a b)) = b - a := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  have hba : b - a ≠ 0 := by linarith
  rw [hreal, smul_eq_mul, show (b:ℝ) ^ 2 - a ^ 2 = (b - a) * (b + a) from by ring]
  field_simp
  ring

/-- **Jensen's inequality for `log(G)`** (Dudley's second application of RAP 10.2.6): if `G` is
continuous and positive on `[s-δ,s+δ]` and `log∘G` is convex there, then `log(G(s)) ≤
(1/2δ)∫_{s-δ}^{s+δ} log(G(u)) du`, since `s` is exactly the mean of `Uniform[s-δ,s+δ]`. -/
theorem massart_jensen_logG (s δ : ℝ) (hδ0 : 0 < δ) (G : ℝ → ℝ)
    (hGpos : ∀ x ∈ Set.Icc (s - δ) (s + δ), 0 < G x)
    (hGcont : ContinuousOn G (Set.Icc (s - δ) (s + δ)))
    (hGconvex : ConvexOn ℝ (Set.Icc (s - δ) (s + δ)) (fun u => Real.log (G u))) :
    Real.log (G s) ≤ (1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), Real.log (G u) := by
  set t := Set.Icc (s - δ) (s + δ) with htdef
  set g : ℝ → ℝ := fun u => Real.log (G u) with hgdef
  have hab : s - δ < s + δ := by linarith
  have hgcont : ContinuousOn g t := hGcont.log (fun x hx => (hGpos x hx).ne')
  have hsc : IsClosed t := isClosed_Icc
  have hμ0 : volume t ≠ 0 := by
    rw [htdef, Real.volume_Icc]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hμtop : volume t ≠ ⊤ := by
    rw [htdef, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hfs : ∀ᵐ x ∂ volume.restrict t, (id : ℝ → ℝ) x ∈ t := by
    filter_upwards [MeasureTheory.ae_restrict_mem hsc.measurableSet] with x hx
    exact hx
  have hfi : IntegrableOn (id : ℝ → ℝ) t volume :=
    (continuousOn_id).integrableOn_compact (isCompact_Icc)
  have hgi : IntegrableOn (g ∘ (id : ℝ → ℝ)) t volume := by
    have hcomp : g ∘ (id : ℝ → ℝ) = g := rfl
    rw [hcomp]
    exact hgcont.integrableOn_compact (isCompact_Icc)
  have hJ := (hGconvex.map_set_average_le hgcont hsc hμ0 hμtop hfs hfi hgi)
  simp only [id_eq] at hJ
  have havg : (⨍ x in t, x) = s := by
    have := massart_setAverage_id_Icc (s - δ) (s + δ) hab
    simpa [htdef] using this
  rw [havg] at hJ
  have hconv : (⨍ x in t, g x) = (1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), Real.log (G u) := by
    rw [MeasureTheory.setAverage_eq, htdef,
      massart_setIntegral_Icc_eq_intervalIntegral g (s - δ) (s + δ) hab.le]
    have hreal : (volume.real (Set.Icc (s - δ) (s + δ))) = 2 * δ := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [hreal]; ring
  rw [hconv] at hJ
  simpa [hgdef] using hJ

/-! ## Part 4: the first Jensen application (tangent-line bound for `exp`) and final assembly

Dudley's first application of Jensen's inequality (`η = exp`) needs no convexity hypothesis
beyond `exp` itself, so it is proved directly via the tangent-line bound `exp(x) ≥
exp(c)(1+(x-c))` (`Real.add_one_le_exp`), sidestepping `ConvexOn.map_set_average_le` a second
time. -/

/-- **Tangent-line Jensen for `exp`**: for `h` continuous on `[a,b]` (`a<b`),
`exp((1/(b-a))∫_a^b h) ≤ (1/(b-a))∫_a^b exp(h(u))du`. -/
theorem massart_exp_jensen (a b : ℝ) (hab : a < b) (h : ℝ → ℝ)
    (hcont : ContinuousOn h (Set.Icc a b)) :
    Real.exp ((1 / (b - a)) * ∫ u in a..b, h u) ≤ (1 / (b - a)) * ∫ u in a..b, Real.exp (h u) := by
  have huicc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hcont' : ContinuousOn h (Set.uIcc a b) := huicc ▸ hcont
  have hexpcont : ContinuousOn (fun u => Real.exp (h u)) (Set.uIcc a b) :=
    Real.continuous_exp.comp_continuousOn hcont'
  have hhi : IntervalIntegrable h volume a b := hcont'.intervalIntegrable
  have hexpi : IntervalIntegrable (fun u => Real.exp (h u)) volume a b :=
    hexpcont.intervalIntegrable
  set c := (1 / (b - a)) * ∫ u in a..b, h u with hcdef
  have hba : (0:ℝ) < b - a := by linarith
  have hint_eq : (∫ u in a..b, h u) = c * (b - a) := by rw [hcdef]; field_simp
  have hlin_i : IntervalIntegrable (fun u => Real.exp c * (1 + (h u - c))) volume a b :=
    (intervalIntegrable_const.add (hhi.sub intervalIntegrable_const)).const_mul _
  have hpt : ∀ u ∈ Set.Icc a b, Real.exp c * (1 + (h u - c)) ≤ Real.exp (h u) := by
    intro u _
    have htang : 1 + (h u - c) ≤ Real.exp (h u - c) := by
      linarith [Real.add_one_le_exp (h u - c)]
    calc Real.exp c * (1 + (h u - c))
        ≤ Real.exp c * Real.exp (h u - c) := mul_le_mul_of_nonneg_left htang (Real.exp_pos c).le
      _ = Real.exp (h u) := by rw [← Real.exp_add]; ring_nf
  have hint_le : (∫ u in a..b, Real.exp c * (1 + (h u - c)))
      ≤ ∫ u in a..b, Real.exp (h u) :=
    intervalIntegral.integral_mono_on hab.le hlin_i hexpi hpt
  have hlhs_eq : (∫ u in a..b, Real.exp c * (1 + (h u - c))) = Real.exp c * (b - a) := by
    rw [intervalIntegral.integral_const_mul]
    have hsum : (∫ u in a..b, (1 + (h u - c))) = b - a := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
            (hhi.sub intervalIntegrable_const),
          intervalIntegral.integral_const, intervalIntegral.integral_sub hhi
            intervalIntegrable_const,
          intervalIntegral.integral_const, hint_eq]
      simp only [smul_eq_mul, mul_one]
      ring
    rw [hsum]
  rw [hlhs_eq] at hint_le
  calc Real.exp c ≤ (∫ u in a..b, Real.exp (h u)) / (b - a) := (le_div_iff₀ hba).mpr hint_le
    _ = (1 / (b - a)) * ∫ u in a..b, Real.exp (h u) := by ring

/-- The partial-fraction identity `1/(u(1-u)) = 1/u + 1/(1-u)` on the relevant domain. -/
theorem massart_partial_fraction (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    1 / (u * (1 - u)) = 1 / u + 1 / (1 - u) := by
  have h1 : u ≠ 0 := hu0.ne'
  have h2 : (1:ℝ) - u ≠ 0 := by linarith
  field_simp
  ring

/-- **Dudley's Lemma 1.40**, fully assembled from Parts 1-4: for `0 < δ < s`, `δ < 1-s`, `s' :=
1-s`, `G` continuous and positive on `[s-δ,s+δ]` with `log∘G` convex there, and any `λ`:
```
(1/2δ)∫_{s-δ}^{s+δ} G(u) exp(-λ²/(2u(1-u))) du
  ≥ G(s) exp(-λ²/(2ss')) exp(-(λ²δ²/6)((s(s²-δ²))⁻¹+(s'(s'²-δ²))⁻¹)).
```
-/
theorem massart_lemma_1_40 (s δ : ℝ) (hδ0 : 0 < δ) (hδs : δ < s) (hδs' : δ < 1 - s)
    (G : ℝ → ℝ) (hGpos : ∀ x ∈ Set.Icc (s - δ) (s + δ), 0 < G x)
    (hGcont : ContinuousOn G (Set.Icc (s - δ) (s + δ)))
    (hGconvex : ConvexOn ℝ (Set.Icc (s - δ) (s + δ)) (fun u => Real.log (G u))) (lam : ℝ) :
    let s' := 1 - s
    Real.exp (-(lam ^ 2 * δ ^ 2 / 6) * ((s * (s ^ 2 - δ ^ 2))⁻¹ + (s' * (s' ^ 2 - δ ^ 2))⁻¹))
        * Real.exp (-(lam ^ 2 / (2 * s * s'))) * G s
      ≤ (1 / (2 * δ))
          * ∫ u in (s - δ)..(s + δ), G u * Real.exp (-(lam ^ 2 / (2 * u * (1 - u)))) := by
  intro s'
  have hs' : s' = 1 - s := rfl
  have hspos : (0:ℝ) < s := by linarith
  have hs'pos : (0:ℝ) < s' := by rw [hs']; linarith
  have hab : s - δ < s + δ := by linarith
  set h : ℝ → ℝ := fun u => Real.log (G u) - lam ^ 2 / (2 * u * (1 - u)) with hhdef
  -- pointwise domain positivity: every u ∈ [s-δ,s+δ] has 0<u<1
  have hudom : ∀ u ∈ Set.Icc (s - δ) (s + δ), 0 < u ∧ u < 1 := by
    intro u hu
    constructor
    · linarith [hu.1]
    · linarith [hu.2]
  have hhcont : ContinuousOn h (Set.Icc (s - δ) (s + δ)) := by
    apply ContinuousOn.sub
    · exact hGcont.log (fun x hx => (hGpos x hx).ne')
    · apply ContinuousOn.div continuousOn_const
      · exact (continuousOn_const.mul continuousOn_id).mul
          (continuousOn_const.sub continuousOn_id)
      · intro x hx
        obtain ⟨hx0, hx1⟩ := hudom x hx
        exact mul_ne_zero (mul_ne_zero two_ne_zero hx0.ne') (sub_pos.mpr hx1).ne'
  -- Step A: the exp-tangent Jensen application
  have hstepA' := massart_exp_jensen (s - δ) (s + δ) hab h hhcont
  have hstepA : Real.exp ((1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), h u)
      ≤ (1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), Real.exp (h u) := by
    have heq : (s + δ) - (s - δ) = 2 * δ := by ring
    rwa [heq] at hstepA'
  -- Step B: the log(G) Jensen application
  have hstepB := massart_jensen_logG s δ hδ0 G hGpos hGcont hGconvex
  -- Step C: the reciprocal-average bounds
  have hstepC1 := massart_avg_inv_le s δ hspos hδ0 hδs
  have hstepC2 := massart_avg_inv_one_sub_le s δ (by linarith) hδ0 hδs'
  -- combine: average of h over [s-δ,s+δ] is bounded below
  have hspos2 : (0:ℝ) < s ^ 2 - δ ^ 2 := by nlinarith
  have hs'pos2 : (0:ℝ) < s' ^ 2 - δ ^ 2 := by rw [hs']; nlinarith
  have hinv_cont : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc (s - δ) (s + δ)) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact (hudom x hx).1.ne'
  have hinv1_cont : ContinuousOn (fun u : ℝ => (1 - u)⁻¹) (Set.Icc (s - δ) (s + δ)) := by
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro x hx
    have hx1 := (hudom x hx).2
    exact (sub_pos.mpr hx1).ne'
  have hinv_int : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (s - δ) (s + δ) :=
    ContinuousOn.intervalIntegrable_of_Icc hab.le hinv_cont
  have hinv1_int : IntervalIntegrable (fun u : ℝ => (1 - u)⁻¹) volume (s - δ) (s + δ) :=
    ContinuousOn.intervalIntegrable_of_Icc hab.le hinv1_cont
  have hlogG_cont : ContinuousOn (fun u => Real.log (G u)) (Set.Icc (s - δ) (s + δ)) :=
    hGcont.log (fun x hx => (hGpos x hx).ne')
  have hlogG_int : IntervalIntegrable (fun u => Real.log (G u)) volume (s - δ) (s + δ) :=
    ContinuousOn.intervalIntegrable_of_Icc hab.le hlogG_cont
  have hrecip_cont :
      ContinuousOn (fun u => lam ^ 2 / (2 * u * (1 - u))) (Set.Icc (s - δ) (s + δ)) := by
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)
    · intro x hx; obtain ⟨hx0, hx1⟩ := hudom x hx
      exact mul_ne_zero (mul_ne_zero two_ne_zero hx0.ne') (sub_pos.mpr hx1).ne'
  have hrecip_int :
      IntervalIntegrable (fun u => lam ^ 2 / (2 * u * (1 - u))) volume (s - δ) (s + δ) :=
    ContinuousOn.intervalIntegrable_of_Icc hab.le hrecip_cont
  have hsplit : ∫ u in (s - δ)..(s + δ), lam ^ 2 / (2 * u * (1 - u))
      = (lam ^ 2 / 2) * ((∫ u in (s - δ)..(s + δ), u⁻¹) + ∫ u in (s - δ)..(s + δ), (1 - u)⁻¹) := by
    have hcombine :
        (lam ^ 2 / 2) * ((∫ u in (s - δ)..(s + δ), u⁻¹) + ∫ u in (s - δ)..(s + δ), (1 - u)⁻¹)
          = ∫ u in (s - δ)..(s + δ), lam ^ 2 / 2 * (u⁻¹ + (1 - u)⁻¹) := by
      rw [← intervalIntegral.integral_add hinv_int hinv1_int,
          ← intervalIntegral.integral_const_mul]
    rw [hcombine]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hab.le] at hu
    obtain ⟨hu0, hu1⟩ := hudom u hu
    have h1 : u ≠ 0 := hu0.ne'
    have h2 : (1:ℝ) - u ≠ 0 := by linarith
    simp only []
    field_simp
    ring
  have havgh : (1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), h u
      ≥ Real.log (G s) - lam ^ 2 / (2 * s * s') - (lam ^ 2 * δ ^ 2 / 6)
          * ((s * (s ^ 2 - δ ^ 2))⁻¹ + (s' * (s' ^ 2 - δ ^ 2))⁻¹) := by
    have hheq : (∫ u in (s - δ)..(s + δ), h u)
        = (∫ u in (s - δ)..(s + δ), Real.log (G u))
          - ∫ u in (s - δ)..(s + δ), lam ^ 2 / (2 * u * (1 - u)) := by
      rw [hhdef]
      exact intervalIntegral.integral_sub hlogG_int hrecip_int
    rw [hheq, hsplit]
    have hcomb : (1 / (2 * δ)) * ((∫ u in (s - δ)..(s + δ), Real.log (G u))
        - lam ^ 2 / 2 * ((∫ u in (s - δ)..(s + δ), u⁻¹) + ∫ u in (s - δ)..(s + δ), (1 - u)⁻¹))
        = (1 / (2 * δ)) * (∫ u in (s - δ)..(s + δ), Real.log (G u))
          - lam ^ 2 / 2 * ((1 / (2 * δ)) * (∫ u in (s - δ)..(s + δ), u⁻¹))
          - lam ^ 2 / 2 * ((1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), (1 - u)⁻¹) := by ring
    rw [hcomb]
    have hbound1 : lam ^ 2 / 2 * ((1 / (2 * δ)) * (∫ u in (s - δ)..(s + δ), u⁻¹))
        ≤ lam ^ 2 / 2 * (1 / s + δ ^ 2 / (3 * s * (s ^ 2 - δ ^ 2))) :=
      mul_le_mul_of_nonneg_left hstepC1 (by positivity)
    have hbound2 : lam ^ 2 / 2 * ((1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), (1 - u)⁻¹)
        ≤ lam ^ 2 / 2 * (1 / s' + δ ^ 2 / (3 * s' * (s' ^ 2 - δ ^ 2))) := by
      change lam ^ 2 / 2 * ((1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), (1 - u)⁻¹)
        ≤ lam ^ 2 / 2 * (1 / (1 - s) + δ ^ 2 / (3 * (1 - s) * ((1 - s) ^ 2 - δ ^ 2)))
      exact mul_le_mul_of_nonneg_left hstepC2 (show (0:ℝ) ≤ lam ^ 2 / 2 by positivity)
    have h1sne : (1:ℝ) - s ≠ 0 := by linarith
    have hss' : (1:ℝ) / s + 1 / s' = 1 / (s * s') := by
      change (1:ℝ) / s + 1 / (1 - s) = 1 / (s * (1 - s))
      field_simp [h1sne]
      ring
    have hss'2 : lam ^ 2 / 2 * (1 / s + 1 / s') = lam ^ 2 / 2 * (1 / (s * s')) := by rw [hss']
    have hthird : lam ^ 2 / (2 * s * s') = lam ^ 2 / 2 * (1 / (s * s')) := by ring
    have hquarter1 : lam ^ 2 / 2 * (δ ^ 2 / (3 * s * (s ^ 2 - δ ^ 2)))
        = lam ^ 2 * δ ^ 2 / 6 * (s * (s ^ 2 - δ ^ 2))⁻¹ := by
      rw [inv_eq_one_div, mul_one_div]
      field_simp
      ring
    have hquarter2 : lam ^ 2 / 2 * (δ ^ 2 / (3 * s' * (s' ^ 2 - δ ^ 2)))
        = lam ^ 2 * δ ^ 2 / 6 * (s' * (s' ^ 2 - δ ^ 2))⁻¹ := by
      rw [inv_eq_one_div, mul_one_div]
      field_simp
      ring
    nlinarith [hstepB, hbound1, hbound2, hss'2, hthird, hquarter1, hquarter2]
  -- Step A gives: exp((1/2δ)∫h) ≤ (1/2δ)∫exp(h(u))du
  have hexph : ∀ u ∈ Set.Icc (s - δ) (s + δ),
      Real.exp (h u) = G u * Real.exp (-(lam ^ 2 / (2 * u * (1 - u)))) := by
    intro u hu
    change Real.exp (Real.log (G u) - lam ^ 2 / (2 * u * (1 - u))) = _
    rw [show Real.log (G u) - lam ^ 2 / (2 * u * (1 - u))
        = Real.log (G u) + (-(lam ^ 2 / (2 * u * (1 - u)))) from by ring,
        Real.exp_add, Real.exp_log (hGpos u hu)]
  have hintcongr : (∫ u in (s - δ)..(s + δ), Real.exp (h u))
      = ∫ u in (s - δ)..(s + δ), G u * Real.exp (-(lam ^ 2 / (2 * u * (1 - u)))) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hab.le] at hu
    exact hexph u hu
  have hStepAB : Real.exp (Real.log (G s) - lam ^ 2 / (2 * s * s')
      - (lam ^ 2 * δ ^ 2 / 6) * ((s * (s ^ 2 - δ ^ 2))⁻¹ + (s' * (s' ^ 2 - δ ^ 2))⁻¹))
      ≤ (1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), Real.exp (h u) := by
    calc Real.exp (Real.log (G s) - lam ^ 2 / (2 * s * s')
        - (lam ^ 2 * δ ^ 2 / 6) * ((s * (s ^ 2 - δ ^ 2))⁻¹ + (s' * (s' ^ 2 - δ ^ 2))⁻¹))
        ≤ Real.exp ((1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), h u) :=
          Real.exp_le_exp.mpr (by linarith [havgh])
      _ ≤ (1 / (2 * δ)) * ∫ u in (s - δ)..(s + δ), Real.exp (h u) := hstepA
  rw [hintcongr] at hStepAB
  have hexpfinal : Real.exp (Real.log (G s) - lam ^ 2 / (2 * s * s')
      - (lam ^ 2 * δ ^ 2 / 6) * ((s * (s ^ 2 - δ ^ 2))⁻¹ + (s' * (s' ^ 2 - δ ^ 2))⁻¹))
      = Real.exp (-(lam ^ 2 * δ ^ 2 / 6) * ((s * (s ^ 2 - δ ^ 2))⁻¹ + (s' * (s' ^ 2 - δ ^ 2))⁻¹))
        * Real.exp (-(lam ^ 2 / (2 * s * s'))) * G s := by
    rw [show Real.log (G s) - lam ^ 2 / (2 * s * s')
        - (lam ^ 2 * δ ^ 2 / 6) * ((s * (s ^ 2 - δ ^ 2))⁻¹ + (s' * (s' ^ 2 - δ ^ 2))⁻¹)
        = (-(lam ^ 2 * δ ^ 2 / 6) * ((s * (s ^ 2 - δ ^ 2))⁻¹ + (s' * (s' ^ 2 - δ ^ 2))⁻¹))
          + (-(lam ^ 2 / (2 * s * s'))) + Real.log (G s) from by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (hGpos s (by constructor <;> linarith))]
  rw [hexpfinal] at hStepAB
  exact hStepAB

end SteinGate
