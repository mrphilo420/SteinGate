/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A variance-scaled mixing covariance bound (Gap A/B, item 3)

`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md` (Gap B update) flags a genuinely new piece: M2a
(`CovarianceBound.lean`'s `abs_cov_le_four_mul_alphaMixCoef`) bounds `|Cov(X,Y)|` in terms of
the **deterministic range** of `X, Y` (`|X|≤C₁, |Y|≤C₂`), giving `4C₁C₂·α`. For the
increments `ψ_{x,y} − ψ_{x',y}` this project's `GapALinearization.lean` produces, the range
stays `O(1)` as `x'→x` (a single sample path can still jump the full range), but the
*variance* shrinks to `0` (`integral_sq_linearizedTerm_diff_le`). M2a alone therefore cannot
give a bound that vanishes as `x'→x`, which is exactly what a chaining/entropy argument needs.

This file closes that gap with an elementary interpolation — no new external theorem
(Davydov/Rio moment machinery) is needed, just M2a combined with Cauchy–Schwarz:

* `abs_integral_mul_le_sqrt_mul_sqrt` — Cauchy–Schwarz for the Bochner integral, proved from
  scratch via the discriminant of the nonnegative quadratic `t ↦ ∫(X − tY)²` (mathlib's
  `discrim_le_zero`), avoiding any `Lp`-space coercion machinery.
* `abs_cov_le_min_mixing_secondMoment` — **the interpolated bound**: for mean-zero,
  bounded (`|X|≤C₁,|Y|≤C₂`), `𝔐`/`𝔑`-measurable `X, Y` with second-moment bounds
  `∫X²≤v₁, ∫Y²≤v₂`, `|Cov(X,Y)| ≤ min(4C₁C₂·α(𝔐,𝔑), √(v₁·v₂))` — valid because *both*
  branches are individually valid upper bounds (M2a; Cauchy–Schwarz), so their minimum is too.
* `abs_cov_le_sqrt_mixing_secondMoment` — the single-formula corollary
  `|Cov(X,Y)| ≤ 2·√(C₁C₂·α(𝔐,𝔑))·(v₁v₂)^{1/4}` (AM–GM, `min(A,B) ≤ √(AB)`), the form
  actually convenient for summing over a window.

**What this gives Gap A's test.** Instantiated with `X = ψ_{x,y}(a) − ψ_{x',y}(a)`,
`Y = ψ_{x,y}(b) − ψ_{x',y}(b)` (`C₁=C₂=2` via `abs_linearizedTerm_le_one`,
`v₁=v₂=|F(x)−F(x')|` via `integral_sq_linearizedTerm_diff_le`), this gives
`|Cov(W_a,W_b)| ≤ 4·√(α(dist a b))·√|F(x)−F(x')|` — a bound that **vanishes as `x'→x`**
(unlike the crude `16·α(dist a b)` M2a alone gives), at the cost of a weaker mixing-decay
exponent (`√α` summable, not just `α` summable — a strictly stronger hypothesis than this
project's existing `θ>2` polynomial-rate assumption, honestly weaker not stronger evidence).

## What is still open

Assembling this pairwise bound into a full `Var(window sum) = O(|F(x)-F(x')|)` statement
needs a lag-collection argument summing `Σ_b √(α(dist a b))` over a growing window — the
existing `OptimalNormal.sum_dist_le_two_tsum` (`MixingBootstrap.lean`) is `ℕ`-indexed
(1-D lag collection); this test's field is `(ℤ×ℤ)`-indexed (2-D), so the collection
combinatorics ("how many sites at each 2-D lag") needs its own (not yet built) argument, plus
`Summable (fun d => Real.sqrt (α d))` as a genuinely new, stronger-than-`θ>2` hypothesis. That
assembly (`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s items 1–2) is not attempted here — this
file's payoff is the *pairwise* interpolated bound itself, which is what "item 3" asked for.
-/
import Mathlib
import SteinGate.Lattice.CovarianceBound
import SteinGate.CvM.GapALinearization
import SteinGate.Lattice.FieldCovariance

namespace SteinGate

open MeasureTheory Set Finset Real

/-! ## Cauchy–Schwarz for the Bochner integral, via the discriminant -/

section CauchySchwarz

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Cauchy–Schwarz for integrals.** *For `X, Y` with `X², Y², XY` integrable,*
`|∫XY| ≤ √(∫X²)·√(∫Y²)`. Proved via the discriminant of the nonnegative quadratic
`t ↦ ∫(X−tY)²` — no `Lp`-space machinery needed. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt {X Y : Ω → ℝ}
    (hX2 : Integrable (fun ω => X ω ^ 2) μ) (hY2 : Integrable (fun ω => Y ω ^ 2) μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    |∫ ω, X ω * Y ω ∂μ| ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * Real.sqrt (∫ ω, Y ω ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ (∫ ω, Y ω ^ 2 ∂μ) * (t * t)
      + (-2 * ∫ ω, X ω * Y ω ∂μ) * t + ∫ ω, X ω ^ 2 ∂μ := by
    intro t
    have hexpand : ∀ ω, (X ω - t * Y ω) ^ 2
        = Y ω ^ 2 * (t * t) + (-2 * (X ω * Y ω)) * t + X ω ^ 2 := by
      intro ω; ring
    have hf1 : Integrable (fun ω => Y ω ^ 2 * (t * t)) μ := hY2.mul_const (t * t)
    have hf2 : Integrable (fun ω => (-2 * (X ω * Y ω)) * t) μ :=
      (hXY.const_mul (-2)).mul_const t
    have hf12 : Integrable (fun ω => Y ω ^ 2 * (t * t) + (-2 * (X ω * Y ω)) * t) μ :=
      hf1.add hf2
    have hint_expand : ∫ ω, (X ω - t * Y ω) ^ 2 ∂μ
        = (∫ ω, Y ω ^ 2 ∂μ) * (t * t) + (-2 * ∫ ω, X ω * Y ω ∂μ) * t + ∫ ω, X ω ^ 2 ∂μ := by
      rw [show (fun ω => (X ω - t * Y ω) ^ 2)
          = (fun ω => Y ω ^ 2 * (t * t) + (-2 * (X ω * Y ω)) * t + X ω ^ 2) from
        funext hexpand]
      rw [integral_add hf12 hX2, integral_add hf1 hf2, integral_mul_const, integral_mul_const,
        integral_const_mul]
    rw [← hint_expand]
    exact integral_nonneg (fun ω => sq_nonneg _)
  have hdiscrim := discrim_le_zero hquad
  unfold discrim at hdiscrim
  have hsq : (∫ ω, X ω * Y ω ∂μ) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) := by nlinarith
  have hX2nn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  have hY2nn : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  calc |∫ ω, X ω * Y ω ∂μ| = Real.sqrt ((∫ ω, X ω * Y ω ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * Real.sqrt (∫ ω, Y ω ^ 2 ∂μ) := Real.sqrt_mul hX2nn _

end CauchySchwarz

/-! ## The interpolated variance-scaled mixing covariance bound -/

section Interpolation

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Interpolated variance-scaled mixing covariance bound.** *For mean-zero, bounded
(`|X|≤C₁,|Y|≤C₂`), `𝔐`/`𝔑`-measurable `X, Y` with second-moment bounds `∫X²≤v₁, ∫Y²≤v₂`,*
`|Cov(X,Y)| ≤ min(4C₁C₂·α(𝔐,𝔑), √(v₁v₂))`. *Both branches are individually valid upper
bounds on `|∫XY|` (M2a; Cauchy–Schwarz), so their minimum is too — no new inequality beyond
combining the two.* -/
theorem abs_cov_le_min_mixing_secondMoment
    {mM mN : MeasurableSpace Ω} (hmM : mM ≤ m0) (hmN : mN ≤ m0)
    {X Y : Ω → ℝ} (hX : @Measurable Ω ℝ mM _ X) (hY : @Measurable Ω ℝ mN _ Y)
    {C₁ C₂ : ℝ} (hC₁ : ∀ ω, |X ω| ≤ C₁) (hC₂ : ∀ ω, |Y ω| ≤ C₂)
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hXmean : ∫ ω, X ω ∂μ = 0) (hYmean : ∫ ω, Y ω ∂μ = 0)
    {v₁ v₂ : ℝ} (hv₁ : ∫ ω, X ω ^ 2 ∂μ ≤ v₁) (hv₂ : ∫ ω, Y ω ^ 2 ∂μ ≤ v₂)
    (hX2_int : Integrable (fun ω => X ω ^ 2) μ) (hY2_int : Integrable (fun ω => Y ω ^ 2) μ)
    (hXY_int : Integrable (fun ω => X ω * Y ω) μ) :
    |∫ ω, X ω * Y ω ∂μ|
      ≤ min (4 * C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN) (Real.sqrt (v₁ * v₂)) := by
  have hX2nn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  have hY2nn : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  have hv₁0 : 0 ≤ v₁ := le_trans hX2nn hv₁
  have hv₂0 : 0 ≤ v₂ := le_trans hY2nn hv₂
  apply le_min
  · have := @abs_cov_le_four_mul_alphaMixCoef Ω m0 μ ‹_› mM mN hmM hmN X Y hX hY C₁ C₂
      hC₁ hC₂ hC₁0 hC₂0
    rwa [hXmean, hYmean, mul_zero, sub_zero] at this
  · calc |∫ ω, X ω * Y ω ∂μ|
        ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * Real.sqrt (∫ ω, Y ω ^ 2 ∂μ) :=
          @abs_integral_mul_le_sqrt_mul_sqrt Ω m0 μ X Y hX2_int hY2_int hXY_int
      _ ≤ Real.sqrt v₁ * Real.sqrt v₂ :=
          mul_le_mul (Real.sqrt_le_sqrt hv₁) (Real.sqrt_le_sqrt hv₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (v₁ * v₂) := (Real.sqrt_mul hv₁0 _).symm

/-- **Closed-form corollary (AM–GM).** *`min(A,B) ≤ √(AB)` for `A,B≥0` collapses the
interpolated bound into a single formula convenient for summing over a window:*
`|Cov(X,Y)| ≤ 2·√(C₁C₂·α(𝔐,𝔑))·(v₁v₂)^{1/4}`. -/
theorem abs_cov_le_sqrt_mixing_secondMoment
    {mM mN : MeasurableSpace Ω} (hmM : mM ≤ m0) (hmN : mN ≤ m0)
    {X Y : Ω → ℝ} (hX : @Measurable Ω ℝ mM _ X) (hY : @Measurable Ω ℝ mN _ Y)
    {C₁ C₂ : ℝ} (hC₁ : ∀ ω, |X ω| ≤ C₁) (hC₂ : ∀ ω, |Y ω| ≤ C₂)
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hXmean : ∫ ω, X ω ∂μ = 0) (hYmean : ∫ ω, Y ω ∂μ = 0)
    {v₁ v₂ : ℝ} (hv₁ : ∫ ω, X ω ^ 2 ∂μ ≤ v₁) (hv₂ : ∫ ω, Y ω ^ 2 ∂μ ≤ v₂)
    (hX2_int : Integrable (fun ω => X ω ^ 2) μ) (hY2_int : Integrable (fun ω => Y ω ^ 2) μ)
    (hXY_int : Integrable (fun ω => X ω * Y ω) μ) :
    |∫ ω, X ω * Y ω ∂μ| ≤
      2 * Real.sqrt (C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN) * Real.sqrt (Real.sqrt (v₁ * v₂)) := by
  have hmin := @abs_cov_le_min_mixing_secondMoment Ω m0 μ ‹_› mM mN hmM hmN X Y hX hY C₁ C₂
    hC₁ hC₂ hC₁0 hC₂0 hXmean hYmean v₁ v₂ hv₁ hv₂ hX2_int hY2_int hXY_int
  set A : ℝ := 4 * C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN with hA_def
  set B : ℝ := Real.sqrt (v₁ * v₂) with hB_def
  have hA0 : 0 ≤ A := by
    rw [hA_def]
    have := @alphaMixCoef_nonneg Ω m0 μ ‹_› mM mN
    positivity
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAM_GM : min A B ≤ Real.sqrt (A * B) := by
    rcases le_total A B with h | h
    · rw [min_eq_left h]
      calc A = Real.sqrt (A * A) := by rw [Real.sqrt_mul_self hA0]
        _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt (by nlinarith)
    · rw [min_eq_right h]
      calc B = Real.sqrt (B * B) := by rw [Real.sqrt_mul_self hB0]
        _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt (by nlinarith)
  calc |∫ ω, X ω * Y ω ∂μ| ≤ min A B := hmin
    _ ≤ Real.sqrt (A * B) := hAM_GM
    _ = Real.sqrt (4 * (C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN) * B) := by rw [hA_def]; ring_nf
    _ = 2 * Real.sqrt (C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN) * Real.sqrt B := by
        have hα_nonneg : (0:ℝ) ≤ @alphaMixCoef Ω m0 μ mM mN := @alphaMixCoef_nonneg Ω m0 μ ‹_› mM mN
        have hCCα_nonneg : (0:ℝ) ≤ C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN :=
          mul_nonneg (mul_nonneg hC₁0 hC₂0) hα_nonneg
        rw [show (4 : ℝ) * (C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN) * B
              = (2:ℝ) ^ 2 * ((C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN) * B) from by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),
          Real.sqrt_mul hCCα_nonneg]
        ring
    _ = 2 * Real.sqrt (C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN) * Real.sqrt (Real.sqrt (v₁ * v₂)) := by
        rw [hB_def]

end Interpolation

/-! ## Field form — the concrete instantiation this test needs -/

section FieldForm

variable {Ω ι : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Field form of the interpolated bound.** *For a measurable field `X : ι → Ω → ℝ`, and
`ξ, η` bounded, mean-zero functionals measurable against the site-generated `σ`-algebras
`fieldSigma X A`, `fieldSigma X B` respectively, with second-moment bounds `v₁, v₂`,*
`|Cov(ξ,η)| ≤ min(4C₁C₂·α(fieldSigma X A, fieldSigma X B), √(v₁v₂))`. Mirrors
`FieldCovariance.lean`'s `abs_cov_le_four_mul_alphaMixCoef_field`, replacing the pure range
bound with the interpolated (range, variance) bound of `abs_cov_le_min_mixing_secondMoment`.

**This is what closes item 3 for Gap A/B's window-sum increment.** Take `A = {a, a+t}`,
`B = {b, b+t}` (the two sites each `linearizedTerm`-difference `W_a, W_b` depends on),
`ξ = W_a := linearizedTermAt a − linearizedTermAt' a`, `η = W_b` similarly, `C₁=C₂=2`
(`abs_linearizedTerm_le_one`, once generalised to a general base site — Gap A's item 1,
not yet done), `v₁=v₂=|F(x)−F(x')|` (`integral_sq_linearizedTerm_diff_le`, same caveat):
this theorem then gives exactly `|Cov(W_a,W_b)| ≤ min(16·α(dist a b), |F(x)−F(x')|)`, the
metric-scaled pairwise bound the window-sum variance computation needs. The *site-general*
version of `linearizedTerm` (currently hardcoded at sites `0, t`) is Gap A's still-open item
1 — this theorem does not require it to exist to be proved, only to be *applied*. -/
theorem abs_cov_le_min_mixing_secondMoment_field
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) {A B : Set ι}
    {ξ η : Ω → ℝ}
    (hξ : @Measurable Ω ℝ (fieldSigma X A) _ ξ) (hη : @Measurable Ω ℝ (fieldSigma X B) _ η)
    {C₁ C₂ : ℝ} (hC₁ : ∀ ω, |ξ ω| ≤ C₁) (hC₂ : ∀ ω, |η ω| ≤ C₂)
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hξmean : ∫ ω, ξ ω ∂μ = 0) (hηmean : ∫ ω, η ω ∂μ = 0)
    {v₁ v₂ : ℝ} (hv₁ : ∫ ω, ξ ω ^ 2 ∂μ ≤ v₁) (hv₂ : ∫ ω, η ω ^ 2 ∂μ ≤ v₂)
    (hξ2_int : Integrable (fun ω => ξ ω ^ 2) μ) (hη2_int : Integrable (fun ω => η ω ^ 2) μ)
    (hξη_int : Integrable (fun ω => ξ ω * η ω) μ) :
    |∫ ω, ξ ω * η ω ∂μ|
      ≤ min (4 * C₁ * C₂ * @alphaMixCoef Ω m0 μ (fieldSigma X A) (fieldSigma X B))
          (Real.sqrt (v₁ * v₂)) :=
  @abs_cov_le_min_mixing_secondMoment Ω m0 μ ‹_› (fieldSigma X A) (fieldSigma X B)
    (fieldSigma_le X hX A) (fieldSigma_le X hX B) ξ η hξ hη C₁ C₂ hC₁ hC₂ hC₁0 hC₂0
    hξmean hηmean v₁ v₂ hv₁ hv₂ hξ2_int hη2_int hξη_int

end FieldForm

/-! ## The concrete pairwise bound for Gap A's window-sum increment

`GapALinearization.lean`'s `linearizedTerm` is now parameterized by a general base site
(item 1, done) — so the field-form corollary above applies directly, no new inequality. -/

section GapAApplication

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **The increment `W_a := ψ_{a,x,y} − ψ_{a,x',y}` is `fieldSigma X {a,a+t}`-measurable.**
Sharper than `measurable_linearizedTerm` (which only gives ambient measurability): needed so
the field-form covariance bound can treat `W_a, W_b` as functionals of *disjoint-when-far*
site sets. Uses `measurable_fieldSigma_apply` directly — no ambient measurability hypothesis
needed, unlike the ambient version. -/
theorem measurable_fieldSigma_linearizedTermDiff
    (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ) (x x' y : ℝ) :
    @Measurable Ω ℝ (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) _
      (fun ω => linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) := by
  have hXa_fs : @Measurable Ω ℝ (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) _ (X a) :=
    measurable_fieldSigma_apply X (Set.mem_insert _ _)
  have hXat_fs : @Measurable Ω ℝ (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) _ (X (a + t)) :=
    measurable_fieldSigma_apply X (Set.mem_insert_of_mem _ rfl)
  have hterm : ∀ x' : ℝ, @Measurable Ω ℝ (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) _
      (linearizedTerm μ X a t x' y) := by
    intro x'
    show @Measurable Ω ℝ (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) _
      (fun ω => ({ω | X a ω ≤ x'}.indicator (1 : Ω → ℝ) ω - μ.real {ω | X a ω ≤ x'})
        * ({ω | X (a + t) ω ≤ y}.indicator (1 : Ω → ℝ) ω - μ.real {ω | X (a + t) ω ≤ y}))
    exact ((measurable_const.indicator (hXa_fs measurableSet_Iic)).sub measurable_const).mul
      ((measurable_const.indicator (hXat_fs measurableSet_Iic)).sub measurable_const)
  exact (hterm x).sub (hterm x')

/-- **`W_a` is bounded by `2`.** Direct from `abs_linearizedTerm_le_one` and the triangle
inequality. -/
theorem abs_linearizedTermDiff_le_two
    (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ) (x x' y : ℝ) (ω : Ω) :
    |linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω| ≤ 2 := by
  calc |linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω|
      ≤ |linearizedTerm μ X a t x y ω| + |linearizedTerm μ X a t x' y ω| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_linearizedTerm_le_one X a t x y ω)
        (abs_linearizedTerm_le_one X a t x' y ω)
    _ = 2 := by ring

/-- **`E[W_a] = 0` under the lag-`t` independence null at site `a`, thresholds `(x,y)` and
`(x',y)`.** Direct from `integral_linearizedTerm_eq_indicatorCov` applied at both threshold
pairs. -/
theorem integral_linearizedTermDiff_eq_zero_of_indep
    (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ) (x x' y : ℝ)
    (hXam : Measurable (X a)) (hXatm : Measurable (X (a + t)))
    (hindep1 : indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ y} = 0)
    (hindep2 : indicatorCov μ {ω | X a ω ≤ x'} {ω | X (a + t) ω ≤ y} = 0) :
    ∫ ω, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ = 0 := by
  have hint1 : Integrable (linearizedTerm μ X a t x y) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ))
      (measurable_linearizedTerm X a t x y hXam hXatm).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs]; exact abs_linearizedTerm_le_one X a t x y ω
  have hint2 : Integrable (linearizedTerm μ X a t x' y) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ))
      (measurable_linearizedTerm X a t x' y hXam hXatm).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs]; exact abs_linearizedTerm_le_one X a t x' y ω
  rw [integral_sub hint1 hint2, integral_linearizedTerm_eq_indicatorCov X a t x y hXam hXatm,
    integral_linearizedTerm_eq_indicatorCov X a t x' y hXam hXatm, hindep1, hindep2, sub_zero]

/-- **The concrete metric-scaled pairwise covariance bound for Gap A's window-sum
increment — item 3, fully instantiated.** *For two sites `a, b : ℤ×ℤ` with `a ≠ b, a+t`
and `b ≠ a, b+t` handled by disjointness of `{a,a+t}` and `{b,b+t}`, under the lag-`t`
independence null at both sites (four threshold-pair conditions),*
$$\bigl|\mathrm{Cov}(W_a, W_b)\bigr| \le \min\bigl(16\cdot\alpha(\mathrm{dist}(a,b))\text{-style
mixing coefficient}, \, |F_a(x)-F_a(x')|\bigr),$$
*vanishing as `x'→x` — exactly the bound the window-sum variance computation
(`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s items 1–2) needs.* Direct substitution of
`abs_cov_le_min_mixing_secondMoment_field` — no new inequality beyond what is already
proved above. -/
theorem abs_cov_linearizedTermDiff_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (a b t : ℤ × ℤ) (x x' y : ℝ)
    (hindepA1 : indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ y} = 0)
    (hindepA2 : indicatorCov μ {ω | X a ω ≤ x'} {ω | X (a + t) ω ≤ y} = 0)
    (hindepB1 : indicatorCov μ {ω | X b ω ≤ x} {ω | X (b + t) ω ≤ y} = 0)
    (hindepB2 : indicatorCov μ {ω | X b ω ≤ x'} {ω | X (b + t) ω ≤ y} = 0)
    (hv : ∫ ω, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2 ∂μ
        ≤ |μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}|)
    (hv' : ∫ ω, (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω) ^ 2 ∂μ
        ≤ |μ.real {ω | X b ω ≤ x} - μ.real {ω | X b ω ≤ x'}|)
    (hWaWb_int : Integrable (fun ω => (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
        * (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω)) μ)
    (hWa2_int : Integrable (fun ω => (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2) μ)
    (hWb2_int : Integrable (fun ω => (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω) ^ 2) μ) :
    |∫ ω, ((linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
        * (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω)) ∂μ|
      ≤ min (4 * (2:ℝ) * 2 * @alphaMixCoef Ω m0 μ
              (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ))))
          (Real.sqrt (|μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}|
            * |μ.real {ω | X b ω ≤ x} - μ.real {ω | X b ω ≤ x'}|)) :=
  @abs_cov_le_min_mixing_secondMoment_field Ω (ℤ × ℤ) m0 μ ‹_› X hXm
    ({a, a + t} : Set (ℤ × ℤ)) ({b, b + t} : Set (ℤ × ℤ))
    (fun ω => linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
    (fun ω => linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω)
    (measurable_fieldSigma_linearizedTermDiff X a t x x' y)
    (measurable_fieldSigma_linearizedTermDiff X b t x x' y)
    2 2
    (fun ω => abs_linearizedTermDiff_le_two X a t x x' y ω)
    (fun ω => abs_linearizedTermDiff_le_two X b t x x' y ω)
    (by norm_num) (by norm_num)
    (integral_linearizedTermDiff_eq_zero_of_indep X a t x x' y (hXm a) (hXm (a + t))
      hindepA1 hindepA2)
    (integral_linearizedTermDiff_eq_zero_of_indep X b t x x' y (hXm b) (hXm (b + t))
      hindepB1 hindepB2)
    (|μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}|)
    (|μ.real {ω | X b ω ≤ x} - μ.real {ω | X b ω ≤ x'}|)
    hv hv' hWa2_int hWb2_int hWaWb_int

end GapAApplication

end SteinGate
