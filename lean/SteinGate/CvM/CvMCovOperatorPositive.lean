/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP5 closed: positivity of `cvmCovOperator`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 5
(`OPEN_OBLIGATIONS.md` Obligation #13). Proves `⟪cvmCovOperator μ f, f⟫ ≥ 0` for every
`f : L²(μ)`, unblocked by `CvMIndicatorJointMeasurable.lean`'s joint measurability of
`cvmInd`.

## The feature-function argument

`covariance`'s own definition (`∫ ω, (X ω − μ[X])·(Y ω − μ[Y]) ∂μ`) unfolds directly, via
`cvmInd_cov`/`cvmInd_mean`, to the representation `CvMCov j l = ∫ (cvmInd j a − cornerCdf
j.1 j.pt)·(cvmInd l a − cornerCdf l.1 l.pt) d(cvmP d)(a)` (`CvMCov_eq_integral`) — the
kernel is the covariance of two centered indicators over the *sample* space, not just the
*index* space. Writing `φ_j(a) := cvmInd j a − cornerCdf j.1 j.pt` and

`Ψ f a := ∫ φ_l(a)·f(l) dμ(l)`  (`cvmPsi`),

two applications of `integral_integral_swap` give:

1. `cvmIntegralOperator μ f j = ∫ φ_j(a)·Ψ(a) d(cvmP d)(a)`
   (`cvmIntegralOperator_eq_integral_psi`);
2. `⟪Tf, f⟫ = ∫ (∫ φ_j(a)·f(j) dμ(j))·Ψ(a) d(cvmP d)(a) = ∫ Ψ(a)² d(cvmP d)(a)`
   (`cvmCovOperator_inner_self_eq_integral_psi_sq`) — the inner integral is *exactly*
   `Ψ(a)` again (same definition, bound variable renamed), so the two factors coincide and
   positivity is then just `∫ (square) ≥ 0`.

Each swap needs its own joint-integrability lemma
(`integrable_cvmFeature_prod_mul_fixed`, `integrable_cvmFeature_psi_prod_mul`), both proved
by the same pattern used throughout WP5: dominate by a tensor product `|f l|·|g a|` via
`Integrable.mul_prod`, using the deterministic `|φ_j(a)| ≤ 1` bound
(`cvmFeature_abs_le_one`, the same style of argument as `CvMCov_abs_le_one`).

All declarations verified via `lake build` and `#print axioms` (`propext, Classical.choice,
Quot.sound` only, no `sorryAx`).

## Status of WP5

* boundedness and `ContinuousLinearMap` construction — **closed**
  (`CvMIntegralOperatorLp.lean`, `CvMCovOperatorMeasurable.lean`,
  `CvMCovOperatorContinuous.lean`)
* joint kernel measurability — **closed** (`CvMCovOperatorMeasurable.lean`)
* self-adjointness — **closed** (`CvMCovOperatorSelfAdjoint.lean`)
* positivity — **closed** (this file)
* compactness / trace-class — **open**, next. Per the plan, a separate
  Hilbert–Schmidt/API task (audit Mathlib's compact-self-adjoint-operator API — already
  partially surveyed in `OPEN_OBLIGATIONS.md`'s Obligation #12 verdict — before attempting a
  from-scratch finite-rank-approximation compactness argument). WP6 does not start until
  compactness exists.

## Roadmap
* `CvMCov_eq_integral`, `cvmFeature_abs_le_one` — ✔ the feature-function representation
* `cvmPsi`, `aestronglyMeasurable_cvmPsi`, `abs_cvmPsi_le`, `memLp_cvmPsi`,
  `integrable_cvmPsi` — ✔ `Ψ`'s basic properties
* `integrable_cvmFeature_prod_mul_fixed`, `cvmIntegralOperator_eq_integral_psi` — ✔ the
  first Fubini swap
* `integrable_cvmFeature_psi_prod_mul`, `cvmCovOperator_inner_self_eq_integral_psi_sq` — ✔
  the second Fubini swap
* `cvmCovOperator_inner_self_nonneg` — ✔ **the headline positivity result**
-/
import Mathlib
import SteinGate.CvM.CvMIndicatorJointMeasurable
import SteinGate.CvM.CvMCovOperatorSelfAdjoint

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- The centered feature `cvmInd j a − cornerCdf j.1 j.pt` is bounded by `1` in absolute
value — deterministically, the same style of fact as `CvMCov_abs_le_one`. -/
theorem cvmFeature_abs_le_one {d : ℕ} (j : CvMIndex d) (a : Fin d → ℝ) :
    |cvmInd j a - cornerCdf j.1 j.pt| ≤ 1 := by
  have h1 := cvmInd_bdd j a
  have h2 := cornerCdf_mem_Icc j.1 (x := j.pt) (fun k _ => j.pt_mem k)
  rcases h1 with h1 | h1 <;> rw [h1] <;> rw [abs_le] <;> constructor <;> linarith [h2.1, h2.2]

/-- **The feature-function representation of `CvMCov`**: the covariance kernel on
`CvMIndex d` is exactly the covariance, over the *sample* space `cvmP d`, of the two
centered corner-indicators. Falls straight out of `covariance`'s own definition
(`∫ (X − 𝔼X)(Y − 𝔼Y)`) combined with `cvmInd_cov`/`cvmInd_mean`. -/
theorem CvMCov_eq_integral {d : ℕ} (j l : CvMIndex d) :
    CvMCov j l
      = ∫ a, (cvmInd j a - cornerCdf j.1 j.pt) * (cvmInd l a - cornerCdf l.1 l.pt) ∂(cvmP d) := by
  rw [← cvmInd_cov j l]
  show cov[cvmInd j, cvmInd l; cvmP d] = _
  unfold covariance
  rw [cvmInd_mean j, cvmInd_mean l]

/-- `Ψ f a := ∫ (cvmInd l a − cornerCdf l.1 l.pt)·f(l) dμ(l)` — the object whose square
integral over `cvmP d` is `⟪Tf,f⟫`. -/
noncomputable def cvmPsi (f : Lp ℝ (2 : ENNReal) μ) (a : Fin d → ℝ) : ℝ :=
  ∫ l, (cvmInd l a - cornerCdf l.1 l.pt) * (⇑f) l ∂μ

theorem aestronglyMeasurable_cvmPsi (f : Lp ℝ (2 : ENNReal) μ) :
    AEStronglyMeasurable (cvmPsi μ f) (cvmP d) := by
  unfold cvmPsi
  have hjoint : AEStronglyMeasurable
      (fun p : (Fin d → ℝ) × CvMIndex d => (cvmInd p.2 p.1 - cornerCdf p.2.1 p.2.pt) * (⇑f) p.2)
      ((cvmP d).prod μ) :=
    measurable_cvmFeature_joint.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).comp_snd)
  exact hjoint.integral_prod_right'

theorem abs_cvmPsi_le (f : Lp ℝ (2 : ENNReal) μ) (a : Fin d → ℝ) :
    |cvmPsi μ f a| ≤ ∫ l, |(⇑f) l| ∂μ := by
  unfold cvmPsi
  calc |∫ l, (cvmInd l a - cornerCdf l.1 l.pt) * (⇑f) l ∂μ|
      = ‖∫ l, (cvmInd l a - cornerCdf l.1 l.pt) * (⇑f) l ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ l, ‖(cvmInd l a - cornerCdf l.1 l.pt) * (⇑f) l‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ l, |cvmInd l a - cornerCdf l.1 l.pt| * |(⇑f) l| ∂μ := by
        simp_rw [Real.norm_eq_abs, abs_mul]
    _ ≤ ∫ l, |(⇑f) l| ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun l => by positivity))
          (integrable_of_Lp2 μ f).abs
        filter_upwards with l
        calc |cvmInd l a - cornerCdf l.1 l.pt| * |(⇑f) l| ≤ 1 * |(⇑f) l| :=
              mul_le_mul_of_nonneg_right (cvmFeature_abs_le_one l a) (abs_nonneg _)
          _ = |(⇑f) l| := one_mul _

theorem memLp_cvmPsi (f : Lp ℝ (2 : ENNReal) μ) : MemLp (cvmPsi μ f) 2 (cvmP d) :=
  MemLp.of_bound (aestronglyMeasurable_cvmPsi μ f) (∫ l, |(⇑f) l| ∂μ)
    (Filter.Eventually.of_forall (abs_cvmPsi_le μ f))

theorem integrable_cvmPsi (f : Lp ℝ (2 : ENNReal) μ) : Integrable (cvmPsi μ f) (cvmP d) :=
  (memLp_cvmPsi μ f).integrable (by norm_num)

/-- Joint integrability behind the first Fubini swap (`cvmIntegralOperator_eq_integral_psi`):
dominated by `|f l| · 1` via `Integrable.mul_prod`, using `|φ_j(a)| ≤ 1` and `|φ_l(a)| ≤ 1`. -/
theorem integrable_cvmFeature_prod_mul_fixed (j : CvMIndex d) (f : Lp ℝ (2 : ENNReal) μ) :
    Integrable (fun p : CvMIndex d × (Fin d → ℝ) =>
      (cvmInd j p.2 - cornerCdf j.1 j.pt) * ((cvmInd p.1 p.2 - cornerCdf p.1.1 p.1.pt) * (⇑f) p.1))
      (μ.prod (cvmP d)) := by
  have hdom : Integrable (fun p : CvMIndex d × (Fin d → ℝ) => |(⇑f) p.1| * (1:ℝ))
      (μ.prod (cvmP d)) := (integrable_of_Lp2 μ f).abs.mul_prod (integrable_const (1:ℝ))
  apply hdom.mono' ?_ ?_
  · have h1 : AEStronglyMeasurable (fun p : CvMIndex d × (Fin d → ℝ) =>
        cvmInd j p.2 - cornerCdf j.1 j.pt) (μ.prod (cvmP d)) :=
      (((cvmInd_meas j).sub_const (cornerCdf j.1 j.pt)).comp measurable_snd).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : CvMIndex d × (Fin d → ℝ) =>
        cvmInd p.1 p.2 - cornerCdf p.1.1 p.1.pt) (μ.prod (cvmP d)) := by
      have := measurable_cvmFeature_joint (d := d)
      exact (this.comp measurable_swap).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : CvMIndex d × (Fin d → ℝ) => (⇑f) p.1)
        (μ.prod (cvmP d)) := (Lp.aestronglyMeasurable f).comp_fst
    exact h1.mul (h2.mul h3)
  · filter_upwards with p
    calc ‖(cvmInd j p.2 - cornerCdf j.1 j.pt) *
          ((cvmInd p.1 p.2 - cornerCdf p.1.1 p.1.pt) * (⇑f) p.1)‖
        = |cvmInd j p.2 - cornerCdf j.1 j.pt| *
            (|cvmInd p.1 p.2 - cornerCdf p.1.1 p.1.pt| * |(⇑f) p.1|) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
      _ ≤ 1 * (1 * |(⇑f) p.1|) := by
          gcongr
          · exact cvmFeature_abs_le_one j p.2
          · exact cvmFeature_abs_le_one p.1 p.2
      _ = |(⇑f) p.1| * (1:ℝ) := by ring

/-- **The first Fubini swap**: `cvmIntegralOperator μ f j = ∫ φ_j(a)·Ψ(a) d(cvmP d)(a)`. -/
theorem cvmIntegralOperator_eq_integral_psi (j : CvMIndex d) (f : Lp ℝ (2 : ENNReal) μ) :
    cvmIntegralOperator μ (⇑f) j
      = ∫ a, (cvmInd j a - cornerCdf j.1 j.pt) * cvmPsi μ f a ∂(cvmP d) := by
  unfold cvmIntegralOperator cvmPsi
  have hjoint := integrable_cvmFeature_prod_mul_fixed μ j f
  calc ∫ l, CvMCov j l * (⇑f) l ∂μ
      = ∫ l, (∫ a, (cvmInd j a - cornerCdf j.1 j.pt) *
          (cvmInd l a - cornerCdf l.1 l.pt) ∂(cvmP d)) * (⇑f) l ∂μ := by
        apply integral_congr_ae
        filter_upwards with l
        rw [CvMCov_eq_integral]
      _ = ∫ l, ∫ a, (cvmInd j a - cornerCdf j.1 j.pt) *
          ((cvmInd l a - cornerCdf l.1 l.pt) * (⇑f) l) ∂(cvmP d) ∂μ := by
        apply integral_congr_ae
        filter_upwards with l
        rw [← integral_mul_const]
        congr 1
        funext a
        ring
      _ = ∫ a, ∫ l, (cvmInd j a - cornerCdf j.1 j.pt) *
          ((cvmInd l a - cornerCdf l.1 l.pt) * (⇑f) l) ∂μ ∂(cvmP d) :=
          integral_integral_swap hjoint
      _ = ∫ a, (cvmInd j a - cornerCdf j.1 j.pt) *
          ∫ l, (cvmInd l a - cornerCdf l.1 l.pt) * (⇑f) l ∂μ ∂(cvmP d) := by
        apply integral_congr_ae
        filter_upwards with a
        rw [← integral_const_mul]

/-- Joint integrability behind the second Fubini swap
(`cvmCovOperator_inner_self_eq_integral_psi_sq`): dominated by `|f l| · |Ψ(a)|` via
`Integrable.mul_prod`. -/
theorem integrable_cvmFeature_psi_prod_mul (f : Lp ℝ (2 : ENNReal) μ) :
    Integrable (fun p : CvMIndex d × (Fin d → ℝ) =>
      (cvmInd p.1 p.2 - cornerCdf p.1.1 p.1.pt) * cvmPsi μ f p.2 * (⇑f) p.1) (μ.prod (cvmP d)) := by
  have hdom : Integrable (fun p : CvMIndex d × (Fin d → ℝ) => |(⇑f) p.1| * |cvmPsi μ f p.2|)
      (μ.prod (cvmP d)) := (integrable_of_Lp2 μ f).abs.mul_prod (integrable_cvmPsi μ f).abs
  apply hdom.mono' ?_ ?_
  · have h1 : AEStronglyMeasurable (fun p : CvMIndex d × (Fin d → ℝ) =>
        cvmInd p.1 p.2 - cornerCdf p.1.1 p.1.pt) (μ.prod (cvmP d)) :=
      ((measurable_cvmFeature_joint (d := d)).comp measurable_swap).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : CvMIndex d × (Fin d → ℝ) => cvmPsi μ f p.2)
        (μ.prod (cvmP d)) := (aestronglyMeasurable_cvmPsi μ f).comp_snd
    have h3 : AEStronglyMeasurable (fun p : CvMIndex d × (Fin d → ℝ) => (⇑f) p.1)
        (μ.prod (cvmP d)) := (Lp.aestronglyMeasurable f).comp_fst
    exact (h1.mul h2).mul h3
  · filter_upwards with p
    calc ‖(cvmInd p.1 p.2 - cornerCdf p.1.1 p.1.pt) * cvmPsi μ f p.2 * (⇑f) p.1‖
        = |cvmInd p.1 p.2 - cornerCdf p.1.1 p.1.pt| * |cvmPsi μ f p.2| * |(⇑f) p.1| := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
      _ ≤ 1 * |cvmPsi μ f p.2| * |(⇑f) p.1| := by
          gcongr
          exact cvmFeature_abs_le_one p.1 p.2
      _ = |(⇑f) p.1| * |cvmPsi μ f p.2| := by ring

/-- **The second Fubini swap**: `⟪Tf,f⟫ = ∫ Ψ(a)² d(cvmP d)(a)`. -/
theorem cvmCovOperator_inner_self_eq_integral_psi_sq (f : Lp ℝ (2 : ENNReal) μ) :
    ⟪cvmCovOperator μ f, f⟫_ℝ = ∫ a, (cvmPsi μ f a) ^ 2 ∂(cvmP d) := by
  have hcoefTf : (⇑(cvmCovOperator μ f) : CvMIndex d → ℝ) =ᵐ[μ] cvmIntegralOperator μ (⇑f) := by
    rw [cvmCovOperator_apply]
    exact (memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable f)
      (integrable_of_Lp2 μ f)).coeFn_toLp
  have hjoint := integrable_cvmFeature_psi_prod_mul μ f
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  calc ∫ j, (⇑f) j * (⇑(cvmCovOperator μ f)) j ∂μ
      = ∫ j, (⇑f) j * cvmIntegralOperator μ (⇑f) j ∂μ := by
        apply integral_congr_ae
        filter_upwards [hcoefTf] with j hj
        rw [hj]
      _ = ∫ j, cvmIntegralOperator μ (⇑f) j * (⇑f) j ∂μ := by
        apply integral_congr_ae
        filter_upwards with j
        ring
      _ = ∫ j, (∫ a, (cvmInd j a - cornerCdf j.1 j.pt) * cvmPsi μ f a ∂(cvmP d)) * (⇑f) j ∂μ := by
        apply integral_congr_ae
        filter_upwards with j
        rw [cvmIntegralOperator_eq_integral_psi]
      _ = ∫ j, ∫ a, (cvmInd j a - cornerCdf j.1 j.pt) * cvmPsi μ f a * (⇑f) j ∂(cvmP d) ∂μ := by
        apply integral_congr_ae
        filter_upwards with j
        rw [← integral_mul_const]
      _ = ∫ a, ∫ j, (cvmInd j a - cornerCdf j.1 j.pt) * cvmPsi μ f a * (⇑f) j ∂μ ∂(cvmP d) :=
          integral_integral_swap hjoint
      _ = ∫ a, (∫ j, (cvmInd j a - cornerCdf j.1 j.pt) * (⇑f) j ∂μ) * cvmPsi μ f a ∂(cvmP d) := by
        apply integral_congr_ae
        filter_upwards with a
        rw [← integral_mul_const]
        congr 1
        funext j
        ring
      _ = ∫ a, cvmPsi μ f a * cvmPsi μ f a ∂(cvmP d) := by
        apply integral_congr_ae
        filter_upwards with a
        rfl
      _ = ∫ a, (cvmPsi μ f a) ^ 2 ∂(cvmP d) := by
        apply integral_congr_ae
        filter_upwards with a
        rw [sq]

/-- **`cvmCovOperator` is positive.** WP5's fourth headline item. -/
theorem cvmCovOperator_inner_self_nonneg (f : Lp ℝ (2 : ENNReal) μ) :
    0 ≤ ⟪cvmCovOperator μ f, f⟫_ℝ := by
  rw [cvmCovOperator_inner_self_eq_integral_psi_sq]
  exact integral_nonneg (fun a => sq_nonneg _)

end SteinGate
