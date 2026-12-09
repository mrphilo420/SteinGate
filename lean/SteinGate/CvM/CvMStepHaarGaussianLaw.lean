/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Joint Gaussianity of the step-Haar cell coordinates (item 12.22b)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.22b.

**What this closes.** `CvMStepHaarProjection.lean` built the genuine cell-average orthogonal
projection `P_K`. This file identifies the law of the normalized cell coordinates
`X_a := ⟪e_a, Ĝ⟫ / √ν(S_{K,a})` (`e_a := cvmStepBasis μ K a`): each is exactly Gaussian, and
*every* finite linear combination of the raw (unnormalized) coordinates `⟪e_a,Ĝ⟫` is exactly
Gaussian — the Cramér–Wold criterion for the joint vector `(⟪e_a,Ĝ⟫)_{a∈I}`. The whole
derivation is essentially free: `CvMLimitApproxProjectionGaussian.cvmLimitHatCoord_map_eq_gaussianReal`
already proves `⟪Ĝ,f⟫` is exactly Gaussian, `gaussianReal 0 ⟪cvmCovOperator μ f,f⟫.toNNReal`, for
*every* `f : Lp ℝ 2 μ` — so specializing `f := cvmStepBasis μ K a` (marginal law) or
`f := cvmLimitApproxCombine μ K t` (an arbitrary finite linear combination of step-basis vectors,
for any weights `t`) gives both results as near-immediate corollaries, and
`CvMKLCoordCovariance.cvmLimitHatCoord_cov_eq_inner` gives the pairwise covariance as the operator
pairing `⟪cvmCovOperator μ e_a, e_b⟫`.

**What this file proves:**
  ✔ `cvmStepCoord` — the normalized cell coordinate `X_a`
  ✔ `cvmStepCoord_map_eq_gaussianReal` — `X_a` is exactly Gaussian, for every cell `a`
  ✔ `cvmStepCombination_map_eq_gaussianReal` — **the Cramér–Wold criterion**: for any finite `t`,
    `∑_a t(a)·⟪e_a,Ĝ⟫` is exactly Gaussian — every linear combination of the cell coordinates is
    Gaussian, certifying their *joint* Gaussianity
  ✔ `cvmStepBasis_cov_eq_operator_inner` — `Cov[⟪e_a,Ĝ⟫,⟪e_b,Ĝ⟫] = ⟪cvmCovOperator μ e_a,e_b⟫`
  ✔ `cvmStepCoord_cov_eq_operator_inner` — the normalized version,
    `Cov[X_a,X_b] = ⟪cvmCovOperator μ e_a,e_b⟫ / √(ν(S_{K,a})·ν(S_{K,b}))`

**Deferred to a follow-up:** rewriting `⟪cvmCovOperator μ e_a, e_b⟫` in the exact closed
double-integral form `∬_{S_{K,a}×S_{K,b}} CvMCov dν dν` the ledger's spec asks for. This is a
Fubini/coercion-chasing exercise on top of `cvmIntegralOperator`'s definition
(`cvmIntegralOperator μ f j = ∫ l, CvMCov j l * f l ∂μ`, `CvMLimitSpectral.lean`) and
`L2.inner_indicatorConstLp_one`, not a new mathematical gap — but a nested a.e.-under-a-binder
argument substantial enough to warrant its own pass, together with 12.22c's concrete numerics.
-/
import Mathlib
import SteinGate.CvM.CvMStepHaarProjection
import SteinGate.CvM.CvMLimitApproxProjectionGaussian
import SteinGate.CvM.CvMKLCoordCovariance

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Classical InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **The normalized cell coordinate `X_a := ⟪e_a,Ĝ⟫ / √ν(S_{K,a})`.** -/
noncomputable def cvmStepCoord (K : ℕ) (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
    (ω : CvMIndex d → ℝ) : ℝ :=
  ⟪cvmStepBasis μ K a, cvmLimitHatLp μ ω⟫_ℝ / Real.sqrt (cvmGalerkinWeight μ K (a : CvMIndex d))

/-- **`X_a` is exactly Gaussian.** Specializing
`CvMLimitApproxProjectionGaussian.cvmLimitHatCoord_map_eq_gaussianReal` to `f := e_a`, then
transporting along the constant-multiplication map `gaussianReal_map_const_mul`. -/
theorem cvmStepCoord_map_eq_gaussianReal {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    (cvmLimitProcess d).map (cvmStepCoord μ K a) =
      gaussianReal 0 ((⟪cvmCovOperator μ (cvmStepBasis μ K a), cvmStepBasis μ K a⟫_ℝ) /
        cvmGalerkinWeight μ K (a : CvMIndex d)).toNNReal := by
  set c : ℝ := (Real.sqrt (cvmGalerkinWeight μ K (a : CvMIndex d)))⁻¹ with hcdef
  set X : ℝ := ⟪cvmCovOperator μ (cvmStepBasis μ K a), cvmStepBasis μ K a⟫_ℝ with hXdef
  set w : ℝ := cvmGalerkinWeight μ K (a : CvMIndex d) with hwdef
  have hwnn : 0 ≤ w := cvmGalerkinWeight_nonneg μ K _
  have hraw := cvmLimitHatCoord_map_eq_gaussianReal μ (hd := hd) (cvmStepBasis μ K a)
  have hcoordEq : cvmStepCoord μ K a =
      (c * ·) ∘ (fun ω => ⟪cvmLimitHatLp μ ω, cvmStepBasis μ K a⟫_ℝ) := by
    funext ω
    show ⟪cvmStepBasis μ K a, cvmLimitHatLp μ ω⟫_ℝ / Real.sqrt w =
      c * ⟪cvmLimitHatLp μ ω, cvmStepBasis μ K a⟫_ℝ
    rw [real_inner_comm (cvmStepBasis μ K a) (cvmLimitHatLp μ ω), hcdef, div_eq_inv_mul]
  have hAEm : AEMeasurable
      (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatLp μ ω, cvmStepBasis μ K a⟫_ℝ) (cvmLimitProcess d) :=
    ((continuous_id.inner
        (continuous_const : Continuous fun _ : Lp ℝ 2 μ => cvmStepBasis μ K a)).comp_aestronglyMeasurable
      (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd))).aemeasurable
  have hstep : Measure.map ((c * ·) ∘ fun ω => ⟪cvmLimitHatLp μ ω, cvmStepBasis μ K a⟫_ℝ)
      (cvmLimitProcess d) =
      (Measure.map (fun ω => ⟪cvmLimitHatLp μ ω, cvmStepBasis μ K a⟫_ℝ) (cvmLimitProcess d)).map
        (c * ·) :=
    (AEMeasurable.map_map_of_aemeasurable (Measurable.aemeasurable (by fun_prop)) hAEm).symm
  rw [hcoordEq, hstep, hraw, gaussianReal_map_const_mul]
  have hc2 : c ^ 2 = w⁻¹ := by rw [hcdef, inv_pow, Real.sq_sqrt hwnn]
  have hXnn : 0 ≤ X := cvmCovOperator_inner_self_nonneg μ (cvmStepBasis μ K a)
  have hdivnn : 0 ≤ X / w := div_nonneg hXnn hwnn
  congr 1
  · ring
  · apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal X hXnn, Real.coe_toNNReal (X / w) hdivnn,
      hc2, div_eq_inv_mul]

/-- **The Cramér–Wold criterion: every finite linear combination of the raw cell
coordinates `⟪e_a,Ĝ⟫` is exactly Gaussian.** For `t : (fixedNet d (4^K):Finset (CvMIndex d))
→ ℝ`, `∑_a t(a)·⟪e_a,Ĝ⟫ = ⟪combine t, Ĝ⟫` (linearity, `cvmLimitApproxCombine_eq_sum_stepBasis`),
so this is `cvmLimitHatCoord_map_eq_gaussianReal` specialized to `f := combine t` — certifying
the *joint* Gaussianity of `(⟪e_a,Ĝ⟫)_{a∈net}`. -/
theorem cvmStepCombination_map_eq_gaussianReal {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    (t : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ) :
    (cvmLimitProcess d).map
        (fun ω => ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)), t a * ⟪cvmStepBasis μ K a,
          cvmLimitHatLp μ ω⟫_ℝ) =
      gaussianReal 0 (⟪cvmCovOperator μ (cvmLimitApproxCombine μ K t),
        cvmLimitApproxCombine μ K t⟫_ℝ).toNNReal := by
  have hfun : (fun ω => ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)), t a *
      ⟪cvmStepBasis μ K a, cvmLimitHatLp μ ω⟫_ℝ) =
      fun ω => ⟪cvmLimitHatLp μ ω, cvmLimitApproxCombine μ K t⟫_ℝ := by
    funext ω
    rw [cvmLimitApproxCombine_eq_sum_stepBasis, inner_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [real_inner_smul_right, real_inner_comm (cvmLimitHatLp μ ω) (cvmStepBasis μ K a)]
  rw [hfun]
  exact cvmLimitHatCoord_map_eq_gaussianReal μ (hd := hd) (cvmLimitApproxCombine μ K t)

/-- **`Cov[⟪e_a,Ĝ⟫,⟪e_b,Ĝ⟫] = ⟪cvmCovOperator μ e_a, e_b⟫`**, the operator-pairing form of the
covariance, via `CvMKLCoordCovariance.cvmLimitHatCoord_cov_eq_inner` specialized to the step
basis. Both coordinates are mean-zero (`cvmLimitHatCoord_map_eq_gaussianReal`'s mean), so this
raw second moment *is* the covariance. -/
theorem cvmStepBasis_cov_eq_operator_inner {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    (a b : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    ∫ ω : CvMIndex d → ℝ, ⟪cvmStepBasis μ K a, cvmLimitHatLp μ ω⟫_ℝ *
        ⟪cvmStepBasis μ K b, cvmLimitHatLp μ ω⟫_ℝ ∂(cvmLimitProcess d) =
      ⟪cvmCovOperator μ (cvmStepBasis μ K a), cvmStepBasis μ K b⟫_ℝ := by
  have h := cvmLimitHatCoord_cov_eq_inner μ (hd := hd) (cvmStepBasis μ K a) (cvmStepBasis μ K b)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  show ⟪cvmStepBasis μ K a, cvmLimitHatLp μ ω⟫_ℝ * ⟪cvmStepBasis μ K b, cvmLimitHatLp μ ω⟫_ℝ =
    ⟪cvmLimitHatLp μ ω, cvmStepBasis μ K a⟫_ℝ * ⟪cvmLimitHatLp μ ω, cvmStepBasis μ K b⟫_ℝ
  rw [real_inner_comm (cvmStepBasis μ K a) (cvmLimitHatLp μ ω),
    real_inner_comm (cvmStepBasis μ K b) (cvmLimitHatLp μ ω)]

/-- **The normalized covariance identity**: `Cov[X_a,X_b] = ⟪cvmCovOperator μ e_a,e_b⟫ /
√(ν(S_{K,a})·ν(S_{K,b}))`. -/
theorem cvmStepCoord_cov_eq_operator_inner {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    (a b : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    ∫ ω : CvMIndex d → ℝ, cvmStepCoord μ K a ω * cvmStepCoord μ K b ω ∂(cvmLimitProcess d) =
      ⟪cvmCovOperator μ (cvmStepBasis μ K a), cvmStepBasis μ K b⟫_ℝ /
        Real.sqrt (cvmGalerkinWeight μ K (a : CvMIndex d) * cvmGalerkinWeight μ K (b : CvMIndex d)) := by
  unfold cvmStepCoord
  rw [Real.sqrt_mul (cvmGalerkinWeight_nonneg μ K _)]
  have hrw : ∀ ω : CvMIndex d → ℝ, ⟪cvmStepBasis μ K a, cvmLimitHatLp μ ω⟫_ℝ /
      Real.sqrt (cvmGalerkinWeight μ K (a : CvMIndex d)) *
      (⟪cvmStepBasis μ K b, cvmLimitHatLp μ ω⟫_ℝ /
        Real.sqrt (cvmGalerkinWeight μ K (b : CvMIndex d))) =
      (⟪cvmStepBasis μ K a, cvmLimitHatLp μ ω⟫_ℝ * ⟪cvmStepBasis μ K b, cvmLimitHatLp μ ω⟫_ℝ) /
        (Real.sqrt (cvmGalerkinWeight μ K (a : CvMIndex d)) *
          Real.sqrt (cvmGalerkinWeight μ K (b : CvMIndex d))) := by
    intro ω; ring
  simp_rw [hrw]
  rw [integral_div, cvmStepBasis_cov_eq_operator_inner μ (hd := hd) K a b]

end SteinGate
