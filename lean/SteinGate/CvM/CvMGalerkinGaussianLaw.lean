/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The finite Gaussian-vector law of the Galerkin sample (Phase 2)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12 (certified
finite-rank spectral approximation). Identifies the finite vector
`X_K = (G(a))_{a ∈ J_K}` (the KL limit process restricted to the level-`K` dyadic net) as
a genuine multivariate Gaussian, and its weighted version `D_K X_K` (weights `√w_{K,a}`,
matching `CvMGalerkinFiniteRank.lean`'s `cvmGalerkinWeight`) as having the congruence-
transformed covariance `B_K = D_K C_K D_K`. No matrix diagonalization is used here — the
whole file is pure finite-dimensional Gaussian identification plus elementary PSD algebra.

## Route

`cvmLimitProcess d`'s finite-dimensional marginals are already pinned down exactly:
`isProjectiveLimit_cvmLimitProcess` identifies the pushforward along `Finset.restrict I`
with `projectiveFamily d I`, itself *defined* as the pushforward of
`multivariateGaussian 0 (covMatrix I)` along the canonical `(I → ℝ) ≃ EuclideanSpace ℝ I`
identification (`GeneralDCvMProcessProjectiveFamily.lean`). Composing the two pushforwards
and cancelling the identification's inverse gives `cvmGalerkinVector_map_eq_multivariateGaussian`
directly, with `I := fixedNet d (4^K)`, `C_K := covMatrix I`. `B_K := D_K C_K D_K` inherits
Hermitian-ness and positive-semidefiniteness from `C_K` (already `covMatrix_posSemidef`) by
elementary congruence-transform algebra, since `D_K` is diagonal (hence symmetric) with
nonnegative real entries.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinFiniteRank
import SteinGate.CvM.CvMEigenTensorGeneralD

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical Matrix

variable {d : ℕ} [Nonempty (CvMIndex d)]

/-- **The Galerkin sample vector**, packaged in `EuclideanSpace ℝ (fixedNet d (4^K))`: the
KL limit process `ω` restricted to the level-`K` net. -/
noncomputable def cvmGalerkinVector (K : ℕ) (ω : CvMIndex d → ℝ) :
    EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)) :=
  MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)
    (Finset.restrict (fixedNet d (4 ^ K)) ω)

theorem measurable_cvmGalerkinVector (K : ℕ) : Measurable (cvmGalerkinVector (d := d) K) :=
  (MeasurableEquiv.measurable _).comp (Finset.measurable_restrict _)

/-- **The finite covariance matrix `C_K`**: the restriction of the KL limit covariance to
the level-`K` net. -/
noncomputable abbrev cvmGalerkinCovMatrix (d K : ℕ) :
    Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d)) (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ :=
  covMatrix (fixedNet d (4 ^ K))

/-- **`X_K` is genuinely multivariate Gaussian**, with covariance `C_K`: the pushforward of
`cvmLimitProcess d` under `cvmGalerkinVector K`. -/
theorem cvmGalerkinVector_map_eq_multivariateGaussian (K : ℕ) :
    (cvmLimitProcess d).map (cvmGalerkinVector K)
      = multivariateGaussian (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
          (cvmGalerkinCovMatrix d K) := by
  have e1 : (cvmLimitProcess d).map (cvmGalerkinVector K)
      = ((cvmLimitProcess d).map (Finset.restrict (fixedNet d (4 ^ K)))).map
          (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)) :=
    (Measure.map_map (MeasurableEquiv.measurable _) (Finset.measurable_restrict _)).symm
  have e2 : ((cvmLimitProcess d).map (Finset.restrict (fixedNet d (4 ^ K)))).map
        (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ))
      = (projectiveFamily d (fixedNet d (4 ^ K))).map
          (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)) := by
    rw [isProjectiveLimit_cvmLimitProcess d (fixedNet d (4 ^ K))]
  have e3 : (projectiveFamily d (fixedNet d (4 ^ K))).map
        (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ))
      = ((multivariateGaussian (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
            (cvmGalerkinCovMatrix d K)).map
          (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)).symm).map
          (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)) := rfl
  have e4 : ((multivariateGaussian (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
        (cvmGalerkinCovMatrix d K)).map
      (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)).symm).map
      (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ))
      = multivariateGaussian (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
          (cvmGalerkinCovMatrix d K) := by
    rw [Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
    have hid : ⇑(MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ))
        ∘ ⇑(MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)).symm = id :=
      funext (fun x => (MeasurableEquiv.toLp 2 _).apply_symm_apply x)
    rw [hid, Measure.map_id]
  rw [e1, e2, e3, e4]

/-- **The Nystrom weight diagonal `D_K`**: entries `√w_{K,a}`. -/
noncomputable def cvmGalerkinWeightSqrt (d K : ℕ) (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    ℝ :=
  Real.sqrt (cvmGalerkinWeight (cvmIndexMeasure d) K (a : CvMIndex d))

noncomputable abbrev cvmGalerkinWeightMatrix (d K : ℕ) :
    Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d)) (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ :=
  Matrix.diagonal (cvmGalerkinWeightSqrt d K)

theorem cvmGalerkinWeightMatrix_isHermitian (d K : ℕ) :
    (cvmGalerkinWeightMatrix d K).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- **`B_K = D_K C_K D_K`**, the weighted finite covariance matrix. -/
noncomputable def cvmGalerkinWeightedCovMatrix (d K : ℕ) :
    Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d)) (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ :=
  cvmGalerkinWeightMatrix d K * cvmGalerkinCovMatrix d K * cvmGalerkinWeightMatrix d K

/-- **`Q_{d,K} = ‖D_K X_K‖²`.** The finite-rank quadratic functional (Phase 1) is exactly
the squared Euclidean norm of the weight-diagonal applied to the (plain, unwrapped)
Galerkin sample vector. No matrix diagonalization is used. -/
theorem cvmGalerkinQuadratic_eq_weightedVector_norm_sq (K : ℕ) (ω : CvMIndex d → ℝ) :
    cvmGalerkinQuadratic (cvmIndexMeasure d) K ω
      = ‖(WithLp.toLp 2 (cvmGalerkinWeightMatrix d K *ᵥ Finset.restrict (fixedNet d (4 ^ K)) ω) :
          EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  unfold cvmGalerkinQuadratic cvmGalerkinWeightMatrix cvmGalerkinWeightSqrt
  apply Finset.sum_congr rfl
  intro a _
  simp only [WithLp.ofLp_toLp, Matrix.mulVec_diagonal, Finset.restrict, Real.norm_eq_abs,
    sq_abs, mul_pow]
  rw [Real.sq_sqrt (cvmGalerkinWeight_nonneg (cvmIndexMeasure d) K (a : CvMIndex d))]

/-- **`B_K` is Hermitian.** `D_K` is diagonal (hence symmetric) and `C_K` is symmetric, so
`(D_K C_K D_K)ᵀ = D_Kᵀ C_Kᵀ D_Kᵀ = D_K C_K D_K`. -/
theorem cvmGalerkinCovMatrix_isHermitian (d K : ℕ) :
    (cvmGalerkinWeightedCovMatrix d K).IsHermitian := by
  unfold cvmGalerkinWeightedCovMatrix Matrix.IsHermitian
  set D := cvmGalerkinWeightMatrix d K
  set C := cvmGalerkinCovMatrix d K
  calc (D * C * D)ᴴ = Dᴴ * (D * C)ᴴ := Matrix.conjTranspose_mul _ _
    _ = Dᴴ * (Cᴴ * Dᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = D * (C * D) := by
        rw [(cvmGalerkinWeightMatrix_isHermitian d K).eq,
          (covMatrix_posSemidef (fixedNet d (4 ^ K))).isHermitian.eq]
    _ = D * C * D := by rw [Matrix.mul_assoc]

/-- **`B_K` is positive semidefinite.** A real diagonal-congruence transform of a PSD
matrix by a real diagonal matrix is PSD: for every `x`, `xᵀ B_K x = (D_K x)ᵀ C_K (D_K x) ≥ 0`
since `C_K` is PSD. -/
theorem cvmGalerkinCovMatrix_posSemidef (d K : ℕ) :
    (cvmGalerkinWeightedCovMatrix d K).PosSemidef := by
  have hC := covMatrix_posSemidef (fixedNet d (4 ^ K))
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (cvmGalerkinCovMatrix_isHermitian d K)
  intro x
  unfold cvmGalerkinWeightedCovMatrix
  set D := cvmGalerkinWeightMatrix d K with hDdef
  set C := cvmGalerkinCovMatrix d K with hCdef
  -- goal: 0 ≤ star x ⬝ᵥ (D * C * D) *ᵥ x
  have hDT : Dᵀ = D := Matrix.IsSymm.eq (cvmGalerkinWeightMatrix_isHermitian d K)
  have hunfold : (D * C * D) *ᵥ x = D *ᵥ (C *ᵥ (D *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hxstar : star x ᵥ* D = D *ᵥ x := by
    rw [← Matrix.mulVec_transpose, hDT]
    funext i
    simp [star_trivial]
  rw [hunfold, Matrix.dotProduct_mulVec, hxstar]
  have hnn := hC.dotProduct_mulVec_nonneg (D *ᵥ x)
  simpa using hnn

end SteinGate
