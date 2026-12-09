/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP6 part I: the thin spectral adapter for `cvmCovOperator`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (CLT for
the CvM test statistic; the `prop:hilbert-clt` gap in
`preprints/13_dependence_robust_cvm/lean_support_index.md`). Instantiates mathlib's compact
self-adjoint spectral theory (`Mathlib/Analysis/InnerProductSpace/Spectrum.lean`,
`Mathlib/LinearAlgebra/Eigenspace/Basic.lean`) for the WP5 covariance operator
`cvmCovOperator μ : L²(μ) → L²(μ)` (`CvMCovOperatorCompact.lean`,
`CvMCovOperatorSelfAdjoint.lean`, `CvMCovOperatorPositive.lean`) and extracts the
nonnegative eigenvalue / eigenvector structure. Deliberately thin: the eigenvalue
enumeration with summability, the Gaussian KL coordinates `Z_m := ⟨G, e_m⟩`, and the
capstone identity `‖G‖₂² = Σ_m λ_m Z_m²` are separate WP6 items; the trace formula
`2⁻ᵈ − 3⁻ᵈ` and the explicit WP7 spectrum are out of scope.

## Roadmap
* `cvmCovOperator_isSymmetric` — ✔ predicate form (`LinearMap.IsSymmetric`) of WP5's
  `cvmCovOperator_inner_symm`
* `cvmCovOperator_isPositive` — ✔ `LinearMap.IsPositive` package (symmetry ∧ nonneg form)
* `cvmCovOperator_orthogonalFamily_eigenspaces` — ✔ spectral theorem: eigenspaces are
  pairwise orthogonal
* `cvmCovOperator_eigenspaces_span` — ✔ spectral theorem: eigenspaces span `L²(μ)`
* `cvmCovOperator_finiteDimensional_eigenspace` — ✔ spectral theorem: nonzero eigenspaces
  are finite-dimensional
* `cvmCovOperator_eigenvalue_nonneg` — ✔ nonnegative eigenvalues (`eigenvalue_nonneg_of_nonneg`)
* `cvmCovOperator_hasEigenvector` — ✔ eigenvector extraction (`HasEigenvalue.exists_hasEigenvector`)
* eigenvalue enumeration `(λ_m, e_m)` with summability `Σ_m λ_m < ∞` — ✔ the flattened,
  orthonormal eigenvector family is built in `CvMKLEnumeration.lean` (`CvMKLIndex`,
  `eigVec`, `eigVal`, `eigVec_orthonormal`, `eigVec_span_eq`); summability
  (`cvmCovOperator μ` is trace class) is established in `CvMKLSummabilityFull.lean`
  (`eigVal_summable`) via Bessel's inequality against WP5's `A*A` factorization — not via
  the candidate-family bound `tensorEigenval_summable` (`CvMKLSummability.lean`), which
  remains a separate, weaker statement (odd sector only)
* Gaussian KL coordinates `Z_m := ⟨G, e_m⟩` — ✔ `CvMKLNormalizedCoordinates.lean`,
  `CvMKLJointGaussianFinal.lean` (`cvmLimitHatKLStdCoord`, finite-vector joint law)
* `cvm_limitQuadratic_eq_weighted_chiSquare` (`‖G‖₂² = Σ_m λ_m Z_m²`) — ✔ the packaged capstone
  is `cvmLimitQ_eq_weighted_chiSquare_ae` (`CvMSpectralIdentification.lean`)
-/
import Mathlib
import SteinGate.CvM.CvMCovOperatorCompact
import SteinGate.CvM.CvMCovOperatorPositive

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-! ## Symmetry and positivity in mathlib's predicate form -/

/-- `cvmCovOperator` is self-adjoint in the sense of `LinearMap.IsSymmetric` — the
predicate form of WP5's `cvmCovOperator_inner_symm`. -/
theorem cvmCovOperator_isSymmetric :
    (cvmCovOperator μ : Lp ℝ (2 : ENNReal) μ →ₗ[ℝ] Lp ℝ (2 : ENNReal) μ).IsSymmetric := by
  intro f g
  exact cvmCovOperator_inner_symm μ f g

/-- `cvmCovOperator` is a positive operator: symmetric, with a nonnegative quadratic
form. -/
theorem cvmCovOperator_isPositive :
    LinearMap.IsPositive
      (cvmCovOperator μ : Lp ℝ (2 : ENNReal) μ →ₗ[ℝ] Lp ℝ (2 : ENNReal) μ) := by
  constructor
  · exact cvmCovOperator_isSymmetric μ
  · intro f
    simpa using cvmCovOperator_inner_self_nonneg μ f

/-! ## The spectral theorem for `cvmCovOperator` -/

/-- The eigenspaces of the self-adjoint `cvmCovOperator` are pairwise orthogonal. -/
theorem cvmCovOperator_orthogonalFamily_eigenspaces :
    OrthogonalFamily ℝ
      (fun a : ℝ =>
        Module.End.eigenspace (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a)
      (fun a : ℝ =>
        (Module.End.eigenspace (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a).subtypeₗᵢ) :=
  (cvmCovOperator_isSymmetric μ).orthogonalFamily_eigenspaces

/-- **The spectral theorem**: the compact self-adjoint `cvmCovOperator` is diagonalized
by its eigenspaces — their orthogonal complement is trivial. -/
theorem cvmCovOperator_eigenspaces_span :
    (⨆ a : ℝ,
        Module.End.eigenspace (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (cvmCovOperator_isCompactOperator μ) (cvmCovOperator_isSymmetric μ)

/-- Nonzero eigenspaces of the compact `cvmCovOperator` are finite-dimensional. -/
theorem cvmCovOperator_finiteDimensional_eigenspace (a : ℝ) (ha : a ≠ 0) :
    FiniteDimensional ℝ
      (Module.End.eigenspace (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (cvmCovOperator_isCompactOperator μ) a ha

/-- Eigenvalues of the positive operator `cvmCovOperator` are nonnegative. -/
theorem cvmCovOperator_eigenvalue_nonneg {a : ℝ}
    (ha : Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a) :
    0 ≤ a := by
  refine eigenvalue_nonneg_of_nonneg ha ?_
  intro x
  simpa [← cvmCovOperator_inner_symm μ x x] using cvmCovOperator_inner_self_nonneg μ x

/-- Every eigenvalue of `cvmCovOperator` is witnessed by a nonzero eigenvector `v` with
`cvmCovOperator μ v = a • v`. -/
theorem cvmCovOperator_hasEigenvector {a : ℝ}
    (ha : Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a) :
    ∃ v : Lp ℝ (2 : ENNReal) μ, v ≠ 0 ∧ cvmCovOperator μ v = a • v := by
  rcases ha.exists_hasEigenvector with ⟨v, hv⟩
  rw [Module.End.hasEigenvector_iff] at hv
  exact ⟨v, hv.2, Module.End.mem_eigenspace_iff.mp hv.1⟩

end SteinGate
