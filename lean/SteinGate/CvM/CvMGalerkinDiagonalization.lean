/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The finite Nystrom law is a weighted chi-square (Galerkin/Nystrom, Phase 3)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12 (certified
finite-rank spectral approximation), Phase 3. Phase 1 (`CvMGalerkinFiniteRank.lean`) gives
the exact finite-rank quadratic functional `Q_{d,K}`; Phase 2 (`CvMGalerkinGaussianLaw.lean`)
gives the law of the raw level-`K` sample vector and the weighted covariance matrix `B_K`.
This file diagonalizes `B_K` and identifies the law of `Q_{d,K}` itself as a weighted
chi-square `Σ_r θ_{K,r} Z_r²` for i.i.d. standard Gaussians `Z_r`, where `θ_{K,r} ≥ 0` are
`B_K`'s eigenvalues.

**Route (static Cramér–Wold, not a fresh characteristic-function proof).** Mathlib's
spectral theorem (`Matrix.IsHermitian.spectral_theorem`,
`Matrix.IsHermitian.eigenvectorUnitary`) supplies the diagonalization certificate directly,
so no bespoke finite-dimensional diagonalization is proved here. The genuinely new
ingredient is `map_multivariateGaussian_linear`: for `L : Matrix κ ι ℝ`, the pushforward of
`N(0,S)` under `x ↦ Lx` is `N(0, LSLᵀ)`. Its proof is a *static* Cramér–Wold argument: for
every direction `t`, `⟪Lx,t⟫ = ⟪x,Lᵀt⟫` (adjoint identity via `Matrix.dotProduct_mulVec` +
`Matrix.mulVec_transpose`), so `CramerWold.map_inner_multivariateGaussian` identifies the
scalar marginal's law as `gaussianReal 0 (t⬝ᵥ(LSLᵀ)*ᵥt)` (matrix algebra collapses
`(Lᵀt)⬝ᵥS*ᵥ(Lᵀt)` to `t⬝ᵥ(LSLᵀ)*ᵥt`), and
`CvMKLJointGaussian.law_eq_multivariateGaussian_of_forall_map_inner` — the *static*
(single-law) Cramér–Wold reduction already proved for the KL coordinates — turns that family
of scalar identifications into the vector law. This reuses existing characteristic-function
uniqueness rather than re-deriving it.

Given `L_K = U_K · diag(√θ_K)` from the spectral theorem applied to `B_K`
(`posSemidef_eq_mul_transpose`, itself just `spectral_theorem` unwound via
`Unitary.conjStarAlgAut_apply`), `L_K L_Kᵀ = B_K` by construction, and unitarity
(`Uᵀ U = 1`, `Matrix.mem_unitaryGroup_iff'`) gives `‖L_K z‖² = Σ_r θ_{K,r} z_r²`
(`norm_toLp_mulVec_of_orthogonal` peels off `U_K`, leaving the diagonal square). Composing:
the weighted level-`K` vector has law `N(0,B_K)` (Phase 2's raw-vector law pushed through the
weight matrix via `map_multivariateGaussian_linear`); `N(0,B_K) = N(0,L_K L_Kᵀ)` is itself
the pushforward of the standard Gaussian `N(0,I) = Measure.pi (fun _ ↦ gaussianReal 0 1)`
(`CvMKLIndependence.multivariateGaussian_identity_eq_pi_gaussianReal`) under `L_K`
(`map_multivariateGaussian_linear` again, with `S = I`); and `Q_{d,K} = ‖·‖²` of the weighted
vector (Phase 2's `cvmGalerkinQuadratic_eq_weightedVector_norm_sq`). Chaining these four
facts through `Measure.map_map` gives the headline.

## What this closes

* **`map_multivariateGaussian_linear`** — reusable: linear pushforward of a centered
  multivariate Gaussian, by static Cramér–Wold.
* **`hermitian_spectral_transpose`**, **`posSemidef_eq_mul_transpose`** — the spectral
  theorem unwound to the plain matrix identity `B = L Lᵀ` for `L = U · diag(√eigenvalues)`.
* **`cvmGalerkinQuadratic_map_eq_weightedChiSquare`** — **the headline**: `Q_{d,K}` pushed
  forward under the KL limit law is exactly `Σ_r θ_{K,r} Z_r²` for i.i.d. `Z_r ~ N(0,1)`.

## What remains open

Phase 4 (certified `L¹` error `E|Q_d − Q_{d,K}| ≤ 2√(d/4^K)`) and Phase 5 (certified
critical-value enclosure) are separate files, not started here. Numerical certification
(rational/interval enclosures for `B_K`'s entries, eigenvalues, and tail probabilities) is a
later layer: `Matrix.eigenvalues` is noncomputable, so this file supplies the *abstract*
diagonalization certificate only.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinGaussianLaw
import SteinGate.Lattice.CramerWold
import SteinGate.CvM.CvMKLJointGaussian
import SteinGate.CvM.CvMKLIndependence

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical Matrix RealInnerProductSpace

variable {d : ℕ} [Nonempty (CvMIndex d)]

section Generic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral theorem, unwound to plain matrix multiplication: `B = U · diag(eigenvalues)
· Uᵀ`, for the unitary `U` mathlib's spectral theorem supplies. -/
theorem hermitian_spectral_transpose (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    B = (hB.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hB.eigenvalues *
        (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  conv_lhs => rw [hB.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  congr 2

/-- **The finite diagonalization certificate.** For a positive semidefinite `B`, `B = L Lᵀ`
where `L = U · diag(√eigenvalues)` and `U` is `B`'s eigenvector unitary. -/
theorem posSemidef_eq_mul_transpose (B : Matrix n n ℝ) (hB : B.PosSemidef) :
    B = ((hB.1.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i => Real.sqrt (hB.1.eigenvalues i))) *
      ((hB.1.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i => Real.sqrt (hB.1.eigenvalues i)))ᵀ := by
  set U := (hB.1.eigenvectorUnitary : Matrix n n ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have h1 := (hB.1.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  have hspec : B = U * Matrix.diagonal hB.1.eigenvalues * Uᵀ :=
    hermitian_spectral_transpose B hB.1
  set D := Matrix.diagonal (fun i => Real.sqrt (hB.1.eigenvalues i)) with hDdef
  have hDD : D * D = Matrix.diagonal hB.1.eigenvalues := by
    rw [hDdef, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hB.eigenvalues_nonneg i)
  show B = U * D * (U * D)ᵀ
  rw [Matrix.transpose_mul, hDdef, Matrix.diagonal_transpose, ← hDdef,
    Matrix.mul_assoc U D (D * Uᵀ), ← Matrix.mul_assoc D D Uᵀ, hDD, ← Matrix.mul_assoc U _ Uᵀ]
  exact hspec

/-- Measurability of `x ↦ WithLp.toLp 2 (L *ᵥ x)` between Euclidean spaces. -/
theorem measurable_toLp_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ n ℝ) :
    Measurable
      (fun x : EuclideanSpace ℝ n => (WithLp.toLp 2 (L *ᵥ (x : n → ℝ)) : EuclideanSpace ℝ κ)) := by
  have hofLp : Measurable (fun x : EuclideanSpace ℝ n => (x : n → ℝ)) :=
    (MeasurableEquiv.toLp 2 (n → ℝ)).symm.measurable
  apply (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable.comp
  exact Measurable.of_eval (fun k =>
    Finset.measurable_sum Finset.univ (f := fun i (x : EuclideanSpace ℝ n) => L k i * x.ofLp i)
      (fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hofLp)))

/-- **Reusable linear pushforward for the centered multivariate Gaussian, by static
Cramér–Wold**: `⟪Lx,t⟫ = ⟪x,Lᵀt⟫` reduces every directional marginal of the image law to
`map_inner_multivariateGaussian`, and `law_eq_multivariateGaussian_of_forall_map_inner`
(the static Cramér–Wold reduction) identifies the vector law from those marginals. -/
theorem map_multivariateGaussian_linear {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (L : Matrix κ n ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ n) S).map
        (fun x : EuclideanSpace ℝ n => (WithLp.toLp 2 (L *ᵥ (x : n → ℝ)) : EuclideanSpace ℝ κ))
      = multivariateGaussian (0 : EuclideanSpace ℝ κ) (L * S * Lᵀ) := by
  have hLSLt : (L * S * Lᵀ).PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same L
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  set X : EuclideanSpace ℝ n → EuclideanSpace ℝ κ :=
    fun x => (WithLp.toLp 2 (L *ᵥ (x : n → ℝ)) : EuclideanSpace ℝ κ) with hXdef
  apply law_eq_multivariateGaussian_of_forall_map_inner
    (multivariateGaussian (0 : EuclideanSpace ℝ n) S) hLSLt X (measurable_toLp_mulVec L)
  intro t
  have hpoint : ∀ x : EuclideanSpace ℝ n, ⟪X x, t⟫
      = ⟪x, (WithLp.toLp 2 (Lᵀ *ᵥ (t : κ → ℝ)) : EuclideanSpace ℝ n)⟫ := by
    intro x
    rw [hXdef]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcongr : (fun x => ⟪X x, t⟫) = (fun x => ⟪x, (WithLp.toLp 2 (Lᵀ *ᵥ (t : κ → ℝ)) :
      EuclideanSpace ℝ n)⟫) := funext hpoint
  rw [hcongr, map_inner_multivariateGaussian hS]
  have halg : (t : κ → ℝ) ⬝ᵥ (L * S * Lᵀ) *ᵥ (t : κ → ℝ)
      = ((WithLp.toLp 2 (Lᵀ *ᵥ (t : κ → ℝ)) : EuclideanSpace ℝ n) : n → ℝ) ⬝ᵥ
        S *ᵥ ((WithLp.toLp 2 (Lᵀ *ᵥ (t : κ → ℝ)) : EuclideanSpace ℝ n) : n → ℝ) := by
    simp only [WithLp.ofLp_toLp]
    have h1 : (L * S * Lᵀ) *ᵥ (t : κ → ℝ) = L *ᵥ (S *ᵥ (Lᵀ *ᵥ (t : κ → ℝ))) := by
      simp [Matrix.mul_assoc]
    rw [h1]
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [halg]

/-- Norm is preserved by `mulVec` against an orthogonal matrix (`Uᵀ * U = 1`). -/
theorem norm_toLp_mulVec_of_orthogonal {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (w : n → ℝ) :
    ‖(WithLp.toLp 2 (U *ᵥ w) : EuclideanSpace ℝ n)‖ ^ 2
      = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ n)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  simp only [WithLp.ofLp_toLp]
  have heq : ∑ i, ‖(U *ᵥ w) i‖ ^ 2 = (U *ᵥ w) ⬝ᵥ (U *ᵥ w) := by
    simp [dotProduct, sq, Real.norm_eq_abs, sq_abs]
  have heq2 : ∑ i, ‖w i‖ ^ 2 = w ⬝ᵥ w := by
    simp [dotProduct, sq, Real.norm_eq_abs, sq_abs]
  rw [heq, heq2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

end Generic

/-- **The finite Nystrom law is a weighted chi-square.** `Q_{d,K}` pushed forward under the
KL limit law is exactly the law of `Σ_r θ_{K,r} Z_r²` for i.i.d. standard Gaussians `Z_r`,
where `θ_{K,r}` are the eigenvalues of the weighted level-`K` covariance matrix `B_K`. -/
theorem cvmGalerkinQuadratic_map_eq_weightedChiSquare (K : ℕ) :
    (cvmLimitProcess d).map (cvmGalerkinQuadratic (cvmIndexMeasure d) K) =
      (Measure.pi (fun _ : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) => gaussianReal 0 1)).map
        (fun w => ∑ r : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
          (cvmGalerkinCovMatrix_isHermitian d K).eigenvalues r * (w r) ^ 2) := by
  set hBherm := cvmGalerkinCovMatrix_isHermitian d K with hBhermdef
  set hBpsd := cvmGalerkinCovMatrix_posSemidef d K with hBpsddef
  set U := (hBherm.eigenvectorUnitary :
      Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d)) (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ)
    with hUdef
  set θ := hBherm.eigenvalues with hθdef
  set D := Matrix.diagonal (fun r => Real.sqrt (θ r)) with hDdef
  set LK := U * D with hLKdef
  have hBeq : cvmGalerkinWeightedCovMatrix d K = LK * LKᵀ := by
    have hh : hBherm = hBpsd.1 := Subsingleton.elim _ _
    rw [hLKdef, hUdef, hDdef, hθdef, hh]
    exact posSemidef_eq_mul_transpose (cvmGalerkinWeightedCovMatrix d K) hBpsd
  have hCpsd : (cvmGalerkinCovMatrix d K).PosSemidef := covMatrix_posSemidef _
  -- Step A: the weighted vector's law is `N(0, B_K)`.
  set φ : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)) →
      EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)) :=
    fun x => (WithLp.toLp 2 (cvmGalerkinWeightMatrix d K *ᵥ (x : _ → ℝ)) :
      EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d))) with hφdef
  have hφm : Measurable φ := measurable_toLp_mulVec (cvmGalerkinWeightMatrix d K)
  have hWeightedLaw : (cvmLimitProcess d).map (φ ∘ cvmGalerkinVector K) =
      multivariateGaussian 0 (cvmGalerkinWeightedCovMatrix d K) := by
    have e1 : (cvmLimitProcess d).map (φ ∘ cvmGalerkinVector K)
        = Measure.map φ (Measure.map (cvmGalerkinVector K) (cvmLimitProcess d)) :=
      (Measure.map_map hφm (measurable_cvmGalerkinVector K)).symm
    have e2 : Measure.map φ (Measure.map (cvmGalerkinVector K) (cvmLimitProcess d))
        = Measure.map φ (multivariateGaussian 0 (cvmGalerkinCovMatrix d K)) := by
      rw [cvmGalerkinVector_map_eq_multivariateGaussian]
    have e3 : Measure.map φ (multivariateGaussian 0 (cvmGalerkinCovMatrix d K))
        = multivariateGaussian 0 (cvmGalerkinWeightMatrix d K * cvmGalerkinCovMatrix d K *
            (cvmGalerkinWeightMatrix d K)ᵀ) :=
      map_multivariateGaussian_linear hCpsd (cvmGalerkinWeightMatrix d K)
    have e4 : cvmGalerkinWeightMatrix d K * cvmGalerkinCovMatrix d K *
        (cvmGalerkinWeightMatrix d K)ᵀ = cvmGalerkinWeightedCovMatrix d K := by
      unfold cvmGalerkinWeightedCovMatrix cvmGalerkinWeightMatrix
      rw [Matrix.diagonal_transpose]
    rw [e1, e2, e3, e4]
  -- Step B: `Q_{d,K} = ‖φ ∘ (raw vector)‖²` pointwise.
  have hpointEq : ∀ ω : CvMIndex d → ℝ,
      cvmGalerkinQuadratic (cvmIndexMeasure d) K ω = ‖φ (cvmGalerkinVector K ω)‖ ^ 2 := by
    intro ω
    rw [cvmGalerkinQuadratic_eq_weightedVector_norm_sq]
    rfl
  have hQeq : cvmGalerkinQuadratic (cvmIndexMeasure d) K =
      (fun y : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)) => ‖y‖ ^ 2) ∘
        (φ ∘ cvmGalerkinVector K) :=
    funext hpointEq
  have hnormMeas : Measurable
      (fun y : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)) => ‖y‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  -- Step C: `N(0,B_K) = N(0,LK LKᵀ)` is the pushforward of the standard Gaussian under `LK`.
  have hUtU : Uᵀ * U = 1 := by
    have h1 := (hBherm.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  set ψ : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)) →
      EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)) :=
    fun x => (WithLp.toLp 2 (LK *ᵥ (x : _ → ℝ)) :
      EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d))) with hψdef
  have hLKm : Measurable ψ := measurable_toLp_mulVec LK
  have hLK1 : multivariateGaussian 0 (LK * LKᵀ) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
          (1 : Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d))
            (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ)).map ψ := by
    have h := map_multivariateGaussian_linear Matrix.PosSemidef.one LK
    rw [Matrix.mul_one] at h
    exact h.symm
  -- Step D: `‖LK w‖² = Σ_r θ_r w_r²`.
  have hnormLK : ∀ w : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ,
      ‖(WithLp.toLp 2 (LK *ᵥ w) : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))‖ ^ 2
        = ∑ r : (fixedNet d (4 ^ K) : Finset (CvMIndex d)), θ r * (w r) ^ 2 := by
    intro w
    have hLKw : LK *ᵥ w = U *ᵥ (D *ᵥ w) := by rw [hLKdef, Matrix.mulVec_mulVec]
    rw [hLKw, norm_toLp_mulVec_of_orthogonal hUtU, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro r _
    simp only [WithLp.ofLp_toLp]
    rw [hDdef, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (hBpsd.eigenvalues_nonneg r)]
  -- Assemble.
  have e1 : (cvmLimitProcess d).map (cvmGalerkinQuadratic (cvmIndexMeasure d) K)
      = Measure.map (fun y => ‖y‖ ^ 2) (Measure.map (φ ∘ cvmGalerkinVector K) (cvmLimitProcess d)) := by
    rw [hQeq]
    exact (Measure.map_map hnormMeas (hφm.comp (measurable_cvmGalerkinVector K))).symm
  have e2 : Measure.map (fun y => ‖y‖ ^ 2) (Measure.map (φ ∘ cvmGalerkinVector K) (cvmLimitProcess d))
      = Measure.map (fun y => ‖y‖ ^ 2) (multivariateGaussian 0 (cvmGalerkinWeightedCovMatrix d K)) := by
    rw [hWeightedLaw]
  have e3 : Measure.map (fun y => ‖y‖ ^ 2) (multivariateGaussian 0 (cvmGalerkinWeightedCovMatrix d K))
      = Measure.map (fun y => ‖y‖ ^ 2) (multivariateGaussian 0 (LK * LKᵀ)) := by
    rw [hBeq]
  have e4 : Measure.map (fun y => ‖y‖ ^ 2) (multivariateGaussian 0 (LK * LKᵀ))
      = Measure.map (fun y => ‖y‖ ^ 2) ((multivariateGaussian
          (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
          (1 : Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d))
            (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ)).map ψ) := by
    rw [hLK1]
  have e5 : Measure.map (fun y => ‖y‖ ^ 2) ((multivariateGaussian
        (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
        (1 : Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d))
          (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ)).map ψ)
      = Measure.map ((fun y => ‖y‖ ^ 2) ∘ ψ)
        (multivariateGaussian (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
          (1 : Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d))
            (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ)) :=
    Measure.map_map hnormMeas hLKm
  have e6 : multivariateGaussian (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
        (1 : Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d))
          (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ)
      = (Measure.pi (fun _ : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) => gaussianReal 0 1)).map
          (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)) :=
    multivariateGaussian_identity_eq_pi_gaussianReal
  have e7 : Measure.map ((fun y => ‖y‖ ^ 2) ∘ ψ)
        (multivariateGaussian (0 : EuclideanSpace ℝ (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
          (1 : Matrix (fixedNet d (4 ^ K) : Finset (CvMIndex d))
            (fixedNet d (4 ^ K) : Finset (CvMIndex d)) ℝ))
      = Measure.map ((fun y => ‖y‖ ^ 2) ∘ ψ)
        ((Measure.pi (fun _ : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) => gaussianReal 0 1)).map
          (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ))) := by
    rw [e6]
  have e8 : Measure.map ((fun y => ‖y‖ ^ 2) ∘ ψ)
        ((Measure.pi (fun _ : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) => gaussianReal 0 1)).map
          (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)))
      = Measure.map (((fun y => ‖y‖ ^ 2) ∘ ψ) ∘
          (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)))
        (Measure.pi (fun _ : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) => gaussianReal 0 1)) :=
    Measure.map_map (hnormMeas.comp hLKm) (MeasurableEquiv.toLp 2 _).measurable
  have hfin : (((fun y => ‖y‖ ^ 2) ∘ ψ) ∘
        (MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)))
      = fun w : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ =>
          ∑ r : (fixedNet d (4 ^ K) : Finset (CvMIndex d)), θ r * (w r) ^ 2 := by
    funext w
    simp only [Function.comp_apply, hψdef]
    have hw : ((MeasurableEquiv.toLp 2 ((fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)) w :
        (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ) = w := rfl
    rw [hw]
    exact hnormLK w
  rw [e1, e2, e3, e4, e5, e7, e8, hfin]

end SteinGate
