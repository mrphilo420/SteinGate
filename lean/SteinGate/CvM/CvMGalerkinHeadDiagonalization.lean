/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The active-grid vector's Gaussian law and the head quadratic's weighted chi-square law

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, design item 8 prerequisite. Phase 2 (`CvMGalerkinGaussianLaw.lean`)
identified the *full* level-`K` net sample vector as multivariate Gaussian; Phase 3
(`CvMGalerkinDiagonalization.lean`) diagonalized it into a weighted chi-square law. This
file redoes both steps for the *active-grid* vector (`CvMGalerkinActiveGrid.lean`'s
reindexing) and the *head* quadratic (`CvMGalerkinRationalHead.lean`'s `Vᵀy`
compression) — the missing probabilistic bridge needed before
`Numerics/WeightedChiSquareBoxTail.lean` can be applied to the actual CvM head statistic:
its soundness theorem is stated for `Σᵢ λᵢZᵢ²` under `Measure.pi (fun _ ↦ gaussianReal 0
1)`, and this file supplies the fact that `cvmGalerkinHeadQuadratic` genuinely has that
law, with weights `λᵢ = c·θᵢ` where `c = 1/(2^d·m^d)` is the active-grid constant weight
and `θᵢ` are the eigenvalues of the **unweighted** head covariance `S = VᵀC_active V`
(`C_active := cvmGalerkinActiveCovMatrix d m`).

## Route

Phase 2's argument only used two structural facts about the level-`K` net: it is a finite
subset of `CvMIndex d` (giving access to `isProjectiveLimit_cvmLimitProcess`,
`projectiveFamily`, `covMatrix`, all generic over any `Finset (CvMIndex d)`), and the
weighting step was *linear*, reusable via `map_multivariateGaussian_linear`
(`CvMGalerkinDiagonalization.lean`'s `section Generic`, already fully generic — no new
analytical work needed there). The only new content here is *reindexing*: the active grid
`CvMGalerkinActiveIndex d m` is not itself a `Finset (CvMIndex d)`, so this file first
transports the law across the canonical bijection `activeGridEquiv : CvMGalerkinActiveIndex
d m ≃ ↥(activeGridFinset d m)` (`activeGridPoint`'s injectivity, already available from
`CvMGalerkinActiveGrid.lean`) via its `PEquiv.toMatrix` — a genuine permutation matrix,
handled by the *same* `map_multivariateGaussian_linear` linear-pushforward lemma, with
orthogonality (`Lᵀ·L = 1`) and the covariance-conjugation identity (`L·S·Lᵀ = S.submatrix e
e`) proved via Mathlib's `PEquiv`/`Equiv.toPEquiv` API rather than by hand.

Diagonalizing the **unweighted** head matrix `S = VᵀC_active V` then reuses
`CvMGalerkinDiagonalization.lean`'s
`hermitian_spectral_transpose`/`posSemidef_eq_mul_transpose`/`norm_toLp_mulVec_of_orthogonal`
verbatim (all generic over any Hermitian/PSD real matrix), following
`cvmGalerkinQuadratic_map_eq_weightedChiSquare`'s proof structure exactly.

## What this closes

* `activeGridPoint_injective`, `activeGridFinset`, `activeGridEquiv`, `activeGridEquiv_coe`
  — the active grid's identification with a genuine `Finset (CvMIndex d)`.
* `permMatrix_transpose`, `permMatrix_orthogonal`, `permMatrix_conj_submatrix` — the
  reusable `PEquiv`-based permutation-matrix facts.
* **`activeGridVector_map_eq_multivariateGaussian`** — the active-grid vector is genuinely
  multivariate Gaussian with covariance `cvmGalerkinActiveCovMatrix d m`.
* **`cvmGalerkinHeadQuadratic_map_eq_weightedChiSquare`** — `cvmGalerkinHeadQuadratic K V`
  pushed forward under `cvmLimitProcess d` is exactly `c · Σᵢ θᵢ Zᵢ²` for i.i.d. standard
  Gaussians `Z`, where `θᵢ` are the eigenvalues of the **unweighted** head covariance
  `S = VᵀC_active V` (`C_active := cvmGalerkinActiveCovMatrix d (4^K)`) and
  `c = 1/(2^d·(4^K)^d)` is the active-grid constant weight. The actual chi-square
  weights are `c·θᵢ`, not `θᵢ` alone.

## What remains open

Connecting this law identity to `Numerics/WeightedChiSquareBoxTail.lean`'s
`Measure.pi`-indexed `eventSet` is direct: both this theorem and the box-tail checker
already use `Fin rk` as the index type, so no `Fintype`-reindexing is needed. The
assembly is:
1. **Head-law bounds.** Certify unweighted eigenvalue intervals `ℓᵢ ≤ θᵢ ≤ uᵢ`, then
   pass the scaled intervals `c·ℓᵢ ≤ c·θᵢ ≤ c·uᵢ` to the box-tail checker (the
   chi-square weights are `c·θᵢ`, not `θᵢ`).
2. **Rational residual.** The raw residual is `τ_raw = tr(C_active) − tr(S)`, computed
   exactly in `ℚ` by `CvMGalerkinRationalHead.lean`'s `residualTraceRat`. Scale it:
   `τ_K = c·τ_raw` (same constant `c = 1/(2^d·(4^K)^d)`), equivalently
   `τ_K = tr(B_K) − tr(VᵀB_KV)` where `B_K := c·C_active` is the *weighted* covariance
   (reserved notation — do **not** call `C_active` weighted).
3. **Head-to-full tail bounds** via `CvMGalerkinHeadTail.lean`'s coupling, then Phase 5's
   (`CvMGalerkinCriticalValue.lean`) quantile enclosure — yielding the final certified
   `q_{d,α}` bracket. Concretely, the d=2 certificate (#33) should output:
   (a) scaled eigenvalue-bracket soundness `c·ℓᵢ ≤ c·θᵢ ≤ c·uᵢ`;
   (b) box-certificate bounds for the actual head statistic;
   (c) the rational residual-scaling identity `τ_K = c·τ_raw`;
   (d) head-to-full tail bounds;
   (e) the final certified `q_{2,α}` interval.

This module is stage 12.16's closed probabilistic prerequisite; the concrete `d=2`
certificate (#33) is the active stage — not attempted in this file.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinActiveGrid
import SteinGate.CvM.CvMGalerkinDiagonalization
import SteinGate.CvM.CvMGalerkinRationalHead
import SteinGate.CvM.CvMGalerkinHeadTail

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical Matrix

variable {d : ℕ} [Nonempty (CvMIndex d)]

/-! ## The active grid as a genuine `Finset (CvMIndex d)` -/

omit [Nonempty (CvMIndex d)] in
theorem activeGridPoint_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (fun p : CvMGalerkinActiveIndex d m => activeGridPoint m p.1 p.2) := by
  intro p p' hpp'
  simp only [] at hpp'
  rw [activeGridPoint_eq_fixedGridPoint, activeGridPoint_eq_fixedGridPoint] at hpp'
  have h : (p.1, fun k => (p.2 k).castSucc) = (p'.1, fun k => (p'.2 k).castSucc) :=
    cornerFixedGridPoint_injective m hm (by exact hpp')
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
  exact Prod.ext h1 (activeEmbed_injective m h2)

/-- **The active grid's image, as a `Finset (CvMIndex d)`.** -/
noncomputable def activeGridFinset (d m : ℕ) : Finset (CvMIndex d) :=
  Finset.univ.image (fun p : CvMGalerkinActiveIndex d m => activeGridPoint m p.1 p.2)

omit [Nonempty (CvMIndex d)] in
theorem activeGridFinset_coe (m : ℕ) :
    (↑(activeGridFinset d m) : Set (CvMIndex d))
      = Set.range (fun p : CvMGalerkinActiveIndex d m => activeGridPoint m p.1 p.2) := by
  unfold activeGridFinset
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- **The canonical bijection** between the active grid and its `Finset` image. -/
noncomputable def activeGridEquiv (m : ℕ) (hm : 0 < m) :
    CvMGalerkinActiveIndex d m ≃ (activeGridFinset d m : Finset (CvMIndex d)) :=
  (Equiv.ofInjective (fun p : CvMGalerkinActiveIndex d m => activeGridPoint m p.1 p.2)
    (activeGridPoint_injective m hm)).trans
    { toFun := fun ⟨x, hx⟩ => ⟨x, by
        have : x ∈ (activeGridFinset d m : Set (CvMIndex d)) :=
          (activeGridFinset_coe m) ▸ hx
        exact Finset.mem_coe.mp this⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, by
        have : x ∈ (activeGridFinset d m : Set (CvMIndex d)) :=
          Finset.mem_coe.mpr hx
        rw [activeGridFinset_coe m] at this
        exact this⟩
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp }

theorem activeGridEquiv_coe (m : ℕ) (hm : 0 < m) (p : CvMGalerkinActiveIndex d m) :
    ((activeGridEquiv m hm p : CvMIndex d)) = activeGridPoint m p.1 p.2 := by
  simp [activeGridEquiv, Equiv.trans_apply, Equiv.ofInjective_apply]

/-! ## Reusable `PEquiv`-based permutation-matrix facts -/

section PermMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
theorem permMatrix_transpose (e : ι ≃ κ) :
    (e.toPEquiv.toMatrix : Matrix ι κ ℝ)ᵀ = (e.symm.toPEquiv.toMatrix : Matrix κ ι ℝ) := by
  rw [← PEquiv.toMatrix_symm, Equiv.toPEquiv_symm]

theorem permMatrix_orthogonal (e : ι ≃ κ) :
    (e.toPEquiv.toMatrix : Matrix ι κ ℝ)ᵀ * (e.toPEquiv.toMatrix : Matrix ι κ ℝ) = 1 := by
  rw [permMatrix_transpose, ← PEquiv.toMatrix_trans]
  rw [show e.symm.toPEquiv.trans e.toPEquiv = (Equiv.trans e.symm e).toPEquiv from
    (Equiv.toPEquiv_trans e.symm e).symm]
  simp

theorem permMatrix_conj_submatrix (e : ι ≃ κ) (S : Matrix κ κ ℝ) :
    (e.toPEquiv.toMatrix : Matrix ι κ ℝ) * S * (e.toPEquiv.toMatrix : Matrix ι κ ℝ)ᵀ
      = S.submatrix e e := by
  rw [PEquiv.toMatrix_toPEquiv_mul e S, permMatrix_transpose,
    PEquiv.mul_toMatrix_toPEquiv (S.submatrix e id) e.symm]
  congr 1

end PermMatrix

/-! ## The active-grid vector's Gaussian law -/

/-- **The active-grid sample vector**, packaged in `EuclideanSpace ℝ (CvMGalerkinActiveIndex
d m)`: the KL limit process `ω` restricted to the active grid. -/
noncomputable def activeGridVector (m : ℕ) (ω : CvMIndex d → ℝ) :
    EuclideanSpace ℝ (CvMGalerkinActiveIndex d m) :=
  MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)
    (fun p => ω (activeGridPoint m p.1 p.2))

omit [Nonempty (CvMIndex d)] in
theorem measurable_activeGridVector (m : ℕ) : Measurable (activeGridVector (d := d) m) :=
  (MeasurableEquiv.measurable _).comp
    (Measurable.of_eval (fun p => (measurable_pi_apply (activeGridPoint m p.1 p.2))))

/-- **The active-grid vector is genuinely multivariate Gaussian**, with covariance
`cvmGalerkinActiveCovMatrix d m`: the pushforward of `cvmLimitProcess d` under
`activeGridVector m`. -/
theorem activeGridVector_map_eq_multivariateGaussian (m : ℕ) (hm : 0 < m) :
    (cvmLimitProcess d).map (activeGridVector m)
      = multivariateGaussian (0 : EuclideanSpace ℝ (CvMGalerkinActiveIndex d m))
          (cvmGalerkinActiveCovMatrix d m) := by
  set I := activeGridFinset d m with hIdef
  set e := activeGridEquiv (d := d) m hm with hedef
  set L : Matrix (CvMGalerkinActiveIndex d m) I ℝ := e.toPEquiv.toMatrix with hLdef
  have hLcov : (fun x : I → ℝ => x ∘ e) = fun x => L *ᵥ x := by
    funext x; exact (PEquiv.toMatrix_toPEquiv_mulVec e x).symm
  have hφeq : activeGridVector m = fun ω : CvMIndex d → ℝ =>
      (MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)) ((Finset.restrict I ω) ∘ e) := by
    funext ω
    unfold activeGridVector
    have : (fun p => ω (activeGridPoint m p.1 p.2)) = (Finset.restrict I ω) ∘ e := by
      funext p
      show ω (activeGridPoint m p.1 p.2) = ω ↑(e p)
      rw [activeGridEquiv_coe m hm p]
    rw [this]
  have hmeas : Measurable
      (fun x : I → ℝ => (MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)) (x ∘ e)) :=
    (MeasurableEquiv.measurable _).comp (Measurable.of_eval (fun p => measurable_pi_apply (e p)))
  have e1 : (cvmLimitProcess d).map (activeGridVector m)
      = ((cvmLimitProcess d).map (Finset.restrict I)).map
          (fun x : I → ℝ => (MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)) (x ∘ e)) := by
    rw [hφeq]
    exact (Measure.map_map hmeas (Finset.measurable_restrict _)).symm
  have e2 : ((cvmLimitProcess d).map (Finset.restrict I)).map
        (fun x : I → ℝ => (MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)) (x ∘ e))
      = (projectiveFamily d I).map
          (fun x : I → ℝ => (MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)) (x ∘ e)) := by
    rw [isProjectiveLimit_cvmLimitProcess d I]
  have e3 : (projectiveFamily d I).map
        (fun x : I → ℝ => (MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)) (x ∘ e))
      = (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)).map
          (fun y : EuclideanSpace ℝ I =>
            (MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)) ((y : I → ℝ) ∘ e)) := by
    unfold projectiveFamily
    rw [Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    rfl
  have e4 : (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)).map
        (fun y : EuclideanSpace ℝ I =>
          (MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)) ((y : I → ℝ) ∘ e))
      = multivariateGaussian (0 : EuclideanSpace ℝ (CvMGalerkinActiveIndex d m))
          (L * covMatrix I * Lᵀ) := by
    have hcongr : (fun y : EuclideanSpace ℝ I =>
        (MeasurableEquiv.toLp 2 (CvMGalerkinActiveIndex d m → ℝ)) ((y : I → ℝ) ∘ e))
        = fun y : EuclideanSpace ℝ I =>
          (WithLp.toLp 2 (L *ᵥ (y : I → ℝ)) : EuclideanSpace ℝ (CvMGalerkinActiveIndex d m)) := by
      funext y; rw [congrFun hLcov (y : I → ℝ)]; rfl
    rw [hcongr]
    exact map_multivariateGaussian_linear (covMatrix_posSemidef I) L
  have hLSLt : L * covMatrix I * Lᵀ = cvmGalerkinActiveCovMatrix d m := by
    rw [hLdef, permMatrix_conj_submatrix]
    unfold cvmGalerkinActiveCovMatrix
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.of_apply, covMatrix]
    rw [activeGridEquiv_coe, activeGridEquiv_coe]
  rw [e1, e2, e3, e4, hLSLt]

/-- **`cvmGalerkinActiveCovMatrix` is Hermitian.** Direct from `CvMCov`'s symmetry, no
transport needed. -/
theorem cvmGalerkinActiveCovMatrix_isHermitian (m : ℕ) :
    (cvmGalerkinActiveCovMatrix d m).IsHermitian := by
  unfold cvmGalerkinActiveCovMatrix Matrix.IsHermitian
  ext p q
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial]
  exact cvmCov_symmetric _ _

/-- **`cvmGalerkinActiveCovMatrix` is positive semidefinite.** Transported from
`covMatrix_posSemidef` along the permutation congruence
(`activeGridVector_map_eq_multivariateGaussian`'s `hLSLt`), since congruence by any matrix
preserves positive semidefiniteness. -/
theorem cvmGalerkinActiveCovMatrix_posSemidef (m : ℕ) (hm : 0 < m) :
    (cvmGalerkinActiveCovMatrix d m).PosSemidef := by
  set I := activeGridFinset d m with hIdef
  set e := activeGridEquiv (d := d) m hm with hedef
  set L : Matrix (CvMGalerkinActiveIndex d m) I ℝ := e.toPEquiv.toMatrix with hLdef
  have hLSLt : L * covMatrix I * Lᵀ = cvmGalerkinActiveCovMatrix d m := by
    rw [hLdef, permMatrix_conj_submatrix]
    unfold cvmGalerkinActiveCovMatrix
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.of_apply, covMatrix]
    rw [activeGridEquiv_coe, activeGridEquiv_coe]
  rw [← hLSLt]
  have h := (covMatrix_posSemidef I).mul_mul_conjTranspose_same L
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-! ## The head quadratic's weighted chi-square law -/

/-- **The (unweighted) head covariance** `S := VᵀC_active V`, `C_active := cvmGalerkinActiveCovMatrix`. -/
noncomputable def cvmGalerkinHeadCovRaw {rk : ℕ} (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) : Matrix (Fin rk) (Fin rk) ℝ :=
  Vᵀ * cvmGalerkinActiveCovMatrix d (4 ^ K) * V

theorem cvmGalerkinHeadCovRaw_isHermitian {rk : ℕ} (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) :
    (cvmGalerkinHeadCovRaw K V).IsHermitian := by
  unfold cvmGalerkinHeadCovRaw Matrix.IsHermitian
  have hCsymm : (cvmGalerkinActiveCovMatrix d (4 ^ K))ᵀ = cvmGalerkinActiveCovMatrix d (4 ^ K) := by
    have h := (cvmGalerkinActiveCovMatrix_isHermitian (d := d) (4 ^ K)).eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hCsymm, Matrix.mul_assoc]

theorem cvmGalerkinHeadCovRaw_posSemidef {rk : ℕ} (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) (hm : 0 < (4:ℕ) ^ K) :
    (cvmGalerkinHeadCovRaw K V).PosSemidef := by
  unfold cvmGalerkinHeadCovRaw
  have h := (cvmGalerkinActiveCovMatrix_posSemidef (4 ^ K) hm).mul_mul_conjTranspose_same Vᵀ
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h

/-- **`cvmGalerkinHeadQuadratic` pushed forward is a weighted chi-square law.** `Q_{d,K}^{head}
= c · ‖Vᵀy‖²` for `y` the active-grid vector, `c = 1/(2^d·m^d)`, is exactly `c · Σᵢ θᵢ Zᵢ²`
for i.i.d. standard Gaussians `Z`, `θ` the eigenvalues of the (unweighted) head covariance
`S = VᵀC_activeV`. -/
theorem cvmGalerkinHeadQuadratic_map_eq_weightedChiSquare {rk : ℕ} (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) (hm : 0 < (4:ℕ) ^ K) :
    (cvmLimitProcess d).map (cvmGalerkinHeadQuadratic K V) =
      (Measure.pi (fun _ : Fin rk => gaussianReal 0 1)).map
        (fun w => (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) *
          ∑ r : Fin rk, (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues r * (w r) ^ 2) := by
  set hSherm := cvmGalerkinHeadCovRaw_isHermitian K V with hShermdef
  set hSpsd := cvmGalerkinHeadCovRaw_posSemidef K V hm with hSpsddef
  set U := (hSherm.eigenvectorUnitary : Matrix (Fin rk) (Fin rk) ℝ) with hUdef
  set θ := hSherm.eigenvalues with hθdef
  set D := Matrix.diagonal (fun r => Real.sqrt (θ r)) with hDdef
  set LK := U * D with hLKdef
  have hSeq : cvmGalerkinHeadCovRaw K V = LK * LKᵀ := by
    have hh : hSherm = hSpsd.1 := Subsingleton.elim _ _
    rw [hLKdef, hUdef, hDdef, hθdef, hh]
    exact posSemidef_eq_mul_transpose (cvmGalerkinHeadCovRaw K V) hSpsd
  set φ : EuclideanSpace ℝ (CvMGalerkinActiveIndex d (4 ^ K)) → EuclideanSpace ℝ (Fin rk) :=
    fun x => (WithLp.toLp 2 (Vᵀ *ᵥ (x : _ → ℝ)) : EuclideanSpace ℝ (Fin rk)) with hφdef
  have hφm : Measurable φ := measurable_toLp_mulVec Vᵀ
  have hYlaw : (cvmLimitProcess d).map (φ ∘ activeGridVector (4 ^ K)) =
      multivariateGaussian 0 (cvmGalerkinHeadCovRaw K V) := by
    have e1 : (cvmLimitProcess d).map (φ ∘ activeGridVector (4 ^ K))
        = Measure.map φ (Measure.map (activeGridVector (4 ^ K)) (cvmLimitProcess d)) :=
      (Measure.map_map hφm (measurable_activeGridVector (4 ^ K))).symm
    rw [e1, activeGridVector_map_eq_multivariateGaussian (4 ^ K) hm]
    unfold cvmGalerkinHeadCovRaw
    exact map_multivariateGaussian_linear (cvmGalerkinActiveCovMatrix_posSemidef (4 ^ K) hm) Vᵀ
  have hpointEq : ∀ ω : CvMIndex d → ℝ,
      Vᵀ *ᵥ (fun p => ω (activeGridPoint (4 ^ K) p.1 p.2)) ⬝ᵥ
          Vᵀ *ᵥ (fun p => ω (activeGridPoint (4 ^ K) p.1 p.2))
        = ‖φ (activeGridVector (4 ^ K) ω)‖ ^ 2 := by
    intro ω
    rw [hφdef]
    show _ = ‖(WithLp.toLp 2 (Vᵀ *ᵥ (activeGridVector (4 ^ K) ω : _ → ℝ)) :
      EuclideanSpace ℝ (Fin rk))‖ ^ 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    unfold activeGridVector dotProduct
    apply Finset.sum_congr rfl
    intro r _
    rw [Real.norm_eq_abs, sq_abs, MeasurableEquiv.toLp_apply, WithLp.ofLp_toLp]
    ring
  have hQeq : cvmGalerkinHeadQuadratic K V =
      (fun x : ℝ => (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * x) ∘
        ((fun y : EuclideanSpace ℝ (Fin rk) => ‖y‖ ^ 2) ∘ (φ ∘ activeGridVector (4 ^ K))) := by
    funext ω
    unfold cvmGalerkinHeadQuadratic
    show _ * (_ ⬝ᵥ _) = (1 / (2 ^ d * ((4:ℝ) ^ K) ^ d)) * ‖φ (activeGridVector (4 ^ K) ω)‖ ^ 2
    rw [hpointEq]
  have hUtU : Uᵀ * U = 1 := by
    have h1 := (hSherm.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  set ψ : EuclideanSpace ℝ (Fin rk) → EuclideanSpace ℝ (Fin rk) :=
    fun x => (WithLp.toLp 2 (LK *ᵥ (x : _ → ℝ)) : EuclideanSpace ℝ (Fin rk)) with hψdef
  have hLK1 : multivariateGaussian 0 (LK * LKᵀ) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin rk)) (1 : Matrix (Fin rk) (Fin rk) ℝ)).map ψ := by
    have h := map_multivariateGaussian_linear Matrix.PosSemidef.one LK
    rw [Matrix.mul_one] at h
    exact h.symm
  have hnormLK : ∀ w : Fin rk → ℝ,
      ‖(WithLp.toLp 2 (LK *ᵥ w) : EuclideanSpace ℝ (Fin rk))‖ ^ 2 = ∑ r : Fin rk, θ r * (w r) ^ 2 := by
    intro w
    have hLKw : LK *ᵥ w = U *ᵥ (D *ᵥ w) := by rw [hLKdef, Matrix.mulVec_mulVec]
    rw [hLKw, norm_toLp_mulVec_of_orthogonal hUtU, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro r _
    simp only [WithLp.ofLp_toLp]
    rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (hSpsd.eigenvalues_nonneg r)]
  have hnormMeas : Measurable (fun y : EuclideanSpace ℝ (Fin rk) => ‖y‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hLKm : Measurable ψ := measurable_toLp_mulVec LK
  have hstdmap : ((cvmLimitProcess d).map (φ ∘ activeGridVector (4 ^ K))).map
      (fun y : EuclideanSpace ℝ (Fin rk) => ‖y‖ ^ 2)
      = (Measure.pi (fun _ : Fin rk => gaussianReal 0 1)).map
          (fun w => ∑ r : Fin rk, θ r * (w r) ^ 2) := by
    rw [hYlaw, hSeq, hLK1, Measure.map_map hnormMeas hLKm,
      multivariateGaussian_identity_eq_pi_gaussianReal,
      Measure.map_map (hnormMeas.comp hLKm) (MeasurableEquiv.toLp 2 _).measurable]
    congr 1
    funext w
    simp only [Function.comp_apply, hψdef]
    have hw : ((MeasurableEquiv.toLp 2 (Fin rk → ℝ)) w : Fin rk → ℝ) = w := rfl
    rw [hw]
    exact hnormLK w
  have hmeasComp : Measurable (φ ∘ activeGridVector (4 ^ K)) :=
    hφm.comp (measurable_activeGridVector (4 ^ K))
  have step2 : (cvmLimitProcess d).map
      ((fun y : EuclideanSpace ℝ (Fin rk) => ‖y‖ ^ 2) ∘ (φ ∘ activeGridVector (4 ^ K)))
      = (Measure.pi (fun _ : Fin rk => gaussianReal 0 1)).map
          (fun w => ∑ r : Fin rk, θ r * (w r) ^ 2) := by
    rw [← hstdmap, Measure.map_map hnormMeas hmeasComp]
  have hmulMeas : Measurable (fun x : ℝ => (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * x) :=
    (by fun_prop : Measurable ((fun _ : ℝ => 1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (·)))
  have hsumMeas : Measurable (fun w : Fin rk → ℝ => ∑ r : Fin rk, θ r * (w r) ^ 2) := by
    fun_prop
  have step3 : (cvmLimitProcess d).map
      ((fun x : ℝ => (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * x) ∘
        ((fun y : EuclideanSpace ℝ (Fin rk) => ‖y‖ ^ 2) ∘ (φ ∘ activeGridVector (4 ^ K))))
      = ((Measure.pi (fun _ : Fin rk => gaussianReal 0 1)).map
          (fun w => ∑ r : Fin rk, θ r * (w r) ^ 2)).map
          (fun x : ℝ => (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * x) := by
    rw [← Measure.map_map hmulMeas (hnormMeas.comp hmeasComp), step2]
  have step4 : ((Measure.pi (fun _ : Fin rk => gaussianReal 0 1)).map
          (fun w => ∑ r : Fin rk, θ r * (w r) ^ 2)).map
          (fun x : ℝ => (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * x)
      = (Measure.pi (fun _ : Fin rk => gaussianReal 0 1)).map
          (fun w => (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * ∑ r : Fin rk, θ r * (w r) ^ 2) := by
    rw [Measure.map_map hmulMeas hsumMeas]
    rfl
  rw [hQeq]
  simpa only [Function.comp_apply] using step3.trans step4

end SteinGate
