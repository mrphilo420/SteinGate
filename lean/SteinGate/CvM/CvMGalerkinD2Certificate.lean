/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Concrete d=2 step certificate (ledger item 12.22c3)

**Plan-id:** SB-P11-GALERKIN-D2-CERT

**Purpose.** Provides the concrete d=2, K=1 (m=4, N=64, r=32) instantiation of the
Galerkin numerical certification pipeline. Supplies:

1. The exact rational 64×64 covariance matrix (`cvmGalerkinRatMatrixFin 2 4`)
2. A checked rational 64×32 head basis (partial identity on `Fin 64`, orthonormal by `decide`)
3. The exact rational residual trace
4. A computation-ready residual-trace rational

**Parameters.** d=2 (bivariate), K=1 (Galerkin level), m=4^K=4 (mesh),
N=2^2·4^2=64 (active grid size), r=32 (head rank).

**What this file proves.**

✔ `d2_headBasisFin_orthonormal` — V^T V = I_{32} on `Fin 64` (by `decide`)
✔ `d2_verifyOrthonormal` — `verifyOrthonormalRat` accepts the `Fin 64` head basis
✔ `d2_residualTraceRat_eq` — the residual trace identity in ℚ
✔ `d2_residualTraceRat_cast` — soundness: τ(ℚ) = τ(ℝ)

**What this file provides (definitions, not theorems).**

• `d2_headBasisFin` — the partial-identity head basis on `Fin 64`
• `d2_covMatrix` — the exact rational 64×64 covariance matrix
• `d2_residualTraceRat` — the exact rational residual trace
• `d2_headBasisFinReal` — the head basis cast to ℝ
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinRationalMatrix
import SteinGate.CvM.CvMGalerkinRationalHead
import SteinGate.CvM.CvMGalerkinHeadDiagonalization

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal Classical

/-! ## §1 Concrete parameters -/

/-- The Galerkin level K. K=1 gives m=4, N=64 — the smallest tractable pilot. -/
def d2_K : ℕ := 1

/-- The mesh parameter m = 4^K = 4. -/
def d2_m : ℕ := 4 ^ d2_K

/-- The active grid size N = 2^d · m^d = 4 · 16 = 64. -/
def d2_N : ℕ := 2 ^ 2 * d2_m ^ 2

/-- The head rank r = 32 (half the active grid). -/
def d2_r : ℕ := 32

/-- Nonemptiness of the CvM index type at d=2. -/
instance : Nonempty (CvMIndex 2) := ⟨(fun _ => false, fun _ => 0)⟩

/-- The active grid size is 64. -/
theorem d2_N_eq : d2_N = 64 := by norm_num [d2_N, d2_m, d2_K]

/-- The head rank is positive. -/
theorem d2_r_pos : 0 < d2_r := by norm_num [d2_r]

/-! ## §2 Head basis on `Fin N` -/

/-- The concrete head basis: partial identity selecting the first `r` standard basis vectors
out of the `N`-dimensional active-grid space. Entry `(i, j)` is `1` iff `i.val = j.val`. -/
def d2_headBasisFin : Matrix (Fin d2_N) (Fin d2_r) ℚ :=
  fun i j => if i.val = j.val then 1 else 0

/-! ## §2b Transport to the active-index type -/

/-- The active-index type for the `d=2`, `K=1` pilot. -/
abbrev D2ActiveIndex : Type := CvMGalerkinActiveIndex 2 d2_m

/-- The canonical equivalence: `CvMGalerkinActiveIndex 2 4 ≃ Fin 64`. -/
noncomputable def d2_activeEquivFin : D2ActiveIndex ≃ Fin d2_N :=
  cvmGalerkinActiveEquivFin 2 d2_m

/-- The head basis transported to the active-index type (rational). -/
noncomputable def d2_headBasisActiveQ :
    Matrix D2ActiveIndex (Fin d2_r) ℚ :=
  fun i j => d2_headBasisFin (d2_activeEquivFin i) j

/-- The head basis transported to the active-index type (real). -/
noncomputable def d2_headBasisActiveReal :
    Matrix D2ActiveIndex (Fin d2_r) ℝ :=
  d2_headBasisActiveQ.map (Rat.castHom ℝ : ℚ →+* ℝ)

/-! ## §2c Head covariance eigenvalues and conservative bounds -/

noncomputable def d2_headCovRaw :
    Matrix (Fin d2_r) (Fin d2_r) ℝ :=
  cvmGalerkinHeadCovRaw d2_K d2_headBasisActiveReal

theorem d2_headCovRaw_herm : d2_headCovRaw.IsHermitian :=
  cvmGalerkinHeadCovRaw_isHermitian d2_K d2_headBasisActiveReal

theorem d2_headCovRaw_psd : d2_headCovRaw.PosSemidef :=
  cvmGalerkinHeadCovRaw_posSemidef d2_K d2_headBasisActiveReal (by norm_num [d2_K])

noncomputable def d2_eigenvalues : Fin d2_r → ℝ :=
  d2_headCovRaw_herm.eigenvalues

theorem d2_eigenvalues_nonneg : ∀ i, 0 ≤ d2_eigenvalues i :=
  d2_headCovRaw_psd.eigenvalues_nonneg

theorem d2_eigenvalues_sum_eq_trace :
    ∑ i, d2_eigenvalues i = d2_headCovRaw.trace :=
  (d2_headCovRaw_herm.trace_eq_sum_eigenvalues).symm

theorem d2_eigenvalues_sq_le_trace_sq :
    ∑ i, d2_eigenvalues i ^ 2 ≤ (∑ i, d2_eigenvalues i) ^ 2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => d2_eigenvalues_nonneg i)

theorem d2_eigenvalues_max_le_trace :
    ∀ i, d2_eigenvalues i ≤ ∑ j, d2_eigenvalues j :=
  fun i => Finset.single_le_sum (fun j _ => d2_eigenvalues_nonneg j) (Finset.mem_univ i)

/-! ## §3 Orthonormality on `Fin N` -/

/-- The head basis has orthonormal columns: V^T V = I_r on `Fin 64`.
Structural, kernel-verifiable proof (no `native_decide`, no extra axioms).
Entrywise, `(VᵀV) j k` is the `Fin 64` sum of
`(if i.val = j.val then 1 else 0) * (if i.val = k.val then 1 else 0)`, which is `1`
when `j = k` — the unique index `i = ⟨j.val, j.isLt.trans_le (d2_r ≤ d2_N)⟩`
survives via `Fin.val_injective` (so `Finset.sum_eq_single` applies) — and `0`
when `j ≠ k`, since `j ≠ k ⟹ j.val ≠ k.val` (again `Fin.val_injective`) and no
index matches both coordinates (so every summand is `0` via `Finset.sum_eq_zero`). -/
theorem d2_headBasisFin_orthonormal : d2_headBasisFinᵀ * d2_headBasisFin = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, d2_headBasisFin, Matrix.one_apply]
  have hrN : d2_r ≤ d2_N := by norm_num [d2_r, d2_N, d2_m, d2_K]
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    let w : Fin d2_N := ⟨j.val, j.isLt.trans_le hrN⟩
    have hwv : w.val = j.val := rfl
    have hwf :
        (if w.val = j.val then (1:ℚ) else 0) * (if w.val = j.val then (1:ℚ) else 0) = 1 := by
      rw [ite_eq_left hwv]; ring
    have h0 : ∀ b ∈ (Finset.univ : Finset (Fin d2_N)), b ≠ w →
        (if b.val = j.val then (1:ℚ) else 0) * (if b.val = j.val then (1:ℚ) else 0) = 0 := by
      intro b _ hbne
      by_cases hb : b.val = j.val
      · exact (hbne (Fin.val_injective (hb.trans hwv.symm))).elim
      · rw [ite_eq_right hb]; ring
    have h1 : w ∉ (Finset.univ : Finset (Fin d2_N)) →
        (if w.val = j.val then (1:ℚ) else 0) * (if w.val = j.val then (1:ℚ) else 0) = 0 :=
      fun h => (h (Finset.mem_univ _)).elim
    have hsum := Finset.sum_eq_single w h0 h1
    exact hsum.trans hwf
  · rw [ite_eq_right hjk]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hij : i.val = j.val
    · have hne_val : j.val ≠ k.val := fun h => hjk (Fin.val_injective h)
      have hik : i.val ≠ k.val := fun h => hne_val (hij.symm.trans h)
      simp only [ite_eq_left hij, ite_eq_right hik, mul_zero]
    · simp only [ite_eq_right hij, zero_mul]

/-- `verifyOrthonormalRat` accepts the `Fin 64` head basis. -/
theorem d2_verifyOrthonormal : verifyOrthonormalRat d2_headBasisFin = true := by
  simp [verifyOrthonormalRat, d2_headBasisFin_orthonormal]

/-! ## §4 Covariance matrix and residual trace -/

/-- The exact rational 64×64 covariance matrix for d=2, m=4. Each entry is a closed-form
rational expression in the active-grid coordinates, computed by
`cvmGalerkinRatMatrix` / `cvmCovRat`. -/
noncomputable def d2_covMatrix : Matrix (Fin d2_N) (Fin d2_N) ℚ :=
  cvmGalerkinRatMatrixFin 2 d2_m

/-- The exact rational residual trace: τ = tr(C) − tr(V^T C V).
This is the total variance discarded by the rank-32 head compression. -/
noncomputable def d2_residualTraceRat : ℚ :=
  residualTraceRat d2_headBasisFin d2_covMatrix

/-- The residual trace unfolds to the difference of traces. -/
theorem d2_residualTraceRat_eq :
    d2_residualTraceRat =
      d2_covMatrix.trace - (d2_headBasisFinᵀ * d2_covMatrix * d2_headBasisFin).trace :=
  rfl

/-! ## §5 Head basis cast to ℝ -/

/-- The head basis cast to ℝ. -/
noncomputable def d2_headBasisFinReal : Matrix (Fin d2_N) (Fin d2_r) ℝ :=
  d2_headBasisFin.map (Rat.castHom ℝ : ℚ →+* ℝ)

/-! ## §6 Soundness of the rational residual trace -/

/-- Soundness: the rational residual trace equals the honest real-valued
trace residual `tr(C̃·(1 − ṼṼᵀ))` of the cast matrices. -/
theorem d2_residualTraceRat_cast :
    ((d2_residualTraceRat : ℚ) : ℝ)
      = ((d2_covMatrix.map (Rat.castHom ℝ : ℚ →+* ℝ))
          * (1 - d2_headBasisFinReal * d2_headBasisFinRealᵀ)).trace := by
  exact residualTraceRat_cast d2_headBasisFin d2_covMatrix

/-! ## §7 Connection to the probability bound

The concrete head basis provides the rational data for the full Galerkin
certification pipeline. The probability bound follows by composing:

1. Transport `d2_headBasisFin` through `cvmGalerkinActiveEquivFin` to get a
   `Matrix (CvMGalerkinActiveIndex 2 d2_m) (Fin d2_r) ℚ` satisfying the type
   expected by `cvmGalerkinHeadQuadratic` and `cvmGalerkinQuadratic_tail_coupling`.

2. Apply `cvmGalerkinQuadratic_tail_coupling` from `CvMGalerkinHeadTail.lean`:
   for any `q` and `s > 0`:
   `P(Q > q) ≤ P(Q^head > q − s) + τ/s`

3. Apply `BoxTailCertificate.verify_sound` from `WeightedChiSquareBoxTail.lean`
   to bound `P(Q^head > q − s)` using eigenvalue brackets for the 32×32 head
   covariance `V^T B_K V`.

4. Apply `cvmCriticalValue_mem_certifiedInterval` from
   `CvMGalerkinPracticalCertificate.lean` to get the final certified q_{2,α}
   bracket. -/

end SteinGate
