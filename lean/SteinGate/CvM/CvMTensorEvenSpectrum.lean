/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P15: finite spectral analysis of the all-even tensor compression, `d = 2`

`CvMTensorGramGeneralD.lean` identifies the compression of the centred CvM covariance
operator to the all-even tensor family with
`tensorGram (evenMode r) (evenMode s) = ∏ i (a_{r_i} δ_{r_i s_i} + w_{r_i} w_{s_i}) − ∏ i w_{r_i} w_{s_i}`,
where `a_r = evenDiag r` and `w_r = evenW r`, i.e. with `A = diagonal a + w wᵀ` and
`P = w wᵀ` the matrix `A^{⊗d} − P^{⊗d}`. This module carries out the finite spectral analysis
of that matrix: the rank-one determinant factorisation and the secular criterion are proved for
every `d` (in the entrywise tensor-power form), the `d = 2` Kronecker instance and its
eigenvalue statements are proved in full, and the reindexed induction identity that would
iterate the rank-one step is isolated for the next stage.

## Main results

* `evenA`, `evenP`, `evenA2`, `evenTensorB`, `evenTensor2` — the `d = 1` block
  `A = diagonal evenDiag + vecMulVec evenW evenW`, its rank-one part `P`, and the `d = 2`
  compression `D₂ = A ⊗ₖ A − P ⊗ₖ P = A ⊗ₖ A − vecMulVec (m ⊗ m) (m ⊗ m)`.
* `evenA_eq_evenGram` — `evenA N` is the concrete `d = 1` secular block `evenGram N`;
  `evenA_det_sub_smul` — its determinant is `∏ (a − μ) (1 + Σ w²/(a − μ))`, restating
  `evenGram_det_sub_smul` in the tensor notation.
* `tensorEvenMatrix` — the general-`d` all-even compression matrix on `Fin d → Fin N`.
* `tensorEvenMatrix_eq_tensorGram` — its entries are `tensorGram (evenMode r) (evenMode s)`
  (`d` arbitrary).
* `tensorEvenPowerA`, `tensorEvenBd`, `tensorEvenMatrix_eq_powerA_sub` — the general-`d`
  rank-one form `D_d = A^{⊗d} − b_d b_dᵀ`, with `b_d = m^{⊗d}`.
* `tensorEvenMatrix_det_sub_smul`, `tensorEvenMatrix_det_eq_zero_iff` — the **general-`d`**
  rank-one determinant factorisation and secular criterion.
* `evenTensor2_eq_tensorEvenMatrix_submatrix` — for `d = 2` this matrix *is* `D₂`.
* `evenTensor2_det_sub_smul` — **the exact determinant identity**:
  `det (D₂ − μ • 1) = det (A ⊗ₖ A − μ • 1) * (1 − (m ⊗ m)ᵀ (A ⊗ₖ A − μ • 1)⁻¹ (m ⊗ m))`.
  This is the precise factorisation the tensor structure gives: the shift `μ` is carried by the
  tensor power `A ⊗ₖ A`, and the second factor is the rank-one secular correction.
* `evenTensor2_det_eq` — the `μ = 0` specialisation with `det_kronecker`:
  `det D₂ = (det A)^{2N} (1 − (m ⊗ m)ᵀ (A⁻¹ ⊗ₖ A⁻¹)(m ⊗ m))`.
* `evenTensor2_det_eq_zero_iff` — off the tensor-power spectrum,
  `det (D₂ − μ • 1) = 0 ↔ (m ⊗ m)ᵀ (A ⊗ₖ A − μ • 1)⁻¹ (m ⊗ m) = 1`.
* `evenTensor2_hasEigenvalue_iff` — the same statement as an eigenvalue criterion for
  `D₂.mulVecLin`.
* `evenTensor2_mulVec_vecMulVec` — **copy eigenvalues**: if `u`, `v` are eigenvectors of `A`
  with eigenvalues `λ`, `γ` and `(wᵀu)(wᵀv) = 0`, then `u vᵀ` is an eigenvector of `D₂` with
  eigenvalue `λγ`. Hence product eigenvalues of `A` survive whenever the rank-one perturbation
  acts trivially.
* `evenTensor2_mulVec_antisymm` — **antisymmetric tensor-power eigenvalues always survive**:
  for eigenvectors `u`, `v` of `A` with eigenvalues `λ`, `γ`, the antisymmetric tensor
  `u vᵀ − v uᵀ` is an eigenvector of `D₂` with eigenvalue `λγ`, because the rank-one
  perturbation `(m ⊗ m)(m ⊗ m)ᵀ` vanishes on `Λ²`.

## The proposed closed form is false

A natural guess is
`det (D₂ − μ • 1) = (det (A − μ • 1))² ((1 − S)² − T²)` with `S = Σ m_i²/(a_i − μ)` and
`T = Σ (m_i/(a_i − μ))²`. It fails already for `N = 2`. Take `a = (1, 2)`, `m = (1, 1)`,
`μ = 1/2`: then `A = [[2,1],[1,3]]`, `det (A − μ • 1) = 11/4`, `S = 8/3`, `T = 40/9`, and
exact arithmetic gives `det (D₂ − μ • 1) = 3555/16`, while the guessed right-hand side is
`(11/4)² ((1 − 8/3)² − (40/9)²) = −166375/1296`. (Reading the first factor as the diagonal
product `(∏ (a_i − μ))²` gives `−1375/144` instead; both readings miss `3555/16`.) The true
identity above gives `det (A ⊗ₖ A − μ • 1) = 5751/16` and secular correction `244/639`,
whose product is `3555/16`. The structural reason is that the eigenvalues of `A ⊗ₖ A` are the
pairwise products `λ_p λ_q` of the eigenvalues of `A`, not the diagonal entries `a_i`; the
scalar sums `S`, `T` built from `a_i` cannot capture them.

## On the "copy eigenvalues" `a_i`

The `d = 1` secular engine singles out the diagonal values `a_i` as the copy poles at which the
secular factor is not evaluated (see `hasEigenvalue_iff_secularFactor_zero`, whose hypothesis
is `μ ∉ Set.range a`). At `d = 2` these values do **not** survive as eigenvalues of the
compression. For `a = (1, 2)`, `m = (1, 1)` the characteristic polynomial of `D₂` is
`(X − 5)(X³ − 16X² + 69X − 80)`, so the spectrum is approximately
`{5, 1.8896, 4.3278, 9.7826}` (`5 = det A` is the antisymmetric direction), and neither `1`
nor `2` is an eigenvalue: `det (D₂ − 1 • 1) = 104` and `det (D₂ − 2 • 1) = −6`. What does
survive is the tensor-power spectrum `λ_p λ_q` together with the rank-one secular correction
(`evenTensor2_hasEigenvalue_iff`), and the exact copy statements: every antisymmetric product
`λ_p λ_q` is an eigenvalue (`evenTensor2_mulVec_antisymm`), and the symmetric products survive
when `(wᵀu)(wᵀv) = 0` (`evenTensor2_mulVec_vecMulVec`). The `μ = a_i` statement is therefore
not the `d = 2` lift of the `d = 1` copy poles; the correct lifting is the antisymmetric
tensor-power spectrum.

## General `d`: the induction step

Write `b_d : (Fin d → Fin N) → ℝ` for `b_d(r) = ∏ i, evenW (r i)` (so `b_d b_dᵀ = P^{⊗d}`) and
`D_d = A^{⊗d} − b_d b_dᵀ`, reindexed along `(Fin d → Fin N) × Fin N ≃ (Fin (d+1) → Fin N)`.
Then, exactly,
`D_{d+1} = D_d ⊗ₖ A + b_d b_dᵀ ⊗ₖ (A − P) = A ⊗ₖ D_d + (A − P) ⊗ₖ b_d b_dᵀ`,
using `A − P = diagonal a`. Since `(A − P) ⊗ₖ b_d b_dᵀ = ((diagonal a) ⊗ₖ b_d) (1 ⊗ₖ b_d)ᵀ`
is a rank-one update of `A ⊗ₖ D_d`, the determinant step is
`det (D_{d+1} − μ • 1) = det (A ⊗ₖ D_d − μ • 1) *
  (1 − (1 ⊗ₖ b_d)ᵀ (A ⊗ₖ D_d − μ • 1)⁻¹ ((diagonal a) ⊗ₖ b_d))`.
The **rank-one determinant step at fixed `d`** is formalised for every `d` as
`tensorEvenMatrix_det_sub_smul` (with `A^{⊗d}` written entrywise as `tensorEvenPowerA`), and
`tensorEvenMatrix_det_eq_zero_iff` gives the corresponding secular criterion. What is not yet
implemented is the induction identity itself, which needs the reindexed iterated Kronecker
product `(Fin d → Fin N) × Fin N ≃ (Fin (d+1) → Fin N)`; iterating the formalised rank-one
step along that identity yields the general-`d` secular factorisation.

## Roadmap

- ✔ `evenA`, `evenP`, `evenA2`, `evenTensorB`, `evenTensor2`.
- ✔ `evenA_eq_evenGram`, `evenA_det_sub_smul`.
- ✔ `tensorEvenMatrix`, `tensorEvenMatrix_eq_tensorGram`.
- ✔ `tensorEvenPowerA`, `tensorEvenBd`, `tensorEvenMatrix_eq_powerA_sub`,
  `tensorEvenMatrix_det_sub_smul`, `tensorEvenMatrix_det_eq_zero_iff` (all `d`).
- ✔ `evenTensor2_apply`, `evenTensorP_kronecker_self`, `evenTensor2_eq_sub_vecMulVec`,
  `evenTensor2_eq_tensorEvenMatrix_submatrix`.
- ✔ `evenTensor2_det_sub_smul`, `evenTensor2_det_eq`, `evenTensor2_det_eq_zero_iff`,
  `evenTensor2_hasEigenvalue_iff`, `evenTensor2_mulVec_vecMulVec`,
  `evenTensor2_mulVec_antisymm`.
- ⏳ the reindexed induction identity `D_{d+1} = D_d ⊗ₖ A + b_d b_dᵀ ⊗ₖ (A − P)`
  (statement fixed above; the rank-one step at fixed `d` is done).
- ⏳ the ambient `d ≥ 2` spectrum (needs the Hilbert tensor power; out of scope here).
-/

import Mathlib
import SteinGate.CvM.CvMTensorGramGeneralD

namespace SteinGate

open Matrix
open scoped Kronecker Matrix

set_option maxHeartbeats 1000000

/-! ### The `d = 1` even block and the `d = 2` tensor compression -/

/-- The `d = 1` even block `A = diagonal evenDiag + vecMulVec evenW evenW`. -/
noncomputable def evenA (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun r : Fin N => evenDiag r.val) +
    Matrix.vecMulVec (fun r : Fin N => evenW r.val) (fun r : Fin N => evenW r.val)

/-- The rank-one part `P = vecMulVec evenW evenW` of the `d = 1` even block. -/
noncomputable def evenP (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.vecMulVec (fun r : Fin N => evenW r.val) (fun r : Fin N => evenW r.val)

/-- The `d = 1` even block is the concrete secular block `evenGram`. -/
theorem evenA_eq_evenGram (N : ℕ) : evenA N = evenGram N := by
  rw [evenA, evenGram_eq_diagonal_add_vecMulVec]

/-- **The determinant of the `d = 1` even block**, in the secular-factorised form of
`evenGram_det_sub_smul`. -/
theorem evenA_det_sub_smul (N : ℕ) (μ : ℝ)
    (hμ : μ ∉ Set.range (fun r : Fin N => evenDiag r.val)) :
    (evenA N - μ • (1 : Matrix (Fin N) (Fin N) ℝ)).det =
      (∏ r : Fin N, (evenDiag r.val - μ)) *
        (1 + ∑ r : Fin N, (evenW r.val) ^ 2 / (evenDiag r.val - μ)) := by
  rw [evenA_eq_evenGram]
  exact evenGram_det_sub_smul N μ hμ

/-- `evenA` is symmetric (a diagonal plus a symmetric rank-one matrix). -/
theorem evenA_transpose (N : ℕ) : (evenA N)ᵀ = evenA N := by
  rw [evenA, Matrix.transpose_add, Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]

/-- The tensor square `A ⊗ₖ A` of the `d = 1` even block. -/
noncomputable def evenA2 (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  evenA N ⊗ₖ evenA N

/-- The vector `m ⊗ m` on the product index, whose rank-one square is `P ⊗ₖ P`. -/
noncomputable def evenTensorB (N : ℕ) : Fin N × Fin N → ℝ :=
  fun p => evenW p.1.val * evenW p.2.val

/-- **The finite all-even compression matrix at `d = 2`**:
`D₂ = A ⊗ₖ A − P ⊗ₖ P`. -/
noncomputable def evenTensor2 (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  evenA2 N - evenP N ⊗ₖ evenP N

/-- The entries of `D₂`: the `d = 2` instance of the product form of `tensorGram_even`. -/
theorem evenTensor2_apply (N : ℕ) (r s : Fin N × Fin N) :
    evenTensor2 N r s =
      (evenDiag r.1.val * (if r.1 = s.1 then (1 : ℝ) else 0)
          + evenW r.1.val * evenW s.1.val) *
        (evenDiag r.2.val * (if r.2 = s.2 then (1 : ℝ) else 0)
          + evenW r.2.val * evenW s.2.val)
      - evenW r.1.val * evenW s.1.val * (evenW r.2.val * evenW s.2.val) := by
  obtain ⟨r1, r2⟩ := r
  obtain ⟨s1, s2⟩ := s
  simp only [evenTensor2, evenA2, evenA, evenP, Matrix.sub_apply, Matrix.kronecker_apply,
    Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  by_cases h1 : r1 = s1 <;> by_cases h2 : r2 = s2 <;> simp [h1, h2]

/-- **The `d = 2` entry identity**: the compression Gram entries are exactly the entries of
the Kronecker matrix `D₂ = A ⊗ₖ A − P ⊗ₖ P`. -/
theorem tensorGram_even_eq_evenTensor2 (N : ℕ) (r s : Fin 2 → Fin N) :
    tensorGram (evenMode (fun i => (r i).val)) (evenMode (fun i => (s i).val)) =
      evenTensor2 N (r 0, r 1) (s 0, s 1) := by
  rw [tensorGram_even, evenTensor2_apply, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Fin.val_eq_val]

/-- The Kronecker square of the rank-one part is the rank-one matrix of `m ⊗ m`. -/
theorem evenTensorP_kronecker_self (N : ℕ) :
    evenP N ⊗ₖ evenP N = Matrix.vecMulVec (evenTensorB N) (evenTensorB N) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.kronecker_apply, evenP, Matrix.vecMulVec_apply, evenTensorB]
  ring

/-- `D₂` as a rank-one perturbation of the tensor square `A ⊗ₖ A`. -/
theorem evenTensor2_eq_sub_vecMulVec (N : ℕ) :
    evenTensor2 N =
      evenA2 N - Matrix.vecMulVec (evenTensorB N) (evenTensorB N) := by
  rw [evenTensor2, evenTensorP_kronecker_self]

/-! ### The general-`d` compression matrix, entrywise -/

/-- The finite all-even compression matrix at dimension `d`, indexed by the multi-index
`r : Fin d → Fin N`; its entry is `∏ i (a_{r_i} δ_{r_i s_i} + w_{r_i} w_{s_i}) − ∏ i w_{r_i} w_{s_i}`. -/
noncomputable def tensorEvenMatrix (d N : ℕ) :
    Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ :=
  Matrix.of fun r s =>
    (∏ i : Fin d,
        (evenDiag (r i).val * (if r i = s i then (1 : ℝ) else 0)
          + evenW (r i).val * evenW (s i).val))
      - ∏ i : Fin d, evenW (r i).val * evenW (s i).val

/-- **The general-`d` entry identity**: the matrix entries are the Gram entries
`tensorGram (evenMode r) (evenMode s)`. -/
theorem tensorEvenMatrix_eq_tensorGram (d N : ℕ) (r s : Fin d → Fin N) :
    tensorEvenMatrix d N r s =
      tensorGram (evenMode (fun i => (r i).val)) (evenMode (fun i => (s i).val)) := by
  rw [tensorEvenMatrix, Matrix.of_apply, tensorGram_even]
  simp only [Fin.val_eq_val]

/-- The `d`-fold tensor power of the `d = 1` even block on multi-indices
`r : Fin d → Fin N`: the entry is `∏ i, A_{r_i s_i}`. -/
noncomputable def tensorEvenPowerA (d N : ℕ) :
    Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ :=
  Matrix.of fun r s => ∏ i : Fin d, evenA N (r i) (s i)

/-- The `d`-fold tensor of `m = evenW` on multi-indices: `r ↦ ∏ i, evenW (r i)`. -/
noncomputable def tensorEvenBd (d N : ℕ) : (Fin d → Fin N) → ℝ :=
  fun r => ∏ i : Fin d, evenW (r i).val

/-- The product of two `d`-fold `m`-tensors is the product of coordinatewise products. -/
lemma tensorEvenBd_mul (d N : ℕ) (r s : Fin d → Fin N) :
    tensorEvenBd d N r * tensorEvenBd d N s =
      ∏ i : Fin d, evenW (r i).val * evenW (s i).val := by
  rw [tensorEvenBd, tensorEvenBd, ← Finset.prod_mul_distrib]

/-- **The general-`d` compression is `A^{⊗d} − b_d b_dᵀ`**, entrywise. -/
theorem tensorEvenMatrix_eq_powerA_sub (d N : ℕ) :
    tensorEvenMatrix d N =
      tensorEvenPowerA d N - Matrix.vecMulVec (tensorEvenBd d N) (tensorEvenBd d N) := by
  ext r s
  rw [tensorEvenMatrix, Matrix.of_apply, Matrix.sub_apply, tensorEvenPowerA,
    Matrix.of_apply, Matrix.vecMulVec_apply, tensorEvenBd_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [evenA, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  by_cases h : r i = s i <;> simp [h]

/-- **The `d = 2` matrix is the general matrix**, up to the canonical reindexing
`(Fin 2 → Fin N) ≃ Fin N × Fin N`. -/
theorem evenTensor2_eq_tensorEvenMatrix_submatrix (N : ℕ) :
    tensorEvenMatrix 2 N =
      (evenTensor2 N).submatrix (finTwoArrowEquiv (Fin N))
        (finTwoArrowEquiv (Fin N)) := by
  ext r s
  rw [tensorEvenMatrix_eq_tensorGram, Matrix.submatrix_apply,
    tensorGram_even_eq_evenTensor2]
  simp [finTwoArrowEquiv]

/-! ### The exact determinant identity -/

/-- The matrix determinant lemma in the exact vector form used below:
`det (A + u vᵀ) = det A * (1 + vᵀ A⁻¹ u)` for invertible `A`. -/
lemma det_add_vecMulVec_eq {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : IsUnit A.det) (u v : m → ℝ) :
    (A + Matrix.vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_add_replicateCol_mul_replicateRow hA]
  congr 1
  rw [Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol,
    Matrix.of_apply]

/-- **The exact determinant factorisation for every `d`.** With `A^{⊗d}` the entrywise tensor
power matrix and `b_d = m^{⊗d}`, the all-even compression `D_d = A^{⊗d} − b_d b_dᵀ` obeys the
rank-one determinant identity at every shift:
`det (D_d − μ • 1) = det (A^{⊗d} − μ • 1) * (1 − b_dᵀ (A^{⊗d} − μ • 1)⁻¹ b_d)`. -/
theorem tensorEvenMatrix_det_sub_smul (d N : ℕ) (μ : ℝ)
    (hA : IsUnit (tensorEvenPowerA d N - μ •
      (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ)).det) :
    (tensorEvenMatrix d N - μ •
      (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ)).det =
      (tensorEvenPowerA d N - μ •
        (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ)).det *
        (1 - tensorEvenBd d N ⬝ᵥ
          ((tensorEvenPowerA d N - μ •
            (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ))⁻¹ *ᵥ tensorEvenBd d N)) := by
  have hsub : tensorEvenMatrix d N - μ •
      (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ) =
      (tensorEvenPowerA d N - μ • 1) +
        Matrix.vecMulVec (-tensorEvenBd d N) (tensorEvenBd d N) := by
    rw [tensorEvenMatrix_eq_powerA_sub, Matrix.neg_vecMulVec]
    abel
  rw [hsub, det_add_vecMulVec_eq _ hA]
  congr 1
  rw [Matrix.mulVec_neg, dotProduct_neg]
  ring

/-- **The general-`d` secular criterion**: off the tensor-power spectrum, `μ` is an eigenvalue
of the all-even compression exactly when `b_dᵀ (A^{⊗d} − μ • 1)⁻¹ b_d = 1`. -/
theorem tensorEvenMatrix_det_eq_zero_iff (d N : ℕ) (μ : ℝ)
    (hA : IsUnit (tensorEvenPowerA d N - μ •
      (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ)).det) :
    (tensorEvenMatrix d N - μ •
      (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ)).det = 0 ↔
      tensorEvenBd d N ⬝ᵥ
        ((tensorEvenPowerA d N - μ •
          (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ))⁻¹ *ᵥ tensorEvenBd d N) = 1 := by
  rw [tensorEvenMatrix_det_sub_smul d N μ hA]
  have hdet : (tensorEvenPowerA d N - μ •
      (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ)).det ≠ 0 := hA.ne_zero
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 hdet
    · linarith
  · intro h
    have hz : 1 - tensorEvenBd d N ⬝ᵥ
        ((tensorEvenPowerA d N - μ •
          (1 : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ))⁻¹ *ᵥ tensorEvenBd d N) = 0 := by
      linarith
    rw [hz, mul_zero]

/-- **The exact determinant factorisation of the `d = 2` all-even compression.**
Off the tensor-power spectrum of `A ⊗ₖ A`, the shift `μ` factors through the tensor power,
and the all-even compression differs from it by the scalar rank-one secular correction
`1 − (m ⊗ m)ᵀ (A ⊗ₖ A − μ • 1)⁻¹ (m ⊗ m)`. -/
theorem evenTensor2_det_sub_smul (N : ℕ) (μ : ℝ)
    (hA : IsUnit (evenA2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)).det) :
    (evenTensor2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)).det =
      (evenA2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)).det *
        (1 - evenTensorB N ⬝ᵥ
          ((evenA2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ))⁻¹ *ᵥ
            evenTensorB N)) := by
  have hsub : evenTensor2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) =
      (evenA2 N - μ • 1) + Matrix.vecMulVec (-evenTensorB N) (evenTensorB N) := by
    rw [evenTensor2_eq_sub_vecMulVec, Matrix.neg_vecMulVec]
    abel
  rw [hsub, det_add_vecMulVec_eq _ hA]
  congr 1
  rw [Matrix.mulVec_neg, dotProduct_neg]
  ring

/-- **The `μ = 0` determinant**, in the Kronecker-factorised form: `det D₂` is the square of
`det A` to the tensor size times the rank-one correction with `(A ⊗ₖ A)⁻¹ = A⁻¹ ⊗ₖ A⁻¹`. -/
theorem evenTensor2_det_eq (N : ℕ) (hA : IsUnit (evenA N).det) :
    (evenTensor2 N).det =
      (evenA N).det ^ (2 * N) *
        (1 - evenTensorB N ⬝ᵥ
          (((evenA N)⁻¹ ⊗ₖ (evenA N)⁻¹) *ᵥ evenTensorB N)) := by
  have hA2 : IsUnit (evenA2 N).det := by
    rw [evenA2, Matrix.det_kronecker]
    simpa using (hA.pow N).mul (hA.pow N)
  have h := evenTensor2_det_sub_smul N 0 (by simpa using hA2)
  simp only [zero_smul, sub_zero] at h
  rw [h, evenA2, Matrix.det_kronecker, Matrix.inv_kronecker, Fintype.card_fin, ← pow_add,
    show N + N = 2 * N by omega]

/-- **The eigenvalue criterion for `D₂`, in determinant form.** Off the tensor-power spectrum,
`μ` is an eigenvalue of `D₂` exactly when the scalar secular equation of the tensor power
`(m ⊗ m)ᵀ (A ⊗ₖ A − μ • 1)⁻¹ (m ⊗ m) = 1` holds. -/
theorem evenTensor2_det_eq_zero_iff (N : ℕ) (μ : ℝ)
    (hA : IsUnit (evenA2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)).det) :
    (evenTensor2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)).det = 0 ↔
      evenTensorB N ⬝ᵥ
        ((evenA2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ))⁻¹ *ᵥ
          evenTensorB N) = 1 := by
  rw [evenTensor2_det_sub_smul N μ hA]
  have hdet :
      (evenA2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)).det ≠ 0 :=
    hA.ne_zero
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 hdet
    · linarith
  · intro h
    have hz : 1 - evenTensorB N ⬝ᵥ
        ((evenA2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ))⁻¹ *ᵥ
          evenTensorB N) = 0 := by
      linarith
    rw [hz, mul_zero]

/-- **The eigenvalue criterion for `D₂`.** Off the tensor-power spectrum of `A ⊗ₖ A`, `μ` is
an eigenvalue of `D₂` (as a linear map) exactly when the tensor secular equation holds. -/
theorem evenTensor2_hasEigenvalue_iff (N : ℕ) (μ : ℝ)
    (hA : IsUnit (evenA2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)).det) :
    Module.End.HasEigenvalue (evenTensor2 N).mulVecLin μ ↔
      evenTensorB N ⬝ᵥ
        ((evenA2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ))⁻¹ *ᵥ
          evenTensorB N) = 1 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
    Polynomial.IsRoot.def, charpoly_eval_eq_neg_det]
  have hsign : ((-1 : ℝ) ^ Fintype.card (Fin N × Fin N)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hiff : ((-1 : ℝ) ^ Fintype.card (Fin N × Fin N)) *
        (evenTensor2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)).det = 0 ↔
      (evenTensor2 N - μ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)).det = 0 := by
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hsign
    · intro h
      rw [h, mul_zero]
  rw [hiff]
  exact evenTensor2_det_eq_zero_iff N μ hA

/-! ### Copy eigenvalues -/

/-- `(vecMulVec b b) *ᵥ vec X` is the rank-one map `p ↦ b p * (b ⬝ᵥ vec X)`. -/
lemma vecMulVec_vec_mulVec (b : Fin N × Fin N → ℝ) (X : Matrix (Fin N) (Fin N) ℝ) :
    (Matrix.vecMulVec b b) *ᵥ Matrix.vec X =
      fun p => b p * (b ⬝ᵥ Matrix.vec X) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The contraction of `m ⊗ m` against `vec (u vᵀ)` is `(wᵀu)(wᵀv)`. -/
lemma evenTensorB_dotProduct_vec (u v : Fin N → ℝ) :
    evenTensorB N ⬝ᵥ Matrix.vec (Matrix.vecMulVec v u) =
      ((fun r : Fin N => evenW r.val) ⬝ᵥ u) *
        ((fun r : Fin N => evenW r.val) ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.vec, Matrix.vecMulVec_apply, evenTensorB]
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Copy eigenvalues of the `d = 2` compression.** If `u` and `v` are eigenvectors of the
`d = 1` even block `A` with eigenvalues `λ` and `γ`, and the rank-one perturbation acts
trivially on `u vᵀ` (`(wᵀu)(wᵀv) = 0`), then `u vᵀ` is an eigenvector of `D₂` with eigenvalue
`λγ`. Thus the product eigenvalues of `A` propagate to `D₂` whenever the perturbation is
orthogonal to the corresponding tensor direction. -/
theorem evenTensor2_mulVec_vecMulVec (N : ℕ) (u v : Fin N → ℝ) (lam gam : ℝ)
    (hu : (evenA N).mulVec u = lam • u) (hv : (evenA N).mulVec v = gam • v)
    (horth : ((fun r : Fin N => evenW r.val) ⬝ᵥ u) *
      ((fun r : Fin N => evenW r.val) ⬝ᵥ v) = 0) :
    (evenTensor2 N).mulVec (Matrix.vec (Matrix.vecMulVec v u)) =
      (lam * gam) • Matrix.vec (Matrix.vecMulVec v u) := by
  have hkr : evenA2 N *ᵥ Matrix.vec (Matrix.vecMulVec v u) =
      Matrix.vec (evenA N * Matrix.vecMulVec v u * (evenA N)ᵀ) := by
    rw [evenA2]
    exact Matrix.kronecker_mulVec_vec _ _ _
  have hleft : evenA N * Matrix.vecMulVec v u = gam • Matrix.vecMulVec v u := by
    rw [Matrix.mul_vecMulVec, hv, Matrix.smul_vecMulVec]
  have hright : Matrix.vecMulVec v u * (evenA N)ᵀ = lam • Matrix.vecMulVec v u := by
    rw [evenA_transpose, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
      evenA_transpose, hu, Matrix.vecMulVec_smul]
  have hX : evenA N * Matrix.vecMulVec v u * (evenA N)ᵀ =
      (lam * gam) • Matrix.vecMulVec v u := by
    rw [hleft, Matrix.smul_mul, hright, smul_smul, mul_comm]
  have hb : (Matrix.vecMulVec (evenTensorB N) (evenTensorB N)) *ᵥ
      Matrix.vec (Matrix.vecMulVec v u) = 0 := by
    rw [vecMulVec_vec_mulVec, evenTensorB_dotProduct_vec, horth]
    funext p
    simp
  rw [evenTensor2_eq_sub_vecMulVec, Matrix.sub_mulVec, hkr, hX,
    Matrix.vec_smul, hb, sub_zero]

/-- **The antisymmetric tensor-power eigenvalues survive.** If `u`, `v` are eigenvectors of `A`
with eigenvalues `lam` and `gam`, then `u vᵀ − v uᵀ` is an eigenvector of `D₂` with eigenvalue
`lam * gam`. The reason is that the rank-one perturbation `(m ⊗ m)(m ⊗ m)ᵀ` vanishes on
antisymmetric tensors: `mᵀ(u vᵀ − v uᵀ)m = (wᵀu)(wᵀv) − (wᵀv)(wᵀu) = 0`. In particular the
pairwise products of the eigenvalues of `A` on the antisymmetric part of `A ⊗ₖ A` are
eigenvalues of `D₂`; for `N = 2` this is the single eigenvalue `det A`. -/
theorem evenTensor2_mulVec_antisymm (N : ℕ) (u v : Fin N → ℝ) (lam gam : ℝ)
    (hu : (evenA N).mulVec u = lam • u) (hv : (evenA N).mulVec v = gam • v) :
    (evenTensor2 N).mulVec
        (Matrix.vec (Matrix.vecMulVec v u - Matrix.vecMulVec u v)) =
      (lam * gam) • Matrix.vec (Matrix.vecMulVec v u - Matrix.vecMulVec u v) := by
  have hvu : evenA N * Matrix.vecMulVec v u = gam • Matrix.vecMulVec v u := by
    rw [Matrix.mul_vecMulVec, hv, Matrix.smul_vecMulVec]
  have huv : evenA N * Matrix.vecMulVec u v = lam • Matrix.vecMulVec u v := by
    rw [Matrix.mul_vecMulVec, hu, Matrix.smul_vecMulVec]
  have hvu' : Matrix.vecMulVec v u * (evenA N)ᵀ = lam • Matrix.vecMulVec v u := by
    rw [evenA_transpose, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, evenA_transpose,
      hu, Matrix.vecMulVec_smul]
  have huv' : Matrix.vecMulVec u v * (evenA N)ᵀ = gam • Matrix.vecMulVec u v := by
    rw [evenA_transpose, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, evenA_transpose,
      hv, Matrix.vecMulVec_smul]
  have hkr : evenA2 N *ᵥ
      Matrix.vec (Matrix.vecMulVec v u - Matrix.vecMulVec u v) =
      Matrix.vec (evenA N * (Matrix.vecMulVec v u - Matrix.vecMulVec u v) *
        (evenA N)ᵀ) := by
    rw [evenA2]
    exact Matrix.kronecker_mulVec_vec _ _ _
  have hX : evenA N * (Matrix.vecMulVec v u - Matrix.vecMulVec u v) * (evenA N)ᵀ =
      (lam * gam) • (Matrix.vecMulVec v u - Matrix.vecMulVec u v) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hvu, huv, Matrix.smul_mul, Matrix.smul_mul,
      hvu', huv', smul_smul, smul_smul, smul_sub, mul_comm gam lam]
  have hb : (Matrix.vecMulVec (evenTensorB N) (evenTensorB N)) *ᵥ
      Matrix.vec (Matrix.vecMulVec v u - Matrix.vecMulVec u v) = 0 := by
    rw [Matrix.vec_sub, Matrix.mulVec_sub, vecMulVec_vec_mulVec, vecMulVec_vec_mulVec,
      evenTensorB_dotProduct_vec, evenTensorB_dotProduct_vec, sub_eq_zero]
    funext p
    ring
  rw [evenTensor2_eq_sub_vecMulVec, Matrix.sub_mulVec, hkr, hX,
    Matrix.vec_smul, hb, sub_zero]

end SteinGate
