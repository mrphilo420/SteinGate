/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Sylvester's law of inertia via general rational congruence (API spike)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, `RationalCongruence` design item 1. A trusted inertia checker should
verify a *general* congruence `M = Bᵀ · diag(d) · B` (`B` invertible, `d` a diagonal), not a
narrowly-shaped `LDLᵀ` decomposition: diagonal-only `LDLᵀ` with symmetric permutations can
fail even for nonsingular matrices — `[[0,1],[1,0]]` has no such factorization (its `(1,1)`
entry is `0` and stays `0` under any symmetric pivot), yet the *general* congruence `B =
[[1,1],[1,-1]]`, `d = (1/2,-1/2)` gives `Bᵀ · diag(d) · B = M` *exactly*, correctly reading
off one positive and one negative eigenvalue. This file is the API spike validating that
route: congruence invariance of sign counts, connection to the actual matrix eigenvalues,
and the shifted-matrix eigenvalue-count theorem an interval-isolating inertia certificate
needs — tested end-to-end on exactly that `2×2` example.

## Route

Mathlib already has the *uniqueness* half of Sylvester's law of inertia, proved abstractly
for `QuadraticForm`s (`QuadraticForm.sigPos_of_equiv_weightedSumSquares` /
`..sigNeg_of_equiv_weightedSumSquares`, `Mathlib.LinearAlgebra.QuadraticForm.Signature`): if
a quadratic form `Q` is *equivalent* (isometric, via *some* linear equivalence) to a
weighted sum of squares with weights `w`, then `Q.sigPos`/`Q.sigNeg` — the maximal
dimension of a subspace on which `Q` is positive/negative-definite — equal the counts of
positive/negative weights, *regardless of which equivalence witnessed it*. This file:

1. Bridges `Matrix.toQuadraticForm'` (`M ↦ (x ↦ x⬝ᵥ(M*ᵥx))`) to `weightedSumSquares`, and
   builds the `IsometryEquiv` a congruence `B, B'` (`B*B'=1`, `B'*B=1`) supplies
   (`congrIsometryEquiv`) — from `Bᵀ·diag(d)·B`'s quadratic form to `diag(d)`'s, via the
   linear equivalence given by `B` itself.
2. Applies the uniqueness lemmas to get `sigPos`/`sigNeg` of the *congruent* matrix's
   quadratic form directly from the diagonal's sign counts (`sigPos_of_congr`,
   `sigNeg_of_congr`), and hence **congruence invariance**: any two valid congruences of
   the same matrix agree on sign counts (`sign_counts_congr_invariant`) — this is exactly
   the well-definedness fact an externally-supplied certificate's checker relies on.
3. Connects `sigPos`/`sigNeg` to the matrix's *actual* eigenvalues
   (`sigPos_eq_card_pos_eigenvalues`, `sigNeg_eq_card_neg_eigenvalues`), by observing that
   `Matrix.IsHermitian.spectral_theorem` is *itself* just another valid congruence witness
   (`B := Uᵀ`, `d :=` the eigenvalues, `U` the eigenvector unitary) — no new argument beyond
   what's already built.
4. Shifts by a threshold `t` to get **the shifted-matrix eigenvalue-count theorem**
   (`sigNeg_shift_eq_card_eigenvalues_lt`): `sigNeg` of `(M - t•1)`'s quadratic form counts
   exactly how many of `M`'s eigenvalues lie below `t` — proved directly from `M`'s *own*
   spectral decomposition of `M - t•1` (`U·diag(eigenvalues - t)·Uᵀ`), without ever needing
   a separately-derived spectral decomposition of `M - t•1` itself (which would otherwise
   require a shift-invariance lemma for `Matrix.IsHermitian.eigenvalues` that doesn't
   obviously exist).

## What this closes

* `toQuadraticForm'_apply`, `diagonal_toQuadraticForm'_eq_weightedSumSquares` — the matrix
  ↔ `QuadraticForm` bridge.
* `congrLinearEquiv`, `congrIsometryEquiv` — the isometry a congruence certificate supplies.
* `sigPos_of_congr`, `sigNeg_of_congr` — sign counts from an arbitrary valid congruence.
* **`sign_counts_congr_invariant`** — congruence invariance (the well-definedness fact).
* `spectral_eq_mul`, `eigenvectorUnitary_mul_transpose`, `eigenvectorUnitary_transpose_mul`
  — the spectral theorem unwound to a plain congruence witness (reusing the pattern from
  `CvMGalerkinDiagonalization.lean`'s `hermitian_spectral_transpose`).
* `sigPos_eq_card_pos_eigenvalues`, `sigNeg_eq_card_neg_eigenvalues` — connection to actual
  eigenvalue sign counts.
* **`sigNeg_shift_eq_card_eigenvalues_lt`** — **the shifted-matrix eigenvalue-count
  theorem**.
* A worked `[[0,1],[1,0]]` example confirming the general congruence route succeeds exactly
  where a narrowly-shaped `LDLᵀ` decomposition would fail.

## What remains open

`RationalCongruence.lean` (the executable `Bool` certificate checker over `ℚ` and its
`verify = true → …` soundness theorem, built on top of `sign_counts_congr_invariant`) is
the next file, not started here — per standing instruction, this spike was to be validated
*before* committing to the full certificate architecture.
-/
import Mathlib

namespace SteinGate

open QuadraticMap Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `M.toQuadraticForm'` evaluates as the ordinary matrix quadratic form `x⬝ᵥ(M*ᵥx)`. -/
theorem toQuadraticForm'_apply (M : Matrix n n ℝ) (x : n → ℝ) :
    M.toQuadraticForm' x = x ⬝ᵥ (M *ᵥ x) := by
  unfold Matrix.toQuadraticForm'
  simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']

/-- A diagonal matrix's quadratic form is exactly the weighted sum of squares. -/
theorem diagonal_toQuadraticForm'_eq_weightedSumSquares (w : n → ℝ) :
    (Matrix.diagonal w).toQuadraticForm' = weightedSumSquares ℝ w := by
  ext v
  rw [toQuadraticForm'_apply, weightedSumSquares_apply]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The linear equivalence a two-sided-inverse pair `B, B'` supplies. -/
noncomputable def congrLinearEquiv (B B' : Matrix n n ℝ)
    (hBB' : B * B' = 1) (hB'B : B' * B = 1) : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin B) (Matrix.mulVecLin B')
    (by rw [← Matrix.mulVecLin_mul, hBB', Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, hB'B, Matrix.mulVecLin_one])

/-- **The congruence isometry.** For an invertible `B`, the matrix `Bᵀ·diag(d)·B`'s
quadratic form is isometric to `diag(d)`'s, via the linear equivalence `B`. -/
noncomputable def congrIsometryEquiv (B B' : Matrix n n ℝ) (d : n → ℝ)
    (hBB' : B * B' = 1) (hB'B : B' * B = 1) :
    (Bᵀ * Matrix.diagonal d * B).toQuadraticForm'.IsometryEquiv
      (Matrix.diagonal d).toQuadraticForm' :=
  { congrLinearEquiv B B' hBB' hB'B with
    map_app' := by
      intro x
      show (Matrix.diagonal d).toQuadraticForm' (B *ᵥ x)
        = (Bᵀ * Matrix.diagonal d * B).toQuadraticForm' x
      rw [toQuadraticForm'_apply, toQuadraticForm'_apply]
      have hassoc : (Bᵀ * Matrix.diagonal d * B) *ᵥ x = Bᵀ *ᵥ (Matrix.diagonal d *ᵥ (B *ᵥ x)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hassoc, Matrix.dotProduct_mulVec x Bᵀ, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
  }

/-- **Sign counts from an arbitrary valid congruence** (positive part). -/
theorem sigPos_of_congr (B B' : Matrix n n ℝ) (d : n → ℝ)
    (hBB' : B * B' = 1) (hB'B : B' * B = 1) :
    sigPos ((Bᵀ * Matrix.diagonal d * B).toQuadraticForm')
      = {i | 0 < d i}.ncard := by
  apply QuadraticForm.sigPos_of_equiv_weightedSumSquares
  rw [← diagonal_toQuadraticForm'_eq_weightedSumSquares]
  exact ⟨congrIsometryEquiv B B' d hBB' hB'B⟩

/-- **Sign counts from an arbitrary valid congruence** (negative part). -/
theorem sigNeg_of_congr (B B' : Matrix n n ℝ) (d : n → ℝ)
    (hBB' : B * B' = 1) (hB'B : B' * B = 1) :
    sigNeg ((Bᵀ * Matrix.diagonal d * B).toQuadraticForm')
      = {i | d i < 0}.ncard := by
  apply QuadraticForm.sigNeg_of_equiv_weightedSumSquares
  rw [← diagonal_toQuadraticForm'_eq_weightedSumSquares]
  exact ⟨congrIsometryEquiv B B' d hBB' hB'B⟩

/-- **Congruence invariance.** Any two valid congruences of the same symmetric matrix agree
on sign counts — the well-definedness fact a certificate-based inertia checker relies on. -/
theorem sign_counts_congr_invariant (B B' C C' : Matrix n n ℝ) (d e : n → ℝ)
    (hBB' : B * B' = 1) (hB'B : B' * B = 1) (hCC' : C * C' = 1) (hC'C : C' * C = 1)
    (hM : Bᵀ * Matrix.diagonal d * B = Cᵀ * Matrix.diagonal e * C) :
    {i | 0 < d i}.ncard = {i | 0 < e i}.ncard ∧ {i | d i < 0}.ncard = {i | e i < 0}.ncard := by
  constructor
  · rw [← sigPos_of_congr B B' d hBB' hB'B, ← sigPos_of_congr C C' e hCC' hC'C, hM]
  · rw [← sigNeg_of_congr B B' d hBB' hB'B, ← sigNeg_of_congr C C' e hCC' hC'C, hM]

theorem eigenvectorUnitary_mul_transpose (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix n n ℝ) * (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  have h1 := (hM.eigenvectorUnitary).2
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  exact h1

theorem eigenvectorUnitary_transpose_mul (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hM.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  have h1 := (hM.eigenvectorUnitary).2
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  exact h1

/-- The spectral theorem, unwound to plain matrix multiplication: `M = U·diag(eigenvalues)·Uᵀ`. -/
theorem spectral_eq_mul (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hM.eigenvalues *
        (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  conv_lhs => rw [hM.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  congr 2

/-- **`sigPos` computes the actual positive-eigenvalue count.** -/
theorem sigPos_eq_card_pos_eigenvalues (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    sigPos M.toQuadraticForm' = {i | 0 < hM.eigenvalues i}.ncard := by
  set U := (hM.eigenvectorUnitary : Matrix n n ℝ) with hUdef
  conv_lhs => rw [spectral_eq_mul M hM]
  exact sigPos_of_congr Uᵀ U hM.eigenvalues (eigenvectorUnitary_transpose_mul M hM)
    (eigenvectorUnitary_mul_transpose M hM)

/-- **`sigNeg` computes the actual negative-eigenvalue count.** -/
theorem sigNeg_eq_card_neg_eigenvalues (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    sigNeg M.toQuadraticForm' = {i | hM.eigenvalues i < 0}.ncard := by
  set U := (hM.eigenvectorUnitary : Matrix n n ℝ) with hUdef
  conv_lhs => rw [spectral_eq_mul M hM]
  exact sigNeg_of_congr Uᵀ U hM.eigenvalues (eigenvectorUnitary_transpose_mul M hM)
    (eigenvectorUnitary_mul_transpose M hM)

/-- **The shifted-matrix eigenvalue-count theorem.** `sigNeg` of the shifted quadratic form
counts exactly how many of `M`'s eigenvalues lie below the threshold `t` — proved directly
from `M`'s own spectral decomposition of `M - t•1`, without ever invoking a separately
derived spectral decomposition of `M - t•1` itself. -/
theorem sigNeg_shift_eq_card_eigenvalues_lt (M : Matrix n n ℝ) (hM : M.IsHermitian) (t : ℝ) :
    sigNeg (M - t • (1 : Matrix n n ℝ)).toQuadraticForm' = {i | hM.eigenvalues i < t}.ncard := by
  set U := (hM.eigenvectorUnitary : Matrix n n ℝ) with hUdef
  set θ := hM.eigenvalues with hθdef
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul M hM
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose M hM
  have hM' : M = U * Matrix.diagonal θ * Uᵀ := spectral_eq_mul M hM
  have htI : t • (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun _ : n => t) * Uᵀ := by
    have hd : (Matrix.diagonal (fun _ : n => t) : Matrix n n ℝ) = t • (1 : Matrix n n ℝ) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
  have hshift : M - t • (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun i => θ i - t) * Uᵀ := by
    rw [hM', htI, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hshift]
  exact sigNeg_of_congr Uᵀ U (fun i => θ i - t) hUtU hUUt |>.trans (by
    apply Set.ncard_congr (fun i _ => i)
    · intro a ha; simpa using ha
    · intros; assumption
    · intro b hb; exact ⟨b, by simpa using hb, rfl⟩)

/-- **The shifted-matrix eigenvalue-count theorem (above).** `sigPos` of the shifted
quadratic form counts exactly how many of `M`'s eigenvalues lie *above* the threshold `t` —
the count-above companion to `sigNeg_shift_eq_card_eigenvalues_lt`, proved the same way
directly from `M`'s own spectral decomposition of `M - t•1`. This is the bridge the
Gap-A certified enclosure uses: bracketing the j-th positive eigenvalue of a PSD head
covariance reduces to certifying `sigPos (S - t•1) = k` for rational `t` via a rational
LDLᵀ congruence (no nullity subtraction needed — the count lives entirely among the
positive eigenvalues). -/
theorem sigPos_shift_eq_card_eigenvalues_gt (M : Matrix n n ℝ) (hM : M.IsHermitian) (t : ℝ) :
    sigPos (M - t • (1 : Matrix n n ℝ)).toQuadraticForm' = {i | t < hM.eigenvalues i}.ncard := by
  set U := (hM.eigenvectorUnitary : Matrix n n ℝ) with hUdef
  set θ := hM.eigenvalues with hθdef
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul M hM
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose M hM
  have hM' : M = U * Matrix.diagonal θ * Uᵀ := spectral_eq_mul M hM
  have htI : t • (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun _ : n => t) * Uᵀ := by
    have hd : (Matrix.diagonal (fun _ : n => t) : Matrix n n ℝ) = t • (1 : Matrix n n ℝ) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
  have hshift : M - t • (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun i => θ i - t) * Uᵀ := by
    rw [hM', htI, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hshift]
  exact sigPos_of_congr Uᵀ U (fun i => θ i - t) hUtU hUUt |>.trans (by
    apply Set.ncard_congr (fun i _ => i)
    · intro a ha; simpa using ha
    · intros; assumption
    · intro b hb; exact ⟨b, by simpa using hb, rfl⟩)

/-- **Worked test case.** `M = [[0,1],[1,0]]` has eigenvalues `±1` and is not
`LDLᵀ`-factorizable (its `(1,1)` entry is `0`, which stays `0` under any symmetric pivot),
yet the general rational congruence `B = [[1,1],[1,-1]]` gives `Bᵀ · diag(1/2,-1/2) · B = M`
*exactly* — not merely a matrix congruent-by-construction to some diagonal, but literally
`M` itself — correctly identifying `M`'s own one positive and one negative eigenvalue. -/
example :
    (!![1, 1; 1, -1]ᵀ * Matrix.diagonal (![(1:ℝ)/2, -1/2]) * !![1, 1; 1, -1] :
        Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

example :
    sigPos ((!![(0:ℝ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)).toQuadraticForm' = 1 ∧
      sigNeg ((!![(0:ℝ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)).toQuadraticForm' = 1 := by
  have hEq : (!![(0:ℝ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      = !![1, 1; 1, -1]ᵀ * Matrix.diagonal (![(1:ℝ)/2, -1/2]) * !![1, 1; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hBinv : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![(1:ℝ)/2, 1/2; 1/2, -1/2] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hinvB : (!![(1:ℝ)/2, 1/2; 1/2, -1/2] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 1, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hEq]
  constructor
  · rw [sigPos_of_congr _ _ (![(1:ℝ)/2, -1/2]) hBinv hinvB]
    rw [Set.ncard_eq_one]
    exact ⟨0, by ext i; fin_cases i <;> simp⟩
  · rw [sigNeg_of_congr _ _ (![(1:ℝ)/2, -1/2]) hBinv hinvB]
    rw [Set.ncard_eq_one]
    exact ⟨1, by ext i; fin_cases i <;> simp <;> norm_num⟩

end SteinGate
