/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-CHARPLOY-LIFT: the 32×32 characteristic polynomial of the extracted block

Continues `SteinGate.Numerics.D2Charpoly`.  The goal is

```lean
theorem d2_headCovData_charpoly :
    d2_headCovData.charpoly = X ^ 20 * (d2_Q1 * d2_Q2)
```

## Why the obvious route is not used

`Matrix.charpoly_mul_comm_of_le` (rectangular) is unusable at `Fin 32`/`Fin 12`
in this toolchain: instantiating it sends `isDefEq`/`whnf` into an unbounded
loop (`maximum recursion depth` at `maxRecDepth 1000000`, `whnf` timeout at
`maxHeartbeats 4000000`).  The same lemma works at `Fin 3`/`Fin 2`, and the
square `Matrix.charpoly_mul_comm` works at `Fin 12` and `Fin 32`.

Padding the rectangular factorisation to square matrices was the planned
workaround, but invoking the Mathlib `[simp]` lemmas
`Matrix.charpoly_fromBlocks_zero₁₂` / `Matrix.charpoly_reindex` at the
*concrete* `Fin 12 ⊕ Fin 20` instance exceeds a 15–30 minute budget, whereas
the same lemmas applied to *abstract* matrix variables are instantaneous.

## What is done instead

Every `[simp]`-lemma application is first synthesised once with **abstract**
matrix variables (`charpoly_fromBlocks_zero12_gen`,
`charpoly_reindex_finSum`), where it is cheap, and the resulting proof term is
then reused at the concrete instance.  The concrete instantiation is a matching
problem, not a re-elaboration of the `simp` proof, and completes immediately.

## Cost note

Invoking the `[simp]` lemmas directly at the concrete block instance takes
15–30 minutes (measured); routing them through the abstract statements below
takes the whole module to about 15 seconds.

## Roadmap

- ✔ `charpoly_fromBlocks_zero12_gen` — abstract block-triangular charpoly.
- ✔ `charpoly_reindex_finSum` — abstract `charpoly` invariance under the
  `Fin 12 ⊕ Fin 20 ≃ Fin 32` reindex.
- ✔ `d2_padCol` / `d2_padRow` / `d2_pad_decomp` / `d2_pad_block` — padding.
- ✔ `d2_charpoly_block32` — `charpoly diag(M12, 0₂₀) = charpoly M12 · X^20`.
- ✔ `d2_headCovData_charpoly` — the 32×32 lift.
- ✔ `d2_headCovRaw_charpoly` — the real form.
-/
import SteinGate.Numerics.D2Charpoly

open Matrix Polynomial
open SteinGate

set_option maxRecDepth 100000

namespace SteinGate

/-! ## §1 Abstract charpoly lemmas for the block structure -/

/-- Block-triangular characteristic polynomial, stated for abstract blocks so
that the `[simp]` proof is elaborated once at the general instance. -/
theorem charpoly_fromBlocks_zero12_gen {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℚ) (D : Matrix (Fin n) (Fin n) ℚ) :
    (Matrix.fromBlocks A (0 : Matrix (Fin m) (Fin n) ℚ)
      (0 : Matrix (Fin n) (Fin m) ℚ) D).charpoly = A.charpoly * D.charpoly := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂]

/-- `charpoly` is invariant under the canonical reindexing of a sum type. -/
theorem charpoly_reindex_finSum {m n : ℕ}
    (A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℚ) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv A).charpoly = A.charpoly := by
  rw [Matrix.charpoly_reindex]

/-- `charpoly` of the zero matrix. -/
theorem charpoly_zero_fin (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℚ).charpoly = X ^ n := by
  rw [Matrix.charpoly_zero, Fintype.card_fin]

/-! ## §2 Padding the rectangular factorisation -/

/-- Append twenty zero columns to a `32 × 12` matrix. -/
def d2_padCol (M : Matrix (Fin 32) (Fin 12) ℚ) : Matrix (Fin 32) (Fin 32) ℚ :=
  fun i j => if h : j.val < 12 then M i ⟨j.val, h⟩ else 0

/-- Append twenty zero rows to a `12 × 32` matrix. -/
def d2_padRow (M : Matrix (Fin 12) (Fin 32) ℚ) : Matrix (Fin 32) (Fin 32) ℚ :=
  fun i j => if h : i.val < 12 then M ⟨i.val, h⟩ j else 0

/-- `diag(M12, 0₂₀)` reindexed onto `Fin 32` (`12 + 20`). -/
def d2_block32 : Matrix (Fin 32) (Fin 32) ℚ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks d2_M12 (0 : Matrix (Fin 12) (Fin 20) ℚ)
      (0 : Matrix (Fin 20) (Fin 12) ℚ) (0 : Matrix (Fin 20) (Fin 20) ℚ))

/-- The padded factorisation reproduces the extracted block symbolically from
`d2_rankA_mul_rankB`. -/
theorem d2_pad_decomp : d2_headCovData = d2_padCol d2_rankA * d2_padRow d2_rankB := by
  rw [← d2_rankA_mul_rankB]
  ext i j
  simp only [Matrix.mul_apply, d2_padCol, d2_padRow]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 32 => k.val < 12)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 32 => ¬ k.val < 12),
      (if h : k.val < 12 then d2_rankA i ⟨k.val, h⟩ else 0)
        * (if h : k.val < 12 then d2_rankB ⟨k.val, h⟩ j else 0) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hnk : ¬ k.val < 12 := (Finset.mem_filter.mp hk).2
    simp [hnk]
  rw [hzero, add_zero]
  refine Finset.sum_bij'
    (fun (k : Fin 32) (hk : k ∈ Finset.univ.filter (fun k : Fin 32 => k.val < 12)) =>
      (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin 12))
    (fun (m : Fin 12) (_ : m ∈ Finset.univ) =>
      (⟨m.val, Nat.lt_trans m.isLt (by decide)⟩ : Fin 32))
    (fun _ _ => Finset.mem_univ _)
    (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩)
    (fun _ _ => Fin.ext rfl)
    (fun _ _ => Fin.ext rfl)
    (fun k hk => ?_)
  have hklt : k.val < 12 := (Finset.mem_filter.mp hk).2
  simp [hklt]

/-- The padded reverse product is the block-diagonal matrix, proved symbolically from
`d2_M12_eq_rank`. -/
theorem d2_pad_block : d2_padRow d2_rankB * d2_padCol d2_rankA = d2_block32 := by
  ext i j
  simp only [Matrix.mul_apply, d2_padRow, d2_padCol, d2_block32, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  have hsymm_inl : ∀ (u : Fin 32) (hu : u.val < 12),
      (finSumFinEquiv (m := 12) (n := 20)).symm u = Sum.inl ⟨u.val, hu⟩ := by
    intro u hu
    rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]
    ext
    rfl
  have hsymm_inr : ∀ (u : Fin 32) (hu : ¬ u.val < 12),
      (finSumFinEquiv (m := 12) (n := 20)).symm u = Sum.inr ⟨u.val - 12, by omega⟩ := by
    intro u hu
    rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]
    ext
    simp
    omega
  by_cases hi : i.val < 12 <;> by_cases hj : j.val < 12
  · simp only [hi, hj, ↓reduceDIte, hsymm_inl i hi, hsymm_inl j hj, Matrix.fromBlocks_apply₁₁]
    have hM : (d2_rankB * d2_rankA) ⟨i.val, hi⟩ ⟨j.val, hj⟩
        = d2_M12 ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
      rw [← d2_M12_eq_rank]
    simpa only [Matrix.mul_apply] using hM
  · simp only [hi, hj, ↓reduceDIte, mul_zero, Finset.sum_const_zero,
      hsymm_inl i hi, hsymm_inr j hj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · simp only [hi, hj, ↓reduceDIte, zero_mul, Finset.sum_const_zero,
      hsymm_inr i hi, hsymm_inl j hj, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · simp only [hi, hj, ↓reduceDIte, zero_mul, Finset.sum_const_zero,
      hsymm_inr i hi, hsymm_inr j hj, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

/-! ## §3 The characteristic polynomial of the block matrix -/

/-- `charpoly diag(M12, 0₂₀) = charpoly M12 · X^20`, through the abstract
lemmas so that no `simp` proof is re-elaborated at `Fin 12 ⊕ Fin 20`. -/
theorem d2_charpoly_block32 : d2_block32.charpoly = d2_M12.charpoly * X ^ 20 := by
  rw [d2_block32, charpoly_reindex_finSum, charpoly_fromBlocks_zero12_gen,
    charpoly_zero_fin]

/-! ## §4 The lift -/

/-- **The characteristic polynomial of the extracted rational block.**
`charpoly(S) = X^20 · (Q1 · Q2)`: the nullity-20 part times the two irreducible
sextics carrying the twelve nonzero eigenvalues. -/
theorem d2_headCovData_charpoly :
    d2_headCovData.charpoly = X ^ 20 * (d2_Q1 * d2_Q2) := by
  rw [d2_pad_decomp, Matrix.charpoly_mul_comm, d2_pad_block, d2_charpoly_block32,
    d2_M12_charpoly_eq]
  ring

/-- The real form, via the Stage-1 bridge `d2_headCovRaw = MR`. -/
theorem d2_headCovRaw_charpoly :
    d2_headCovRaw.charpoly
      = (X ^ 20 * (d2_Q1 * d2_Q2)).map (algebraMap ℚ ℝ) := by
  rw [d2_headCovRaw_charpoly_eq_MR, d2_MR_charpoly_eq, d2_headCovData_charpoly]

/-! ## §5 Link to the eigenvalues (stage-3 intermediate)

`d2_eigenvalues` is Mathlib's `IsHermitian.eigenvalues`, i.e. `eigenvalues₀`
composed with an *arbitrary* `Fintype.equivOfCardEq : Fin 32 ≃ Fin 32`, so the
map `i ↦ d2_eigenvalues i` carries no order information.  The meaningful
statements are therefore about the *values*: every eigenvalue is `0` or a root of
`Q1 · Q2`. -/

/-- **Every eigenvalue of the head covariance is either `0` or a root of the
sextic product `Q1 · Q2`.**  This is the link between `d2_eigenvalues` and the
explicit rational polynomials; it follows from
`charpoly = X^20 · Q1 · Q2` and `IsRoot` of a product. -/
theorem d2_eigenvalues_eq_zero_or_root (i : Fin d2_r) :
    d2_eigenvalues i = 0
      ∨ ((d2_Q1 * d2_Q2).map (algebraMap ℚ ℝ)).IsRoot (d2_eigenvalues i) := by
  have h := d2_eigenvalues_isRoot i
  have hm : ((X ^ 20 * (d2_Q1 * d2_Q2)).map (algebraMap ℚ ℝ))
      = (X : Polynomial ℝ) ^ 20 * (d2_Q1 * d2_Q2).map (algebraMap ℚ ℝ) := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  rw [d2_headCovRaw_charpoly, hm, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  rcases mul_eq_zero.mp h with h0 | h1
  · left
    exact (pow_eq_zero_iff (by norm_num : (20 : ℕ) ≠ 0)).mp h0
  · right
    exact h1

end SteinGate
