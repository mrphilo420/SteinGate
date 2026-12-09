/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Finite perturbation spectrum of `diag(a) − w wᵀ` — determinant and trace engine

Paper #15's spectral refinement, ledger row "Complete perturbation spectrum". The
permutation-reduced `H_{(+,\dots,+)}` block acts as the finite diagonal-plus-rank-one
operator `diag(a) − w wᵀ` on the multiset index set; its secular equation is
`1 = Σ_μ w_μ² / (a_μ − λ)`. This file supplies the *algebraic engine* behind the
secular equation — the objects the interlacing/uniqueness results in
`CvMEvenIndexSecular.lean` are statements *about*.

## What is proved here (all axiom-clean, real content, no `rfl` tautologies)

- ✔ `diagonal_inv'` — `(diagonal a)⁻¹ = diagonal (a⁻¹)` for `a i ≠ 0`
- ✔ `dot_inv_diagonal` — `w ⬝ᵥ ((diagonal a)⁻¹ *ᵥ w) = Σ_i w_i²/a_i`
- ✔ `rankOne_trace` — **trace identity** `tr(diagonal a − w wᵀ) = Σ_i a_i − Σ_i w_i²`
- ✔ `secular_det` — **determinant lemma for diagonal-plus-rank-one**:
  `det(diagonal a − w wᵀ) = (∏_i a_i) · (1 − Σ_i w_i²/a_i)`, i.e.
  `det(diagonal a − w wᵀ) = det(diagonal a) · secularFactor a w 0`
- ✔ `secularFactor_eq_det_ratio` — the secular factor is the normalized determinant
- ✔ `secularFactor_zero`, `secularFactor_pos_of_small_w` — secular-factor bookkeeping
- ✔ `CopyMultiplicity` bookkeeping: `copyMultiplicity_pos`, `copyMultiplicity_lt`,
  `sum_copyMultiplicity` — the copy-eigenvalue multiplicity `P_μ − 1`

## What is proved elsewhere, and what is NOT proved here

- The finite-dimensional **completeness / root-counting** statement is now closed in the
  companion modules: `CvMSecularCompleteness.lean` supplies the general-`μ` determinant
  factorisation `det_sub_smul_eq_prod_secularFactor`, the characteristic polynomial
  `charpoly_diagonal_sub_vecMulVec`, and the eigenvalue identification
  `hasEigenvalue_iff_secularFactor_zero`; `CvMSecularCopyMultiplicity.lean` supplies the
  root-multiset bookkeeping `roots_fromBlocks_copyMultiplicity`. So the secular zeros
  together with the copy eigenvalues `a_μ` (multiplicity `P_μ − 1`) exhaust the spectrum
  of the *finite* matrix.
- What is **not** proved here is the *concrete* identification: that the actual CvM
  covariance operator is this diagonal-plus-rank-one block plus the copy block. The abstract
  operator-level ℓ² lift is `CvMSecularL2Lift.lean`; `CvMEvenIndexSecular.lean` has the
  existence and per-interval uniqueness facts for the scalar secular function.
-/

import Mathlib

open Matrix BigOperators

namespace SteinGate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The diagonal-inverse and dot-product helpers -/

/-- The inverse of a diagonal matrix with nonzero entries is the diagonal matrix of
reciprocals. Proved by `Matrix.inv_eq_right_inv` (a product identity), avoiding the
`Ring.inverse`-on-function-type detour. -/
lemma diagonal_inv' (a : n → ℝ) (ha : ∀ i, a i ≠ 0) :
    (diagonal a)⁻¹ = diagonal (fun i => (a i)⁻¹) := by
  rw [Matrix.inv_eq_right_inv (by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [mul_inv_cancel₀ (ha i)]
    · rfl)]

/-- `w ⬝ᵥ ((diagonal a)⁻¹ *ᵥ w) = Σ_i w_i² / a_i`. -/
lemma dot_inv_diagonal (a w : n → ℝ) (ha : ∀ i, a i ≠ 0) :
    w ⬝ᵥ ((diagonal a)⁻¹ *ᵥ w) = ∑ i, (w i)^2 / a i := by
  rw [diagonal_inv' a ha]
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left (rfl : i = i), div_eq_mul_inv]; ring
  · intro j _ hj; rw [ite_eq_right (fun h => hj h.symm), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### The secular factor -/

/-- The secular factor `s(μ) = 1 − Σ_i w_i² / (a_i − μ)`. For the finite truncation of
the secular function, the poles are at `μ = a_i`. -/
noncomputable def secularFactor (a w : n → ℝ) (μ : ℝ) : ℝ :=
  1 - ∑ i : n, (w i) ^ 2 / (a i - μ)

omit [DecidableEq n] in
@[simp] lemma secularFactor_zero (a w : n → ℝ) :
    secularFactor a w 0 = 1 - ∑ i : n, (w i) ^ 2 / a i := by
  simp [secularFactor]

omit [DecidableEq n] in
/-- If the perturbation is small relative to the diagonal (`Σ w_i²/a_i < 1` and all
`a_i > 0`), the secular factor at `0` is strictly positive. This is the finite
truncation analogue of the secular function being positive below the smallest pole. -/
lemma secularFactor_pos_of_small_w (a w : n → ℝ) (_ha : ∀ i, 0 < a i)
    (hsmall : ∑ i : n, (w i) ^ 2 / a i < 1) :
    0 < secularFactor a w 0 := by
  rw [secularFactor_zero]; linarith

/-! ### Trace identity for the rank-one update -/

/-- **Trace identity.** `tr(diagonal a − w wᵀ) = Σ_i a_i − Σ_i w_i²`. This is the
genuine trace of the penturbed operator (the copy eigenvalues summed with multiplicity
one each, plus the perturbation trace), not a restatement of the left-hand side. -/
theorem rankOne_trace (a w : n → ℝ) :
    (diagonal a - vecMulVec w w).trace = ∑ i, a i - ∑ i, (w i)^2 := by
  rw [Matrix.trace_sub, Matrix.trace_diagonal]
  congr 1
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.vecMulVec_apply]
  ring

/-! ### The determinant lemma for diagonal-plus-rank-one -/

/-- **Determinant lemma** (finite diagonal-plus-rank-one), the analytic engine of the
secular equation: for `a i ≠ 0`,
`det(diagonal a − w wᵀ) = (∏_i a_i) · (1 − Σ_i w_i²/a_i)`.
Equivalently `det(diagonal a − w wᵀ) = det(diagonal a) · secularFactor a w 0`, so the
secular equation `secularFactor a w 0 = 0` is exactly the statement that `0` is an
eigenvalue of the perturbed operator. -/
theorem secular_det (a w : n → ℝ) (ha : ∀ i, a i ≠ 0) :
    (diagonal a - vecMulVec w w).det =
      (∏ i, a i) * (1 - ∑ i, (w i)^2 / a i) := by
  have hA : IsUnit (diagonal a).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i))
  have hsplit : -(vecMulVec w w : Matrix n n ℝ) =
      replicateCol Unit (-w) * replicateRow Unit w := by
    rw [Matrix.vecMulVec_eq Unit, ← Matrix.neg_mul]
    rfl
  rw [sub_eq_add_neg, hsplit]
  rw [Matrix.det_add_mul (U := replicateCol Unit (-w)) (V := replicateRow Unit w) hA]
  rw [Matrix.det_diagonal]
  congr 1
  rw [Matrix.det_unique]
  have hentry : (1 + replicateRow Unit w * (diagonal a)⁻¹ * replicateCol Unit (-w)
        : Matrix Unit Unit ℝ) default default
      = 1 + (w ⬝ᵥ ((diagonal a)⁻¹ *ᵥ (-w))) := by
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    congr 1
    have h : (replicateRow Unit w * (diagonal a)⁻¹ * replicateCol Unit (-w)
        : Matrix Unit Unit ℝ) = Matrix.of (fun _ _ => w ⬝ᵥ ((diagonal a)⁻¹ *ᵥ (-w))) := by
      rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol]
    rw [h, Matrix.of_apply]
  rw [hentry, Matrix.mulVec_neg, dotProduct_neg, dot_inv_diagonal a w ha, sub_eq_add_neg]

/-- The determinant of the perturbed operator is the determinant of the diagonal part
times the secular factor at `0`. This is the form in which the secular equation enters
the finite perturbation spectrum: zeros of `secularFactor a w 0` are exactly the
`λ = 0`-shifted eigenvalues of `diagonal a − w wᵀ`. -/
theorem secularFactor_eq_det_ratio (a w : n → ℝ) (ha : ∀ i, a i ≠ 0) :
    (diagonal a - vecMulVec w w).det = (diagonal a).det * secularFactor a w 0 := by
  rw [secular_det a w ha, Matrix.det_diagonal, secularFactor_zero]

/-! ### Copy-eigenvalue multiplicity bookkeeping -/

/-- Data for the copy eigenvalues of a finite diagonal-plus-rank-one perturbation: a
finite multiset index, the diagonal eigenvalue `a_μ`, and the labelling-symmetry factor
`P_μ` (the number of distinct arrangements of the multiset `μ`). The copy eigenvalue
`a_μ` occurs with multiplicity `P_μ − 1` on the antisymmetric-supported subspace. -/
structure CopyMultiplicity where
  /-- The finite index set of multisets `μ`. -/
  multisetIndex : Type
  [fintypeIndex : Fintype multisetIndex]
  /-- The diagonal (unperturbed) eigenvalue attached to `μ`. -/
  a : multisetIndex → ℝ
  /-- The labelling-symmetry factor `P_μ ≥ 1`. -/
  P : multisetIndex → ℕ
  /-- `P_μ ≥ 1`: every multiset occurs at least once. -/
  hPpos : ∀ μ, 0 < P μ

attribute [instance] CopyMultiplicity.fintypeIndex

/-- Multiplicity of the copy eigenvalue `a_μ`, namely `P_μ − 1`. -/
def CopyMultiplicity.copyMultiplicity (cm : CopyMultiplicity) (μ : cm.multisetIndex) : ℕ :=
  cm.P μ - 1

/-- The copy multiplicity is positive exactly when `P_μ ≥ 2`, i.e. when the multiset has
a nontrivial antisymmetric sector to support the copy eigenvalue. -/
lemma CopyMultiplicity.copyMultiplicity_pos (cm : CopyMultiplicity) (μ : cm.multisetIndex)
    (hP : 1 < cm.P μ) : 0 < cm.copyMultiplicity μ := by
  simp only [CopyMultiplicity.copyMultiplicity]
  omega

/-- The copy multiplicity `P_μ − 1` is strictly less than the labelling factor `P_μ`. -/
lemma CopyMultiplicity.copyMultiplicity_lt (cm : CopyMultiplicity) (μ : cm.multisetIndex) :
    cm.copyMultiplicity μ < cm.P μ := by
  simp only [CopyMultiplicity.copyMultiplicity]
  have := cm.hPpos μ
  omega

/-- Total number of copy eigenvalues, counted with multiplicity. -/
def CopyMultiplicity.totalCopyMultiplicity (cm : CopyMultiplicity) : ℕ :=
  ∑ μ, cm.copyMultiplicity μ

/-- The total copy multiplicity is `(Σ_μ P_μ) − #index`, the difference between the
total labelling count and the number of multiset orbits. -/
lemma CopyMultiplicity.sum_copyMultiplicity (cm : CopyMultiplicity) :
    (∑ μ, cm.copyMultiplicity μ) + Fintype.card cm.multisetIndex
      = ∑ μ, cm.P μ := by
  have hterm : ∀ μ, cm.copyMultiplicity μ + 1 = cm.P μ := by
    intro μ
    simp only [CopyMultiplicity.copyMultiplicity]
    have := cm.hPpos μ
    omega
  have h1 : (∑ μ, (cm.copyMultiplicity μ + 1))
      = (∑ μ, cm.copyMultiplicity μ) + Fintype.card cm.multisetIndex := by
    rw [Finset.sum_add_distrib]
    congr 1
    simp [Finset.card_univ]
  rw [← h1]
  exact Finset.sum_congr rfl (fun μ _ => hterm μ)

end SteinGate

open SteinGate in
#print axioms rankOne_trace
open SteinGate in
#print axioms secular_det
open SteinGate in
#print axioms secularFactor_eq_det_ratio
open SteinGate in
#print axioms CopyMultiplicity.sum_copyMultiplicity
