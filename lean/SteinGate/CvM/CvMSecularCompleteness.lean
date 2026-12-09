/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P15: finite-dimensional secular completeness (characteristic-polynomial engine)

`CvMSecularPerturbationSpectrum.lean` proves the determinant lemma for
`diagonal a − w wᵀ` at the single point `μ = 0`. This module supplies the general-`μ`
engine of the secular equation:

* `det_sub_smul_eq_prod_secularFactor` — `det(diagonal a − w wᵀ − μ·1) = (∏ (a_i − μ)) · secularFactor a w μ`
  for `μ` outside the diagonal spectrum;
* `charpoly_eval_eq_neg_det` — `A.charpoly.eval μ = (−1)^card · det(A − μ·1)`;
* `det_diagonal_add_vecMulVec` — the additive matrix determinant lemma
  `det(diagonal d + w wᵀ) = ∏ d_i + Σ_i w_i² ∏_{j≠i} d_j`;
* `charpoly_diagonal_sub_vecMulVec` — the characteristic polynomial in secular-numerator form
  `charpoly = ∏ (X − a_i) + Σ_i w_i² ∏_{j≠i} (X − a_j)`.

This retires the file's "secular determinantal identity only at 0" bullet. The multiplicity
identity is closed in `CvMSecularCopyMultiplicity.lean`, and the abstract operator-level ℓ²
lift in `CvMSecularL2Lift.lean`; what remains for P15 is the concrete identification of
`cvmCovOperator` with this block.

## Roadmap

- ✔ `det_sub_smul_eq_prod_secularFactor`, `charpoly_eval_eq_neg_det`.
- ✔ `det_diagonal_add_vecMulVec`, `charpoly_diagonal_sub_vecMulVec`.
- ✔ `hasEigenvalue_iff_secularFactor_zero` — `μ` is an eigenvalue iff `secularFactor a w μ = 0`.
- ✔ the multiplicity identity (`CvMSecularCopyMultiplicity.lean`).
- ✔ the abstract ℓ² lift (`CvMSecularL2Lift.lean`).
- ⏳ the concrete `cvmCovOperator` block identification.
-/
import SteinGate.CvM.CvMSecularPerturbationSpectrum

namespace SteinGate
open Matrix Polynomial BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The general-`μ` determinant.** `det(diagonal a − w wᵀ − μ·1)` factors as the
diagonal determinant times the secular factor. -/
theorem det_sub_smul_eq_prod_secularFactor (a w : n → ℝ) (μ : ℝ)
    (hμ : μ ∉ Set.range a) :
    (diagonal a - vecMulVec w w - μ • (1 : Matrix n n ℝ)).det =
      (∏ i, (a i - μ)) * secularFactor a w μ := by
  have ha : ∀ i, a i - μ ≠ 0 := by
    intro i h
    exact hμ ⟨i, by linarith⟩
  have hmat : diagonal a - vecMulVec w w - μ • (1 : Matrix n n ℝ)
      = diagonal (fun i => a i - μ) - vecMulVec w w := by
    rw [smul_one_eq_diagonal]
    have hd : diagonal a - diagonal (fun _ : n => μ) = diagonal (fun i => a i - μ) := by
      rw [diagonal_sub]
    rw [← hd]
    abel
  rw [hmat, secular_det (fun i => a i - μ) w ha]
  simp [secularFactor]

/-- **Characteristic-polynomial evaluation.** `charpoly A` is `det(μ·1 − A)`, hence
`A.charpoly.eval μ = (-1)^card · det(A − μ·1)`. -/
theorem charpoly_eval_eq_neg_det (A : Matrix n n ℝ) (μ : ℝ) :
    A.charpoly.eval μ = (-1) ^ Fintype.card n * (A - μ • (1 : Matrix n n ℝ)).det := by
  rw [Matrix.eval_charpoly]
  have hscalar : (Matrix.scalar n μ : Matrix n n ℝ) = μ • 1 := by
    rw [smul_one_eq_diagonal]
    rfl
  rw [hscalar]
  have hneg : μ • (1 : Matrix n n ℝ) - A = -(A - μ • (1 : Matrix n n ℝ)) := by
    rw [neg_sub]
  rw [hneg, Matrix.det_neg]

/-- **The additive matrix determinant lemma**:
`det(diagonal d + w wᵀ) = ∏ d_i + Σ_i w_i² ∏_{j≠i} d_j`. -/
theorem det_diagonal_add_vecMulVec (d w : n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (diagonal d + vecMulVec w w).det =
      (∏ i, d i) + ∑ i, (w i)^2 * ∏ j ∈ Finset.univ.erase i, d j := by
  have hA : IsUnit (diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))
  have hsplit : (vecMulVec w w : Matrix n n ℝ) =
      replicateCol Unit w * replicateRow Unit w := by
    rw [Matrix.vecMulVec_eq Unit]
  rw [hsplit, Matrix.det_add_mul (U := replicateCol Unit w) (V := replicateRow Unit w) hA]
  rw [Matrix.det_diagonal]
  have hentry : (1 + replicateRow Unit w * (diagonal d)⁻¹ * replicateCol Unit w
        : Matrix Unit Unit ℝ) default default
      = 1 + (w ⬝ᵥ ((diagonal d)⁻¹ *ᵥ w)) := by
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    congr 1
    have h : (replicateRow Unit w * (diagonal d)⁻¹ * replicateCol Unit w
        : Matrix Unit Unit ℝ) = Matrix.of (fun _ _ => w ⬝ᵥ ((diagonal d)⁻¹ *ᵥ w)) := by
      rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
        Matrix.replicateRow_mul_replicateCol]
    rw [h, Matrix.of_apply]
  rw [Matrix.det_unique, hentry, dot_inv_diagonal d w hd, mul_add, mul_one]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hprod : (∏ j, d j) * (d i)⁻¹ = ∏ j ∈ Finset.univ.erase i, d j := by
    rw [← div_eq_mul_inv, div_eq_iff (hd i), mul_comm]
    exact (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
  rw [div_eq_mul_inv]
  calc (∏ j, d j) * ((w i)^2 * (d i)⁻¹)
      = (w i)^2 * ((∏ j, d j) * (d i)⁻¹) := by ring
    _ = (w i)^2 * ∏ j ∈ Finset.univ.erase i, d j := by rw [hprod]

/-- **The characteristic polynomial of `diagonal a − w wᵀ`**, in secular-numerator form:
`charpoly = ∏ (X − a_i) + Σ_i w_i² ∏_{j≠i} (X − a_j)`. -/
theorem charpoly_diagonal_sub_vecMulVec (a w : n → ℝ) :
    (diagonal a - vecMulVec w w).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (a i)) +
        ∑ i, Polynomial.C ((w i)^2) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.Finite.infinite_compl (Set.finite_range a))
  intro μ hμ
  simp only [Set.mem_compl_iff, Set.mem_range, not_exists] at hμ
  change (diagonal a - vecMulVec w w).charpoly.eval μ
      = (∏ i, (Polynomial.X - Polynomial.C (a i)) +
          ∑ i, Polynomial.C ((w i)^2) * ∏ j ∈ Finset.univ.erase i,
            (Polynomial.X - Polynomial.C (a j))).eval μ
  rw [Matrix.eval_charpoly]
  have hscalar : (Matrix.scalar n μ : Matrix n n ℝ) = μ • 1 := by
    rw [smul_one_eq_diagonal]
    rfl
  rw [hscalar]
  have hmat : μ • (1 : Matrix n n ℝ) - (diagonal a - vecMulVec w w)
      = diagonal (fun i => μ - a i) + vecMulVec w w := by
    rw [smul_one_eq_diagonal]
    have hd : diagonal (fun _ : n => μ) - diagonal a = diagonal (fun i => μ - a i) := by
      rw [diagonal_sub]
    rw [← hd]
    abel
  rw [hmat, det_diagonal_add_vecMulVec (fun i => μ - a i) w
    (fun i => sub_ne_zero.mpr (Ne.symm (hμ i)))]
  simp [Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]

/-- **Eigenvalue–secular equivalence.** Off the diagonal spectrum, `μ` is an eigenvalue of the
linear map `diagonal a − w wᵀ` iff the secular factor vanishes at `μ`. -/
theorem hasEigenvalue_iff_secularFactor_zero (a w : n → ℝ) (μ : ℝ)
    (hμ : μ ∉ Set.range a) :
    Module.End.HasEigenvalue ((diagonal a - vecMulVec w w).mulVecLin) μ
      ↔ secularFactor a w μ = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
    Polynomial.IsRoot.def, charpoly_eval_eq_neg_det,
    det_sub_smul_eq_prod_secularFactor a w μ hμ]
  have h1 : ((-1 : ℝ) ^ Fintype.card n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (∏ i, (a i - μ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr (fun h => hμ ⟨i, h⟩)
  simp [mul_eq_zero, h1, h2]

end SteinGate
