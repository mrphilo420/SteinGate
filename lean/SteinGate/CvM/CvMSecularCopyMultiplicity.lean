/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P15: copy-multiplicity bookkeeping for the secular spectrum

`CvMSecularCompleteness.lean` identifies the reduced (multiset) operator's characteristic
polynomial with the secular numerator. The full operator carries, in addition, `P_μ − 1`
copies of each diagonal value `a_μ` (the `CopyMultiplicity` bookkeeping of
`CvMSecularPerturbationSpectrum.lean`). This module supplies the algebraic copy step:

* `charpoly_fromBlocks_diagonal` — `(fromBlocks A 0 0 (diagonal d)).charpoly =
  A.charpoly * ∏_i (X − d_i)`;
* `roots_diagonal_charpoly` — the diagonal block contributes one copy of each `d_i`;
* `roots_fromBlocks_diagonal` — the extended root multiset is the reduced one plus the copies;
* `roots_fromBlocks_copyMultiplicity` — the `Σ_μ Fin (P_μ − 1)` copy-indexed form.

**Honest scope.** This is the block-diagonal bookkeeping, not a proof that the *actual*
CvM covariance operator decomposes into the reduced secular block plus these copies. That
decomposition remains open (the abstract operator-level ℓ² lift is
`CvMSecularL2Lift.lean`); the P15 row stays PARTIAL.

## Roadmap

- ✔ `charpoly_fromBlocks_diagonal`, `roots_diagonal_charpoly`.
- ✔ `roots_fromBlocks_diagonal`, `roots_fromBlocks_copyMultiplicity`.
- ✔ the abstract ℓ² lift (`CvMSecularL2Lift.lean`).
- ⏳ the concrete `cvmCovOperator` block decomposition.
-/
import SteinGate.CvM.CvMSecularCompleteness

namespace SteinGate
open Matrix Polynomial BigOperators

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Characteristic polynomial of the block-diagonal copy extension.** -/
theorem charpoly_fromBlocks_diagonal (A : Matrix m m ℝ) (d : n → ℝ) :
    (fromBlocks A 0 0 (diagonal d)).charpoly =
      A.charpoly * ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal]

/-- **Roots of the diagonal copy block**: one copy of each `d i`. -/
theorem roots_diagonal_charpoly (d : n → ℝ) :
    (∏ i, (Polynomial.X - Polynomial.C (d i))).roots = Finset.univ.val.map d := by
  rw [Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C]
  · exact (Polynomial.monic_prod_of_monic _ _
      (fun i _ => Polynomial.monic_X_sub_C (d i))).ne_zero

/-- **The multiplicity identity at the block level.** The extended spectrum is the reduced
spectrum plus one copy of each `d i`. -/
theorem roots_fromBlocks_diagonal (A : Matrix m m ℝ) (d : n → ℝ) :
    (fromBlocks A 0 0 (diagonal d)).charpoly.roots =
      A.charpoly.roots + Finset.univ.val.map d := by
  rw [charpoly_fromBlocks_diagonal, Polynomial.roots_mul]
  · rw [roots_diagonal_charpoly]
  · exact mul_ne_zero (A.charpoly_monic.ne_zero)
      (Polynomial.monic_prod_of_monic _ _
        (fun i _ => Polynomial.monic_X_sub_C (d i))).ne_zero

/-- **The copy-multiplicity corollary** (`CopyMultiplicity` bookkeeping). Extending the
reduced multiset operator by `P μ − 1` copies of each diagonal value `a μ` adds exactly those
copies to the root multiset. -/
theorem roots_fromBlocks_copyMultiplicity (A : Matrix m m ℝ) (a : m → ℝ) (P : m → ℕ) :
    (fromBlocks A 0 0
        (diagonal (fun p : Sigma (fun i : m => Fin (P i - 1)) => a p.1))).charpoly.roots =
      A.charpoly.roots +
        Finset.univ.val.map (fun p : Sigma (fun i : m => Fin (P i - 1)) => a p.1) := by
  rw [roots_fromBlocks_diagonal]

end SteinGate
