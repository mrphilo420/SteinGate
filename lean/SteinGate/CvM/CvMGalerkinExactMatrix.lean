/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The square-root-free eigenvalue transfer for `B_K` (Galerkin/Nystrom, numerical layer 6A)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, step 1 of the recommended architecture ("exact finite matrix data").
Kept **separate** from the abstract Phase 3 file (`CvMGalerkinDiagonalization.lean`): that
file's `posSemidef_eq_mul_transpose` genuinely needs `√θ_i` to build the diagonalizing
matrix `L_K = U_K·diag(√θ_K)`, since it constructs an *explicit square root of `B_K`*. A
numerical certificate computing `B_K`'s eigenvalues, by contrast, never needs to *build*
that square root — only to know that `B_K` and a square-root-free rational matrix share the
same characteristic polynomial (hence the same eigenvalues, with multiplicity).

## What this closes

`cvmGalerkinWeightedCovMatrix d K = D · C · D` where `D := cvmGalerkinWeightMatrix d K =
diag(√w_a)` and `C := cvmGalerkinCovMatrix d K` (both from Phase 2). Two facts:

* **`cvmGalerkinWeightMatrix_sq_eq_diagonal_weight`** — `D·D = diag(w_a)` *exactly*, with no
  surviving square root (`diagonal_mul_diagonal` + `Real.mul_self_sqrt` cancel the
  `√w_a·√w_a` pointwise).
* **`cvmGalerkinWeightedCovMatrix_charpoly_eq_covMatrix_mul_weight`** — **the headline**:
  `B_K.charpoly = (C · diag(w_a)).charpoly`. This is `Matrix.charpoly_mul_comm` applied to
  `D·(C·D)`: `(D·(C·D)).charpoly = ((C·D)·D).charpoly = (C·(D·D)).charpoly = (C·diag(w_a))
  .charpoly`. Unlike the naive `D⁻¹B_KD = CD²` similarity argument (which needs `D`
  invertible, i.e. every cell weight strictly positive — a genuine boundary-cell case
  split), `charpoly_mul_comm` needs **no invertibility hypothesis at all**: it holds for
  *every* level `K`, including levels where some cells (`fixedRound (4^K) j` landing on a
  net point whose grid coordinate is at the cube boundary) carry zero weight. Those
  zero-weight cells simply make `C · diag(w_a)` rank-deficient in the corresponding
  columns, contributing zero eigenvalues automatically — no explicit removal step is
  needed for *this* fact (it may still be worth removing them before handing the matrix to
  a numerical solver, for performance, but that is bookkeeping for whoever assembles the
  final certificate, not a correctness obligation here).

  Consequently: a numerical checker that computes `B_K`'s eigenvalues never needs a single
  literal square root — it only ever needs the *exactly rational* matrix `C · diag(w_a)`,
  built from `CvMCov`'s already-closed-form definition (`crossPairProb − cornerCdf·cornerCdf`,
  a finite product/sum of `min`/`max`/subtraction of the grid's rational coordinates) and
  the grid weights `w_a`.

## What remains open

This file does **not** yet supply: (a) a closed-form numeric value for `cvmGalerkinWeight`
at a general dyadic grid point (the existing infrastructure, `CvMGridQuadrature.lean`,
deliberately computes with the weight as *the measure of its own rounding fiber* rather
than an explicit cube-volume formula — extracting one needs a currently-missing bridge
between `cvmIndexMeasure`'s `Set.Icc`-subtype `volume` factor and the standard ambient
box-volume lemmas, `MeasureTheory.volume_pi_pi`/`Real.volume_Icc`); (b) a proof that
boundary-grid-point weights are exactly zero (plausible, and not needed for the charpoly
fact above, but not proved here); (c) the rational `LDLᵀ` verifier and everything after it
in the recommended numerical architecture. None of (a)–(c) blocks a numerical generator
from proceeding today: it can evaluate `cvmGalerkinWeight`/`CvMCov`'s existing definitions
directly in `ℚ` arithmetic (both are already finite closed-form expressions in the grid's
rational coordinates), and this file's charpoly fact is exactly what tells it *which*
square-root-free matrix (`C · diag(w_a)`) is safe to feed a certified eigenvalue solver.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinGaussianLaw

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

variable {d : ℕ} [Nonempty (CvMIndex d)]

/-- **No surviving square root.** `D·D = diag(w_a)` exactly: the diagonal weight-square-root
matrix, squared, is the plain diagonal weight matrix — `√w_a · √w_a` cancels pointwise. -/
theorem cvmGalerkinWeightMatrix_sq_eq_diagonal_weight (K : ℕ) :
    cvmGalerkinWeightMatrix d K * cvmGalerkinWeightMatrix d K
      = Matrix.diagonal
          (fun a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) =>
            cvmGalerkinWeight (cvmIndexMeasure d) K (a : CvMIndex d)) := by
  unfold cvmGalerkinWeightMatrix cvmGalerkinWeightSqrt
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  exact Real.mul_self_sqrt (cvmGalerkinWeight_nonneg (cvmIndexMeasure d) K (a : CvMIndex d))

/-- **The square-root-free eigenvalue transfer.** `B_K`'s characteristic polynomial — hence
its eigenvalues, with multiplicity — equals that of the exactly rational matrix
`C_K · diag(w_a)`, unconditionally (no positive-weight / invertibility hypothesis needed:
`Matrix.charpoly_mul_comm` handles `D·(C·D)` vs. `(C·D)·D` for every `D`, singular or not). -/
theorem cvmGalerkinWeightedCovMatrix_charpoly_eq_covMatrix_mul_weight (K : ℕ) :
    (cvmGalerkinWeightedCovMatrix d K).charpoly
      = (cvmGalerkinCovMatrix d K *
          Matrix.diagonal
            (fun a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) =>
              cvmGalerkinWeight (cvmIndexMeasure d) K (a : CvMIndex d))).charpoly := by
  unfold cvmGalerkinWeightedCovMatrix
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    cvmGalerkinWeightMatrix_sq_eq_diagonal_weight]

end SteinGate
