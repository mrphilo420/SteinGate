/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The exact rational covariance matrix and its `Fin N` encoding (numerical layer 6, part 2)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer. `CvMGalerkinActiveGrid.lean` closed the weight side of the bridge
(`w_{d,m} = 1/(2^d m^d)` exactly, on the active grid); this file closes the *covariance*
side — a `ℚ`-valued kernel that a `native_decide`-style checker can evaluate directly, with
a Lean-checked proof that its real cast is exactly `CvMCov` at the corresponding grid
points, plus an explicit, choice-free `Fin N` row/column encoding so a generator's output
and Lean's own indexing agree on the same order.

## Route

`CvMCov j l := crossPairProb j.1 l.1 j.pt l.pt − cornerCdf j.1 j.pt · cornerCdf l.1 l.pt`
is already a finite composition of `if`/`min`/`max`/`+`/`−`/`·` on the coordinates — at a
dyadic active-grid point (`activeGridPoint m c r`, coordinates `r_k/m`), every one of those
coordinates is rational, so the whole kernel evaluates in `ℚ`. This file re-implements each
layer of `CvMCov`'s definition verbatim over `ℚ` (`cvmCornerCdf1Rat`, `crossFactorPairRat`,
`cvmCornerCdfRat`, `cvmCrossPairProbRat`, `cvmCovRat`) and proves, layer by layer, that the
real cast of each `ℚ`-valued function agrees with its `ℝ`-valued counterpart applied to the
active-grid point — `Rat.cast` is a ring hom (so it commutes with `+`, `−`, `·`, `∏`) and
also preserves `if`/`min`/`max` (order-embedding), so each layer's cast lemma is a short
`push_cast`/`Finset.prod_congr` argument, composing into the headline
`cvmCovRat_cast_eq_CvMCov`.

For the row/column order, `Fintype.equivFin` (or any construction routed through
`Classical.choice`) is unusable: its enumeration order is an implementation detail, not
something an external generator emitting a matrix literal could reproduce. Mathlib's
`finFunctionFinEquiv : (Fin n → Fin m) ≃ Fin (m^n)` and `finProdFinEquiv : Fin m × Fin n ≃
Fin (m*n)` are fully explicit mixed-radix constructions with no choice involved, so
`cvmGalerkinActiveEquivFin` composes them directly: `Corner d × (Fin d → Fin m) ≃ (Fin d →
Fin 2) × (Fin d → Fin m) ≃ Fin (2^d) × Fin (m^d) ≃ Fin (2^d · m^d)`.

## What this closes

* `cvmCornerCdf1Rat`, `crossFactorPairRat`, `cvmCornerCdfRat`, `cvmCrossPairProbRat` — the
  rational re-implementation of each layer of `CvMCov`'s definition, each with a cast lemma
  to its real counterpart.
* **`cvmCovRat`**, **`cvmCovRat_cast_eq_CvMCov`** — the exact rational covariance kernel and
  its correctness proof.
* **`cvmGalerkinRatMatrix`**, **`cvmGalerkinRatMatrix_cast_eq`** — the matrix packaging and
  its correctness proof, indexed by `CvMGalerkinActiveIndex d m`.
* **`cvmGalerkinActiveEquivFin`** — the explicit, choice-free `Fin (2^d·m^d)` encoding.
* `cvmGalerkinRatMatrixFin` — the checker-layer matrix, indexed by that encoding, ready for
  a `Matrix (Fin N) (Fin N) ℚ`-based rational `LDLᵀ` verifier.

## What remains open

`Numerics/RationalLDLT.lean` (the Boolean verifier and soundness theorem for a rational
`LDLᵀ` inertia certificate over `cvmGalerkinRatMatrixFin`) is the next file, not started
here — per standing instruction, deliberately not started until this bridge (now complete)
landed.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinActiveGrid

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter SteinGate

variable {d : ℕ}

/-- Rational per-coordinate corner CDF factor. -/
def cvmCornerCdf1Rat (c : Bool) (x : ℚ) : ℚ := if c then 1 - x else x

theorem cvmCornerCdf1Rat_cast (c : Bool) (x : ℚ) :
    ((cvmCornerCdf1Rat c x : ℚ) : ℝ) = cornerCdf1 c (x : ℝ) := by
  unfold cvmCornerCdf1Rat cornerCdf1
  split <;> push_cast <;> ring

/-- Rational per-coordinate cross factor. -/
def crossFactorPairRat (cA cB : Bool) (pA pB : ℚ) : ℚ :=
  if cA = cB then (if cA then 1 - max pA pB else min pA pB)
  else (if cA then max 0 (pB - pA) else max 0 (pA - pB))

theorem crossFactorPairRat_cast (cA cB : Bool) (pA pB : ℚ) :
    ((crossFactorPairRat cA cB pA pB : ℚ) : ℝ) = crossFactorPair cA cB (pA : ℝ) (pB : ℝ) := by
  unfold crossFactorPairRat crossFactorPair
  split <;> split <;> push_cast [Rat.cast_max, Rat.cast_min] <;> ring

/-- Rational corner CDF, evaluated at active-grid coordinates. -/
def cvmCornerCdfRat {m : ℕ} (c : Corner d) (r : Fin d → Fin m) : ℚ :=
  ∏ k : Fin d, cvmCornerCdf1Rat (c k) ((r k : ℚ) / m)

theorem cvmCornerCdfRat_cast {m : ℕ} (hm : 0 < m) (c : Corner d) (r : Fin d → Fin m) :
    ((cvmCornerCdfRat c r : ℚ) : ℝ) = cornerCdf c (activeGridPoint m c r).pt := by
  unfold cvmCornerCdfRat cornerCdf
  push_cast
  apply Finset.prod_congr rfl
  intro k _
  rw [cvmCornerCdf1Rat_cast]
  unfold cornerCdf1
  rw [activeGridPoint_pt]
  push_cast
  ring_nf

/-- Rational cross-corner joint probability, evaluated at active-grid coordinates. -/
def cvmCrossPairProbRat {m : ℕ} (c1 c2 : Corner d) (r1 r2 : Fin d → Fin m) : ℚ :=
  ∏ k : Fin d, crossFactorPairRat (c1 k) (c2 k) ((r1 k : ℚ) / m) ((r2 k : ℚ) / m)

theorem cvmCrossPairProbRat_cast {m : ℕ} (hm : 0 < m) (c1 c2 : Corner d) (r1 r2 : Fin d → Fin m) :
    ((cvmCrossPairProbRat c1 c2 r1 r2 : ℚ) : ℝ)
      = crossPairProb c1 c2 (activeGridPoint m c1 r1).pt (activeGridPoint m c2 r2).pt := by
  unfold cvmCrossPairProbRat crossPairProb
  push_cast
  apply Finset.prod_congr rfl
  intro k _
  rw [crossFactorPairRat_cast]
  rw [activeGridPoint_pt, activeGridPoint_pt]
  push_cast
  ring_nf

/-- **The exact rational covariance kernel at active-grid points.** -/
def cvmCovRat {m : ℕ} (a b : CvMGalerkinActiveIndex d m) : ℚ :=
  cvmCrossPairProbRat a.1 b.1 a.2 b.2 - cvmCornerCdfRat a.1 a.2 * cvmCornerCdfRat b.1 b.2

/-- **`cvmCovRat` matches `CvMCov` exactly at the corresponding active-grid points.** -/
theorem cvmCovRat_cast_eq_CvMCov {m : ℕ} (hm : 0 < m) (a b : CvMGalerkinActiveIndex d m) :
    ((cvmCovRat a b : ℚ) : ℝ) = CvMCov (activeGridPoint m a.1 a.2) (activeGridPoint m b.1 b.2) := by
  unfold cvmCovRat CvMCov
  push_cast
  rw [cvmCrossPairProbRat_cast hm, cvmCornerCdfRat_cast hm, cvmCornerCdfRat_cast hm]
  simp [activeGridPoint_corner]

/-- **The exact rational covariance matrix on the active grid.** -/
noncomputable def cvmGalerkinRatMatrix (d m : ℕ) :
    Matrix (CvMGalerkinActiveIndex d m) (CvMGalerkinActiveIndex d m) ℚ :=
  Matrix.of (cvmCovRat (d := d) (m := m))

/-- **The rational matrix's real cast matches the active-grid covariance kernel exactly.** -/
theorem cvmGalerkinRatMatrix_cast_eq {m : ℕ} (hm : 0 < m) :
    (fun a b => ((cvmGalerkinRatMatrix d m a b : ℚ) : ℝ))
      = (fun a b : CvMGalerkinActiveIndex d m =>
          CvMCov (activeGridPoint m a.1 a.2) (activeGridPoint m b.1 b.2)) := by
  funext a b
  exact cvmCovRat_cast_eq_CvMCov hm a b

/-- **Explicit, choice-free mixed-radix encoding** of the active grid index into `Fin N`,
`N = 2^d·m^d`, via mathlib's canonical `finFunctionFinEquiv`/`finProdFinEquiv` (never
`Fintype.equivFin`, whose enumeration order is unspecified and hence not reproducible by
an external generator). -/
def cvmGalerkinActiveEquivFin (d m : ℕ) :
    CvMGalerkinActiveIndex d m ≃ Fin (2 ^ d * m ^ d) :=
  ((Equiv.arrowCongr (Equiv.refl (Fin d)) finTwoEquiv.symm).trans finFunctionFinEquiv).prodCongr
    finFunctionFinEquiv |>.trans finProdFinEquiv

/-- **The checker-layer rational matrix**, indexed by the stable `Fin N` encoding. -/
noncomputable def cvmGalerkinRatMatrixFin (d m : ℕ) :
    Matrix (Fin (2 ^ d * m ^ d)) (Fin (2 ^ d * m ^ d)) ℚ :=
  Matrix.of (fun i j => cvmCovRat (d := d) (m := m)
    ((cvmGalerkinActiveEquivFin d m).symm i) ((cvmGalerkinActiveEquivFin d m).symm j))

end SteinGate
