/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP5: boundedness of the CvM covariance kernel

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 5
(`OPEN_OBLIGATIONS.md` Obligation #13).

**Scope of this file.** WP5 asks for the covariance kernel `CvMCov` (`CvMLimitSpectral.lean`)
to be packaged as a genuine bounded/compact self-adjoint operator on `L2 μ`
(`cvmCovOperator : L2 μ →L[ℝ] L2 μ`). This file closes the *first* prerequisite the plan
lists under "Measurability and boundedness": `CvMCov` is bounded — deterministically,
`|CvMCov j l| ≤ 1` for every `j, l`, with no probability or measure-theoretic content
needed at all. This is the direct algebraic fact behind Cauchy–Schwarz giving
`‖cvmIntegralOperator μ f‖ ≤ ‖f‖` for any probability measure `μ`.

**What remains open** (not attempted here, to keep this a single well-scoped closure):
joint measurability of `CvMCov` on `CvMIndex d × CvMIndex d` (needed for the Fubini step
behind self-adjointness — per-argument measurability, which is all the boundedness result
above needs, is comparatively easy but the *joint* version was not pursued past a first
attempt); the actual `ContinuousLinearMap` packaging of `cvmIntegralOperator μ` as
`cvmCovOperator : L2 μ →L[ℝ] L2 μ` (well-definedness on `Lp` equivalence classes, linearity,
`LinearMap.mkContinuous` with the Cauchy–Schwarz bound); and compactness (the plan's own
recommendation is to audit Mathlib's compact-self-adjoint spectral API first, which is
already partially done — see `OPEN_OBLIGATIONS.md`'s Obligation #12 verdict — before
attempting a from-scratch finite-rank-approximation compactness proof).

## Roadmap
* `crossFactorPair_mem_Icc` — ✔ per-coordinate bound: `crossFactorPair ∈ [0,1]` given both
  points are in `[0,1]`
* `crossPairProb_mem_Icc` — ✔ the `d`-fold product bound, via `Finset.prod_nonneg`/`prod_le_one`
* `CvMCov_abs_le_one` — ✔ the headline bound `|CvMCov j l| ≤ 1`, combining
  `crossPairProb_mem_Icc` with `CvMCoreMeasure.lean`'s `cornerCdf_mem_Icc`
-/
import Mathlib
import SteinGate.CvM.CvMLimitSpectral
import SteinGate.CvM.CvMCoreMeasure

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter

/-- Per-coordinate bound: `crossFactorPair` lands in `[0,1]` when both points do. Each of
the four `crossFactorPair` branches (`1 - max`, `min`, and the two `max 0 (· - ·)` forms) is
individually bounded in `[0,1]` given `pA, pB ∈ [0,1]`. -/
theorem crossFactorPair_mem_Icc {cA cB : Bool} {pA pB : ℝ}
    (hpA : pA ∈ Set.Icc (0:ℝ) 1) (hpB : pB ∈ Set.Icc (0:ℝ) 1) :
    crossFactorPair cA cB pA pB ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hpA0, hpA1⟩ := hpA
  obtain ⟨hpB0, hpB1⟩ := hpB
  have hmax1 : max 0 (pA - pB) ≤ (1:ℝ) := max_le zero_le_one (by linarith)
  have hmax2 : max 0 (pB - pA) ≤ (1:ℝ) := max_le zero_le_one (by linarith)
  cases cA <;> cases cB <;> simp only [crossFactorPair, ↓reduceIte, Bool.true_eq_false,
    Bool.false_eq_true, Set.mem_Icc]
  · exact ⟨le_min hpA0 hpB0, (min_le_left pA pB).trans hpA1⟩
  · exact ⟨le_max_left 0 (pA - pB), hmax1⟩
  · exact ⟨le_max_left 0 (pB - pA), hmax2⟩
  · constructor <;> linarith [le_max_left pA pB, max_le hpA1 hpB1]

/-- The `d`-fold product bound: `crossPairProb` lands in `[0,1]` when both evaluation points
do, coordinatewise. -/
theorem crossPairProb_mem_Icc {d : ℕ} {c1 c2 : Corner d} {pt1 pt2 : Fin d → ℝ}
    (h1 : ∀ k, pt1 k ∈ Set.Icc (0:ℝ) 1) (h2 : ∀ k, pt2 k ∈ Set.Icc (0:ℝ) 1) :
    crossPairProb c1 c2 pt1 pt2 ∈ Set.Icc (0:ℝ) 1 := by
  unfold crossPairProb
  constructor
  · exact Finset.prod_nonneg (fun k _ => (crossFactorPair_mem_Icc (h1 k) (h2 k)).1)
  · exact Finset.prod_le_one₀ (fun k _ => (crossFactorPair_mem_Icc (h1 k) (h2 k)).1)
      (fun k _ => (crossFactorPair_mem_Icc (h1 k) (h2 k)).2)

/-- **The headline boundedness fact WP5's operator construction needs**: the CvM covariance
kernel is bounded by `1` in absolute value, deterministically — no probability or
measure-theoretic content required. Combined with `IsProbabilityMeasure (cvmIndexMeasure d)`
(`CvMEigenTensorGeneralD.lean`), this is exactly the ingredient Cauchy–Schwarz needs to bound
`cvmIntegralOperator μ` as an operator on `L2 μ`. -/
theorem CvMCov_abs_le_one {d : ℕ} (j l : CvMIndex d) : |CvMCov j l| ≤ 1 := by
  unfold CvMCov
  have hc := crossPairProb_mem_Icc (c1 := j.1) (c2 := l.1) (pt1 := j.pt) (pt2 := l.pt)
    j.pt_mem l.pt_mem
  have hj := cornerCdf_mem_Icc j.1 (x := j.pt) (fun k _ => j.pt_mem k)
  have hl := cornerCdf_mem_Icc l.1 (x := l.pt) (fun k _ => l.pt_mem k)
  rw [abs_le]
  constructor <;> nlinarith [hc.1, hc.2, hj.1, hj.2, hl.1, hl.2]

end SteinGate
