/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `cvmProcessRel` as a difference of two single-corner normalized sums

Step 6 piece (ii) of the outer-probability combinator theorem's proof strategy
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`, §3.5):
a pure algebraic identity (no measure theory) unfolding `cvmProcessRel`/`cvmIncrement`/`cvmInd`
into exactly the shape `tendsto_multivariateGaussian_edf_allCorners`'s own per-coordinate
formula uses — the piece that lets the extended-index theorem instantiation
(`CvMExtendedIndexFDConvergence.lean`) and the difference map (`CvMEuclidDiffMap.lean`)
eventually connect to `cvmProcessRel` itself.
-/
import Mathlib
import SteinGate.CvM.CvMBernsteinIncrement

namespace SteinGate

/-- **`cvmProcessRel` as a difference of two single-corner normalized sums**, matching
`tendsto_multivariateGaussian_edf_allCorners`'s own per-coordinate formula shape. -/
theorem cvmProcessRel_eq_sub {d n : ℕ} (l0 j : CvMIndex d) (ω : Fin n → (Fin d → ℝ)) :
    cvmProcessRel l0 n j ω
      = (Real.sqrt n)⁻¹ * (∑ i : Fin n,
          ((if cornerLe j.1 (ω i) j.pt then (1:ℝ) else 0) - cornerCdf j.1 j.pt))
        - (Real.sqrt n)⁻¹ * (∑ i : Fin n,
            ((if cornerLe l0.1 (ω i) l0.pt then (1:ℝ) else 0) - cornerCdf l0.1 l0.pt)) := by
  unfold cvmProcessRel cvmIncrement cvmInd
  rw [Real.sqrt_inv, ← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end SteinGate
