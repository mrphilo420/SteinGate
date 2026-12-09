/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The `l0`-relativized limit process

A third clarification found while working out step 6 of the outer-probability combinator
theorem's proof strategy
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`, §3.5):
`cvmLimitProcess d`'s covariance (`CvMCov`/`covMatrix`, `GeneralDCvMProcessProjectiveFamily.lean`)
is the limit covariance of the **un-relativized** single-corner process
`Z_j := √n·(edf_j − cornerCdf_j)`. But `cvmProcessRel`/`cvmPath`/`cvmPathNet` — the objects
Step H's tail bound and this design's steps 3–5 actually control — are **`l0`-relativized**:
`cvmProcessRel l0 n j ω = Z_j(ω) − Z_{l0}(ω)` (via `cvmIncrement`'s definition, a difference of
two single-corner increments). So the correct convergence target for the combinator theorem is
*not* `cvmLimitProcess d` itself, but its pushforward under `G ↦ (fun j => G j − G l0)` — this
file supplies that pushforward, `cvmLimitProcessRel d l0`.
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily

namespace SteinGate

open MeasureTheory

/-- **The `l0`-relativized limit process**: `cvmLimitProcess d` pushed forward under
`G ↦ (fun j => G j - G l0)` — the correct convergence target for `cvmProcessRel`/`cvmPathNet`,
which are themselves `l0`-relativized (differences from a fixed base point), unlike
`cvmLimitProcess d` itself, whose covariance (`CvMCov`/`covMatrix`) is for the *un-relativized*
single-corner process. -/
noncomputable def cvmLimitProcessRel (d : ℕ) (l0 : CvMIndex d) : Measure (CvMIndex d → ℝ) :=
  (cvmLimitProcess d).map (fun G => fun j => G j - G l0)

theorem measurable_cvmLimitProcessRel_map {d : ℕ} (l0 : CvMIndex d) :
    Measurable (fun G : CvMIndex d → ℝ => fun j => G j - G l0) :=
  measurable_pi_iff.mpr (fun j => (measurable_pi_apply j).sub (measurable_pi_apply l0))

instance isProbabilityMeasure_cvmLimitProcessRel (d : ℕ) [Nonempty (CvMIndex d)]
    (l0 : CvMIndex d) : IsProbabilityMeasure (cvmLimitProcessRel d l0) := by
  unfold cvmLimitProcessRel
  exact Measure.isProbabilityMeasure_map (measurable_cvmLimitProcessRel_map l0).aemeasurable

end SteinGate
