/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The `l0`-relativizing linear map on `EuclideanSpace`

Part of step 6 of the outer-probability combinator theorem's proof strategy
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`, §3.5):
`euclidDiffMap l0 J : EuclideanSpace ℝ ↥(insert l0 J) → EuclideanSpace ℝ ↥J` is the
"subtract the `l0`-coordinate" map, transported through `EuclideanSpace.equiv` so it can be
applied to `tendsto_multivariateGaussian_edf_allCorners_infinitePi`'s
(`CvMExtendedIndexFDConvergence.lean`) `EuclideanSpace`-valued conclusion via
`ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous` (mathlib's continuous mapping theorem
for weak convergence) — this is what recovers the `l0`-relativized finite-dimensional
convergence `cvmProcessRel`/`cvmPathNet` actually need from the un-relativized
`tendsto_multivariateGaussian_edf_allCorners_infinitePi`.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily

namespace SteinGate

/-- **The `l0`-relativizing linear map**: `v ↦ (fun j => v j − v l0)`, transported through
`EuclideanSpace.equiv` so its domain/codomain are `EuclideanSpace`. -/
noncomputable def euclidDiffMap {d : ℕ} (l0 : CvMIndex d) (J : Finset (CvMIndex d)) :
    EuclideanSpace ℝ ↥(insert l0 J) → EuclideanSpace ℝ ↥J :=
  fun v => (EuclideanSpace.equiv (↥J) ℝ).symm
    (fun j : ↥J => (EuclideanSpace.equiv (↥(insert l0 J)) ℝ) v
        ⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩
      - (EuclideanSpace.equiv (↥(insert l0 J)) ℝ) v ⟨l0, Finset.mem_insert_self l0 J⟩)

theorem continuous_euclidDiffMap {d : ℕ} (l0 : CvMIndex d) (J : Finset (CvMIndex d)) :
    Continuous (euclidDiffMap l0 J) := by
  unfold euclidDiffMap
  apply (EuclideanSpace.equiv (↥J) ℝ).symm.continuous.comp
  apply continuous_pi
  intro j
  apply Continuous.sub
  · exact (continuous_apply (⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩ : ↥(insert l0 J))).comp
      (EuclideanSpace.equiv (↥(insert l0 J)) ℝ).continuous
  · exact (continuous_apply (⟨l0, Finset.mem_insert_self l0 J⟩ : ↥(insert l0 J))).comp
      (EuclideanSpace.equiv (↥(insert l0 J)) ℝ).continuous

end SteinGate
