/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The compact metric completion of `CvMIndex d`

Step A of the Prokhorov + Arzelà–Ascoli packaging design
(`docs/superpowers/specs/2026-07-21-obligation11-prokhorov-arzela-ascoli-design.md`, §3.A):
build a genuine compact metric space from `(CvMIndex d, cvmDist)`.

**Simplification found while building this file (updates the design doc's §3.A plan):** the
design doc's plan called for an explicit `SeparationQuotient (CvMIndex d)` step before
completing, since `cvmDist` provably fails separation (see the design doc §1's counterexample).
That explicit step turns out to be unnecessary: `UniformSpace.Completion` already performs
separation internally — `Completion.t0Space` and `Completion.instMetricSpace`
(`Mathlib.Topology.MetricSpace.Completion`, via `MetricSpace.ofT0PseudoMetricSpace`) are
*unconditional* instances requiring only `[PseudoMetricSpace α]`, not `[T0Space α]`/
`[MetricSpace α]` on the source. So `UniformSpace.Completion (CvMIndex d)` directly already
carries a genuine (non-pseudo) `MetricSpace` structure, with no separate quotient needed.
-/
import Mathlib
import SteinGate.CvM.CvMIndexMetric
import SteinGate.CvM.CvMIndexDyadicNets

namespace SteinGate

open UniformSpace

/-- **The compact metric completion of `CvMIndex d`.** `UniformSpace.Completion` of the
`cvmDist` pseudometric space, which is automatically a genuine (separated) `MetricSpace`
(see the file docstring) and, by `instCompactSpace` below, compact. -/
noncomputable abbrev CvMIndexK (d : ℕ) : Type := Completion (CvMIndex d)

/-- **The canonical map `CvMIndex d → CvMIndexK d`.** -/
noncomputable def toK {d : ℕ} (j : CvMIndex d) : CvMIndexK d := (j : Completion (CvMIndex d))

/-- `toK` is an exact isometry onto its (dense) range: `dist` on `CvMIndexK d` restricts to
`cvmDist` on `CvMIndex d`. -/
theorem toK_dist {d : ℕ} (j l : CvMIndex d) : dist (toK j) (toK l) = cvmDist j l := by
  unfold toK
  rw [Completion.dist_eq]
  rfl

theorem uniformContinuous_toK (d : ℕ) : UniformContinuous (toK (d := d)) :=
  Completion.uniformContinuous_coe (CvMIndex d)

/-- The image of `univ` under `toK` is totally bounded, since `toK` is uniformly continuous
and `univ : Set (CvMIndex d)` is totally bounded (`totallyBounded_univ_cvmIndex`). -/
theorem totallyBounded_range_toK (d : ℕ) : TotallyBounded (Set.range (toK (d := d))) := by
  have h := (totallyBounded_univ_cvmIndex d).image (uniformContinuous_toK d)
  simpa [Set.image_univ] using h

theorem denseRange_toK (d : ℕ) : DenseRange (toK (d := d)) :=
  Completion.denseRange_coe

/-- **`CvMIndexK d` is compact.** `range toK` is totally bounded and dense, so its closure
(`= univ`, by density) is totally bounded; combined with completeness (`Completion` is always
complete), `univ` is compact by `isCompact_iff_totallyBounded_isComplete`. -/
instance instCompactSpace (d : ℕ) : CompactSpace (CvMIndexK d) := by
  have hclosure : closure (Set.range (toK (d := d))) = Set.univ :=
    (denseRange_toK d).closure_range
  have htb : TotallyBounded (Set.univ : Set (CvMIndexK d)) := by
    rw [← hclosure]
    exact (totallyBounded_range_toK d).closure
  have hcomp : IsComplete (Set.univ : Set (CvMIndexK d)) := isComplete_univ
  exact ⟨isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, hcomp⟩⟩

end SteinGate
