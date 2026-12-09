import Mathlib

-- Backport: Function.abs was removed in v4.34.0-rc2
def Function.abs {α : Type*} {β : Type*} [Lattice β] [AddGroup β] (f : α → β) : α → β := fun x => |f x|

open MeasureTheory in
theorem Measure.isProbabilityMeasure_map
    {α β : Type _} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β}
    (hf : AEMeasurable f μ) [hμ : IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr hμ
