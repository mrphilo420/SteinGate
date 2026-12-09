/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Lifting a uniform-in-`ω` Rademacher tail bound to the joint `(ω, r)` measure

`CvMSymmetrizationBridge.lean`'s end-to-end result `cvmProcessRel_finiteSup_le_radCvmProcessRel`
bounds a `cvmProcessRel` (sample-only) tail by a `radCvmProcessRel` tail stated on the **joint**
product measure `(cvmSampleMeasure d n).prod (radSampleMeasure n)` — not on the
Rademacher-conditional measure `radSampleMeasure n` alone that `CvMChainingTelescopedAbsTail.lean`
(and the rest of the chaining machinery) is stated with respect to, for a *fixed* `ω`.

This file supplies the connecting step: if a bound on the `r`-measure of an event holds for
*every* fixed `ω` with the *same* constant (i.e. the chaining bound, which does not itself depend
on `ω` beyond `radCvmProcessRel_bounded`'s uniform envelope), then the same bound holds for the
joint measure of that event — no extra factor, via `Measure.prod_apply` (`μ.prod ν s = ∫⁻ x, ν
(Prod.mk x ⁻¹' s) ∂μ`) followed by `lintegral_mono` and `lintegral_const` (using that
`cvmSampleMeasure d n` is a probability measure, so `∫⁻ B ∂μ = B`).

**Honest scope.** This lemma is generic Fubini/Tonelli bookkeeping, not new probabilistic content.
The substantive remaining work — checking that `cvmChainingTelescopedAbsTail`'s `hbound` hypothesis
is actually satisfiable *uniformly in `ω`* by the existing per-level chaining machinery, and the
union bound over the sample-dependent grid-crossing locus (`OPEN_OBLIGATIONS.md` Obligation #11,
steps 2-3) — remains open.
-/
import Mathlib
import SteinGate.CvM.CvMChainingTelescopedAbsTail
import SteinGate.CvM.CvMBernsteinIncrement
import SteinGate.CvM.CvMSymmetrization

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal

/-- **The Fubini/Tonelli lift**: a uniform-in-`ω` bound on the `r`-measure of an event lifts to
a bound on the joint `(cvmSampleMeasure d n).prod (radSampleMeasure n)`-measure of the same
event, with the *same* bound (no extra factor). This is the piece connecting a "for all `ω`"
Rademacher-conditional tail bound (as `cvmChainingTelescopedAbsTail` produces) to the joint-measure
tail bound `cvmProcessRel_finiteSup_le_radCvmProcessRel`'s RHS is stated in terms of. -/
theorem prod_measure_le_of_forall_snd_measure_le {d n : ℕ}
    (s : Set ((Fin n → (Fin d → ℝ)) × (Fin n → Bool))) (hs : MeasurableSet s)
    (B : ℝ≥0∞) (hB : ∀ ω, (radSampleMeasure n) {r | (ω, r) ∈ s} ≤ B) :
    (cvmSampleMeasure d n).prod (radSampleMeasure n) s ≤ B := by
  rw [Measure.prod_apply hs]
  calc ∫⁻ ω, (radSampleMeasure n) (Prod.mk ω ⁻¹' s) ∂(cvmSampleMeasure d n)
      ≤ ∫⁻ _ω, B ∂(cvmSampleMeasure d n) := by
        apply lintegral_mono
        intro ω
        show (radSampleMeasure n) (Prod.mk ω ⁻¹' s) ≤ B
        have : Prod.mk ω ⁻¹' s = {r | (ω, r) ∈ s} := rfl
        rw [this]
        exact hB ω
    _ = B := by
        rw [lintegral_const, measure_univ, mul_one]

end SteinGate
