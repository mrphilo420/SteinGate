/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The instantiated telescoped tail bound: an `ω`-independent constant, for every `ω`

The capstone of Obligation #11 step 1 (`OPEN_OBLIGATIONS.md`): composes the concrete
cardinality-tracked multi-level construction (`cvmChainingMultiLevelAbsCard`,
`CvMChainingMultiLevelAbsCard.lean`) with the cardinality-upper-bound tail variant
(`cvmChainingTelescopedAbsTailUniform`, `CvMChainingTelescopedAbsTailUniform.lean`).

The resulting statement is the exact shape `prod_measure_le_of_forall_snd_measure_le`
(`CvMFubiniLift.lean`) demands on its `∀ ω` premise: **for every** `ω` satisfying the
standing range/injectivity hypotheses, there is a chaining-target family whose telescoped
sup has tail probability at most a **single, `ω`-independent** constant
`B(d, M0, K, t) = (Σ_{k<K} √(εₖ+3εₖ²)·√(2·log(2·cvmChainingCardBound d M0 k))) / t`
— every `ω`-dependence is confined to the (existentially quantified) target family, none
remains in the bound's numeric value.

**Honest scope.** The target family `target` (hence the tail *event* itself, through
`cvmChainIterate target j K`) still varies with `ω` — so this does not yet produce a single
fixed joint-measure event for `prod_measure_le_of_forall_snd_measure_le` to consume; wiring
the `ω`-dependent event into a fixed measurable set on the product space is part of the
crossing union-bound work (Obligation #11 steps 2–3), which remains untouched. What this file
settles is that the *constant* is uniform over `ω` — the half of the Fubini-lift premise the
ledger flagged as needing an explicit check.
-/
import SteinGate.CvM.CvMChainingMultiLevelAbsCard
import SteinGate.CvM.CvMChainingTelescopedAbsTailUniform

open Finset SteinGate ProbabilityTheory MeasureTheory Real

namespace SteinGate

/-- **The instantiated telescoped tail bound.** For every sample `ω` in range with injective
coordinates, the multi-level chaining construction supplies a target family whose telescoped
sup over `T0` has `radSampleMeasure`-tail at most the fixed, `ω`-independent constant built
from `cvmChainingCardBound d M0`. -/
theorem cvmChainingTelescopedTailInstance {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n)
    (c : Corner d) (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (p0 p1 : CvMIndex d) (hp0c : p0.1 = c) (hp1c : p1.1 = c) (hp01 : p0 ≠ p1)
    (T0 : Finset (CvMIndex d)) (hT0c : ∀ j ∈ T0, j.1 = c) (hT02 : 2 ≤ T0.card)
    (M0 : ℕ) (hM0 : T0.card ≤ M0)
    (K : ℕ) (hK : (1 : ℝ) / n ≤ (1 / 2 : ℝ) ^ K / (4 * d))
    (t : ℝ) (ht : 0 < t) :
    ∃ target : ℕ → CvMIndex d → CvMIndex d,
      (radSampleMeasure n)
          {r | t < T0.sup' (Finset.card_pos.mp (by omega))
            (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)}
        ≤ ENNReal.ofReal
          ((∑ k ∈ Finset.range K,
              Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * cvmChainingCardBound d M0 k))) / t) := by
  obtain ⟨T, target, hTne, hT0, _hTc, _hTcard, hMcard, hmem, hbound⟩ :=
    cvmChainingMultiLevelAbsCard hd hn c ω hω hωinj p0 p1 hp0c hp1c hp01 T0 hT0c hT02
      M0 hM0 K hK
  exact ⟨target, cvmChainingTelescopedAbsTailUniform T target T0 hT0 hT02 K ω t ht
    (cvmChainingCardBound d M0) (fun k hk => hMcard k hk.le) hmem hTne hbound⟩

end SteinGate
