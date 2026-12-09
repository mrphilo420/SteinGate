/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The cardinality-upper-bound variant of the telescoped tail bound

`CvMChainingTelescopedAbsTail.lean`'s `cvmChainingTelescopedAbsTail` states its conclusion in
terms of the *exact* cardinality `(T k).card` of each level's index set. But `T k` (via
`cvmChainingLevelStepAbs'`/`cvmChainingLevelStepRobustAbs'`, `CvMChainingLevelStepAbsCard.lean`)
is built from the grid `Gd`, which depends on the fixed sample `ω` (through `cornerLe_and_
cornerCdf_grid hd c ω ...`) — so as stated, the tail bound's numeric value is itself `ω`-dependent
through `(T k).card`, even though nothing else in the bound is.

`CvMFubiniLift.lean`'s `prod_measure_le_of_forall_snd_measure_le` needs a bound that is genuinely
`ω`-*independent* to lift a per-`ω` tail bound to the joint `(ω, r)` measure the symmetrization
bridge (`cvmProcessRel_finiteSup_le_radCvmProcessRel`, `CvMSymmetrizationBridge.lean`) is stated
against. `cvmChainingLevelStepAbs'` already supplies exactly the fix: its own conclusion exposes
an `ω`-independent cardinality *upper* bound, `Gd.card ≤ (⌈4d/ε⌉₊+⌈d/ε⌉₊+4)^d` (hence `Tnext.card
≤ (...)^d + 2`, fixed once `ε` is fixed, with no dependence on `ω` at all).

This file replaces the exact `(T k).card` by an arbitrary hypothesis-supplied upper bound `M k`
(with `(T k).card ≤ M k` as a hypothesis), using monotonicity of `Real.log` and `Real.sqrt` to
carry the exact-cardinality tail bound through to the `M`-based one — no new probabilistic
content, purely a monotonicity replacement, but the piece that makes the telescoped tail bound
ready for `prod_measure_le_of_forall_snd_measure_le` to consume.

**Honest scope.** This file does not itself supply a concrete `M`, nor build the cardinality-
tracked multi-level induction (`CvMChainingLevelStepAbsCard.lean`'s own "honest scope" note:
propagating `cvmChainingLevelStepRobustAbs'` through a `K`-level induction is a separate,
not-yet-attempted step) that would instantiate `T`, `target`, and `M` concretely from the grid
construction. Nor does it touch the crossing union bound (`OPEN_OBLIGATIONS.md` Obligation #11,
steps 2-3), which remains the harder, still-untouched piece of the final assembly.
-/
import SteinGate.CvM.CvMChainingTelescopedAbsTail

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Real

/-- **The cardinality-upper-bound variant of `cvmChainingTelescopedAbsTail`.** Same conclusion
shape, but the per-level bound is stated against a *fixed*, `ω`-independent cardinality upper
bound `M k` (with `(T k).card ≤ M k` as a hypothesis) rather than the exact, `ω`-dependent
`(T k).card`. -/
theorem cvmChainingTelescopedAbsTailUniform {d n : ℕ} (T : ℕ → Finset (CvMIndex d))
    (target : ℕ → CvMIndex d → CvMIndex d) (T0 : Finset (CvMIndex d)) (hT0 : T 0 = T0)
    (hT02 : 2 ≤ T0.card) (K : ℕ) (ω : Fin n → (Fin d → ℝ)) (t : ℝ) (ht : 0 < t)
    (M : ℕ → ℕ) (hMcard : ∀ k, k < K → (T k).card ≤ M k)
    (hmem : ∀ k, k < K → ∀ j ∈ T k, target k j ∈ T (k + 1))
    (hTne : ∀ k, k < K → (T k).Nonempty)
    (hbound : ∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
          (fun j => |radCvmProcessRel j (target k j) ω r|) ∂(radSampleMeasure n)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (2 * (T k).card)) ) :
    (radSampleMeasure n)
        {r | t < T0.sup' (Finset.card_pos.mp (by omega))
          (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)}
      ≤ ENNReal.ofReal
        ((∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * M k))) / t) := by
  have hbase := cvmChainingTelescopedAbsTail T target T0 hT0 hT02 K ω t ht hmem hTne hbound
  refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
  apply div_le_div_of_nonneg_right ?_ ht.le
  apply Finset.sum_le_sum
  intro k hk
  have hklt : k < K := Finset.mem_range.mp hk
  have hcardpos : 0 < (T k).card := Finset.card_pos.mpr (hTne k hklt)
  have hlog_le : Real.log (2 * ((T k).card : ℝ)) ≤ Real.log (2 * (M k : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have := hMcard k hklt
    exact_mod_cast (by omega : 2 * (T k).card ≤ 2 * M k)
  have hsqrt_le : Real.sqrt (2 * Real.log (2 * ((T k).card : ℝ)))
      ≤ Real.sqrt (2 * Real.log (2 * (M k : ℝ))) := by
    apply Real.sqrt_le_sqrt
    linarith
  exact mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)

end SteinGate
