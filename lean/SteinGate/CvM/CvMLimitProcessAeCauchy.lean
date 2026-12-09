/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The Kolmogorov–Chentsov-via-chaining construction: a.s. Cauchy convergence

"Step 5" of the Gaussian-chaining route for Step 7 of the outer-probability combinator
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7.1) — the piece flagged there as "the single largest remaining piece of genuine
mathematical content in this whole design."

`cvmLimitProcess_ae_cauchy` is the core existence result: `cvmLimitProcess d`-almost every
sample `G` has the property that, for *every* `j : CvMIndex d` (the full continuum, not
just the dyadic skeleton or `RatCvMIndex d`), the sequence of dyadic-net roundings `K ↦ G
(fixedRound (4^K) j)` is Cauchy — hence converges, since `ℝ` is complete. This is the
classical Kolmogorov–Chentsov theorem's *construction* (not the abstract theorem, which
the design doc §6.1 confirmed is not in mathlib), built from the pieces
`CvMLimitLinkTail.lean`/`CvMLimitLevelTail.lean`/`CvMLimitChainSummable.lean` already
supply:

1. Borel–Cantelli (`ae_eventually_notMem`, using `cvmLimitBadLevel_tail_summable`): a.s.,
   for `K` large enough, *every* level-`(K+1)` net point's value is within
   `cvmLimitChainThreshold d K` of its level-`K` rounding's value.
2. For a *fixed* `j` (continuum or not), `fixedRound (4^(K+1)) j` is itself such a net
   point (`fixedRound_mem_fixedNet`), and its own level-`K` rounding is `fixedRound (4^K)
   j` (`fixedRound_pow_nested`) — so step 1's bound directly controls the consecutive-level
   gap `|G (fixedRound (4^(K+1)) j) - G (fixedRound (4^K) j)|`, for *every* `j`
   simultaneously (the same a.s. event works for all `j`, since it doesn't depend on `j`).
3. Since `∑ cvmLimitChainThreshold d K < ∞` (`cvmLimitChainThreshold_summable`), a sequence
   with consecutive gaps eventually bounded by a summable series is Cauchy
   (`cauchySeq_of_dist_le_of_summable`, applied to the tail via `cauchySeq_shift`).

What remains beyond this file (not yet attempted): defining the a.s. limit function `Ĝ`
explicitly, establishing its modulus of continuity (inherited from the geometric decay of
the `tK` schedule — standard in the classical proof, not yet formalized here), and wiring
this into Step 8's combinator statement.
-/
import Mathlib
import SteinGate.CvM.CvMLimitChainSummable
import SteinGate.CvM.CvMTightnessAssembly

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter

/-- **The core Kolmogorov–Chentsov-via-chaining construction**: `cvmLimitProcess d`-a.e. `G`,
for *every* `j : CvMIndex d` (continuum included), the sequence of dyadic-net roundings
`K ↦ G (fixedRound (4^K) j)` is Cauchy — hence converges (`ℝ` is complete). -/
theorem cvmLimitProcess_ae_cauchy {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d),
      ∀ j : CvMIndex d, CauchySeq (fun K : ℕ => G (fixedRound (4 ^ K) j)) := by
  have hBC := ae_eventually_notMem (cvmLimitBadLevel_tail_summable hd)
  filter_upwards [hBC] with G hG j
  obtain ⟨N, hN⟩ := eventually_atTop.mp hG
  rw [← cauchySeq_shift N]
  apply cauchySeq_of_dist_le_of_summable (fun K => cvmLimitChainThreshold d (K + N))
  · intro K
    have hgood := hN (K + N) (by omega)
    have hmem : fixedRound (4 ^ (K + N + 1)) j ∈ fixedNet d (4 ^ (K + N + 1)) :=
      fixedRound_mem_fixedNet _ j
    have hnotmem : G ∉ {G : CvMIndex d → ℝ | cvmLimitChainThreshold d (K + N)
        < |G (fixedRound (4 ^ (K + N + 1)) j)
            - G (fixedRound (4 ^ (K + N)) (fixedRound (4 ^ (K + N + 1)) j))|} := by
      intro hcontra
      apply hgood
      unfold cvmLimitBadLevel
      exact Set.mem_biUnion hmem hcontra
    simp only [Set.mem_ofPred_eq, not_lt] at hnotmem
    have hnest : fixedRound (4 ^ (K + N)) (fixedRound (4 ^ (K + N + 1)) j)
        = fixedRound (4 ^ (K + N)) j :=
      fixedRound_pow_nested (Nat.le_succ (K + N)) j
    rw [hnest] at hnotmem
    show dist (G (fixedRound (4 ^ (K + N)) j)) (G (fixedRound (4 ^ (K + 1 + N)) j)) ≤ _
    rw [show K + 1 + N = K + N + 1 from by ring]
    rw [Real.dist_eq, abs_sub_comm]
    exact hnotmem
  · exact (summable_nat_add_iff N).mpr (cvmLimitChainThreshold_summable hd)

end SteinGate
