/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The level-`K` chaining-link tail bound for the limit process

Step 3 of the Gaussian-chaining route for Step 7 of the outer-probability combinator
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7, §7.1): the Gaussian analogue of `CvMTightnessAssembly.lean`'s `BadL` event bound, for
the limit process `cvmLimitProcess d` instead of the finite-`n` empirical process.

`cvmLimitBadLevel K t` is the event that *some* level-`(K+1)` net point's value differs
from its level-`K` rounding's value by more than `t`. Its tail is bounded via a union bound
over the finite net (`measure_biUnion_finset_le`) plus `cvmLimitLink_tail` at each point —
simpler than the empirical `BadL` bound (`CvMTightnessAssembly.lean:340-370`), since no
`cvmProcessRel_cocycle` rewrite is needed (Gaussian differences are already the canonical
object `cvmLimitLink_tail` is stated on).
-/
import Mathlib
import SteinGate.CvM.CvMLimitLinkTail
import SteinGate.CvM.CvMFixedDyadicNet

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-- **The bad event at chaining level `K`**: some level-`(K+1)` net point's Gaussian value
differs from its level-`K` rounding's value by more than `t`. -/
def cvmLimitBadLevel {d : ℕ} (K : ℕ) (t : ℝ) : Set (CvMIndex d → ℝ) :=
  ⋃ a ∈ fixedNet d (4 ^ (K + 1)), {G | t < |G a - G (fixedRound (4 ^ K) a)|}

/-- **The level-`K` bad-event tail bound**: a union bound over the finite level-`(K+1)`
net, using `cvmLimitLink_tail` at each point. -/
theorem cvmLimitBadLevel_tail {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (K : ℕ) {t : ℝ} (ht : 0 < t) :
    (cvmLimitProcess d) (cvmLimitBadLevel K t)
      ≤ (fixedNet d (4 ^ (K + 1))).card
          * ENNReal.ofReal (2 * Real.exp (-t ^ 2 * 4 ^ K / (2 * d))) := by
  have hm4 : (0 : ℕ) < 4 ^ K := by positivity
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  calc (cvmLimitProcess d) (cvmLimitBadLevel K t)
      ≤ ∑ a ∈ fixedNet d (4 ^ (K + 1)),
          (cvmLimitProcess d) {G | t < |G a - G (fixedRound (4 ^ K) a)|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ fixedNet d (4 ^ (K + 1)),
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 * 4 ^ K / (2 * d))) := by
        apply Finset.sum_le_sum
        intro a _
        have hρpos' : (0:ℝ) < Real.sqrt ((d:ℝ) / 4 ^ K) := by positivity
        have hdist : cvmDistSq a (fixedRound (4 ^ K) a) ≤ (Real.sqrt ((d:ℝ) / 4 ^ K)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          have := fixedRound_cvmDistSq_le hm4 a
          push_cast at this ⊢
          exact this
        have hlink := cvmLimitLink_tail a (fixedRound (4 ^ K) a) ht hρpos' hdist
        have heq : -t ^ 2 / (2 * (Real.sqrt ((d:ℝ) / 4 ^ K)) ^ 2) = -t ^ 2 * 4 ^ K / (2 * d) := by
          rw [Real.sq_sqrt (by positivity)]
          field_simp
        rwa [heq] at hlink
    _ = (fixedNet d (4 ^ (K + 1))).card
          * ENNReal.ofReal (2 * Real.exp (-t ^ 2 * 4 ^ K / (2 * d))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end SteinGate
