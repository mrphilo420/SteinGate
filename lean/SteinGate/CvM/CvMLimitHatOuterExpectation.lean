/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Step 7, properly stated: the outer-expectation gap for `cvmLimitHat`

The payoff of the Gaussian-chaining route
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7.2): `cvmLimitHat_outerExpectation_h_diff_le` is the exact Gaussian analogue of
`CvMOuterExpectationHDiff.lean`'s `outerExpectation_h_diff_le` (Step 5), but for the limit
process instead of the finite-`n` empirical process — proven, not axiomatized, closing what
the reverted `limitSide_continuous` axiom (`CvMOuterWeakConvergence.lean`, removed
2026-07-22, see the design doc §6) stood in for.

Uses `outerExpectation` (van der Vaart & Wellner's `E*`, `CvMOuterExpectation.lean`) rather
than an ordinary Bochner integral, sidestepping the (real, unresolved) question of whether
`h ∘ cvmLimitHat` is measurable — exactly the reason this project's outer-probability
apparatus exists in the first place.

The good/bad-event split uses `cvmLimitGoodEvent d k0` — a *deterministic*, measurable event
(`∀ K ≥ k0, G ∉ cvmLimitBadLevel K (...)`) — rather than the `G`-dependent random threshold
index `cvmLimitProcess_ae_cauchy`/`cvmLimitHat_dist_le` use, which avoids a
measurable-selection difficulty. `cvmLimitGoodEvent_dist_le` re-derives the tail-sum
distance bound for this deterministic event (mirroring `cvmLimitHat_dist_le`'s proof
exactly, but with `k0` given directly rather than obtained via `Filter.Eventually`), and
`cvmLimitGoodEvent_compl_tendsto_zero` shows its complement's measure vanishes as `k0 → ∞`,
via countable subadditivity plus `ENNReal.tendsto_sum_nat_add` on the already-summable
per-level tail probabilities.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatDistBound
import SteinGate.CvM.CvMOuterExpectation

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

theorem measurableSet_cvmLimitBadLevel {d : ℕ} (K : ℕ) (t : ℝ) :
    MeasurableSet (cvmLimitBadLevel (d := d) K t) := by
  unfold cvmLimitBadLevel
  apply Finset.measurableSet_biUnion
  intro a _
  exact measurableSet_lt measurable_const
    ((measurable_pi_apply a).sub (measurable_pi_apply (fixedRound (4 ^ K) a))).abs

/-- **The deterministic good event at level `k0`**: no bad level event fires from `k0`
onward. Measurable, unlike a random threshold index. -/
def cvmLimitGoodEvent (d k0 : ℕ) : Set (CvMIndex d → ℝ) :=
  {G | ∀ K ≥ k0, G ∉ cvmLimitBadLevel K (cvmLimitChainThreshold d K)}

theorem measurableSet_cvmLimitGoodEvent {d k0 : ℕ} :
    MeasurableSet (cvmLimitGoodEvent d k0) := by
  have heq : cvmLimitGoodEvent d k0
      = ⋂ K : ℕ, ⋂ _ : K ≥ k0, (cvmLimitBadLevel K (cvmLimitChainThreshold d K))ᶜ := by
    ext G
    simp only [cvmLimitGoodEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  rw [heq]
  apply MeasurableSet.iInter
  intro K
  apply MeasurableSet.iInter
  intro _
  exact (measurableSet_cvmLimitBadLevel K _).compl

/-- **Deterministic version of the tail-sum distance bound**, for `G` in the (measurable,
non-random) good event at level `k0` — avoids the measurability difficulty of a
`G`-dependent random threshold index. -/
theorem cvmLimitGoodEvent_dist_le {d : ℕ} (hd : 1 ≤ d) {k0 : ℕ}
    {G : CvMIndex d → ℝ} (hG : G ∈ cvmLimitGoodEvent d k0)
    (j : CvMIndex d) (k : ℕ) (hk : k0 ≤ k) :
    dist (G (fixedRound (4 ^ k) j)) (cvmLimitHat G j)
      ≤ ∑' m : ℕ, cvmLimitChainThreshold d (m + k) := by
  have hcauchy : CauchySeq (fun K : ℕ => G (fixedRound (4 ^ K) j)) := by
    rw [← cauchySeq_shift k0]
    apply cauchySeq_of_dist_le_of_summable (fun K => cvmLimitChainThreshold d (K + k0))
    · intro K
      have hgood := hG (K + k0) (by omega)
      have hmem : fixedRound (4 ^ (K + k0 + 1)) j ∈ fixedNet d (4 ^ (K + k0 + 1)) :=
        fixedRound_mem_fixedNet _ j
      have hnotmem : G ∉ {G : CvMIndex d → ℝ | cvmLimitChainThreshold d (K + k0)
          < |G (fixedRound (4 ^ (K + k0 + 1)) j)
              - G (fixedRound (4 ^ (K + k0)) (fixedRound (4 ^ (K + k0 + 1)) j))|} := by
        intro hcontra
        apply hgood
        unfold cvmLimitBadLevel
        exact Set.mem_biUnion hmem hcontra
      simp only [Set.mem_ofPred_eq, not_lt] at hnotmem
      have hnest : fixedRound (4 ^ (K + k0)) (fixedRound (4 ^ (K + k0 + 1)) j)
          = fixedRound (4 ^ (K + k0)) j :=
        fixedRound_pow_nested (Nat.le_succ (K + k0)) j
      rw [hnest] at hnotmem
      show dist (G (fixedRound (4 ^ (K + k0)) j)) (G (fixedRound (4 ^ (K + 1 + k0)) j)) ≤ _
      rw [show K + 1 + k0 = K + k0 + 1 from by ring, Real.dist_eq, abs_sub_comm]
      exact hnotmem
    · exact (summable_nat_add_iff k0).mpr (cvmLimitChainThreshold_summable hd)
  have hTG : Tendsto (fun K : ℕ => G (fixedRound (4 ^ K) j)) atTop (𝓝 (cvmLimitHat G j)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  have hshift : Tendsto (fun m : ℕ => G (fixedRound (4 ^ (m + k)) j)) atTop
      (𝓝 (cvmLimitHat G j)) := hTG.comp (tendsto_add_atTop_nat k)
  have hstep' : ∀ n : ℕ,
      dist (G (fixedRound (4 ^ (n + k)) j)) (G (fixedRound (4 ^ (n.succ + k)) j))
        ≤ cvmLimitChainThreshold d (n + k) := by
    intro n
    have hgood := hG (n + k) (by omega)
    have hmem : fixedRound (4 ^ (n + k + 1)) j ∈ fixedNet d (4 ^ (n + k + 1)) :=
      fixedRound_mem_fixedNet _ j
    have hnotmem : G ∉ {G : CvMIndex d → ℝ | cvmLimitChainThreshold d (n + k)
        < |G (fixedRound (4 ^ (n + k + 1)) j)
            - G (fixedRound (4 ^ (n + k)) (fixedRound (4 ^ (n + k + 1)) j))|} := by
      intro hcontra
      apply hgood
      unfold cvmLimitBadLevel
      exact Set.mem_biUnion hmem hcontra
    simp only [Set.mem_ofPred_eq, not_lt] at hnotmem
    have hnest : fixedRound (4 ^ (n + k)) (fixedRound (4 ^ (n + k + 1)) j)
        = fixedRound (4 ^ (n + k)) j :=
      fixedRound_pow_nested (Nat.le_succ (n + k)) j
    rw [hnest] at hnotmem
    rw [show n.succ + k = n + k + 1 from by omega, Real.dist_eq, abs_sub_comm]
    exact hnotmem
  have hbound := dist_le_tsum_of_dist_le_of_tendsto
    (fun m => cvmLimitChainThreshold d (m + k))
    hstep' ((summable_nat_add_iff k).mpr (cvmLimitChainThreshold_summable hd))
    hshift 0
  simpa using hbound

/-- **The good event's complement measure vanishes** as `k0 → ∞`, via countable
subadditivity plus the (already-proven) summability of the per-level tail probabilities. -/
theorem cvmLimitGoodEvent_compl_tendsto_zero {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    Tendsto (fun k0 => (cvmLimitProcess d) (cvmLimitGoodEvent d k0)ᶜ) atTop (𝓝 0) := by
  have hcompl_eq : ∀ k0 : ℕ, (cvmLimitGoodEvent d k0)ᶜ
      = ⋃ m : ℕ, cvmLimitBadLevel (m + k0) (cvmLimitChainThreshold d (m + k0)) := by
    intro k0
    ext G
    simp only [cvmLimitGoodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_not, Set.mem_iUnion]
    constructor
    · rintro ⟨K, hK, hGK⟩
      exact ⟨K - k0, by rwa [show K - k0 + k0 = K from by omega]⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + k0, by omega, hm⟩
  have hle : ∀ k0 : ℕ, (cvmLimitProcess d) (cvmLimitGoodEvent d k0)ᶜ
      ≤ ∑' m : ℕ, (cvmLimitProcess d)
          (cvmLimitBadLevel (m + k0) (cvmLimitChainThreshold d (m + k0))) := by
    intro k0
    rw [hcompl_eq]
    exact measure_iUnion_le _
  have htail := ENNReal.tendsto_sum_nat_add
    (fun K => (cvmLimitProcess d) (cvmLimitBadLevel K (cvmLimitChainThreshold d K)))
    (cvmLimitBadLevel_tail_summable hd)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun _ => bot_le) hle

/-- **The Gaussian analogue of `outerExpectation_h_diff_le`, at the limit process level.**
For a bounded, sup-norm-uniformly-continuous `h`, the outer expectation of `|h(Ĝ) -
h(G ∘ fixedRound (4^k0))|` under `cvmLimitProcess d` is controlled by `h`'s modulus of
continuity plus the measure of the bad (Cauchy-schedule-fails) event at level `k0`. -/
theorem cvmLimitHat_outerExpectation_h_diff_le {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (_hC : 0 ≤ C) (hh_bdd : ∀ f, |h f| ≤ C)
    {ρ ε_h : ℝ} (_hε_h : 0 ≤ ε_h)
    (hh_uc : ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h)
    {k0 : ℕ} (hktail : (∑' m : ℕ, cvmLimitChainThreshold d (m + k0)) ≤ ρ) :
    outerExpectation (cvmLimitProcess d)
        (fun G => ENNReal.ofReal |h (cvmLimitHat G) - h (fun j => G (fixedRound (4 ^ k0) j))|)
      ≤ ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) * (cvmLimitProcess d) (cvmLimitGoodEvent d k0)ᶜ := by
  set bad : Set (CvMIndex d → ℝ) := (cvmLimitGoodEvent d k0)ᶜ with hbaddef
  have hpointwise : ∀ G, ENNReal.ofReal |h (cvmLimitHat G) - h (fun j => G (fixedRound (4 ^ k0) j))|
      ≤ ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) * bad.indicator (fun _ => (1:ℝ≥0∞)) G := by
    intro G
    by_cases hG : G ∈ bad
    · rw [Set.indicator_of_mem hG]
      have hb1 : |h (cvmLimitHat G)| ≤ C := hh_bdd _
      have hb2 : |h (fun j => G (fixedRound (4 ^ k0) j))| ≤ C := hh_bdd _
      have hdiff : |h (cvmLimitHat G) - h (fun j => G (fixedRound (4 ^ k0) j))| ≤ 2 * C := by
        have htri := abs_sub_le (h (cvmLimitHat G)) 0 (h (fun j => G (fixedRound (4 ^ k0) j)))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        calc |h (cvmLimitHat G) - h (fun j => G (fixedRound (4 ^ k0) j))|
            ≤ |h (cvmLimitHat G)| + |h (fun j => G (fixedRound (4 ^ k0) j))| := htri
          _ ≤ C + C := add_le_add hb1 hb2
          _ = 2 * C := by ring
      calc ENNReal.ofReal |h (cvmLimitHat G) - h (fun j => G (fixedRound (4 ^ k0) j))|
          ≤ ENNReal.ofReal (2 * C) := ENNReal.ofReal_le_ofReal hdiff
        _ ≤ ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) * 1 := by
            rw [mul_one]; exact le_add_self
    · rw [show bad.indicator (fun _ => (1:ℝ≥0∞)) G = 0 by simp [hG], mul_zero, add_zero]
      have hGgood : G ∈ cvmLimitGoodEvent d k0 := by
        rw [hbaddef, Set.mem_compl_iff, not_not] at hG
        exact hG
      have hclose : ∀ j, |cvmLimitHat G j - G (fixedRound (4 ^ k0) j)| ≤ ρ := by
        intro j
        have hbd := cvmLimitGoodEvent_dist_le hd hGgood j k0 le_rfl
        rw [Real.dist_eq, abs_sub_comm] at hbd
        exact hbd.trans hktail
      exact ENNReal.ofReal_le_ofReal (hh_uc _ _ hclose)
  calc outerExpectation (cvmLimitProcess d)
        (fun G => ENNReal.ofReal |h (cvmLimitHat G) - h (fun j => G (fixedRound (4 ^ k0) j))|)
      ≤ outerExpectation (cvmLimitProcess d)
          (fun G => ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) *
            bad.indicator (fun _ => (1:ℝ≥0∞)) G) :=
        outerExpectation_mono (cvmLimitProcess d) hpointwise
    _ ≤ ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) * (cvmLimitProcess d) bad :=
        outerExpectation_const_add_const_mul_indicator_le (cvmLimitProcess d) bad
          (ENNReal.ofReal ε_h) (ENNReal.ofReal (2 * C))

end SteinGate
