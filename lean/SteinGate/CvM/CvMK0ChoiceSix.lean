/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The full six-condition `k₀`-choice for Step H's final assembly

Extends `CvMK0ChoiceFive.lean::exists_k0_for_stepH_five`'s four conditions with
`CvMChebyStructural.lean::lamC_nonneg_eventually`'s fifth — `coarse_subgaussian_piece_le`'s
`hlamC` hypothesis needs `lamC ≥ 0`, which is *not* implied by the earlier `hkcheby` condition
(that bounds the *sum* `log(2·cardBound²)+lamC`, not `lamC`'s sign alone) — discovered while
actually trying to invoke `coarse_subgaussian_piece_le`. This is the complete `k₀`-choice Step
H's final assembly needs.
-/
import SteinGate.CvM.CvMTcTendstoZero
import SteinGate.CvM.CvMTailSumVanishes
import SteinGate.CvM.CvMTkClosedSummable
import SteinGate.CvM.CvMSubgaussianTailVanishes
import SteinGate.CvM.CvMChebyStructural

namespace SteinGate

open Filter Topology

/-- **The full six-condition `k₀`-choice for Step H's final assembly.** -/
theorem exists_k0_for_stepH_six {d : ℕ} (hd : 1 ≤ d) {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∃ k₀ : ℕ,
      (∀ K, k₀ ≤ K → ∑ k ∈ Finset.Ico k₀ K, tkClosed d k < t / 8)
      ∧ 8 * (3 * Real.sqrt ((d:ℝ) / 4 ^ k₀)) *
          Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
            + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)) < t / 8
      ∧ (∀ K, k₀ ≤ K → ∑ k ∈ Finset.Ico k₀ K, 4 / ((k:ℝ)+1)^2 < η / 24)
      ∧ (1/8:ℝ) ≤ Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
          + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)
      ∧ (0:ℝ) ≤ Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η) := by
  obtain ⟨k₁, hk₁⟩ := tail_sum_lt_of_summable (tkClosed_summable hd) (fun _ => tkClosed_nonneg)
    (t/8) (by linarith)
  obtain ⟨k₂, hk₂⟩ := tail_four_div_succ_sq_lt (ε := η/24) (by linarith)
  have htail_ev : ∀ᶠ k in atTop, ∀ K, k ≤ K → ∑ j ∈ Finset.Ico k K, tkClosed d j < t / 8 := by
    rw [eventually_atTop]
    refine ⟨k₁, fun b hb K hK => ?_⟩
    have hsub : Finset.Ico b K ⊆ Finset.Ico k₁ K := Finset.Ico_subset_Ico_left hb
    calc ∑ j ∈ Finset.Ico b K, tkClosed d j
        ≤ ∑ j ∈ Finset.Ico k₁ K, tkClosed d j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => tkClosed_nonneg)
      _ < t / 8 := hk₁ K (hb.trans hK)
  have hsub_ev : ∀ᶠ k : ℕ in atTop, ∀ K, k ≤ K → ∑ j ∈ Finset.Ico k K, 4 / ((j:ℝ)+1)^2 < η / 24 := by
    rw [eventually_atTop]
    refine ⟨k₂, fun b hb K hK => ?_⟩
    have hsub : Finset.Ico b K ⊆ Finset.Ico k₂ K := Finset.Ico_subset_Ico_left hb
    calc ∑ j ∈ Finset.Ico b K, 4 / ((j:ℝ)+1)^2
        ≤ ∑ j ∈ Finset.Ico k₂ K, 4 / ((j:ℝ)+1)^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => four_div_succ_sq_nonneg j)
      _ < η / 24 := hk₂ K (hb.trans hK)
  have htC_ev : ∀ᶠ k in atTop,
      8 * (3 * Real.sqrt ((d:ℝ) / 4 ^ k)) *
        Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k + 1) ^ d : ℕ) : ℝ) ^ 2)
          + Real.log (24 * ((2 ^ d * (4 ^ k + 1) ^ d : ℕ) : ℝ) ^ 2 / η)) < t / 8 :=
    (tC_tendsto_zero hd hη).eventually_lt_const (by linarith)
  have hcheby_ev := tC_cheby_bound_eventually hd hη
  have hlamC_ev := lamC_nonneg_eventually hd hη
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((((htail_ev.and htC_ev).and hsub_ev).and hcheby_ev).and hlamC_ev)
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, he⟩, hf⟩ := hk k le_rfl
  exact ⟨k, ha, hb, hc, he, hf⟩

end SteinGate
