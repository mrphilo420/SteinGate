/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `cvmLimitHat`'s agreement with `G` on the dyadic skeleton, and its tail-sum distance bound

Packaging step for the Gaussian-chaining route
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7.2): two facts about `cvmLimitHat` (`CvMLimitHat.lean`) needed to state the "step 7"
combinator fact correctly.

`cvmLimitHat_eq_of_mem_fixedNet`: for a genuine dyadic-net point `a`, the rounding sequence
`fixedRound (4^K) a` is eventually *exactly* `a` (not just close), so `cvmLimitHat G a = G
a` — `Ĝ` agrees with `G` exactly on the dyadic skeleton, not just approximately.

`cvmLimitHat_dist_le`: the tail-sum distance bound — a.e. `G`, uniformly over *every* `j`
(continuum included), the gap from `G`'s level-`k` rounding to the limit `cvmLimitHat G j`
is at most the tail of the (already summable) chaining-threshold series from `k`. Combined
with the previous fact, this gives exactly what "step 7" needs: since `fixedRound (4^k) j`
is always a dyadic-skeleton point, `cvmLimitHat G (fixedRound (4^k) j) = G (fixedRound
(4^k) j)`, so this bound is literally `dist (cvmLimitHat G (fixedRound (4^k) j))
(cvmLimitHat G j)` — the gap between `Ĝ` and its own coarse rounding, which is exactly
Step 7's target quantity.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHat
import SteinGate.CvM.CvMTightnessAssembly

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- **The dyadic net at level `k` is included in the dyadic net at any finer level
`K ≥ k`.** Every level-`k` grid point is exactly representable at the finer `4^K`-grid
scale, since `4^k` divides `4^K`. -/
theorem fixedNet_mono {d : ℕ} {k K : ℕ} (hkK : k ≤ K) :
    fixedNet d (4 ^ k) ⊆ fixedNet d (4 ^ K) := by
  intro a ha
  unfold fixedNet at ha ⊢
  obtain ⟨s, hs⟩ := Nat.le.dest hkK
  obtain ⟨⟨c, v⟩, _, rfl⟩ := Finset.mem_image.mp ha
  apply Finset.mem_image.mpr
  refine ⟨(c, fun i => ⟨(v i : ℕ) * 4 ^ s, ?_⟩), Finset.mem_univ _, ?_⟩
  · rw [Nat.lt_succ_iff]
    have hvi : (v i : ℕ) ≤ 4 ^ k := Nat.lt_succ_iff.mp (v i).isLt
    calc (v i : ℕ) * 4 ^ s ≤ 4 ^ k * 4 ^ s := by gcongr
      _ = 4 ^ K := by rw [← pow_add, ← hs]
  · unfold fixedGridPoint
    congr 1
    funext i
    apply Subtype.ext
    dsimp only
    rw [← hs, pow_add]
    push_cast
    field_simp

/-- **`cvmLimitHat` agrees with `G` exactly on the dyadic skeleton.** -/
theorem cvmLimitHat_eq_of_mem_fixedNet {d : ℕ} (G : CvMIndex d → ℝ) {k : ℕ}
    {a : CvMIndex d} (ha : a ∈ fixedNet d (4 ^ k)) :
    cvmLimitHat G a = G a := by
  have htendsto : Tendsto (fun K : ℕ => G (fixedRound (4 ^ K) a)) atTop (𝓝 (G a)) := by
    apply tendsto_atTop_of_eventually_const (i₀ := k)
    intro K hK
    exact congrArg G (fixedRound_eq_self_of_mem (by positivity) (fixedNet_mono hK ha))
  unfold cvmLimitHat
  exact htendsto.limUnder_eq

/-- **The tail-sum distance bound**: a.e. `G`, there is `N` such that for every `j` and
every `k ≥ N`, the gap from `G`'s level-`k` rounding to the limit `cvmLimitHat G j` is at
most the tail of the chaining-threshold series from `k`. -/
theorem cvmLimitHat_dist_le {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d), ∃ N : ℕ, ∀ (j : CvMIndex d) (k : ℕ), N ≤ k →
      dist (G (fixedRound (4 ^ k) j)) (cvmLimitHat G j)
        ≤ ∑' m : ℕ, cvmLimitChainThreshold d (m + k) := by
  have hBC := ae_eventually_notMem (cvmLimitBadLevel_tail_summable hd)
  filter_upwards [hBC, tendsto_cvmLimitHat hd] with G hG hTG
  obtain ⟨N, hN⟩ := eventually_atTop.mp hG
  refine ⟨N, fun j k hk => ?_⟩
  have hshift : Tendsto (fun m : ℕ => G (fixedRound (4 ^ (m + k)) j)) atTop
      (𝓝 (cvmLimitHat G j)) :=
    (hTG j).comp (tendsto_add_atTop_nat k)
  have hstep : ∀ m : ℕ,
      dist (G (fixedRound (4 ^ (m + k)) j)) (G (fixedRound (4 ^ (m + k + 1)) j))
        ≤ cvmLimitChainThreshold d (m + k) := by
    intro m
    have hgood := hN (m + k) (by omega)
    have hmem : fixedRound (4 ^ (m + k + 1)) j ∈ fixedNet d (4 ^ (m + k + 1)) :=
      fixedRound_mem_fixedNet _ j
    have hnotmem : G ∉ {G : CvMIndex d → ℝ | cvmLimitChainThreshold d (m + k)
        < |G (fixedRound (4 ^ (m + k + 1)) j)
            - G (fixedRound (4 ^ (m + k)) (fixedRound (4 ^ (m + k + 1)) j))|} := by
      intro hcontra
      apply hgood
      unfold cvmLimitBadLevel
      exact Set.mem_biUnion hmem hcontra
    simp only [Set.mem_ofPred_eq, not_lt] at hnotmem
    have hnest : fixedRound (4 ^ (m + k)) (fixedRound (4 ^ (m + k + 1)) j)
        = fixedRound (4 ^ (m + k)) j :=
      fixedRound_pow_nested (Nat.le_succ (m + k)) j
    rw [hnest] at hnotmem
    rw [Real.dist_eq, abs_sub_comm]
    exact hnotmem
  have hstep' : ∀ n : ℕ,
      dist (G (fixedRound (4 ^ (n + k)) j)) (G (fixedRound (4 ^ (n.succ + k)) j))
        ≤ cvmLimitChainThreshold d (n + k) := by
    intro n
    have := hstep n
    rwa [show n.succ + k = n + k + 1 from by omega]
  have hbound := dist_le_tsum_of_dist_le_of_tendsto
    (fun m => cvmLimitChainThreshold d (m + k))
    hstep' ((summable_nat_add_iff k).mpr (cvmLimitChainThreshold_summable hd))
    hshift 0
  simpa using hbound

end SteinGate
