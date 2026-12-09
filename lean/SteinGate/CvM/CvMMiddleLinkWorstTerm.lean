/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Count × worst-term domination of the middle-link Chernoff sum

`CvMTightnessAssembly.lean::cvmRatPairSup_tail_master`'s middle-link failure term is a sum, over
`k ∈ [k₀, K)`, of `|H_{4^{k+1}}| · 4 · exp(−n·(d/4^k)/32)`. Both factors are individually
monotone *increasing* in `k`: the cardinality bound `|H_{4^{k+1}}| = 2^d(4^{k+1}+1)^d` grows with
`k`, and the Chernoff decay `exp(−n(d/4^k)/32)` also grows toward `1` as `k` grows (since `d/4^k`
*shrinks*). So the whole sum, however many terms it has, is at most that many copies of its
largest (`k = K-1`) term — a crude but sufficient bound for Step H's Phase 2
(`OPEN_OBLIGATIONS.md` Obligation #11), avoiding a sharper geometric-domination argument.
-/
import SteinGate.CvM.CvMKnSchedule

namespace SteinGate

open Filter Topology

/-- **Count × worst-term domination of the middle-link Chernoff sum**: for `k₀ < K`, each
summand's two factors are individually monotone increasing in `k`, so the whole sum is bounded
by `K` copies of the `k = K-1` term. -/
theorem middleLink_sum_le_worst_term {d n K k₀ : ℕ} (hK : k₀ < K) :
    ∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
        * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
      ≤ (K : ℝ) * (((2 ^ d * (4 ^ K + 1) ^ d : ℕ) : ℝ)
        * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ (K-1)) / 32))) := by
  have hcard_mono : ∀ k, k + 1 ≤ K → ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
      ≤ ((2 ^ d * (4 ^ K + 1) ^ d : ℕ) : ℝ) := by
    intro k hk
    have hpow : (4:ℕ)^(k+1) ≤ 4^K := Nat.pow_le_pow_right (by norm_num) hk
    have hpow' : ((4:ℕ)^(k+1):ℝ) ≤ ((4:ℕ)^K:ℝ) := by exact_mod_cast hpow
    gcongr
  have hexp_mono : ∀ k, k ≤ K - 1 → Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)
      ≤ Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ (K-1)) / 32) := by
    intro k hk
    apply Real.exp_le_exp.mpr
    have hpow_le : (4:ℝ)^k ≤ (4:ℝ)^(K-1) := by
      apply pow_le_pow_right₀ (by norm_num) hk
    have hd' : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hn' : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h4k_pos : (0:ℝ) < (4:ℝ)^k := by positivity
    have h4K_pos : (0:ℝ) < (4:ℝ)^(K-1) := by positivity
    have hdiv_le : (d:ℝ) / 4^(K-1) ≤ (d:ℝ) / 4^k :=
      div_le_div_of_nonneg_left hd' h4k_pos hpow_le
    have : -(n:ℝ) * ((d:ℝ)/4^k) ≤ -(n:ℝ) * ((d:ℝ)/4^(K-1)) := by
      have := mul_le_mul_of_nonneg_left hdiv_le hn'
      linarith
    linarith [div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 32)]
  calc ∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
        * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
      ≤ ∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ K + 1) ^ d : ℕ) : ℝ)
          * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ (K-1)) / 32)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Ico] at hk
        apply mul_le_mul (hcard_mono k (by omega)) ?_ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left (hexp_mono k (by omega)) (by norm_num)
    _ = (Finset.Ico k₀ K).card * (((2 ^ d * (4 ^ K + 1) ^ d : ℕ) : ℝ)
          * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ (K-1)) / 32))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K:ℝ) * (((2 ^ d * (4 ^ K + 1) ^ d : ℕ) : ℝ)
          * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ (K-1)) / 32))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (Finset.Ico k₀ K).card ≤ K := by
          rw [Nat.card_Ico]; omega
        exact_mod_cast this

end SteinGate
