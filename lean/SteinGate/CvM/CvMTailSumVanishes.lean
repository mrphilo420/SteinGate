/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The tail of a nonnegative summable series can be made arbitrarily small

Generic real-analysis fact, not specific to the CvM cluster: for `f : ℕ → ℝ` nonnegative and
summable, and any `ε > 0`, there is a `k₀` such that every finite tail sum `∑_{k ∈ [k₀, K)} f k`
(for any `K ≥ k₀`) is `< ε`. This is Step H's mechanism for choosing `k₀` (`OPEN_OBLIGATIONS.md`
Obligation #11, the "(H) — what remains" plan, step 1): applied to `tkClosed d`
(`CvMTkClosedSummable.lean`), it gives the `k₀` making the coarse/link n-independent budget
`2·Σ_{k₀≤k<K} tk k` arbitrarily small, uniformly in the (later, n-dependent) depth `K`.

**Proof.** Partial sums tend to the total (`HasSum.tendsto_sum_nat`), so their difference from the
total tends to `0`; unwind the resulting `ε`-`N` statement, then rewrite the tail sum as a
difference of two partial sums (`Finset.sum_Ico_eq_sub`) and bound using that partial sums are
`≤` the total for nonnegative summable `f` (`Summable.sum_le_tsum`).
-/
import Mathlib

namespace SteinGate

open Filter Topology

/-- **The tail of a nonnegative summable series vanishes**: for any `ε > 0`, there is a `k₀`
past which every finite tail sum `∑_{k ∈ [k₀,K)} f k` (any `K ≥ k₀`) is `< ε`. -/
theorem tail_sum_lt_of_summable {f : ℕ → ℝ} (hf : Summable f) (hnn : ∀ k, 0 ≤ f k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ K, k₀ ≤ K → ∑ k ∈ Finset.Ico k₀ K, f k < ε := by
  have htendsto : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop (𝓝 (∑' i, f i)) :=
    hf.hasSum.tendsto_sum_nat
  have hdiff : Tendsto (fun n => (∑' i, f i) - ∑ i ∈ Finset.range n, f i) atTop (𝓝 0) := by
    have hcs := htendsto.const_sub (∑' i, f i)
    simpa using hcs
  rw [Metric.tendsto_atTop] at hdiff
  obtain ⟨k₀, hk₀⟩ := hdiff ε hε
  refine ⟨k₀, fun K hK => ?_⟩
  have hIco_eq : ∑ k ∈ Finset.Ico k₀ K, f k
      = ∑ i ∈ Finset.range K, f i - ∑ i ∈ Finset.range k₀, f i :=
    Finset.sum_Ico_eq_sub f hK
  rw [hIco_eq]
  have hpartial_le : ∑ i ∈ Finset.range k₀, f i ≤ ∑' i, f i :=
    hf.sum_le_tsum (Finset.range k₀) (fun i _ => hnn i)
  have hpartialK_le : ∑ i ∈ Finset.range K, f i ≤ ∑' i, f i :=
    hf.sum_le_tsum (Finset.range K) (fun i _ => hnn i)
  have hspec := hk₀ k₀ le_rfl
  rw [Real.dist_eq, sub_zero] at hspec
  have hnn2 : 0 ≤ (∑' i, f i) - ∑ i ∈ Finset.range k₀, f i := by linarith [hpartial_le]
  rw [abs_of_nonneg hnn2] at hspec
  linarith [hpartialK_le]

end SteinGate
