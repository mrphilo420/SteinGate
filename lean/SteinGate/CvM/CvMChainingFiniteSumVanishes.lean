/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The finite chaining sum's linear term vanishes, at chaining depth `K(n)`

Combines `CvMChainingGrowthRate.lean`'s explicit growth-rate bound with
`CvMChainingKn.lean`'s `K(n) := chainingDepth n` to close the piece of Obligation #11's
`K(n)`-coupling plan (`OPEN_OBLIGATIONS.md`) that was left as "distinct asymptotic-analysis
work": the *linear* term of the widened per-level chaining sum (`CvMChainingPerLevelBound.
lean::cvmChainingLevelBound_ownCard_widened`), summed over `k = 0, …, K(n) - 1`, tends to `0`
as `n → ∞`.

**What this does NOT do.** This is the linear-term half of the finite chaining sum. The
sqrt-term half (`∑_k 2·dyadicScale(D,k)·√(log netCard(k+1))`, summed to `K(n)` levels) is a
partial sum of a *convergent* series (confirmed numerically in `OPEN_OBLIGATIONS.md`) but its
convergence has not itself been formalized here — a separate, standard (comparison-series)
lemma. Nor does this file assemble the full residual-tightness statement (`Tightness.lean`'s
target `5.` in `OPEN_OBLIGATIONS.md`) — that still needs the sqrt-term summability, the
coarse-tail-via-L² step (`CvMChainingResidual.lean` + Markov), and the continuum-lifting
argument.
-/
import Mathlib
import SteinGate.CvM.CvMChainingGrowthRate
import SteinGate.CvM.CvMChainingKn

namespace SteinGate

open Filter Topology

/-- **The finite-sum bound on `∑_{k<K} log netCard(k+1)`.** From `log_netCard_le_linear`
(`log netCard(k+1) ≤ A + B·(k+1)`) and the crude term-wise bound `k + 1 ≤ K` for `k ∈
range K`, giving a total of at most `K·(A + B·K)`. -/
theorem cvmChainingFiniteSum_log_le {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) (K : ℕ) :
    ∑ k ∈ Finset.range K, Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ)
      ≤ (K : ℝ) * (Real.log ((2 : ℝ) ^ d * ((d : ℝ) / D ^ 2 + 3) ^ d)
          + (d : ℝ) * Real.log 4 * K) := by
  set A : ℝ := Real.log ((2 : ℝ) ^ d * ((d : ℝ) / D ^ 2 + 3) ^ d) with hAdef
  set B : ℝ := (d : ℝ) * Real.log 4 with hBdef
  have hB_nonneg : 0 ≤ B := by
    rw [hBdef]
    have : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  calc ∑ k ∈ Finset.range K, Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ)
      ≤ ∑ k ∈ Finset.range K, (A + B * (k + 1)) := by
        apply Finset.sum_le_sum
        intro k _
        have := log_netCard_le_linear hd hD (k + 1)
        push_cast at this
        linarith [this]
    _ ≤ ∑ _k ∈ Finset.range K, (A + B * K) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        have hk1 : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
        gcongr
    _ = (K : ℝ) * (A + B * K) := by rw [Finset.sum_const, Finset.card_range]; ring

/-- **The linear term of the widened finite chaining sum, at chaining depth `K(n)`, vanishes
as `n → ∞`.** Combines `cvmChainingFiniteSum_log_le` with `chainingDepth_tendsto_atTop` and
`chainingDepth_sq_div_sqrt_tendsto_zero`/`chainingDepth_div_sqrt_tendsto_zero` — this is the
resolution of the divergence found in `CvMChainingPerLevelBound.lean`'s un-widened version:
summing to `K → ∞` for *fixed* `n` diverges, but summing to `K(n) → ∞` while `n → ∞` in a
coupled way vanishes. -/
theorem cvmChainingFiniteSum_linear_term_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun n : ℕ =>
        4 * (n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (chainingDepth n),
          Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ))
      atTop (𝓝 0) := by
  set A : ℝ := Real.log ((2 : ℝ) ^ d * ((d : ℝ) / D ^ 2 + 3) ^ d) with hAdef
  set B : ℝ := (d : ℝ) * Real.log 4 with hBdef
  have hbound : ∀ n : ℕ, 4 * (n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (chainingDepth n),
      Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ)
      ≤ 4 * A * ((chainingDepth n : ℝ) / (n : ℝ).sqrt)
        + 4 * B * ((chainingDepth n : ℝ) ^ 2 / (n : ℝ).sqrt) := by
    intro n
    have hsum_le := cvmChainingFiniteSum_log_le hd hD (chainingDepth n)
    have hinv_nonneg : (0 : ℝ) ≤ (n : ℝ).sqrt⁻¹ := by positivity
    calc 4 * (n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (chainingDepth n),
          Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ)
        ≤ 4 * (n : ℝ).sqrt⁻¹
            * ((chainingDepth n : ℝ) * (A + B * (chainingDepth n : ℝ))) := by
          gcongr
      _ = 4 * A * ((chainingDepth n : ℝ) / (n : ℝ).sqrt)
          + 4 * B * ((chainingDepth n : ℝ) ^ 2 / (n : ℝ).sqrt) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hlim : Tendsto (fun n : ℕ => 4 * A * ((chainingDepth n : ℝ) / (n : ℝ).sqrt)
        + 4 * B * ((chainingDepth n : ℝ) ^ 2 / (n : ℝ).sqrt)) atTop (𝓝 0) := by
    have h1 := (chainingDepth_div_sqrt_tendsto_zero).const_mul (4 * A)
    have h2 := (chainingDepth_sq_div_sqrt_tendsto_zero).const_mul (4 * B)
    simpa using h1.add h2
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity)
    (Filter.Eventually.of_forall hbound) hlim

end SteinGate
