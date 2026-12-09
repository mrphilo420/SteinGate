/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The middle-link sub-Gaussian tail `Σ 4/(k+1)²` vanishes

`CvMTightnessAssembly.lean::cvmRatPairSup_tail_master`'s middle-link failure term has *two*
pieces per level: the Chernoff variance-failure term `exp(−n(d/4^k)/32)`
(`CvMMiddleLinkVanishes.lean::middleLink_sum_tendsto_zero` handles this, an `n → ∞` fact) *and*
the sub-Gaussian term `2·exp(−(tk k)²/(64·(d/4^k)))`. For `tk = tkClosed`
(`CvMTkClosedSummable.lean`), `link_subgaussian_piece_le` (`CvMAsymptoticEquicontinuity.lean`)
bounds this by `1/(|H_{4^{k+1}}|·(k+1)²)` — cardinality-canceling, so the *cardinality-weighted*
sub-Gaussian sum telescopes down to `Σ_{k∈[k₀,K)} 4/(k+1)²`, an **`n`-independent** quantity
(unlike the Chernoff half). This needs its own tail-vanishing fact, as `k₀ → ∞` — a *third*
condition for Step H's Phase 1 `k₀`-choice (`CvMK0Choice.lean::exists_k0_for_stepH` only handles
two of the three conditions `k₀` needs to satisfy simultaneously; this file supplies the missing
piece, to be combined via `Filter.Eventually.and` at the final assembly).
-/
import SteinGate.CvM.CvMTailSumVanishes

namespace SteinGate

open Filter Topology

/-- **`Σ_k 4/(k+1)²` is summable** — a shifted, scaled `p`-series with `p = 2 > 1`. -/
theorem summable_four_div_succ_sq : Summable (fun k : ℕ => 4 / ((k:ℝ)+1)^2) := by
  have h1 : Summable (fun n : ℕ => 1 / (n:ℝ)^(2:ℝ)) := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h1' : Summable (fun n : ℕ => 1 / (n:ℝ)^2) := by
    have heq : ∀ n : ℕ, 1 / (n:ℝ)^(2:ℝ) = 1 / (n:ℝ)^2 := by
      intro n
      rw [show (2:ℝ) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast]
    simp only [heq] at h1; exact h1
  have h2 : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^2) := by
    rw [← summable_nat_add_iff 1] at h1'
    have heqfun : (fun n : ℕ => 1 / (((n+1:ℕ)):ℝ)^2) = (fun k : ℕ => 1 / ((k:ℝ)+1)^2) := by
      funext k; push_cast; ring_nf
    rwa [heqfun] at h1'
  have h3 := h2.mul_left 4
  have heqfun2 : (fun k : ℕ => 4 * (1 / ((k:ℝ)+1)^2)) = (fun k : ℕ => 4 / ((k:ℝ)+1)^2) := by
    funext k; ring
  rwa [heqfun2] at h3

theorem four_div_succ_sq_nonneg (k : ℕ) : 0 ≤ 4 / ((k:ℝ)+1)^2 := by positivity

/-- **The tail of the sub-Gaussian sum vanishes**: for any `ε > 0`, there is a `k₀` past which
every finite tail sum `Σ_{k∈[k₀,K)} 4/(k+1)²` (any `K ≥ k₀`) is `< ε`. -/
theorem tail_four_div_succ_sq_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ K, k₀ ≤ K → ∑ k ∈ Finset.Ico k₀ K, 4 / ((k:ℝ)+1)^2 < ε :=
  tail_sum_lt_of_summable summable_four_div_succ_sq (fun k => four_div_succ_sq_nonneg k) ε hε

end SteinGate
