/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The chaining-depth sequence `K(n)`, and its two asymptotic properties

Obligation #11's `K(n)`-coupling plan (`OPEN_OBLIGATIONS.md`) needs a sequence `K : ℕ → ℕ`
that grows to infinity (so the sqrt-term chaining tail vanishes) but slowly enough that
`K(n)² / √n → 0` (so the widened per-level bound's now-`n`-shrinking linear term, summed
over `K(n)` finite levels, still vanishes — `CvMChainingGrowthRate.lean`'s
`log_netCard_le_linear` makes that finite sum `O(K²)`). `K(n) := ⌊√(√(√n))⌋₊` (targeting
`n^{1/8}`) is a concrete witness: `K(n)² ≤ √(√n)` (three nested square roots, squared once,
leaves two), and `√(√n)/√n = 1/√(√n) → 0`.
-/
import Mathlib
import SteinGate.CvM.CvMChainingGrowthRate
import SteinGate.CvM.CvMChainingPerLevelBound

namespace SteinGate

open Filter Topology

/-- **The chaining-depth sequence `K(n) := ⌊√(√(√n))⌋₊`**, targeting `n^{1/8}`. -/
noncomputable def chainingDepth (n : ℕ) : ℕ :=
  ⌊Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))⌋₊

/-- **`K(n) → ∞`** — needed so the sqrt-term chaining tail vanishes as `n → ∞`. -/
theorem chainingDepth_tendsto_atTop : Tendsto chainingDepth atTop atTop := by
  unfold chainingDepth
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 := Real.tendsto_sqrt_atTop.comp h1
  have h3 := Real.tendsto_sqrt_atTop.comp h2
  have h4 := Real.tendsto_sqrt_atTop.comp h3
  exact tendsto_nat_floor_atTop.comp h4

/-- **`K(n)² / √n → 0`** — needed so the widened chain's finite linear term (which is
`O(K(n)² / √n)` by `CvMChainingGrowthRate.lean`'s growth-rate bound) vanishes as `n → ∞`. -/
theorem chainingDepth_sq_div_sqrt_tendsto_zero :
    Tendsto (fun n : ℕ => ((chainingDepth n : ℝ)) ^ 2 / (n : ℝ).sqrt) atTop (𝓝 0) := by
  have hg_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 := Real.tendsto_sqrt_atTop.comp h1
    have h3 := Real.tendsto_sqrt_atTop.comp h2
    have h4 := tendsto_inv_atTop_zero.comp h3
    simp only [one_div]
    exact h4
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrtn_pos : (0 : ℝ) < (n : ℝ).sqrt := Real.sqrt_pos.mpr hn_pos
    have hsqrtsqrtn_pos : (0 : ℝ) < Real.sqrt (Real.sqrt (n : ℝ)) :=
      Real.sqrt_pos.mpr hsqrtn_pos
    have hinner_nonneg : (0 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) :=
      Real.sqrt_nonneg _
    have hfloor_le : (chainingDepth n : ℝ) ≤ Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) :=
      Nat.floor_le hinner_nonneg
    have hsq_le : (chainingDepth n : ℝ) ^ 2 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
      have hfloor_nonneg : (0 : ℝ) ≤ (chainingDepth n : ℝ) := Nat.cast_nonneg _
      calc (chainingDepth n : ℝ) ^ 2
          ≤ (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 2 := by
            gcongr
        _ = Real.sqrt (Real.sqrt (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hy_sq : Real.sqrt (n : ℝ).sqrt * Real.sqrt (n : ℝ).sqrt = (n : ℝ).sqrt :=
      Real.mul_self_sqrt hsqrtn_pos.le
    have hdiv_eq : Real.sqrt (Real.sqrt (n : ℝ)) / (n : ℝ).sqrt
        = 1 / Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [div_eq_div_iff hsqrtn_pos.ne' hsqrtsqrtn_pos.ne', one_mul]
      exact hy_sq
    calc (chainingDepth n : ℝ) ^ 2 / (n : ℝ).sqrt
        ≤ Real.sqrt (Real.sqrt (n : ℝ)) / (n : ℝ).sqrt := by
          gcongr
        _ = 1 / Real.sqrt (Real.sqrt (n : ℝ)) := hdiv_eq
  · exact hg_tendsto

/-- **`K(n) / √n → 0`** too — a corollary of `chainingDepth_sq_div_sqrt_tendsto_zero` via
`K(n) ≤ K(n)²` (once `K(n) ≥ 1`, i.e. eventually since `K(n) → ∞`). -/
theorem chainingDepth_div_sqrt_tendsto_zero :
    Tendsto (fun n : ℕ => (chainingDepth n : ℝ) / (n : ℝ).sqrt) atTop (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity)
  · filter_upwards [chainingDepth_tendsto_atTop.eventually_ge_atTop 1] with n hn
    have hK1 : (1 : ℝ) ≤ (chainingDepth n : ℝ) := by exact_mod_cast hn
    have hle : (chainingDepth n : ℝ) ≤ (chainingDepth n : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
  · exact chainingDepth_sq_div_sqrt_tendsto_zero

end SteinGate
