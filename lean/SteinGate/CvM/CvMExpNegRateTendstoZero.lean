/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A fixed-rate exponential Chernoff term vanishes as `n → ∞`

The coarse Chernoff term in `cvmRatPairSup_tail_master`'s RHS, `exp(−n·δ'²/32)` (`δ'` fixed once
`k₀`, hence `δ`, is fixed by Step H's Phase 1 `k₀`-choice), is the simplest of the three failure
terms to send to `0`: a single fixed positive rate in the exponent, no `K(n)` dependence at all.
-/
import Mathlib

namespace SteinGate

open Filter Topology

/-- **`exp(−n·c) → 0`** as `n → ∞`, for any fixed `c > 0`. -/
theorem exp_neg_rate_mul_n_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-(n:ℝ) * c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) * c) atTop atTop := by
    have := tendsto_natCast_atTop_atTop (R := ℝ)
    exact this.atTop_mul_const hc
  have h2 : Tendsto (fun n : ℕ => -(n:ℝ) * c) atTop atBot := by
    have h1' : Tendsto (fun n : ℕ => -((n:ℝ) * c)) atTop atBot := tendsto_neg_atBot_iff.mpr h1
    simpa [neg_mul] using h1'
  exact Real.tendsto_exp_atBot.comp h2

end SteinGate
