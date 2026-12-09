/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The sqrt-term half of the widened chaining sum is summable

`CvMChainingFiniteSumVanishes.lean` closed the *linear*-term half of the widened per-level
chaining sum (`CvMChainingPerLevelBound.lean::cvmChainingLevelBound_ownCard_widened`),
summed to the coupled chaining depth `K(n)`. This file closes the other half: the *sqrt*
term, `∑_k 2·dyadicScale(D,k)·√(log netCard(k+1))`, is `Summable` as a series over all
`k : ℕ` — confirming, as an actual Lean proof rather than the earlier by-hand numerics in
`OPEN_OBLIGATIONS.md`, that this half of the sum stays controlled (converges to a fixed
finite total) as the chaining depth `K(n) → ∞`.

**Derivation.** `dyadicScale(D,k) = D·(1/2)^k` and `log netCard(k+1) ≤ A + B·(k+1)`
(`CvMChainingGrowthRate.lean::log_netCard_le_linear`), so `√(log netCard(k+1)) ≤ √A +
√B·√(k+1) ≤ √A + √B·(k+1)` (using `√x ≤ x` for `x ≥ 1`). Hence each term is at most
`2D·(√A+√B)·(k+1)·(1/2)^k`, and `∑_k (k+1)·(1/2)^k` is summable (shift of the standard
`∑_k k·rᵏ` geometric-derivative series, `r = 1/2`), so the whole series is summable by
comparison.
-/
import Mathlib
import SteinGate.CvM.CvMChainingGrowthRate

namespace SteinGate

open Filter Topology

/-- **`∑_k (k+1)·(1/2)^k` is summable.** The shifted geometric-derivative series. -/
theorem summable_succ_mul_half_pow : Summable (fun k : ℕ => ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr
  have h0 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have := h1.add h0
  simpa [add_mul] using this

/-- **The sqrt-term half of the widened chaining sum is summable.** -/
theorem cvmChainingSqrtTerm_summable {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) :
    Summable (fun k : ℕ => 2 * dyadicScale D k
        * Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ))) := by
  set A : ℝ := Real.log ((2 : ℝ) ^ d * ((d : ℝ) / D ^ 2 + 3) ^ d) with hAdef
  set B : ℝ := (d : ℝ) * Real.log 4 with hBdef
  have hA_nonneg : 0 ≤ A := by
    rw [hAdef]
    apply Real.log_nonneg
    have h1 : (1:ℝ) ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
    have h0 : (0:ℝ) ≤ (d:ℝ)/D^2 := by positivity
    have h2 : (1:ℝ) ≤ ((d:ℝ)/D^2+3)^d := one_le_pow₀ (by linarith)
    nlinarith [h1, h2]
  have hB_nonneg : 0 ≤ B := by
    rw [hBdef]
    exact mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
  have hdyadic_eq : ∀ k : ℕ, dyadicScale D k = D * (1 / 2 : ℝ) ^ k := by
    intro k
    unfold dyadicScale
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by linarith [dyadicScale_pos hD k]) (Real.sqrt_nonneg _)) ?_
    (summable_succ_mul_half_pow.mul_left (2 * D * (Real.sqrt A + Real.sqrt B)))
  · intro k
    have hlog_le : Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ)
        ≤ A + B * (k + 1) := by
      have := log_netCard_le_linear hd hD (k + 1)
      push_cast at this
      linarith [this]
    have hBk1_nonneg : (0:ℝ) ≤ B * ((k:ℝ)+1) := by positivity
    have hsqrt_subadd : Real.sqrt (A + B * ((k:ℝ)+1)) ≤ Real.sqrt A + Real.sqrt (B * ((k:ℝ)+1)) := by
      have hsq : (Real.sqrt A + Real.sqrt (B * ((k:ℝ)+1))) ^ 2
          = A + B * ((k:ℝ)+1) + 2 * Real.sqrt A * Real.sqrt (B * ((k:ℝ)+1)) := by
        rw [add_sq, Real.sq_sqrt hA_nonneg, Real.sq_sqrt hBk1_nonneg]; ring
      have hge : A + B * ((k:ℝ)+1) ≤ (Real.sqrt A + Real.sqrt (B * ((k:ℝ)+1))) ^ 2 := by
        rw [hsq]
        nlinarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg (B * ((k:ℝ)+1)))]
      calc Real.sqrt (A + B * ((k:ℝ)+1))
          ≤ Real.sqrt ((Real.sqrt A + Real.sqrt (B * ((k:ℝ)+1))) ^ 2) := Real.sqrt_le_sqrt hge
        _ = Real.sqrt A + Real.sqrt (B * ((k:ℝ)+1)) :=
            Real.sqrt_sq (by positivity)
    have hk1_ge1 : (1:ℝ) ≤ (k:ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ))]
    have hsqrtk1_le : Real.sqrt ((k:ℝ)+1) ≤ (k:ℝ)+1 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ (k:ℝ)+1 by positivity),
        Real.sqrt_nonneg ((k:ℝ)+1), hk1_ge1]
    have hsqrt_le : Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k+1)).card : ℝ))
        ≤ (Real.sqrt A + Real.sqrt B) * ((k:ℝ) + 1) := by
      have hsqrtA_nonneg : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
      have hsqrtB_nonneg : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
      have hBmul : Real.sqrt (B * ((k:ℝ)+1)) = Real.sqrt B * Real.sqrt ((k:ℝ)+1) :=
        Real.sqrt_mul hB_nonneg _
      calc Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k+1)).card : ℝ))
          ≤ Real.sqrt (A + B * ((k:ℝ)+1)) := Real.sqrt_le_sqrt hlog_le
        _ ≤ Real.sqrt A + Real.sqrt (B * ((k:ℝ)+1)) := hsqrt_subadd
        _ = Real.sqrt A + Real.sqrt B * Real.sqrt ((k:ℝ)+1) := by rw [hBmul]
        _ ≤ Real.sqrt A * ((k:ℝ)+1) + Real.sqrt B * ((k:ℝ)+1) := by
            nlinarith [hsqrtk1_le, hsqrtA_nonneg, hsqrtB_nonneg, hk1_ge1]
        _ = (Real.sqrt A + Real.sqrt B) * ((k:ℝ) + 1) := by ring
    rw [hdyadic_eq k]
    calc 2 * (D * (1/2:ℝ)^k)
          * Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k+1)).card : ℝ))
        ≤ 2 * (D * (1/2:ℝ)^k) * ((Real.sqrt A + Real.sqrt B) * ((k:ℝ)+1)) := by
          have hDpow_nonneg : (0:ℝ) ≤ 2 * (D * (1/2:ℝ)^k) := by positivity
          nlinarith [hsqrt_le, hDpow_nonneg]
      _ = (2 * D * (Real.sqrt A + Real.sqrt B)) * (((k:ℝ)+1) * (1/2:ℝ)^k) := by ring

end SteinGate
