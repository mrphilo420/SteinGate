/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# EXP-RATIONAL: a rational majorant for `exp(-q)` at large rational `q`

Ledger item 12.21c, stage 4.  The shortcut (tail) cells of the cell-mass grid are
bounded by `2 · exp(-a/(2·wHi))`; to turn that into a rational certificate one
needs `exp(-q) ≤ 10⁻¹³` for the rationals `q = a/(2·wHi) ≥ 30` occurring in the
grid.

## Roadmap

- ✔ `d2_exp_thirty_ge` — `10^13 ≤ exp 30`.
- ✔ `d2_exp_neg_le_inv_pow_ten` — `exp (-q) ≤ 1/10^13` for rational `q ≥ 30`.
-/
import Mathlib

open Real

namespace SteinGate

/-- `10^13 ≤ exp 30`.  From `exp 1 > 2.7182818283`, hence
`(exp 1)^10 > 22026` and `exp 30 = ((exp 1)^10)^3 > 22026^3 > 10^13`. -/
theorem d2_exp_thirty_ge : (10 : ℝ) ^ 13 ≤ Real.exp 30 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h10 : (22026 : ℝ) < (Real.exp 1) ^ 10 := by
    have hpow : (2.7182818283 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ h1 (by norm_num : (0 : ℝ) ≤ 2.7182818283) (n := 10) (by norm_num)
    have hnum : (22026 : ℝ) < (2.7182818283 : ℝ) ^ 10 := by norm_num
    linarith
  have hexp30 : Real.exp 30 = (Real.exp 1) ^ 30 := by
    have h := Real.exp_nat_mul (x := (1 : ℝ)) 30
    simpa using h
  rw [hexp30, show (30 : ℕ) = 3 * 10 from by norm_num, pow_mul]
  have h3 : (22026 : ℝ) ^ 3 < ((Real.exp 1) ^ 10) ^ 3 :=
    pow_lt_pow_left₀ h10 (by positivity) (n := 3) (by norm_num)
  have h13 : (10 : ℝ) ^ 13 < (22026 : ℝ) ^ 3 := by norm_num
  linarith

/-- **Rational exponential majorant.** `exp(-q) ≤ 10⁻¹³` for every rational
`q ≥ 30`.  This is the arithmetic input for the shortcut-cell tail bound
`P(θ Z² ∈ [a, b)) ≤ 2 · exp(-a/(2·wHi)) ≤ 2 · 10⁻¹³`. -/
theorem d2_exp_neg_le_inv_pow_ten (q : ℚ) (hq : 30 ≤ q) :
    Real.exp (-(q : ℝ)) ≤ 1 / 10 ^ 13 := by
  have hqR : (30 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmono : Real.exp (-(q : ℝ)) ≤ Real.exp (-(30 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hinv : Real.exp (-(30 : ℝ)) = 1 / Real.exp 30 := by
    rw [Real.exp_neg, one_div]
  rw [hinv] at hmono
  have hge : (10 : ℝ) ^ 13 ≤ Real.exp 30 := d2_exp_thirty_ge
  have hpos' : (0 : ℝ) < (10 : ℝ) ^ 13 := by norm_num
  calc Real.exp (-(q : ℝ)) ≤ 1 / Real.exp 30 := hmono
    _ ≤ 1 / (10 : ℝ) ^ 13 := one_div_le_one_div_of_le hpos' hge

end SteinGate
