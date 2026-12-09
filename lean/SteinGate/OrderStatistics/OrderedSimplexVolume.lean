/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The ordered-simplex volume `Vol{a ≤ y_1 ≤ ... ≤ y_m ≤ 1} = (1-a)^m/m!`

The classical fact that the "upper" ordered simplex `{a ≤ y_1 ≤ ⋯ ≤ y_m ≤ 1}` has Lebesgue
measure `(1-a)^m/m!`. This is the tail-marginalization ingredient Proposition 1.35's probability
computation needs: integrating out the order statistics `X_(j+2),…,X_(n)` beyond a fixed value
`x_{j+1} = a` collapses to exactly this volume (with `m = n-j-1`), which is what turns the raw
`n`-dimensional order-statistics probability into the `(j+1)`-dimensional `I_j·J_j` integral
Dudley's proof of Proposition 1.35 uses.

**Encoding**, following the same pattern as `lean/SteinGate/MassartIntegralIj.lean`: rather than the
literal `m`-fold nested integral, define the volume via the 1-D recursion
`V_0 := 1, V_{m+1}(a) := ∫_a^1 V_m(y) dy` (peeling the *innermost* variable `y_1` and reducing the
remaining `m`-fold integral over `[y_1,1]` to `V_m(y_1)` by definition) and prove the closed form
by induction, using only `intervalIntegral` + `integral_pow` — no genuine multivariable
integration is needed. -/
import Mathlib

namespace SteinGate

open Real intervalIntegral

/-- `orderedSimplexVol m a` is `Vol{a ≤ y_1 ≤ ⋯ ≤ y_m ≤ 1}`, encoded via the recursion
`V_0 := 1`, `V_{m+1}(a) := ∫_a^1 V_m(y) dy`. -/
noncomputable def orderedSimplexVol : ℕ → ℝ → ℝ
  | 0,       _ => 1
  | (m + 1), a => ∫ y in a..(1 : ℝ), orderedSimplexVol m y

@[simp] theorem orderedSimplexVol_zero (a : ℝ) : orderedSimplexVol 0 a = 1 := rfl

theorem orderedSimplexVol_succ (m : ℕ) (a : ℝ) :
    orderedSimplexVol (m + 1) a = ∫ y in a..(1 : ℝ), orderedSimplexVol m y := rfl

/-- **The closed form**: `Vol{a ≤ y_1 ≤ ⋯ ≤ y_m ≤ 1} = (1-a)^m/m!`, for `a ≤ 1`. -/
theorem orderedSimplexVol_closed :
    ∀ (m : ℕ) (a : ℝ), a ≤ 1 →
      orderedSimplexVol m a = (1 - a) ^ m / (Nat.factorial m : ℝ) := by
  intro m
  induction m with
  | zero => intro a _ha; simp
  | succ k ih =>
      intro a ha
      rw [orderedSimplexVol_succ]
      have hcongr : (∫ y in a..(1 : ℝ), orderedSimplexVol k y)
          = ∫ y in a..(1 : ℝ), (1 - y) ^ k / (Nat.factorial k : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le ha] at hy
        exact ih y hy.2
      rw [hcongr, intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_left (fun x => x ^ k) 1, integral_pow]
      have h1a : (1 : ℝ) - 1 = 0 := by ring
      rw [h1a]
      have hk1 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        have : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
        rw [this]; push_cast; ring
      have hfacne : (Nat.factorial k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos k).ne'
      rcases eq_or_lt_of_le ha with heq | hlt
      · simp [← heq]
      · have h1ma_pos : (0 : ℝ) < 1 - a := by linarith
        rw [hk1, zero_pow (Nat.succ_ne_zero k)]
        field_simp
        ring

end SteinGate
