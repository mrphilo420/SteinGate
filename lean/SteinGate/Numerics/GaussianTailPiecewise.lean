/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Gaussian tail enclosure, stage 5: Bernoulli bounds, piecewise enclosure, cell lemma

Ledger item 12.21c, numerical-quality repair.  `GaussianTailEnclosure.lean`
supplies the Taylor (Regime A) and integration-by-parts (Regime B) bounds.  This
module adds:

- §5.1 the two Bernoulli exponential bounds at `n = 200`
  (`bernoulli_upper`, `bernoulli_lower`);
- §5.2 the computable piecewise rational enclosure `tailLo`/`tailHi`
  (Taylor at `r ≤ 4`, IBP at `r > 4`);
- §5.3 `gaussTail_bounds` for rational `r ≥ 0`;
- §5.4 the cell lemma `gaussCell_bounds`, parameterised so the `d2` layer can
  instantiate it with `a = k·3/4`, `b = (k+1)·3/4`.

## Roadmap

- ✔ §5.1 Bernoulli bounds.
- ✔ §5.2 `tailLo`, `tailHi`.
- ✔ §5.3 `gaussTail_bounds`.
- ✔ §5.4 `gaussCell_bounds`.
- ⏳ §6 fixed-scale evaluation (separate module `GaussianTailFixedScale.lean`).
-/
import SteinGate.Numerics.GaussianTailEnclosure

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §5.1 Bernoulli exponential bounds at `n = 200` -/

/-- `exp x ≤ 1/(1-x)` for `x < 1`, from `1 - x ≤ exp(-x)`. -/
theorem exp_le_one_div_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hx1 : Real.exp x = (Real.exp (-x))⁻¹ := by
    rw [Real.exp_neg]
    simp
  rw [hx1]
  simpa [one_div] using (inv_le_inv₀ (Real.exp_pos (-x)) hpos).mpr h1

/-- **Upper Bernoulli bound**: `exp(-x) ≤ (1 + x/200)^(-200)` for `x ≥ 0`. -/
theorem bernoulli_upper (x : ℚ) (hx : 0 ≤ x) :
    Real.exp (-(x : ℝ)) ≤ (((1 + x/200)^200 : ℚ) : ℝ)⁻¹ := by
  have hxR : (0:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have h1 : 1 + (x:ℝ)/200 ≤ Real.exp ((x:ℝ)/200) := by
    have := Real.add_one_le_exp ((x:ℝ)/200)
    linarith
  have h2 : (1 + (x:ℝ)/200)^200 ≤ Real.exp (x:ℝ) := by
    have h3 : (Real.exp ((x:ℝ)/200))^200 = Real.exp (x:ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc (1 + (x:ℝ)/200)^200 ≤ (Real.exp ((x:ℝ)/200))^200 :=
          pow_le_pow_left₀ (by positivity) h1 200
      _ = Real.exp (x:ℝ) := h3
  have hcast : (((1 + x/200)^200 : ℚ) : ℝ) = (1 + (x:ℝ)/200)^200 := by
    push_cast
    ring
  rw [hcast, Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos (x:ℝ)) (by positivity)).mpr h2

/-- **Lower Bernoulli bound**: `(1 - x/200)^200 ≤ exp(-x)` for `0 ≤ x < 200`. -/
theorem bernoulli_lower (x : ℚ) (hx0 : 0 ≤ x) (hx200 : x < 200) :
    (((1 - x/200)^200 : ℚ) : ℝ) ≤ Real.exp (-(x : ℝ)) := by
  have hxR : (0:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx0
  have h200R : (x:ℝ) < 200 := by exact_mod_cast hx200
  have h1 : Real.exp ((x:ℝ)/200) ≤ 1 / (1 - (x:ℝ)/200) := by
    apply exp_le_one_div_one_sub
    rw [div_lt_one (by norm_num)]
    exact h200R
  have hA : (0:ℝ) < 1 - (x:ℝ)/200 := by
    rw [sub_pos, div_lt_one (by norm_num)]
    exact h200R
  have h2 : (1 - (x:ℝ)/200)^200 ≤ (Real.exp (x:ℝ))⁻¹ := by
    have h3 : Real.exp (x:ℝ) = (Real.exp ((x:ℝ)/200))^200 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h4 : (Real.exp ((x:ℝ)/200))^200 ≤ (1 / (1 - (x:ℝ)/200))^200 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 200
    have h5 : (1 / (1 - (x:ℝ)/200))^200 = (((1 - (x:ℝ)/200)^200)⁻¹) := by
      rw [div_pow, one_pow, one_div]
    have h6 : Real.exp (x:ℝ) ≤ (((1 - (x:ℝ)/200)^200)⁻¹) := by
      calc Real.exp (x:ℝ) = (Real.exp ((x:ℝ)/200))^200 := h3
        _ ≤ (1 / (1 - (x:ℝ)/200))^200 := h4
        _ = (((1 - (x:ℝ)/200)^200)⁻¹) := h5
    have hmul : (1 - (x:ℝ)/200)^200 * Real.exp (x:ℝ) ≤ 1 := by
      calc (1 - (x:ℝ)/200)^200 * Real.exp (x:ℝ)
          ≤ (1 - (x:ℝ)/200)^200 * (((1 - (x:ℝ)/200)^200)⁻¹) :=
            mul_le_mul_of_nonneg_left h6 (pow_pos hA 200).le
        _ = 1 := mul_inv_cancel₀ (pow_pos hA 200).ne'
    rw [← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hmul
  have hcast : (((1 - x/200)^200 : ℚ) : ℝ) = (1 - (x:ℝ)/200)^200 := by
    push_cast
    ring
  rw [hcast, Real.exp_neg]
  exact h2

/-! ## §5.2 The computable piecewise enclosure -/

/-- Upper rational bound for `exp(-x)`: `(1 + x/200)^(-200)`. -/
def expNegHiQ (x : ℚ) : ℚ := ((1 + x/200)^200)⁻¹

/-- Lower rational bound for `exp(-x)`: `(1 - x/200)^200` for `x < 200`,
and `0` beyond. -/
def expNegLoQ (x : ℚ) : ℚ := if x < 200 then (1 - x/200)^200 else 0

theorem expNegHiQ_sound (x : ℚ) (hx : 0 ≤ x) :
    Real.exp (-(x : ℝ)) ≤ (expNegHiQ x : ℝ) := by
  rw [expNegHiQ, Rat.cast_inv]
  exact bernoulli_upper x hx

theorem expNegLoQ_sound (x : ℚ) (hx : 0 ≤ x) :
    (expNegLoQ x : ℝ) ≤ Real.exp (-(x : ℝ)) := by
  by_cases h200 : x < 200
  · rw [expNegLoQ, if_pos h200]
    exact bernoulli_lower x hx h200
  · rw [expNegLoQ, if_neg h200]
    push_cast
    exact (Real.exp_pos _).le

/-- Upper rational bound for the two-sided tail `gaussTailAbs r`. -/
def tailHi (r : ℚ) : ℚ :=
  if r ≤ 4 then
    1 - 2 * invSqrtTwoPiLo * (taylorJQ 48 r - taylorEQ 48 r)
  else
    2 * invSqrtTwoPiHi * (expNegHiQ (r^2/2) / r)

/-- `(15/16)/r ≤ 1/r - 1/r³` for `r ≥ 4`. -/
theorem one_div_sub_inv_cube_ge (r : ℝ) (hr : 4 ≤ r) :
    (15/16 : ℝ)/r ≤ 1/r - 1/r^3 := by
  have hr0 : 0 < r := by linarith
  rw [div_le_iff₀ hr0]
  field_simp
  nlinarith

/-- Lower rational bound for the two-sided tail `gaussTailAbs r`.  The Regime B
branch uses the factored bound `(1/r)(1 - 1/r²) ≥ (15/16)/r` (`r ≥ 4`), so the
fixed-scale evaluation is a product of nonnegative factors only. -/
def tailLo (r : ℚ) : ℚ :=
  if r ≤ 4 then
    1 - 2 * invSqrtTwoPiHi * (taylorJQ 48 r + taylorEQ 48 r)
  else
    2 * invSqrtTwoPiLo * expNegLoQ (r^2/2) * ((15/16) / r)

/-! ## §5.3 The piecewise two-sided enclosure -/

/-- The tail as `2 c K(r)`, `K(r) = ∫_{Ioi r} exp(-t²/2)`. -/
theorem gaussTailAbs_eq_K (r : ℝ) (hr : 0 ≤ r) :
    gaussTailAbs r = 2 * (Real.sqrt (2*π))⁻¹ * ∫ t in Set.Ioi r, Real.exp (-(t^2)/2) := by
  have hIci : ∫ t in Set.Ici r, Real.exp (-(t^2)/2) = ∫ t in Set.Ioi r, Real.exp (-(t^2)/2) :=
    integral_Ici_eq_integral_Ioi' (by simp : volume ({r} : Set ℝ) = 0)
  rw [gaussTailAbs_eq r hr]
  have hdens : ∀ x : ℝ, gaussianPDFReal 0 1 x = (Real.sqrt (2*π))⁻¹ * Real.exp (-(x^2)/2) := by
    intro x
    rw [gaussianPDFReal_def]
    norm_num
  have h1 : ∫ x in Set.Ici r, gaussianPDFReal 0 1 x
      = (Real.sqrt (2*π))⁻¹ * ∫ x in Set.Ici r, Real.exp (-(x^2)/2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    exact hdens x
  rw [h1, hIci]
  ring

/-- **The piecewise two-sided enclosure** of `gaussTailAbs` at rational `r ≥ 0`. -/
theorem gaussTail_bounds (r : ℚ) (hr0 : 0 ≤ r) :
    (tailLo r : ℝ) ≤ gaussTailAbs (r : ℝ) ∧ gaussTailAbs (r : ℝ) ≤ (tailHi r : ℝ) := by
  have hr0R : (0:ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  by_cases hr4 : r ≤ 4
  · have h := gaussTail_bounds_A r hr0
    rw [tailLo, if_pos hr4, tailHi, if_pos hr4]
    exact h
  · push Not at hr4
    have hrR : (0:ℝ) < (r : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ) < 4) hr4.le
    have hr1Q : (1:ℚ) ≤ r := by linarith
    have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr1Q
    have hxcast : ((r^2/2 : ℚ) : ℝ) = (r:ℝ)^2/2 := by push_cast; ring
    have hK := gaussTailAbs_eq_K (r : ℝ) hr0R
    have hupper := tail_upper (r : ℝ) hrR
    have hlower := tail_lower (r : ℝ) hrR
    have hcLo := invSqrtTwoPiLo_le
    have hcHi := le_invSqrtTwoPiHi
    have hcLo0 : (0:ℝ) ≤ (invSqrtTwoPiLo : ℝ) := by norm_num [invSqrtTwoPiLo]
    have hcHi0 : (0:ℝ) ≤ (invSqrtTwoPiHi : ℝ) := by norm_num [invSqrtTwoPiHi]
    have hEhi := expNegHiQ_sound (r^2/2) (by positivity)
    have hElo := expNegLoQ_sound (r^2/2) (by positivity)
    rw [hxcast, ← neg_div] at hEhi hElo
    have hEhi_pos : (0:ℝ) < (expNegHiQ (r^2/2) : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) hEhi
    have hEhi0 : (0:ℝ) ≤ (expNegHiQ (r^2/2) : ℝ) := hEhi_pos.le
    have hfac : 0 ≤ 1/(r:ℝ) - 1/(r:ℝ)^3 := by
      have hr2 : (1:ℝ) ≤ (r:ℝ)^2 := by nlinarith
      have hdiff : 1/(r:ℝ) - 1/(r:ℝ)^3 = ((r:ℝ)^2 - 1)/(r:ℝ)^3 := by
        field_simp
      rw [hdiff]
      apply div_nonneg _ (by positivity)
      linarith
    have hneg4 : ¬ r ≤ 4 := not_le.mpr hr4
    have hLoEq : (tailLo r : ℝ)
        = 2 * ((invSqrtTwoPiLo : ℝ) *
            ((expNegLoQ (r^2/2) : ℝ) * ((15/16 : ℝ) / (r:ℝ)))) := by
      rw [tailLo, if_neg hneg4]
      push_cast
      ring
    have hHiEq : (tailHi r : ℝ)
        = 2 * ((invSqrtTwoPiHi : ℝ) * ((expNegHiQ (r^2/2) : ℝ) / (r:ℝ))) := by
      rw [tailHi, if_neg hneg4]
      push_cast
      ring
    constructor
    · rw [hLoEq, hK]
      have hfac15 : (15/16 : ℝ)/(r:ℝ) ≤ 1/(r:ℝ) - 1/(r:ℝ)^3 :=
        one_div_sub_inv_cube_ge (r:ℝ) (by exact_mod_cast hr4.le)
      have h1 : (expNegLoQ (r^2/2) : ℝ) * ((15/16 : ℝ)/(r:ℝ))
          ≤ Real.exp (-((r:ℝ)^2)/2) * (1/(r:ℝ) - 1/(r:ℝ)^3) :=
        mul_le_mul hElo hfac15 (by positivity) (Real.exp_pos _).le
      have h2 : Real.exp (-((r:ℝ)^2)/2) * (1/(r:ℝ) - 1/(r:ℝ)^3)
          ≤ ∫ t in Set.Ioi (r:ℝ), Real.exp (-(t^2)/2) := hlower
      have h1' : (invSqrtTwoPiLo : ℝ) *
            ((expNegLoQ (r^2/2) : ℝ) * ((15/16 : ℝ)/(r:ℝ)))
          ≤ (invSqrtTwoPiLo : ℝ) *
            (Real.exp (-((r:ℝ)^2)/2) * (1/(r:ℝ) - 1/(r:ℝ)^3)) :=
        mul_le_mul_of_nonneg_left h1 hcLo0
      have h2' : (invSqrtTwoPiLo : ℝ) *
            (Real.exp (-((r:ℝ)^2)/2) * (1/(r:ℝ) - 1/(r:ℝ)^3))
          ≤ (Real.sqrt (2*π))⁻¹ *
            (Real.exp (-((r:ℝ)^2)/2) * (1/(r:ℝ) - 1/(r:ℝ)^3)) :=
        mul_le_mul_of_nonneg_right hcLo
          (mul_nonneg (Real.exp_pos _).le (by linarith [hfac15]))
      have h3 : (Real.sqrt (2*π))⁻¹ *
            (Real.exp (-((r:ℝ)^2)/2) * (1/(r:ℝ) - 1/(r:ℝ)^3))
          ≤ (Real.sqrt (2*π))⁻¹ * ∫ t in Set.Ioi (r:ℝ), Real.exp (-(t^2)/2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · rw [hHiEq, hK]
      have h1 : Real.exp (-((r:ℝ)^2)/2) / (r:ℝ)
          ≤ (expNegHiQ (r^2/2) : ℝ) / (r:ℝ) :=
        div_le_div_of_nonneg_right hEhi hrR.le
      have h2 : ∫ t in Set.Ioi (r:ℝ), Real.exp (-(t^2)/2)
          ≤ (expNegHiQ (r^2/2) : ℝ) / (r:ℝ) :=
        hupper.trans h1
      have h3 : (Real.sqrt (2*π))⁻¹ * ∫ t in Set.Ioi (r:ℝ), Real.exp (-(t^2)/2)
          ≤ (invSqrtTwoPiHi : ℝ) * ((expNegHiQ (r^2/2) : ℝ) / (r:ℝ)) := by
        calc (Real.sqrt (2*π))⁻¹ * ∫ t in Set.Ioi (r:ℝ), Real.exp (-(t^2)/2)
            ≤ (Real.sqrt (2*π))⁻¹ * ((expNegHiQ (r^2/2) : ℝ) / (r:ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (invSqrtTwoPiHi : ℝ) * ((expNegHiQ (r^2/2) : ℝ) / (r:ℝ)) :=
              mul_le_mul_of_nonneg_right hcHi (div_nonneg hEhi0 hrR.le)
      linarith

/-! ## §5.4 The cell lemma -/

/-- `gaussTailAbs` is antitone. -/
theorem gaussTailAbs_anti {s t : ℝ} (hst : s ≤ t) : gaussTailAbs t ≤ gaussTailAbs s := by
  unfold gaussTailAbs
  exact measureReal_mono (fun x hx => le_trans hst hx) (by finiteness)

/-- **The cell lemma.**  For `0 ≤ a ≤ b`, `0 < θ`, and rational brackets
`rALo ≤ √(a/θ) ≤ rAHi`, `rBLo ≤ √(b/θ) ≤ rBHi`, the mass
`gaussTailAbs √(a/θ) - gaussTailAbs √(b/θ)` is bracketed by the piecewise
rational enclosure. -/
theorem gaussCell_bounds {a b θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hθ : 0 < θ)
    {rALo rAHi rBLo rBHi : ℚ}
    (hALo : (rALo : ℝ) ≤ Real.sqrt (a/θ)) (hAHi : Real.sqrt (a/θ) ≤ (rAHi : ℝ))
    (hBLo : (rBLo : ℝ) ≤ Real.sqrt (b/θ)) (hBHi : Real.sqrt (b/θ) ≤ (rBHi : ℝ))
    (hLo0 : 0 ≤ rALo) (hLo0' : 0 ≤ rBLo) :
    ((tailLo rAHi : ℚ) : ℝ) - ((tailHi rBLo : ℚ) : ℝ)
        ≤ gaussTailAbs (Real.sqrt (a/θ)) - gaussTailAbs (Real.sqrt (b/θ))
      ∧ gaussTailAbs (Real.sqrt (a/θ)) - gaussTailAbs (Real.sqrt (b/θ))
        ≤ ((tailHi rALo : ℚ) : ℝ) - ((tailLo rBHi : ℚ) : ℝ) := by
  have hsqA : 0 ≤ Real.sqrt (a/θ) := Real.sqrt_nonneg _
  have hsqB : 0 ≤ Real.sqrt (b/θ) := Real.sqrt_nonneg _
  have hAHi0 : (0:ℚ) ≤ rAHi := by
    have : (0:ℝ) ≤ (rAHi : ℝ) := le_trans hsqA hAHi
    exact_mod_cast this
  have hBHi0 : (0:ℚ) ≤ rBHi := by
    have : (0:ℝ) ≤ (rBHi : ℝ) := le_trans hsqB hBHi
    exact_mod_cast this
  obtain ⟨-, hALoT⟩ := gaussTail_bounds rALo hLo0
  obtain ⟨hAHiL, -⟩ := gaussTail_bounds rAHi hAHi0
  obtain ⟨-, hBLoT⟩ := gaussTail_bounds rBLo hLo0'
  obtain ⟨hBHiL, -⟩ := gaussTail_bounds rBHi hBHi0
  constructor
  · have h1 : (tailLo rAHi : ℝ) ≤ gaussTailAbs (Real.sqrt (a/θ)) :=
      hAHiL.trans (gaussTailAbs_anti hAHi)
    have h2 : gaussTailAbs (Real.sqrt (b/θ)) ≤ (tailHi rBLo : ℝ) :=
      (gaussTailAbs_anti hBLo).trans hBLoT
    linarith
  · have h1 : gaussTailAbs (Real.sqrt (a/θ)) ≤ (tailHi rALo : ℝ) :=
      (gaussTailAbs_anti hALo).trans hALoT
    have h2 : (tailLo rBHi : ℝ) ≤ gaussTailAbs (Real.sqrt (b/θ)) :=
      hBHiL.trans (gaussTailAbs_anti hBHi)
    linarith

end SteinGate
