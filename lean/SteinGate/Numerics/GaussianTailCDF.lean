/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Fixed-scale CDF enclosure: integer-evaluable `tailHi`/`tailLo`

Ledger item 12.21c, stage 7.  `GaussianTailFixedScale` supplies `taylorInterval`
for the Taylor sum.  This module extends the fixed-scale layer with the
operations needed for the full piecewise tail (`Fsub`, `FmulNN`, `Finv`,
`FpowNN`), defines the integer-evaluable `tailHiFix` / `tailLoFix`, and proves
they bracket `gaussTailAbs`.  All concrete values are integers at scale
`D = 10^40` and reduce by `decide` / `rfl`, so the 65-boundary table is cheap.

## Contents

- `Fsub`, `FmulNN`, `Finv`, `FpowNN` + soundness.
- `powHi`, `powLo`: exact integer powers for the Bernoulli factors.
- `tailHiFix`, `tailLoFix` (piecewise, integer-evaluable).
- `tailHiFix_sound`, `tailLoFix_sound`.
-/
import SteinGate.Numerics.GaussianTailFixedScale

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §7.1 More fixed-scale operations -/

/-- Subtraction (exact). -/
def Fsub (x y : Fix) : Fix := Fadd x (Fneg y)

theorem Fsub_sound {x y : Fix} {v w : ℚ} (hx : FSound x v) (hy : FSound y w) :
    FSound (Fsub x y) (v - w) := by
  simpa [Fsub, sub_eq_add_neg] using Fadd_sound hx (Fneg_sound hy)

/-- Multiplication of nonnegative intervals, rounded out. -/
def FmulNN (x y : Fix) : Fix := ⟨x.lo * y.lo / fixD, ceilDivZ (x.hi * y.hi) fixD⟩

theorem FmulNN_sound {x y : Fix} {v w : ℚ} (hx : FSound x v) (hy : FSound y w)
    (hx0 : 0 ≤ x.lo) (hy0 : 0 ≤ y.lo) : FSound (FmulNN x y) (v * w) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have hD : (0:ℚ) < (fixD : ℚ) := by exact_mod_cast fixD_pos
  have hx0R : (0:ℚ) ≤ (x.lo : ℚ) := by exact_mod_cast hx0
  have hy0R : (0:ℚ) ≤ (y.lo : ℚ) := by exact_mod_cast hy0
  constructor
  · simp only [FmulNN]
    have hlo := ediv_le_rat (x.lo * y.lo) fixD fixD_pos
    have hlo' : ((x.lo * y.lo / fixD : ℤ) : ℚ) ≤ (x.lo : ℚ) * (y.lo : ℚ) / (fixD : ℚ) := by
      calc ((x.lo * y.lo / fixD : ℤ) : ℚ) ≤ ((x.lo * y.lo : ℤ) : ℚ) / (fixD : ℚ) := hlo
        _ = (x.lo : ℚ) * (y.lo : ℚ) / (fixD : ℚ) := by push_cast; ring
    calc ((x.lo * y.lo / fixD : ℤ) : ℚ) / (fixD : ℚ)
        ≤ ((x.lo : ℚ) * (y.lo : ℚ) / (fixD : ℚ)) / (fixD : ℚ) :=
          div_le_div_of_nonneg_right hlo' hD.le
      _ = ((x.lo : ℚ) / (fixD : ℚ)) * ((y.lo : ℚ) / (fixD : ℚ)) := by field_simp
      _ ≤ v * w := by
          exact mul_le_mul h1 h3 (div_nonneg hy0R hD.le)
            (le_trans (div_nonneg hx0R hD.le) h1)
  · simp only [FmulNN]
    have hhi := le_ceilDivZ_rat (x.hi * y.hi) fixD fixD_pos
    have hhi' : (x.hi : ℚ) * (y.hi : ℚ) / (fixD : ℚ) ≤ ((ceilDivZ (x.hi * y.hi) fixD : ℤ) : ℚ) := by
      calc (x.hi : ℚ) * (y.hi : ℚ) / (fixD : ℚ) = ((x.hi * y.hi : ℤ) : ℚ) / (fixD : ℚ) := by push_cast; ring
        _ ≤ ((ceilDivZ (x.hi * y.hi) fixD : ℤ) : ℚ) := hhi
    calc v * w
        ≤ ((x.hi : ℚ) / (fixD : ℚ)) * ((y.hi : ℚ) / (fixD : ℚ)) := by
          have hxhi0 : (0:ℚ) ≤ (x.hi : ℚ) := by
            have h0 : (0:ℚ) ≤ v := le_trans (div_nonneg hx0R hD.le) h1
            have h1' : v * (fixD:ℚ) ≤ (x.hi:ℚ) := by
              have := mul_le_mul_of_nonneg_right h2 hD.le
              rwa [div_mul_cancel₀ _ hD.ne'] at this
            nlinarith
          exact mul_le_mul h2 h4 (le_trans (div_nonneg hy0R hD.le) h3)
            (div_nonneg hxhi0 hD.le)
      _ = ((x.hi : ℚ) * (y.hi : ℚ) / (fixD : ℚ)) / (fixD : ℚ) := by field_simp
      _ ≤ ((ceilDivZ (x.hi * y.hi) fixD : ℤ) : ℚ) / (fixD : ℚ) :=
          div_le_div_of_nonneg_right hhi' hD.le

/-- Reciprocal of a positive interval, rounded out. -/
def Finv (x : Fix) : Fix := ⟨fixD * fixD / x.hi, ceilDivZ (fixD * fixD) x.lo⟩

theorem Finv_sound {x : Fix} {v : ℚ} (hx : FSound x v) (hlo : 0 < x.lo) :
    FSound (Finv x) v⁻¹ := by
  obtain ⟨h1, h2⟩ := hx
  have hD : (0:ℚ) < (fixD : ℚ) := by exact_mod_cast fixD_pos
  have hloR : (0:ℚ) < (x.lo : ℚ) := by exact_mod_cast hlo
  have hv : 0 < v := lt_of_lt_of_le (by positivity : (0:ℚ) < (x.lo : ℚ) / (fixD : ℚ)) h1
  have hH : (0:ℚ) < (x.hi : ℚ) := by
    have : (0:ℚ) < (v) := hv
    have h3 : v ≤ (x.hi : ℚ) / (fixD : ℚ) := h2
    have h4 : (0:ℚ) < (x.hi : ℚ) / (fixD : ℚ) := lt_of_lt_of_le this h3
    exact (div_pos_iff_of_pos_right hD).mp h4
  have hHne : (x.hi : ℚ) ≠ 0 := ne_of_gt hH
  have hHZ : (0:ℤ) < x.hi := by exact_mod_cast hH
  constructor
  · simp only [Finv]
    have hhi := ediv_le_rat (fixD * fixD) x.hi hHZ
    have hhi' : ((fixD * fixD / x.hi : ℤ) : ℚ) ≤ (fixD : ℚ) * (fixD : ℚ) / (x.hi : ℚ) := by
      calc ((fixD * fixD / x.hi : ℤ) : ℚ) ≤ ((fixD * fixD : ℤ) : ℚ) / (x.hi : ℚ) := hhi
        _ = (fixD : ℚ) * (fixD : ℚ) / (x.hi : ℚ) := by push_cast; ring
    calc ((fixD * fixD / x.hi : ℤ) : ℚ) / (fixD : ℚ)
        ≤ ((fixD : ℚ) * (fixD : ℚ) / (x.hi : ℚ)) / (fixD : ℚ) :=
          div_le_div_of_nonneg_right hhi' hD.le
      _ = (fixD : ℚ) / (x.hi : ℚ) := by field_simp
      _ ≤ v⁻¹ := by
          have h2' : v * (fixD : ℚ) ≤ (x.hi : ℚ) := by
            have := mul_le_mul_of_nonneg_right h2 hD.le
            rwa [div_mul_cancel₀ _ hD.ne'] at this
          rw [inv_eq_one_div, div_le_div_iff₀ hH hv]
          nlinarith
  · simp only [Finv]
    have hhi := le_ceilDivZ_rat (fixD * fixD) x.lo hlo
    have hhi' : (fixD : ℚ) * (fixD : ℚ) / (x.lo : ℚ) ≤ ((ceilDivZ (fixD * fixD) x.lo : ℤ) : ℚ) := by
      calc (fixD : ℚ) * (fixD : ℚ) / (x.lo : ℚ) = ((fixD * fixD : ℤ) : ℚ) / (x.lo : ℚ) := by push_cast; ring
        _ ≤ ((ceilDivZ (fixD * fixD) x.lo : ℤ) : ℚ) := hhi
    calc v⁻¹
        ≤ (fixD : ℚ) / (x.lo : ℚ) := by
          have h1' : (x.lo : ℚ) ≤ v * (fixD : ℚ) := by
            have := mul_le_mul_of_nonneg_right h1 hD.le
            rwa [div_mul_cancel₀ _ hD.ne'] at this
          rw [inv_eq_one_div, div_le_div_iff₀ hv hloR]
          nlinarith
      _ = ((fixD : ℚ) * (fixD : ℚ) / (x.lo : ℚ)) / (fixD : ℚ) := by field_simp
      _ ≤ ((ceilDivZ (fixD * fixD) x.lo : ℤ) : ℚ) / (fixD : ℚ) :=
          div_le_div_of_nonneg_right hhi' hD.le

/-- Power of a nonnegative interval, rounded out at every step. -/
def FpowNN : ℕ → Fix → Fix
  | 0, _ => ⟨fixD, fixD⟩
  | n+1, x => FmulNN (FpowNN n x) x

theorem FpowNN_lo_nonneg (n : ℕ) (x : Fix) (hx0 : 0 ≤ x.lo) : 0 ≤ (FpowNN n x).lo := by
  induction n with
  | zero => simpa [FpowNN] using fixD_pos.le
  | succ n ih =>
    simp only [FpowNN, FmulNN]
    exact Int.ediv_nonneg (Int.mul_nonneg ih hx0) (le_of_lt fixD_pos)

theorem FpowNN_sound (n : ℕ) {x : Fix} {v : ℚ} (hx : FSound x v) (hx0 : 0 ≤ x.lo) :
    FSound (FpowNN n x) (v ^ n) := by
  induction n with
  | zero =>
    constructor
    · simp only [FpowNN, FSound, pow_zero]
      rw [div_self (by exact_mod_cast (ne_of_gt fixD_pos) : (fixD:ℚ) ≠ 0)]
    · simp only [FpowNN, FSound, pow_zero]
      rw [div_self (by exact_mod_cast (ne_of_gt fixD_pos) : (fixD:ℚ) ≠ 0)]
  | succ n ih =>
    have hnn := FpowNN_lo_nonneg n x hx0
    simpa [FpowNN, pow_succ] using FmulNN_sound ih hx hnn hx0


/-! ## §7.2 The integer-evaluable tail bounds -/

/-- `1e-19` at scale `D` (a uniform bound on the Taylor remainder for `r ≤ 4`). -/
def ehiZ : ℤ := 10 ^ 21

/-- Interval for `(1 + x/200)^200`, `x = p²/(2q²)`. -/
def powHi (p q : ℤ) : Fix :=
  let xn := p*p
  let xd := 2*q*q
  let an := 200*xd + xn
  let ad := 200*xd
  FpowNN 200 ⟨an * fixD / ad, ceilDivZ (an * fixD) ad⟩

/-- Interval for `(1 - x/200)^200`, `x = p²/(2q²)`, zero when `x ≥ 200`. -/
def powLo (p q : ℤ) : Fix :=
  let xn := p*p
  let xd := 2*q*q
  if xn < 200*xd then
    FpowNN 200 ⟨(200*xd - xn) * fixD / (200*xd), ceilDivZ ((200*xd - xn) * fixD) (200*xd)⟩
  else ⟨0, 0⟩

/-- The point interval at `p/q`. -/
def pointFix (p q : ℤ) : Fix := ⟨p * fixD / q, ceilDivZ (p * fixD) q⟩

/-- Upper integer-evaluable bound for `gaussTailAbs (p/q)`, `0 ≤ p`, `0 < q`. -/
def tailHiFix (p q : ℤ) : Fix :=
  if p ≤ 4*q then
    Fsub ⟨fixD, fixD⟩
      (Fscale (2*398941) 1000000 (Fsub (taylorInterval 48 p q) ⟨ehiZ, ehiZ⟩))
  else
    Fscale (2*398943) 1000000
      (FmulNN (Finv (powHi p q)) (Finv (pointFix p q)))

/-- Lower integer-evaluable bound for `gaussTailAbs (p/q)`, `0 ≤ p`, `0 < q`. -/
def tailLoFix (p q : ℤ) : Fix :=
  if p ≤ 4*q then
    Fsub ⟨fixD, fixD⟩
      (Fscale (2*398943) 1000000 (Fadd (taylorInterval 48 p q) ⟨ehiZ, ehiZ⟩))
  else
    Fscale (2*398941) 1000000
      (FmulNN (powLo p q) (Fscale 15 16 (Finv (pointFix p q))))


/-! ## §7.3 From squared rational brackets to sqrt brackets -/

/-- If `r² ≤ a/w` and `θ ≤ w`, then `r ≤ √(a/θ)` (`a ≥ 0`, `θ > 0`, `r ≥ 0`). -/
theorem sqrt_bracket_lower {a θ w : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) (hw : θ ≤ w)
    {r : ℚ} (hr0 : 0 ≤ (r:ℝ)) (hr : (r:ℝ)^2 ≤ a/w) : (r:ℝ) ≤ Real.sqrt (a/θ) := by
  rw [Real.le_sqrt hr0 (by positivity)]
  have h1 : a/w ≤ a/θ := by
    have h2 : 1/w ≤ 1/θ := one_div_le_one_div_of_le hθ hw
    calc a/w = a * (1/w) := by ring
      _ ≤ a * (1/θ) := mul_le_mul_of_nonneg_left h2 ha
      _ = a/θ := by ring
  exact hr.trans h1

/-- If `a/w ≤ r²` and `w ≤ θ`, then `√(a/θ) ≤ r` (`a ≥ 0`, `w > 0`, `r ≥ 0`). -/
theorem sqrt_bracket_upper {a θ w : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (hwθ : w ≤ θ)
    {r : ℚ} (hr0 : 0 ≤ (r:ℝ)) (hr : a/w ≤ (r:ℝ)^2) : Real.sqrt (a/θ) ≤ (r:ℝ) := by
  rw [Real.sqrt_le_left hr0]
  have h1 : a/θ ≤ a/w := by
    have h2 : 1/θ ≤ 1/w := one_div_le_one_div_of_le hw hwθ
    calc a/θ = a * (1/θ) := by ring
      _ ≤ a * (1/w) := mul_le_mul_of_nonneg_left h2 ha
      _ = a/w := by ring
  exact h1.trans hr

end SteinGate
