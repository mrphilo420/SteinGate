/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The middle-link Chernoff sum vanishes as `n → ∞`

Closes the hardest sub-piece of Step H's Phase 2 (`OPEN_OBLIGATIONS.md` Obligation #11, "(H) —
what remains", step 2): for a fixed `k₀` (from Phase 1's `k₀`-choice) and `K = Kn n`
(`CvMKnSchedule.lean`'s `n^{2/3}` chaining-depth schedule), the middle-link Chernoff failure sum
`∑_{k₀≤k<Kn n} |H_{4^{k+1}}| · 4 · exp(−n(d/4^k)/32)` tends to `0` as `n → ∞`.

**Assembly.** `CvMMiddleLinkWorstTerm.lean`'s "count × worst-term" bound reduces the sum to `(Kn
n) · |H_{4^{Kn n}}| · 4 · exp(−n(d/4^{Kn n - 1})/32)`. Three bridging facts (`Kn_le_n`,
`cardBound_Kn_le`, `exp_Kn_le`) convert this into the explicit closed form `4^{d+1}·n^{1+2d/3}
·exp(−(d/8)·n^{1/3})` (`middleLink_worstTerm_bound`), which `CvMLittleOCbrt.lean`'s
`isLittleO_rpow_exp_cbrt_atTop` shows tends to `0` (`dominating_fn_tendsto_zero`). A final
`squeeze_zero'` (using `Kn_tendsto_atTop` to get past the small-`n` edge case where `Kn n < 1` or
`Kn n ≤ k₀`) closes `middleLink_sum_tendsto_zero`.
-/
import SteinGate.CvM.CvMKnSchedule
import SteinGate.CvM.CvMMiddleLinkWorstTerm
import SteinGate.CvM.CvMLittleOCbrt

namespace SteinGate

open Filter Topology Asymptotics Real

/-- **`Kn n ≤ n`** for `n ≥ 1` — a crude but sufficient bound (`Kn n` grows only logarithmically,
`n` linearly), letting the count factor of the worst-term bound be absorbed into a fixed power
of `n`. -/
theorem Kn_le_n (n : ℕ) (hn : 1 ≤ n) : (Kn n : ℝ) ≤ (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlogb_nonneg : (0:ℝ) ≤ Real.logb 4 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h1 : (Kn n : ℝ) ≤ (2/3:ℝ) * Real.logb 4 n := Nat.floor_le (by positivity)
  have hlog4 : (1:ℝ) < Real.log 4 := by
    have hexp1 : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9
      linarith
    have : Real.log (Real.exp 1) < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at this
  have hlogb_eq : Real.logb 4 n = Real.log n / Real.log 4 := rfl
  have hlogn_le : Real.log n ≤ (n:ℝ) - 1 := Real.log_le_sub_one_of_pos hn'
  have hlogb_le : Real.logb 4 n ≤ Real.log n := by
    rw [hlogb_eq]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.log_nonneg (show (1:ℝ) ≤ n from by exact_mod_cast hn)]
  linarith [h1, hlogb_le, hlogn_le]

/-- **`|H_{4^{Kn n}}| ≤ 4^d·n^{2d/3}`**, from `Kn_le`'s `4^{Kn n} ≤ n^{2/3}` bound. -/
theorem cardBound_Kn_le {d : ℕ} (n : ℕ) (hn : 1 ≤ n) :
    ((2 ^ d * (4 ^ (Kn n) + 1) ^ d : ℕ) : ℝ) ≤ (4:ℝ)^d * (n:ℝ)^(2*(d:ℝ)/3) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hKle := Kn_le n hn
  have hn23_ge1 : (1:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by
    apply Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hcard_le : (4:ℝ)^(Kn n) + 1 ≤ 2 * (n:ℝ)^(2/3:ℝ) := by linarith
  have hpow_le : ((4:ℝ)^(Kn n) + 1)^d ≤ (2 * (n:ℝ)^(2/3:ℝ))^d :=
    pow_le_pow_left₀ (by positivity) hcard_le d
  have heq : (2 * (n:ℝ)^(2/3:ℝ))^d = 2^d * (n:ℝ)^(2*(d:ℝ)/3) := by
    rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(2/3:ℝ)) d, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  calc ((2 ^ d * (4 ^ (Kn n) + 1) ^ d : ℕ) : ℝ)
      = (2:ℝ)^d * ((4:ℝ)^(Kn n) + 1)^d := by push_cast; ring
    _ ≤ (2:ℝ)^d * (2 * (n:ℝ)^(2/3:ℝ))^d := by gcongr
    _ = (2:ℝ)^d * (2^d * (n:ℝ)^(2*(d:ℝ)/3)) := by rw [heq]
    _ = (4:ℝ)^d * (n:ℝ)^(2*(d:ℝ)/3) := by
        rw [show (4:ℝ) = 2*2 from by norm_num, mul_pow]
        ring

/-- **`exp(−n(d/4^{Kn n -1})/32) ≤ exp(−(d/8)·n^{1/3})`**, from `4^{Kn n - 1} ≤ n^{2/3}/4`. -/
theorem exp_Kn_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (hn : 1 ≤ n) (hKge1 : 1 ≤ Kn n) :
    Real.exp (-(n:ℝ) * ((d:ℝ) / 4 ^ (Kn n - 1)) / 32) ≤ Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply Real.exp_le_exp.mpr
  have hKle := Kn_le n hn
  have h4pow_eq : (4:ℝ)^(Kn n) = 4 * (4:ℝ)^(Kn n - 1) := by
    conv_lhs => rw [show Kn n = (Kn n - 1) + 1 from by omega]
    rw [pow_succ]
    ring
  have h4pow1_le : (4:ℝ)^(Kn n - 1) ≤ (n:ℝ)^(2/3:ℝ) / 4 := by
    rw [h4pow_eq] at hKle
    linarith
  have h4pow1_pos : (0:ℝ) < (4:ℝ)^(Kn n - 1) := by positivity
  have hn23_pos : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
  have hkey : (d:ℝ) / 4^(Kn n - 1) ≥ (d:ℝ) * 4 / (n:ℝ)^(2/3:ℝ) := by
    rw [ge_iff_le, div_le_div_iff₀ (by positivity) h4pow1_pos]
    nlinarith [h4pow1_le, hd'.le]
  have hstep : -(n:ℝ) * ((d:ℝ) / 4 ^ (Kn n - 1)) / 32 ≤ -(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ) := by
    have hndiv : (n:ℝ) / (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(1/3:ℝ) := by
      have hstep' : (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(1:ℝ) := by
        rw [← Real.rpow_add hn']; norm_num
      rw [Real.rpow_one] at hstep'
      field_simp
      linarith [hstep']
    have hrhs_eq : (d:ℝ) * 4 / (n:ℝ)^(2/3:ℝ) * (n:ℝ) / 32 = (d:ℝ)/8 * (n:ℝ)^(1/3:ℝ) := by
      rw [show (d:ℝ)*4/(n:ℝ)^(2/3:ℝ)*(n:ℝ)/32 = (d:ℝ)*4*((n:ℝ)/(n:ℝ)^(2/3:ℝ))/32 from by ring]
      rw [hndiv]
      ring
    have hmul : (n:ℝ) * ((d:ℝ) / 4^(Kn n - 1)) ≥ (n:ℝ) * ((d:ℝ)*4/(n:ℝ)^(2/3:ℝ)) :=
      mul_le_mul_of_nonneg_left hkey hn'.le
    linarith [div_le_div_of_nonneg_right hmul (by norm_num : (0:ℝ) ≤ 32), hrhs_eq]
  linarith

/-- **The middle-link Chernoff worst-term bound, in explicit `n^s·exp(-c·n^{1/3})` form.** -/
theorem middleLink_worstTerm_bound {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (hn : 1 ≤ n) (hKge1 : 1 ≤ Kn n) :
    (Kn n : ℝ) * (((2 ^ d * (4 ^ (Kn n) + 1) ^ d : ℕ) : ℝ)
        * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ (Kn n - 1)) / 32)))
      ≤ (4:ℝ)^(d+1) * (n:ℝ)^(1 + 2*(d:ℝ)/3) * Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ)) := by
  have h1 := Kn_le_n n hn
  have h2 := cardBound_Kn_le (d := d) n hn
  have h3 := exp_Kn_le hd n hn hKge1
  have hKnn : (0:ℝ) ≤ (Kn n:ℝ) := Nat.cast_nonneg _
  have hcardpos : (0:ℝ) ≤ ((2 ^ d * (4 ^ (Kn n) + 1) ^ d : ℕ) : ℝ) := by positivity
  have hexppos : (0:ℝ) ≤ Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ (Kn n - 1)) / 32) := (Real.exp_pos _).le
  have hstep1 : (Kn n : ℝ) * (((2 ^ d * (4 ^ (Kn n) + 1) ^ d : ℕ) : ℝ)
        * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ (Kn n - 1)) / 32)))
      ≤ (n:ℝ) * ((4:ℝ)^d * (n:ℝ)^(2*(d:ℝ)/3)
        * (4 * Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ)))) := by
    apply mul_le_mul h1 ?_ (by positivity) (by exact_mod_cast Nat.zero_le n)
    apply mul_le_mul h2 ?_ (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left h3 (by norm_num)
  have heq : (n:ℝ) * ((4:ℝ)^d * (n:ℝ)^(2*(d:ℝ)/3)
        * (4 * Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ))))
      = (4:ℝ)^(d+1) * (n:ℝ)^(1 + 2*(d:ℝ)/3) * Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ)) := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hncomb : (n:ℝ) * (n:ℝ)^(2*(d:ℝ)/3) = (n:ℝ)^(1 + 2*(d:ℝ)/3) := by
      have : (n:ℝ)^(1:ℝ) * (n:ℝ)^(2*(d:ℝ)/3) = (n:ℝ)^(1 + 2*(d:ℝ)/3) :=
        (Real.rpow_add hn' 1 (2*(d:ℝ)/3)).symm
      rwa [Real.rpow_one] at this
    rw [pow_succ]
    rw [show (n:ℝ) * ((4:ℝ)^d * (n:ℝ)^(2*(d:ℝ)/3) * (4 * Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ))))
        = (4:ℝ)^d * 4 * ((n:ℝ) * (n:ℝ)^(2*(d:ℝ)/3)) * Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ))
        from by ring]
    rw [hncomb]
  linarith [hstep1, heq.le, heq.ge]

/-- **`4^{d+1}·n^{1+2d/3}·exp(-(d/8)·n^{1/3}) → 0`**, from `isLittleO_rpow_exp_cbrt_atTop`. -/
theorem dominating_fn_tendsto_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => (4:ℝ)^(d+1) * (n:ℝ)^(1 + 2*(d:ℝ)/3) * Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ)))
      atTop (𝓝 0) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hlo : (fun x : ℝ => x ^ (1 + 2*(d:ℝ)/3)) =o[atTop]
      (fun x : ℝ => Real.exp ((d:ℝ)/8 * x ^ (1/3:ℝ))) :=
    isLittleO_rpow_exp_cbrt_atTop (1 + 2*(d:ℝ)/3) (by positivity)
  have hlo' := hlo.tendsto_div_nhds_zero
  have heq : ∀ x : ℝ, x ^ (1 + 2*(d:ℝ)/3) / Real.exp ((d:ℝ)/8 * x ^ (1/3:ℝ))
      = x ^ (1 + 2*(d:ℝ)/3) * Real.exp (-(d:ℝ)/8 * x ^ (1/3:ℝ)) := by
    intro x
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  have hlo'' : Tendsto (fun x : ℝ => x ^ (1 + 2*(d:ℝ)/3) * Real.exp (-(d:ℝ)/8 * x ^ (1/3:ℝ)))
      atTop (𝓝 0) := by
    have := hlo'
    simp only [heq] at this
    exact this
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 := hlo''.comp h1
  have h3 := h2.const_mul ((4:ℝ)^(d+1))
  simp only [mul_zero] at h3
  convert h3 using 1
  ext n
  simp only [Function.comp]
  ring

/-- **The middle-link Chernoff sum vanishes as `n → ∞`**, for `K = Kn n`, `k₀` fixed. -/
theorem middleLink_sum_tendsto_zero {d : ℕ} (hd : 1 ≤ d) (k₀ : ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Ico k₀ (Kn n), ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
        * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))) atTop (𝓝 0) := by
  have hnn : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ ∑ k ∈ Finset.Ico k₀ (Kn n),
      ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)) := by
    filter_upwards with n
    apply Finset.sum_nonneg
    intro k _
    positivity
  have hbound : ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Ico k₀ (Kn n),
        ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
      ≤ (4:ℝ)^(d+1) * (n:ℝ)^(1 + 2*(d:ℝ)/3) * Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ)) := by
    have hev1 : ∀ᶠ n : ℕ in atTop, k₀ < Kn n :=
      Kn_tendsto_atTop.eventually_gt_atTop k₀
    have hev2 : ∀ᶠ n : ℕ in atTop, 1 ≤ Kn n :=
      Kn_tendsto_atTop.eventually_ge_atTop 1
    filter_upwards [eventually_ge_atTop 1, hev1, hev2] with n hn hKn hKge1
    calc ∑ k ∈ Finset.Ico k₀ (Kn n), ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
          * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
        ≤ (Kn n : ℝ) * (((2 ^ d * (4 ^ (Kn n) + 1) ^ d : ℕ) : ℝ)
            * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ (Kn n - 1)) / 32))) :=
          middleLink_sum_le_worst_term hKn
      _ ≤ (4:ℝ)^(d+1) * (n:ℝ)^(1 + 2*(d:ℝ)/3) * Real.exp (-(d:ℝ)/8 * (n:ℝ)^(1/3:ℝ)) :=
          middleLink_worstTerm_bound hd n hn hKge1
  exact squeeze_zero' hnn hbound (dominating_fn_tendsto_zero hd)

end SteinGate
