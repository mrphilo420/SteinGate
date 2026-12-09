/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The one-dimensional sector operators `S_±` : explicit eigenpairs

`S_σ` (σ = ±1) is the integral operator on `[0,1]` with kernel `½ (min(a,t) + σ (a + t - 1)^+)`
(`S1 σ`).  Thesis Theorem "Decomposition", part (c).  Formalised here:

* `S1_formula` : closed form of `S_σ f(a)` from antiderivatives of `f` and of `t f(t)`.
* `S1_neg_eigen` : `S_- (√2 sin(kπ ·)) = (kπ)^{-2} √2 sin(kπ ·)` for odd `k`
  (eigenvalues `ν⁻_i = (π(2i-1))^{-2}`).
* `S1_pos_eigen` : if `ω > 0` satisfies `ω sin(ω/2) = 2 cos(ω/2)` (equivalently `ω tan(ω/2) = 2`)
  then `sin(ω(a - ½)) + sin(ω/2)` is an eigenfunction of `S_+` with eigenvalue `ω^{-2}`
  (eigenvalues `ν⁺_i`), and the eigenfunction is not identically zero.
* `positive_root_in_interval` : every positive root of the equation lies in an interval
  `(2π(i-1), 2π(i-1)+π)`, `i ≥ 1`; `exists_unique_root` : each such interval contains exactly one.

Not formalised: that these are *all* the non-zero eigenvalues of `S_±` (completeness of the
eigenfunctions), and the trace identities `Σ ν⁺_i = 3/8`.
-/
import Mathlib

open Real MeasureTheory intervalIntegral Set Filter Topology

namespace SteinGate

/-- The one-dimensional sector operator with kernel `½ (min(a,t) + σ (a+t-1)^+)`. -/
noncomputable def S1 (σ : ℝ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 / 2) * (min a t + σ * max 0 (a + t - 1)) * f t

theorem S1_formula (σ : ℝ) (f F1 F2 : ℝ → ℝ) (hf : Continuous f)
    (hF1 : ∀ t, HasDerivAt F1 (f t) t) (hF2 : ∀ t, HasDerivAt F2 (t * f t) t)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    S1 σ f a = (1 / 2) * ((F2 a - F2 0) + a * (F1 1 - F1 a)
        + σ * ((F2 1 - F2 (1 - a)) - (1 - a) * (F1 1 - F1 (1 - a)))) := by
  have hcont1 : Continuous (fun t : ℝ => t * f t) := continuous_id.mul hf
  have hA : ∫ t in (0 : ℝ)..a, t * f t = F2 a - F2 0 :=
    integral_eq_sub_of_hasDerivAt (fun t _ => hF2 t) (hcont1.intervalIntegrable _ _)
  have hB : ∫ t in a..1, f t = F1 1 - F1 a :=
    integral_eq_sub_of_hasDerivAt (fun t _ => hF1 t) (hf.intervalIntegrable _ _)
  have hC : ∫ t in (1 - a)..1, t * f t = F2 1 - F2 (1 - a) :=
    integral_eq_sub_of_hasDerivAt (fun t _ => hF2 t) (hcont1.intervalIntegrable _ _)
  have hD : ∫ t in (1 - a)..1, f t = F1 1 - F1 (1 - a) :=
    integral_eq_sub_of_hasDerivAt (fun t _ => hF1 t) (hf.intervalIntegrable _ _)
  have hcmin : Continuous (fun t : ℝ => min a t * f t) :=
    (continuous_const.min continuous_id).mul hf
  have hcpos : Continuous (fun t : ℝ => max 0 (a + t - 1) * f t) :=
    (continuous_const.max (by fun_prop)).mul hf
  have hmin : ∫ t in (0 : ℝ)..1, min a t * f t
      = (∫ t in (0 : ℝ)..a, t * f t) + a * ∫ t in a..1, f t := by
    rw [← integral_add_adjacent_intervals (hcmin.intervalIntegrable 0 a) (hcmin.intervalIntegrable a 1)]
    congr 1
    · refine integral_congr (fun t ht => ?_)
      rw [uIcc_of_le ha0] at ht
      simp only [min_eq_right ht.2]
    · rw [← intervalIntegral.integral_const_mul]
      refine integral_congr (fun t ht => ?_)
      rw [uIcc_of_le ha1] at ht
      simp only [min_eq_left ht.1]
  have hpos : ∫ t in (0 : ℝ)..1, max 0 (a + t - 1) * f t
      = (∫ t in (1 - a)..1, t * f t) - (1 - a) * ∫ t in (1 - a)..1, f t := by
    have hle : (0 : ℝ) ≤ 1 - a := by linarith
    have hle' : 1 - a ≤ 1 := by linarith
    rw [← integral_add_adjacent_intervals (hcpos.intervalIntegrable 0 (1 - a))
      (hcpos.intervalIntegrable (1 - a) 1)]
    have h0 : ∫ t in (0 : ℝ)..(1 - a), max 0 (a + t - 1) * f t = 0 := by
      have : ∫ t in (0 : ℝ)..(1 - a), max 0 (a + t - 1) * f t = ∫ t in (0 : ℝ)..(1 - a), (0 : ℝ) := by
        refine integral_congr (fun t ht => ?_)
        rw [uIcc_of_le hle] at ht
        simp only [max_eq_left (by linarith [ht.2] : a + t - 1 ≤ 0), zero_mul]
      rw [this]; simp
    rw [h0, zero_add, ← intervalIntegral.integral_const_mul, ← integral_sub (hcont1.intervalIntegrable _ _)
      ((hf.intervalIntegrable _ _).const_mul _)]
    refine integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hle'] at ht
    simp only [max_eq_right (by linarith [ht.1] : 0 ≤ a + t - 1)]
    ring
  unfold S1
  have hsplit : ∀ t : ℝ, (1 / 2) * (min a t + σ * max 0 (a + t - 1)) * f t
      = (1 / 2) * (min a t * f t) + (σ / 2) * (max 0 (a + t - 1) * f t) := fun t => by ring
  simp_rw [hsplit]
  rw [integral_add ((hcmin.intervalIntegrable 0 1).const_mul _)
    ((hcpos.intervalIntegrable 0 1).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hmin, hpos, hA, hB, hC, hD]
  ring

/-! ### The sector `S_-` -/

theorem S1_neg_eigen (k : ℕ) (hk : Odd k) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    S1 (-1) (fun t => Real.sqrt 2 * Real.sin (k * π * t)) a
      = (1 / (k * π) ^ 2) * (Real.sqrt 2 * Real.sin (k * π * a)) := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
    exact_mod_cast this
  set K : ℝ := (k : ℝ) * π with hK
  have hK0 : K ≠ 0 := mul_ne_zero hk0 Real.pi_ne_zero
  have hF1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(Real.sqrt 2) * Real.cos (K * t) / K)
      (Real.sqrt 2 * Real.sin (K * t)) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul K).cos.const_mul (-(Real.sqrt 2))).div_const K
    refine h.congr_deriv ?_
    rw [div_eq_iff hK0]
    simp only [id]
    ring
  have hF2 : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => Real.sqrt 2 * (-(t * Real.cos (K * t)) / K + Real.sin (K * t) / K ^ 2))
      (t * (Real.sqrt 2 * Real.sin (K * t))) t := by
    intro t
    have h1 := (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul K).cos)
    have h2 := ((hasDerivAt_id t).const_mul K).sin
    have h := (((h1.neg).div_const K).add (h2.div_const (K ^ 2))).const_mul (Real.sqrt 2)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rw [S1_formula (-1) (fun t => Real.sqrt 2 * Real.sin (K * t)) _ _ (by fun_prop) hF1 hF2 a ha0 ha1]
  have hcos : Real.cos K = -1 := by
    rw [hK, Real.cos_nat_mul_pi]; exact hk.neg_one_pow
  have hsin : Real.sin K = 0 := by rw [hK]; exact Real.sin_nat_mul_pi k
  have hc1 : Real.cos (K * (1 - a)) = -Real.cos (K * a) := by
    rw [mul_sub, mul_one, Real.cos_sub, hcos, hsin]; ring
  have hs1 : Real.sin (K * (1 - a)) = Real.sin (K * a) := by
    rw [mul_sub, mul_one, Real.sin_sub, hcos, hsin]; ring
  simp only [mul_zero, mul_one, Real.cos_zero, Real.sin_zero, hcos, hsin, hc1, hs1]
  field_simp
  ring

/-! ### The sector `S_+` -/

theorem S1_pos_eigen (ω : ℝ) (hω : 0 < ω) (hroot : ω * Real.sin (ω / 2) = 2 * Real.cos (ω / 2))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    S1 1 (fun t => Real.sin (ω * (t - 1 / 2)) + Real.sin (ω / 2)) a
      = (1 / ω ^ 2) * (Real.sin (ω * (a - 1 / 2)) + Real.sin (ω / 2)) := by
  have hω0 : ω ≠ 0 := hω.ne'
  set S : ℝ := Real.sin (ω / 2) with hS
  set Cc : ℝ := Real.cos (ω / 2) with hC
  have hin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ω * (t - 1 / 2)) ω t := fun t =>
    (((hasDerivAt_id t).sub_const (1 / 2)).const_mul ω).congr_deriv (by ring)
  have hF1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -Real.cos (ω * (t - 1 / 2)) / ω + S * t)
      (Real.sin (ω * (t - 1 / 2)) + S) t := by
    intro t
    have h := (((hin t).cos.neg).div_const ω).add ((hasDerivAt_id t).const_mul S)
    refine h.congr_deriv ?_
    field_simp
  have hF2 : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => -(t * Real.cos (ω * (t - 1 / 2))) / ω + Real.sin (ω * (t - 1 / 2)) / ω ^ 2
        + S * t ^ 2 / 2)
      (t * (Real.sin (ω * (t - 1 / 2)) + S)) t := by
    intro t
    have h1 := (hasDerivAt_id t).mul (hin t).cos
    have h2 := (hin t).sin
    have h3 := ((hasDerivAt_id t).pow 2).const_mul S
    have h := (((h1.neg).div_const ω).add (h2.div_const (ω ^ 2))).add (h3.div_const 2)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rw [S1_formula 1 (fun t => Real.sin (ω * (t - 1 / 2)) + S) _ _ (by fun_prop) hF1 hF2 a ha0 ha1]
  -- trigonometric values at 0, 1, 1 - a
  have e0c : Real.cos (ω * (0 - 1 / 2)) = Cc := by
    rw [hC, ← Real.cos_neg]; congr 1; ring
  have e0s : Real.sin (ω * (0 - 1 / 2)) = -S := by
    rw [hS, ← Real.sin_neg]; congr 1; ring
  have e1c : Real.cos (ω * (1 - 1 / 2)) = Cc := by rw [hC]; congr 1; ring
  have e1s : Real.sin (ω * (1 - 1 / 2)) = S := by rw [hS]; congr 1; ring
  have eac : Real.cos (ω * (1 - a - 1 / 2)) = Real.cos (ω * (a - 1 / 2)) := by
    rw [← Real.cos_neg]; congr 1; ring
  have eas : Real.sin (ω * (1 - a - 1 / 2)) = -Real.sin (ω * (a - 1 / 2)) := by
    rw [← Real.sin_neg]; congr 1; ring
  simp only [e0c, e0s, e1c, e1s, eac, eas]
  have hroot' : ω * S - 2 * Cc = 0 := by rw [hS, hC]; linarith
  rw [← sub_eq_zero]
  have hk : ∀ X : ℝ, X = a / (2 * ω) * (ω * S - 2 * Cc) → X = 0 := fun X h => by
    rw [h, hroot', mul_zero]
  apply hk
  field_simp
  ring

theorem S1_pos_eigenfunction_ne_zero (ω : ℝ) (hω : 0 < ω)
    (hroot : ω * Real.sin (ω / 2) = 2 * Real.cos (ω / 2)) :
    (Real.sin (ω * (1 - 1 / 2)) + Real.sin (ω / 2)) ≠ 0 := by
  have h1 : Real.sin (ω * (1 - 1 / 2)) = Real.sin (ω / 2) := by congr 1; ring
  rw [h1]
  intro h
  have hs : Real.sin (ω / 2) = 0 := by linarith
  have hc : Real.cos (ω / 2) = 0 := by
    rw [hs] at hroot; linarith
  have := Real.sin_sq_add_cos_sq (ω / 2)
  rw [hs, hc] at this
  norm_num at this

/-! ### The roots of `ω tan(ω/2) = 2` -/

/-- Reduction of the root equation to the shifted function
`g_m(x) = (x + π m) sin x - cos x` with `ω = 2 (x + π m)`. -/
lemma root_iff_g (m : ℕ) (x : ℝ) :
    (2 * (x + π * m)) * Real.sin ((2 * (x + π * m)) / 2)
        = 2 * Real.cos ((2 * (x + π * m)) / 2)
      ↔ (x + π * m) * Real.sin x - Real.cos x = 0 := by
  have h : (2 * (x + π * m)) / 2 = x + m * π := by ring
  rw [h, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
  have hne : ((-1 : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro h1
    have : (-1 : ℝ) ^ m * (2 * ((x + π * m) * Real.sin x - Real.cos x)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 hne
    · linarith
  · intro h1
    have : (2 * (x + π * m)) * ((-1 : ℝ) ^ m * Real.sin x) - 2 * ((-1 : ℝ) ^ m * Real.cos x)
        = (-1 : ℝ) ^ m * (2 * ((x + π * m) * Real.sin x - Real.cos x)) := by ring
    rw [h1] at this
    linarith

/-- **Every positive root of `ω sin(ω/2) = 2 cos(ω/2)` lies in an interval
`(2π m, 2π m + π)`** (`m = i - 1`, `i ≥ 1`). -/
theorem positive_root_in_interval (ω : ℝ) (hω : 0 < ω)
    (hroot : ω * Real.sin (ω / 2) = 2 * Real.cos (ω / 2)) :
    ∃ m : ℕ, 2 * π * m < ω ∧ ω < 2 * π * m + π := by
  have hpi := Real.pi_pos
  set m : ℕ := ⌊ω / (2 * π)⌋₊ with hm
  have h1 : (m : ℝ) ≤ ω / (2 * π) := Nat.floor_le (by positivity)
  have h2 : ω / (2 * π) < m + 1 := Nat.lt_floor_add_one _
  have h1' : 2 * π * m ≤ ω := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * π)).1 h1; linarith
  have h2' : ω < 2 * π * m + 2 * π := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * π)).1 h2; linarith
  set x : ℝ := ω / 2 - π * m with hx
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hxpi : x < π := by rw [hx]; linarith
  have hω' : ω = 2 * (x + π * m) := by rw [hx]; ring
  have hg : (x + π * m) * Real.sin x - Real.cos x = 0 := by
    rw [← root_iff_g m x, ← hω']; exact hroot
  refine ⟨m, ?_, ?_⟩
  · rcases hx0.lt_or_eq with hpos | hzero
    · rw [hω']; linarith
    · exfalso
      rw [← hzero] at hg
      simp at hg
  · by_contra hge
    push Not at hge
    have hxge : π / 2 ≤ x := by rw [hω'] at hge; linarith
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith) hxpi
    have hcos : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hxge (by linarith)
    have hpos : 0 < (x + π * m) := by
      have : 0 ≤ π * (m : ℝ) := by positivity
      linarith
    nlinarith [mul_pos hpos hsin]

/-- **Exactly one root in each interval** `(2π m, 2π m + π)`. -/
theorem exists_unique_root (m : ℕ) :
    ∃! ω : ℝ, ω ∈ Ioo (2 * π * m) (2 * π * m + π) ∧
      ω * Real.sin (ω / 2) = 2 * Real.cos (ω / 2) := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun x => (x + π * m) * Real.sin x - Real.cos x with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hg0 : g 0 < 0 := by simp [hg]
  have hm0 : 0 ≤ π * (m : ℝ) := by positivity
  have hgpi : 0 < g (π / 2) := by
    simp only [hg, Real.sin_pi_div_two, Real.cos_pi_div_two]
    linarith
  have hderiv : ∀ x : ℝ, HasDerivAt g (2 * Real.sin x + (x + π * m) * Real.cos x) x := by
    intro x
    have h := (((hasDerivAt_id x).add_const (π * m)).mul (Real.hasDerivAt_sin x)).sub
      (Real.hasDerivAt_cos x)
    refine h.congr_deriv ?_
    simp only [id]; ring
  have hmono : StrictMonoOn g (Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) hgc.continuousOn (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2.le⟩
    have : 0 ≤ (x + π * m) * Real.cos x := mul_nonneg (by linarith [hx.1]) hc
    linarith
  obtain ⟨x0, hx0, hgx0⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ π / 2)
    hgc.continuousOn (show (0 : ℝ) ∈ Icc (g 0) (g (π / 2)) from ⟨hg0.le, hgpi.le⟩)
  have hx0pos : 0 < x0 := by
    rcases hx0.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hgx0; linarith
  have hx0lt : x0 < π / 2 := by
    rcases hx0.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hgx0; linarith
  refine ⟨2 * (x0 + π * m), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · linarith
  · linarith
  · exact (root_iff_g m x0).2 hgx0
  · rintro ω ⟨⟨hl, hr⟩, hroot⟩
    set x : ℝ := ω / 2 - π * m with hx
    have hω' : ω = 2 * (x + π * m) := by rw [hx]; ring
    have hgx : g x = 0 := by
      have := (root_iff_g m x).1 (by rw [← hω']; exact hroot)
      exact this
    have hxmem : x ∈ Icc 0 (π / 2) := ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
    have : x = x0 := hmono.injOn hxmem hx0 (by rw [hgx, hgx0])
    rw [hω', this]

/-! ### Traces of the sector `S_-` -/

lemma odd_part_hasSum (p : ℕ) (L : ℝ) (h : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ p) L) :
    HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ p) (L - L / 2 ^ p) := by
  set f : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ p with hfdef
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b hab => by
    have : 2 * a + 1 = 2 * b + 1 := hab
    omega
  have hodd : Summable (fun k : ℕ => f (2 * k + 1)) := h.summable.comp_injective hinj
  have heq : (fun k : ℕ => f (2 * k)) = fun k : ℕ => 1 / 2 ^ p * f k := by
    funext k
    simp only [hfdef]
    push_cast
    rw [mul_pow, one_div_mul_one_div]
  have heven : HasSum (fun k : ℕ => f (2 * k)) (L / 2 ^ p) := by
    rw [heq]
    have h2 := h.mul_left (1 / 2 ^ p)
    have e2 : 1 / 2 ^ p * L = L / 2 ^ p := by ring
    rw [e2] at h2
    exact h2
  have hsum : HasSum f (L / 2 ^ p + ∑' k : ℕ, f (2 * k + 1)) := heven.even_add_odd hodd.hasSum
  have hL : L = L / 2 ^ p + ∑' k : ℕ, f (2 * k + 1) := h.unique hsum
  have hb : L - L / 2 ^ p = ∑' k : ℕ, f (2 * k + 1) := by linarith
  rw [hb]
  exact hodd.hasSum

/-- `Σ_{i ≥ 1} ν⁻_i = Σ_{i ≥ 1} (π (2i-1))^{-2} = 1/8`: the trace of `S_-`. -/
theorem hasSum_nu_minus : HasSum (fun k : ℕ => (1 : ℝ) / (π * (2 * k + 1)) ^ 2) (1 / 8) := by
  have h := (odd_part_hasSum 2 (π ^ 2 / 6) hasSum_zeta_two).mul_left (1 / π ^ 2)
  have hf : (fun k : ℕ => (1 : ℝ) / (π * (2 * k + 1)) ^ 2)
      = fun k : ℕ => 1 / π ^ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
    funext k
    push_cast
    rw [mul_pow, one_div_mul_one_div]
  have hv : (1 : ℝ) / π ^ 2 * (π ^ 2 / 6 - π ^ 2 / 6 / 2 ^ 2) = 1 / 8 := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  rw [hv] at h
  rw [hf]
  exact h

/-- `Σ_{i ≥ 1} (ν⁻_i)^2 = 1/96`: the second trace of `S_-` (thesis, `tr S_-^2 = 1/96`). -/
theorem hasSum_nu_minus_sq : HasSum (fun k : ℕ => (1 : ℝ) / (π * (2 * k + 1)) ^ 4) (1 / 96) := by
  have h := (odd_part_hasSum 4 (π ^ 4 / 90) hasSum_zeta_four).mul_left (1 / π ^ 4)
  have hf : (fun k : ℕ => (1 : ℝ) / (π * (2 * k + 1)) ^ 4)
      = fun k : ℕ => 1 / π ^ 4 * (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 4) := by
    funext k
    push_cast
    rw [mul_pow, one_div_mul_one_div]
  have hv : (1 : ℝ) / π ^ 4 * (π ^ 4 / 90 - π ^ 4 / 90 / 2 ^ 4) = 1 / 96 := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  rw [hv] at h
  rw [hf]
  exact h

end SteinGate

open SteinGate in
#print axioms S1_formula
open SteinGate in
#print axioms S1_neg_eigen
open SteinGate in
#print axioms S1_pos_eigen
open SteinGate in
#print axioms S1_pos_eigenfunction_ne_zero
open SteinGate in
#print axioms positive_root_in_interval
open SteinGate in
#print axioms exists_unique_root
open SteinGate in
#print axioms hasSum_nu_minus
open SteinGate in
#print axioms hasSum_nu_minus_sq
