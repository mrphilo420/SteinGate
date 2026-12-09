/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M6C: the saddle-point exchange and the sharp exponent

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.2–2.4; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** The counting event of `MassartCounting` runs over the integer levels
`k ≤ K`, where `K = n - ⌊nε⌋ - 1` is the last level with `u_K < 1`. To optimise the free
parameter `λ` we relax `k` to a real variable `x ∈ [0, K]` and apply Sion's minimax theorem to
`f = -massartG`:

`inf_x sup_λ (-g) = sup_λ inf_x (-g)`.

The two structural inputs are Le Boudec's single-crossing lemmas: `x ↦ g(x, λ)` is
quasi-concave and `λ ↦ g(x, λ)` is quasi-convex. This file supplies the boundary facts at
`x = 0` (where the single-crossing formula degenerates), the closed-interval version of the
`x` quasi-concavity, and the endpoint/floor arithmetic for `K`.

- `massartK` and its endpoint lemmas: `u_K < 1 ≤ u_k` for `k > K`.
- `neg_log_one_sub_gt_two_mul_sq`: `2 ε² < -log (1 - ε)`, via the series lower bound
  `Real.sum_range_le_log_div` at `x = ε/(2-ε)`.
- `massartG_zero_ge`, `exists_massartG_zero_le`: the `x = 0` boundary value is at most
  `-2 n ε²`.
- `massartG_quasiconcave_x_Icc`: `x ↦ g(x, λ)` is quasi-concave on `[0, K]`.

**Roadmap.**
- ✔ `massartK` — the last admissible level
- ✔ `massartK_cast`, `one_sub_massartU_massartK`, `massartK_lt_one`,
  `one_le_massartU_of_K_lt` — endpoint arithmetic
- ✔ `neg_log_one_sub_gt_two_mul_sq` — the numerical boundary inequality
- ✔ `massartG_zero_ge`, `exists_massartG_zero_le` — the `x = 0` boundary
- ✔ `massartG_quasiconcave_x_Icc` — quasi-concavity on the closed Sion interval
- ✔ `exists_lam_massartG_lt` — the Sion exchange on `[0, K] × (0, ∞)`: for every `η > 0`
  there is `λ > 0` with `g(k, λ) < -2 n ε² + η` for all `k ≤ K`
- ✔ the `η → 0` passage and the counting bound `q ≤ e^{-2nε²}` — in
  `SteinGate.MassartMartingale.MassartDKW` (`massart_counting_bound`)
-/
import SteinGate.MassartMartingale.MassartQuasiconvex
import SteinGate.MassartMartingale.MassartAtom
import SteinGate.MassartMartingale.MassartPinsker

open scoped NNReal ENNReal

namespace SteinGate
open MeasureTheory ProbabilityTheory

/-! ## Part 1: the last admissible level `K = n - ⌊nε⌋ - 1` -/

/-- The last integer level with `massartU n ε k < 1`, i.e. with `n - k > 0`. -/
noncomputable def massartK (n : ℕ) (ε : ℝ) : ℕ := n - ⌊(n : ℝ) * ε⌋₊ - 1

lemma floor_mul_le_self (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1) :
    ⌊(n : ℝ) * ε⌋₊ ≤ n := by
  have h1 : ((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * ε :=
    Nat.floor_le (mul_nonneg (by positivity) hε0)
  have h2 : (n : ℝ) * ε ≤ (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (n : ℝ))
  exact_mod_cast le_trans h1 h2

lemma floor_mul_add_one_le_self (n : ℕ) (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1) :
    ⌊(n : ℝ) * ε⌋₊ + 1 ≤ n := by
  have h1 : ((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * ε :=
    Nat.floor_le (mul_nonneg (by positivity) hε0)
  have h2 : (n : ℝ) * ε < (n : ℝ) := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have h3 : ((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt h1 h2
  have h4 : ⌊(n : ℝ) * ε⌋₊ < n := by exact_mod_cast h3
  omega

lemma massartK_cast {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ((massartK n ε : ℕ) : ℝ) = (n : ℝ) - ((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ) - 1 := by
  have h1 : ⌊(n : ℝ) * ε⌋₊ ≤ n := floor_mul_le_self n hε0 (le_of_lt hε1)
  have h2 : 1 ≤ n - ⌊(n : ℝ) * ε⌋₊ := by
    have := floor_mul_add_one_le_self n hn hε0 hε1
    omega
  unfold massartK
  rw [Nat.cast_sub h2, Nat.cast_sub h1]
  ring

lemma one_sub_massartU_massartK {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - massartU n ε (massartK n ε)
      = (((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ) + 1 - (n : ℝ) * ε) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold massartU
  rw [massartK_cast hn hε0 hε1]
  field_simp
  ring

lemma massartK_lt_one {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    massartU n ε (massartK n ε) < 1 := by
  have h := one_sub_massartU_massartK hn hε0 hε1
  have hpos : 0 < (((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ) + 1 - (n : ℝ) * ε) / (n : ℝ) := by
    apply div_pos _ (by positivity)
    have := Nat.lt_floor_add_one ((n : ℝ) * ε)
    linarith
  linarith

lemma one_le_massartU_of_K_lt {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {k : ℕ} (hk : massartK n ε < k) : 1 ≤ massartU n ε k := by
  have hfk : massartK n ε + 1 ≤ k := hk
  have hmono : massartU n ε (massartK n ε + 1) ≤ massartU n ε k := massartU_mono hn ε hfk
  have hval : massartU n ε (massartK n ε + 1)
      = ε + ((n : ℝ) - ((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ)) / (n : ℝ) := by
    unfold massartU
    have hc : ((massartK n ε + 1 : ℕ) : ℝ) = ((massartK n ε : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hc, massartK_cast hn hε0 hε1]
    ring
  rw [hval] at hmono
  have hfloor : ((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * ε :=
    Nat.floor_le (mul_nonneg (by positivity) hε0)
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hge : (1 : ℝ) ≤ ε + ((n : ℝ) - ((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ)) / (n : ℝ) := by
    have h : (1 : ℝ) - ε ≤ ((n : ℝ) - ((⌊(n : ℝ) * ε⌋₊ : ℕ) : ℝ)) / (n : ℝ) := by
      rw [le_div_iff₀ hn']
      nlinarith
    linarith
  linarith

/-! ## Part 2: the boundary `x = 0` -/

/-- The elementary inequality `2 ε² < -log (1 - ε)` on `(0, 1)`. -/
lemma neg_log_one_sub_gt_two_mul_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 * ε ^ 2 < -Real.log (1 - ε) := by
  set x : ℝ := ε / (2 - ε) with hxdef
  have hden : 0 < 2 - ε := by linarith
  have h1 : (1 : ℝ) - ε ≠ 0 := by linarith
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hx1 : x < 1 := by
    rw [hxdef, div_lt_one hden]
    linarith
  have h := Real.sum_range_le_log_div hx0 hx1 1
  norm_num at h
  have hratio : (1 + x) / (1 - x) = 1 / (1 - ε) := by
    rw [hxdef]
    have h2 : (2 : ℝ) - ε ≠ 0 := hden.ne'
    have h3 : (1 : ℝ) - ε / (2 - ε) ≠ 0 := by
      intro hc
      have he : ε / (2 - ε) = 1 := by linarith
      rw [div_eq_iff h2] at he
      linarith
    rw [div_eq_div_iff h3 h1]
    field_simp
    ring
  rw [hratio, Real.log_div one_ne_zero h1, Real.log_one] at h
  have h2 : 2 * ε ^ 2 < 2 * x := by
    rw [hxdef]
    rw [show (2 : ℝ) * (ε / (2 - ε)) = 2 * ε / (2 - ε) by ring]
    rw [lt_div_iff₀ hden]
    have hsq : 0 < (1 - ε) ^ 2 := by
      apply sq_pos_of_ne_zero
      linarith
    nlinarith [hsq]
  linarith

/-- At the left endpoint `x = 0`, `g(0, λ) = n log ((1+λ)/(1+λ/(1-ε)))`, and the ratio is at
least `1 - ε`. -/
lemma massartG_zero_ge {n ε lam : ℝ} (hn : 0 < n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : 0 < lam) : n * Real.log (1 - ε) ≤ massartG n ε 0 lam := by
  have hq : 0 < 1 - ε := by linarith
  have hden : 0 < 1 + lam / (1 - ε) := by
    have : 0 ≤ lam / (1 - ε) := le_of_lt (div_pos hlam hq)
    linarith
  have hnum : 0 < 1 + lam := by linarith
  have heq : (1 - ε) * (1 + lam / (1 - ε)) = (1 - ε) + lam := by
    field_simp
  have hratio : 1 - ε ≤ (1 + lam) / (1 + lam / (1 - ε)) := by
    rw [le_div_iff₀ hden, heq]
    linarith
  have hlog : Real.log (1 - ε) ≤
      Real.log ((1 + lam) / (1 + lam / (1 - ε))) := Real.log_le_log hq hratio
  have hmul : n * Real.log (1 - ε) ≤
      n * Real.log ((1 + lam) / (1 + lam / (1 - ε))) :=
    mul_le_mul_of_nonneg_left hlog hn.le
  have hg : massartG n ε 0 lam =
      n * Real.log ((1 + lam) / (1 + lam / (1 - ε))) := by
    unfold massartG
    rw [show 1 - ε - 0 / n = 1 - ε by norm_num, sub_zero,
      Real.log_div hnum.ne' hden.ne']
    ring
  rw [hg]
  exact hmul

/-- At the left endpoint `x = 0` some `λ > 0` reaches `-2 n ε²`. -/
lemma exists_massartG_zero_le {n ε : ℝ} (_hn : 0 < n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ lam : ℝ, 0 < lam ∧ massartG n ε 0 lam ≤ -2 * n * ε ^ 2 := by
  set q : ℝ := 1 - ε with hqdef
  set c : ℝ := Real.exp (-2 * ε ^ 2) with hcdef
  have hq : 0 < q := by rw [hqdef]; linarith
  have hcpos : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := by
    rw [hcdef, Real.exp_lt_one_iff]
    nlinarith
  have hcq : q < c := by
    rw [← Real.log_lt_log_iff hq hcpos, hcdef, Real.log_exp]
    have h := neg_log_one_sub_gt_two_mul_sq hε0 hε1
    rw [hqdef]
    linarith
  have hden : 0 < c / q - 1 := by
    rw [sub_pos, one_lt_div hq]
    exact hcq
  set lam : ℝ := (1 - c) / (c / q - 1) with hlamdef
  have hlam : 0 < lam := by
    rw [hlamdef]
    exact div_pos (by linarith) hden
  refine ⟨lam, hlam, ?_⟩
  have hden' : 0 < 1 + lam / q := by
    have : 0 ≤ lam / q := le_of_lt (div_pos hlam hq)
    linarith
  have hnum : 0 < 1 + lam := by linarith
  have hratio : (1 + lam) / (1 + lam / q) = c := by
    rw [div_eq_iff hden'.ne']
    rw [hlamdef]
    have hd : c / q - 1 ≠ 0 := ne_of_gt hden
    have hqne : q ≠ 0 := hq.ne'
    have hcq' : c - q ≠ 0 := by linarith
    field_simp
    ring
  have hg : massartG n ε 0 lam = n * Real.log ((1 + lam) / (1 + lam / q)) := by
    unfold massartG
    rw [show 1 - ε - 0 / n = q by rw [hqdef]; norm_num, sub_zero,
      Real.log_div hnum.ne' hden'.ne']
    ring
  rw [hg, hratio, hcdef, Real.log_exp]
  linarith

/-! ## Part 2b: sign flips and the degenerate level `x = 0` -/

/-- The pointwise negation of a quasi-concave function is quasi-convex. -/
lemma quasiconvexOn_neg_of_quasiconcaveOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : QuasiconcaveOn ℝ s f) : QuasiconvexOn ℝ s (fun x => -f x) := by
  rw [quasiconcaveOn_iff_min_le] at hf
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hf.2 hx hy ha hb hab
  have hmax : max (-f x) (-f y) = -min (f x) (f y) := by
    rcases le_total (f x) (f y) with hle | hle
    · rw [min_eq_left hle, max_eq_left (neg_le_neg hle)]
    · rw [min_eq_right hle, max_eq_right (neg_le_neg hle)]
  rw [hmax]
  linarith

/-- The pointwise negation of a quasi-convex function is quasi-concave. -/
lemma quasiconcaveOn_neg_of_quasiconvexOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : QuasiconvexOn ℝ s f) : QuasiconcaveOn ℝ s (fun x => -f x) := by
  rw [quasiconvexOn_iff_le_max] at hf
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hf.2 hx hy ha hb hab
  have hmin : min (-f x) (-f y) = -max (f x) (f y) := by
    rcases le_total (f x) (f y) with hle | hle
    · rw [max_eq_right hle, min_eq_right (neg_le_neg hle)]
    · rw [max_eq_left hle, min_eq_left (neg_le_neg hle)]
  rw [hmin]
  linarith

lemma quasiconcaveOn_singleton (f : ℝ → ℝ) (a : ℝ) : QuasiconcaveOn ℝ ({a} : Set ℝ) f := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_singleton a, ?_⟩
  intro x hx y hy c d hc hd hcd
  rw [Set.mem_singleton_iff] at hx hy
  have hxa : x = a := hx
  have hya : y = a := hy
  have hz : c • a + d • a = a := by
    rw [smul_eq_mul, smul_eq_mul]
    linear_combination a * hcd
  rw [hxa, hya, hz]
  exact min_le_left _ _

lemma quasiconvexOn_singleton (f : ℝ → ℝ) (a : ℝ) : QuasiconvexOn ℝ ({a} : Set ℝ) f := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_singleton a, ?_⟩
  intro x hx y hy c d hc hd hcd
  rw [Set.mem_singleton_iff] at hx hy
  have hxa : x = a := hx
  have hya : y = a := hy
  have hz : c • a + d • a = a := by
    rw [smul_eq_mul, smul_eq_mul]
    linear_combination a * hcd
  rw [hxa, hya, hz]
  exact le_max_left _ _

/-- At `x = 0` the map `λ ↦ g(0, λ)` is antitone on `(0, ∞)`. -/
lemma massartG_zero_antitoneOn {n ε : ℝ} (hn : 0 < n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    AntitoneOn (fun lam => massartG n ε 0 lam) (Set.Ioi (0 : ℝ)) := by
  have hr : 0 < 1 - ε - 0 / n := by
    rw [zero_div, sub_zero]
    linarith
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
  · exact (continuousOn_massartG_lam (x := 0) hr).mono
      (fun y hy => Set.mem_Ici.mpr (le_of_lt hy))
  · intro lam hlam
    rw [interior_Ioi] at hlam
    have hlam0 : (0 : ℝ) < lam := hlam
    have h1 : 1 + lam ≠ 0 := by positivity
    have hr' : 1 - ε - 0 / n ≠ 0 := by
      rw [zero_div, sub_zero]
      linarith
    have hrl : 1 - ε - 0 / n + lam ≠ 0 := by
      rw [zero_div, sub_zero]
      linarith
    have h := hasDerivAt_massartG_lam (n := n) (ε := ε) (x := 0) (lam := lam) h1 hr' hrl
    have hder : n / (1 + lam) - (n - 0) / (1 - ε - 0 / n + lam)
        = n / (1 + lam) - n / (1 - ε + lam) := by
      rw [zero_div, sub_zero]
      ring
    rw [hder] at h
    exact h.hasDerivWithinAt
  · intro lam hlam
    rw [interior_Ioi] at hlam
    have hlam0 : (0 : ℝ) < lam := hlam
    have hpos : (0 : ℝ) < 1 + lam := by linarith
    have hpos2 : (0 : ℝ) < 1 - ε + lam := by linarith
    have hcalc : n / (1 + lam) - n / (1 - ε + lam)
        = -(n * ε) / ((1 + lam) * (1 - ε + lam)) := by
      field_simp
      ring
    rw [hcalc]
    exact (div_neg_of_neg_of_pos (by nlinarith) (by positivity)).le

/-! ## Part 3: quasi-concavity on the closed Sion interval -/

/-- A function that is monotone on `[a, m]` and antitone on `[m, b]` is quasi-concave on
`[a, b]`. -/
lemma quasiconcaveOn_Icc_of_monotoneOn_of_antitoneOn {f : ℝ → ℝ} {a b m : ℝ}
    (_hab : a < b) (_ham : a ≤ m) (_hmb : m ≤ b)
    (hmono : MonotoneOn f (Set.Icc a m)) (hanti : AntitoneOn f (Set.Icc m b)) :
    QuasiconcaveOn ℝ (Set.Icc a b) f := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy c d hc hd hcd
  have hmain : ∀ {x y c d : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      0 ≤ c → 0 ≤ d → c + d = 1 → min (f x) (f y) ≤ f (c * x + d * y) := by
    intro x y c d hx hy hxy hc hd hcd
    have hzmem : c * x + d * y ∈ Set.Icc a b := convex_Icc a b hx hy hc hd hcd
    have hxz : x ≤ c * x + d * y := by
      have h : c * x + d * y - x = d * (y - x) := by linear_combination x * hcd
      have h2 : 0 ≤ d * (y - x) := mul_nonneg hd (sub_nonneg.mpr hxy)
      linarith
    have hzy : c * x + d * y ≤ y := by
      have h : y - (c * x + d * y) = c * (y - x) := by linear_combination (-y) * hcd
      have h2 : 0 ≤ c * (y - x) := mul_nonneg hc (sub_nonneg.mpr hxy)
      linarith
    by_cases hcase : c * x + d * y ≤ m
    · have hx_mem : x ∈ Set.Icc a m := ⟨hx.1, le_trans hxz hcase⟩
      have hz_mem : c * x + d * y ∈ Set.Icc a m := ⟨hzmem.1, hcase⟩
      exact le_trans (min_le_left _ _) (hmono hx_mem hz_mem hxz)
    · push Not at hcase
      have hz_mem : c * x + d * y ∈ Set.Icc m b := ⟨hcase.le, hzmem.2⟩
      have hy_mem : y ∈ Set.Icc m b := ⟨le_trans hcase.le hzy, hy.2⟩
      exact le_trans (min_le_right _ _) (hanti hz_mem hy_mem hzy)
  by_cases hxy : x ≤ y
  · exact hmain hx hy hxy hc hd hcd
  · push Not at hxy
    have h := hmain hy hx hxy.le hd hc (by linarith)
    rw [min_comm] at h
    rwa [show d * y + c * x = c * x + d * y by rw [add_comm]] at h

/-- `x ↦ massartG n ε x lam` is quasi-concave on any `[0, R]` with `R < n * (1 - ε)`. -/
theorem massartG_quasiconcave_x_Icc {n ε R : ℝ} (hn : 0 < n) (hε : 0 < ε) (hε1 : ε < 1)
    (_hR0 : 0 < R) (hRK : R < n * (1 - ε)) {lam : ℝ} (hlam : 0 < lam) :
    QuasiconcaveOn ℝ (Set.Icc (0 : ℝ) R) (fun x => massartG n ε x lam) := by
  set K := n * (1 - ε) with hKdef
  have hKpos : 0 < K := mul_pos hn (by linarith)
  have hαpos : 0 < ε / lam := div_pos hε hlam
  have hr_of : ∀ x ∈ Set.Icc (0 : ℝ) R, 0 < 1 - ε - x / n := by
    intro x hx
    have hK : 0 < n * (1 - ε) - x := by rw [← hKdef]; linarith [hx.2, hRK]
    have h : 1 - ε - x / n = (n * (1 - ε) - x) / n := by field_simp
    rw [h]; exact div_pos hK hn
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) R, HasDerivAt (fun x => massartG n ε x lam)
      (massartAuxH (ε / lam) (lam / (1 - ε - x / n))) x := by
    intro x hx
    have hK : 0 < n * (1 - ε) - x := by rw [← hKdef]; linarith [hx.2, hRK]
    have h := hasDerivAt_massartG_x hn hlam hK
    rw [massartG_deriv_x_eq hn hlam hK] at h
    exact h
  have hcont : ContinuousOn (fun x => massartG n ε x lam) (Set.Icc (0 : ℝ) R) := by
    have h : ContinuousOn (fun x => massartG n ε x lam) (Set.Ico 0 (n * (1 - ε))) :=
      continuousOn_massartG_x hn hlam
    exact h.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hRK⟩)
  rcases massartAuxH_sign_cases hαpos with hnonpos | ⟨t0, ht0pos, hpos, hneg⟩
  · have hanti : AntitoneOn (fun x => massartG n ε x lam) (Set.Icc (0 : ℝ) R) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R)
      · exact hcont
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x hx).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact hnonpos _ (div_pos hlam (hr_of x ⟨hx.1.le, hx.2.le⟩))
    exact hanti.quasiconcaveOn (convex_Icc 0 R)
  · set x0 := K - n * lam / t0 with hx0def
    have hx0ltK : x0 < K := by
      have hpos' : 0 < n * lam / t0 := div_pos (mul_pos hn hlam) ht0pos
      rw [hx0def]; linarith
    have hiff : ∀ x ∈ Set.Ioo 0 R, (lam / (1 - ε - x / n) < t0 ↔ x < x0) := by
      intro x hx
      have hr : 0 < 1 - ε - x / n := hr_of x ⟨hx.1.le, hx.2.le⟩
      have hrK : 1 - ε - x / n = (K - x) / n := by rw [hKdef]; field_simp
      have step : lam / (1 - ε - x / n) < t0 ↔ lam * n < t0 * (K - x) := by
        rw [div_lt_iff₀ hr, hrK, show t0 * ((K - x) / n) = t0 * (K - x) / n by ring,
          lt_div_iff₀ hn]
      rw [step, hx0def]
      constructor
      · intro h
        have h2 : n * lam / t0 < K - x := by
          rw [div_lt_iff₀ ht0pos]
          nlinarith
        linarith
      · intro h
        have h2 : n * lam / t0 < K - x := by linarith
        rw [div_lt_iff₀ ht0pos] at h2
        nlinarith
    have hiff' : ∀ x ∈ Set.Ioo 0 R, (t0 < lam / (1 - ε - x / n) ↔ x0 < x) := by
      intro x hx
      have hr : 0 < 1 - ε - x / n := hr_of x ⟨hx.1.le, hx.2.le⟩
      have hrK : 1 - ε - x / n = (K - x) / n := by rw [hKdef]; field_simp
      have step : t0 < lam / (1 - ε - x / n) ↔ t0 * (K - x) < lam * n := by
        rw [lt_div_iff₀ hr, hrK, show t0 * ((K - x) / n) = t0 * (K - x) / n by ring,
          div_lt_iff₀ hn]
      rw [step, hx0def]
      constructor
      · intro h
        have h2 : K - x < n * lam / t0 := by
          rw [lt_div_iff₀ ht0pos]
          nlinarith
        linarith
      · intro h
        have h2 : K - x < n * lam / t0 := by linarith
        rw [lt_div_iff₀ ht0pos] at h2
        nlinarith
    by_cases hx0pos : 0 < x0
    · by_cases hx0R : x0 < R
      · have hmono : MonotoneOn (fun x => massartG n ε x lam) (Set.Icc 0 x0) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x0)
          · exact hcont.mono (fun x hx => ⟨hx.1, le_trans hx.2 hx0R.le⟩)
          · intro x hx
            rw [interior_Icc] at hx
            exact (hderiv x ⟨hx.1, lt_trans hx.2 hx0R⟩).hasDerivWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            have hmem : x ∈ Set.Ioo 0 R := ⟨hx.1, lt_trans hx.2 hx0R⟩
            have hlt : lam / (1 - ε - x / n) < t0 := (hiff x hmem).mpr hx.2
            exact le_of_lt (hpos _ (div_pos hlam (hr_of x ⟨hmem.1.le, hmem.2.le⟩)) hlt)
        have hanti : AntitoneOn (fun x => massartG n ε x lam) (Set.Icc x0 R) := by
          apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x0 R)
          · exact hcont.mono (fun x hx => ⟨le_trans hx0pos.le hx.1, hx.2⟩)
          · intro x hx
            rw [interior_Icc] at hx
            exact (hderiv x ⟨lt_trans hx0pos hx.1, hx.2⟩).hasDerivWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            have hmem : x ∈ Set.Ioo 0 R := ⟨lt_trans hx0pos hx.1, hx.2⟩
            have hlt : t0 < lam / (1 - ε - x / n) := (hiff' x hmem).mpr hx.1
            exact (hneg _ hlt).le
        exact quasiconcaveOn_Icc_of_monotoneOn_of_antitoneOn (by linarith) hx0pos.le
          hx0R.le hmono hanti
      · push Not at hx0R
        have hmono : MonotoneOn (fun x => massartG n ε x lam) (Set.Icc 0 R) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 R)
          · exact hcont
          · intro x hx
            rw [interior_Icc] at hx
            exact (hderiv x hx).hasDerivWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            have hmem : x ∈ Set.Ioo 0 R := hx
            have hlt : x < x0 := lt_of_lt_of_le hx.2 hx0R
            have hlt' : lam / (1 - ε - x / n) < t0 := (hiff x hmem).mpr hlt
            exact le_of_lt (hpos _ (div_pos hlam (hr_of x ⟨hmem.1.le, hmem.2.le⟩)) hlt')
        exact hmono.quasiconcaveOn (convex_Icc 0 R)
    · push Not at hx0pos
      have hanti : AntitoneOn (fun x => massartG n ε x lam) (Set.Icc (0 : ℝ) R) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R)
        · exact hcont
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x hx).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hmem : x ∈ Set.Ioo 0 R := hx
          have hx0ltx : x0 < x := lt_of_le_of_lt hx0pos hx.1
          have hlt : t0 < lam / (1 - ε - x / n) := (hiff' x hmem).mpr hx0ltx
          exact (hneg _ hlt).le
      exact hanti.quasiconcaveOn (convex_Icc 0 R)

/-- The saddle-point exchange: for every `η > 0` there is `λ > 0` such that every integer
level `k ≤ K` satisfies `g(k, λ) < -2 n ε² + η`. -/
theorem exists_lam_massartG_lt {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ k : ℕ, k ≤ massartK n ε →
      massartG (n : ℝ) ε (k : ℝ) lam < -2 * (n : ℝ) * ε ^ 2 + η := by
  set N : ℝ := (n : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast hn
  set K : ℝ := (massartK n ε : ℝ) with hKdef
  have hKnonneg : 0 ≤ K := by rw [hKdef]; positivity
  have hKlt : K < N * (1 - ε) := by
    have hu := massartK_lt_one hn hε0.le hε1
    unfold massartU at hu
    rw [← hKdef, ← hN] at hu
    have h2 : K / N < 1 - ε := by linarith
    rw [div_lt_iff₀ hNpos] at h2
    linarith
  have hden : ∀ x ∈ Set.Icc (0 : ℝ) K, 0 < 1 - ε - x / N := by
    intro x hx
    have h : 1 - ε - x / N = (N * (1 - ε) - x) / N := by field_simp
    rw [h]
    exact div_pos (by linarith [hx.2]) hNpos
  have hX0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) K := ⟨le_refl 0, hKnonneg⟩
  have hY1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp
  have hcontX : ∀ lam ∈ Set.Ioi (0 : ℝ),
      ContinuousOn (fun x : ℝ => massartG N ε x lam) (Set.Icc 0 K) := by
    intro lam hlam
    have hc : ContinuousOn (fun x : ℝ => massartG N ε x lam) (Set.Ico 0 (N * (1 - ε))) :=
      continuousOn_massartG_x (n := N) (ε := ε) (lam := lam) hNpos hlam
    exact hc.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hKlt⟩)
  have hfy : ∀ lam ∈ Set.Ioi (0 : ℝ),
      LowerSemicontinuousOn (fun x : ℝ => -massartG N ε x lam) (Set.Icc 0 K) := by
    intro lam hlam
    exact ContinuousOn.lowerSemicontinuousOn (ContinuousOn.neg (hcontX lam hlam))
  have hfy' : ∀ lam ∈ Set.Ioi (0 : ℝ),
      QuasiconvexOn ℝ (Set.Icc 0 K) (fun x : ℝ => -massartG N ε x lam) := by
    intro lam hlam
    have hqc : QuasiconcaveOn ℝ (Set.Icc 0 K) (fun x : ℝ => massartG N ε x lam) := by
      rcases eq_or_lt_of_le hKnonneg with hK0 | hKpos
      · rw [← hK0, Set.Icc_self]
        exact quasiconcaveOn_singleton _ _
      · exact massartG_quasiconcave_x_Icc hNpos hε0 hε1 hKpos hKlt hlam
    exact quasiconvexOn_neg_of_quasiconcaveOn hqc
  have hfx : ∀ x ∈ Set.Icc (0 : ℝ) K,
      UpperSemicontinuousOn (fun lam : ℝ => -massartG N ε x lam) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hr : 0 < 1 - ε - x / N := hden x hx
    have hc : ContinuousOn (fun lam : ℝ => massartG N ε x lam) (Set.Ici (0 : ℝ)) :=
      continuousOn_massartG_lam (n := N) (ε := ε) (x := x) hr
    have hcY : ContinuousOn (fun lam : ℝ => massartG N ε x lam) (Set.Ioi (0 : ℝ)) :=
      hc.mono (fun y hy => Set.mem_Ici.mpr (le_of_lt hy))
    exact ContinuousOn.upperSemicontinuousOn (ContinuousOn.neg hcY)
  have hfx' : ∀ x ∈ Set.Icc (0 : ℝ) K,
      QuasiconcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun lam : ℝ => -massartG N ε x lam) := by
    intro x hx
    have hqv : QuasiconvexOn ℝ (Set.Ioi (0 : ℝ)) (fun lam : ℝ => massartG N ε x lam) := by
      rcases eq_or_lt_of_le hx.1 with hx0 | hxpos
      · rw [← hx0]
        exact (massartG_zero_antitoneOn hNpos hε0 hε1).quasiconvexOn (convex_Ioi (0 : ℝ))
      · have hxN : x < N := by nlinarith [hx.2, hKlt, mul_pos hNpos hε0]
        have hr : 0 < 1 - x / N - ε := by
          have := hden x hx
          linarith
        exact massartG_quasiconvex_lam hNpos hε0 hxpos hxN hr
    exact quasiconcaveOn_neg_of_quasiconvexOn hqv
  have hBddAbove : ∀ x ∈ Set.Icc (0 : ℝ) K,
      BddAbove ((fun lam => -massartG N ε x lam) '' Set.Ioi (0 : ℝ)) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hx0 | hxpos
    · refine ⟨-N * Real.log (1 - ε), ?_⟩
      rintro z ⟨y, hy, rfl⟩
      have hg := massartG_zero_ge (n := N) (ε := ε) hNpos hε0 hε1 hy
      have hx0' : x = 0 := hx0.symm
      rw [hx0']
      linarith
    · have hxN : x < N := by nlinarith [hx.2, hKlt, mul_pos hNpos hε0]
      have hr0 : 0 < 1 - x / N - ε := by
        have := hden x hx
        linarith
      have hr1 : 1 - x / N - ε < 1 := by
        have : 0 < x / N := div_pos hxpos hNpos
        linarith
      refine ⟨N * binKL (1 - x / N) (1 - x / N - ε), ?_⟩
      rintro z ⟨y, hy, rfl⟩
      have hg := massartG_ge_kl (n := N) (ε := ε) (x := x) hNpos hε0 hxpos hxN hr0 hr1 y hy
      linarith
  set sup_y : ℝ → ℝ := fun x => sSup ((fun lam => -massartG N ε x lam) '' Set.Ioi (0 : ℝ))
    with hsup_y_def
  have hsup_y : ∀ x ∈ Set.Icc (0 : ℝ) K,
      IsLUB ((fun lam => -massartG N ε x lam) '' Set.Ioi (0 : ℝ)) (sup_y x) := by
    intro x hx
    exact isLUB_csSup ⟨_, ⟨1, hY1, rfl⟩⟩ (hBddAbove x hx)
  have hsup_lower : ∀ x ∈ Set.Icc (0 : ℝ) K, 2 * N * ε ^ 2 ≤ sup_y x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hx0 | hxpos
    · obtain ⟨lam, hlam, hgl⟩ := exists_massartG_zero_le (n := N) (ε := ε) hNpos hε0 hε1
      have hmem : lam ∈ Set.Ioi (0 : ℝ) := hlam
      have hle : -massartG N ε x lam ≤ sSup ((fun lam => -massartG N ε x lam) '' Set.Ioi (0 : ℝ)) :=
        le_csSup (hBddAbove x hx) ⟨lam, hmem, rfl⟩
      have hx0' : x = 0 := hx0.symm
      rw [hx0'] at hle
      have hsp : sup_y x = sSup ((fun lam => -massartG N ε 0 lam) '' Set.Ioi (0 : ℝ)) := by
        rw [hsup_y_def, hx0']
      rw [hsp]
      linarith
    · have hxN : x < N := by nlinarith [hx.2, hKlt, mul_pos hNpos hε0]
      have hr0 : 0 < 1 - x / N - ε := by
        have := hden x hx
        linarith
      have hr1 : 1 - x / N - ε < 1 := by
        have : 0 < x / N := div_pos hxpos hNpos
        linarith
      have hp0 : 0 < 1 - x / N := by
        have : 0 < x / N := div_pos hxpos hNpos
        linarith
      have hp1 : 1 - x / N < 1 := by
        have : 0 < x / N := div_pos hxpos hNpos
        linarith
      have hlampos : 0 < ε * N / x := div_pos (mul_pos hε0 hNpos) hxpos
      have hmem : ε * N / x ∈ Set.Ioi (0 : ℝ) := hlampos
      have hle : -massartG N ε x (ε * N / x)
          ≤ sSup ((fun lam => -massartG N ε x lam) '' Set.Ioi (0 : ℝ)) :=
        le_csSup (hBddAbove x hx) ⟨ε * N / x, hmem, rfl⟩
      have hat := massartG_at_opt (n := N) (ε := ε) (x := x) hNpos hε0 hxpos hxN hr0 hr1
      have hpin := binKL_pinsker hp0 hp1 hr0 hr1
      have hdiff : (1 - x / N) - (1 - x / N - ε) = ε := by ring
      rw [hdiff] at hpin
      have hmul : N * (2 * ε ^ 2) ≤ N * binKL (1 - x / N) (1 - x / N - ε) :=
        mul_le_mul_of_nonneg_left hpin hNpos.le
      rw [hat] at hle
      linarith
  set inf_sup : ℝ := sInf (sup_y '' Set.Icc (0 : ℝ) K) with hinf_sup_def
  have hinf_sup : IsGLB (sup_y '' Set.Icc (0 : ℝ) K) inf_sup := by
    exact isGLB_csInf ⟨sup_y 0, ⟨0, hX0, rfl⟩⟩
      ⟨2 * N * ε ^ 2, by rintro z ⟨x, hx, rfl⟩; exact hsup_lower x hx⟩
  set inf_x : ℝ → ℝ := fun lam => sInf ((fun x => -massartG N ε x lam) '' Set.Icc (0 : ℝ) K)
    with hinf_x_def
  have hBddBelow_x : ∀ lam ∈ Set.Ioi (0 : ℝ),
      BddBelow ((fun x => -massartG N ε x lam) '' Set.Icc (0 : ℝ) K) := by
    intro lam hlam
    exact IsCompact.bddBelow_image isCompact_Icc (ContinuousOn.neg (hcontX lam hlam))
  have hinf_x : ∀ lam ∈ Set.Ioi (0 : ℝ),
      IsGLB ((fun x => -massartG N ε x lam) '' Set.Icc (0 : ℝ) K) (inf_x lam) := by
    intro lam hlam
    exact isGLB_csInf ⟨_, ⟨0, hX0, rfl⟩⟩ (hBddBelow_x lam hlam)
  set sup_inf : ℝ := sSup (inf_x '' Set.Ioi (0 : ℝ)) with hsup_inf_def
  have hBddAbove_infX : BddAbove (inf_x '' Set.Ioi (0 : ℝ)) := by
    refine ⟨-N * Real.log (1 - ε), ?_⟩
    rintro z ⟨lam, hlam, rfl⟩
    have hle : inf_x lam ≤ -massartG N ε 0 lam :=
      csInf_le (hBddBelow_x lam hlam) ⟨0, hX0, rfl⟩
    have hg := massartG_zero_ge (n := N) (ε := ε) hNpos hε0 hε1 hlam
    linarith
  have hsup_inf : IsLUB (inf_x '' Set.Ioi (0 : ℝ)) sup_inf := by
    exact isLUB_csSup ⟨_, ⟨1, hY1, rfl⟩⟩ hBddAbove_infX
  have hmin : inf_sup = sup_inf :=
    Sion.minimax ⟨0, hX0⟩ isCompact_Icc hfy hfy' (convex_Ioi (0 : ℝ)) hfx hfx'
      (convex_Icc 0 K) sup_y hsup_y inf_sup hinf_sup inf_x hinf_x sup_inf hsup_inf
  have hle : 2 * N * ε ^ 2 ≤ inf_sup :=
    le_csInf ⟨sup_y 0, ⟨0, hX0, rfl⟩⟩ (by rintro z ⟨x, hx, rfl⟩; exact hsup_lower x hx)
  have hlt : 2 * N * ε ^ 2 - η < sup_inf := by rw [← hmin]; linarith
  obtain ⟨z, hz, hzlt⟩ :=
    (lt_csSup_iff hBddAbove_infX ⟨_, ⟨1, hY1, rfl⟩⟩).mp hlt
  obtain ⟨lam, hlamY, rfl⟩ := hz
  refine ⟨lam, hlamY, ?_⟩
  intro k hk
  have hxk : ((k : ℝ)) ∈ Set.Icc (0 : ℝ) K := by
    refine ⟨by positivity, ?_⟩
    rw [hKdef]
    exact_mod_cast hk
  have hmem : -massartG N ε (k : ℝ) lam
      ∈ (fun x => -massartG N ε x lam) '' Set.Icc (0 : ℝ) K := ⟨(k : ℝ), hxk, rfl⟩
  have hle2 : inf_x lam ≤ -massartG N ε (k : ℝ) lam :=
    csInf_le (hBddBelow_x lam hlamY) hmem
  have hlt2 : 2 * N * ε ^ 2 - η < -massartG N ε (k : ℝ) lam := lt_of_lt_of_le hzlt hle2
  have : massartG N ε (k : ℝ) lam < -2 * N * ε ^ 2 + η := by linarith
  simpa [hN] using this

end SteinGate
