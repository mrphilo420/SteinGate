/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The both-fixed local punctured-box lemma at the exceptional point

Target.  Let `a₀` be a real root in `(0,1)` of the octic in `a₀²` (the critical coupling
`a_c*`).  Then for every `a y : ℝ` with
`a₀ ≤ a ≤ a₀ + 10⁻¹²`, `|y - 1| ≤ 10⁻¹²`, `(a,y) ≠ (a₀,1)`, and every `L ≥ 1`,
`Qboth (a : ℂ) (I * y) L ≠ 0`.

The proof is the both-fixed analogue of `LocalIndep.Qleft_ne_zero_local_punctured`; the
three-term decomposition is taken for the *shifted* sequence `m ↦ v_{3+m}/v₃`
(`n₀ = 3`), because at `n₀ = 0` the shifted first moment is not aligned with the sector of
the discriminant (see `local_both.py`).  The cubic, its small root `l₃`, `G = P'(l₃)`, the
deflated discriminant `δ` and `μ` are the same as in the left-fixed case; only `c₃` and `e`
change, and their rational-ball enclosures are in `LeeYangFixedEndBothLocalData`.

No `sorry`, no `native_decide`, no new axiom.  Trust base: `propext`, `Classical.choice`,
`Quot.sound`; kernel-checked rational arithmetic for the numerical certificates.
-/
import SteinGate.LeeYang.LeeYangFixedEndBothLocalData
import SteinGate.LeeYang.LeeYangFixedEndBothLocalIneq
import SteinGate.LeeYang.LeeYangFixedEndBothCoverTree

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SteinGate
namespace FixedEndCylinder
namespace LocalB

open Complex
open LocalBall
open LocalIndep

/-! ### The certificate -/

/-- The numerical certificate at a parameter point `(a,y)` for the shifted both-fixed sequence:
`v₂ ≠ 0`, `v₃ ≠ 0`, a third root `l₃` of the cubic, `P'(l₃) ≠ 0`, the enclosures of `μ`, `e`,
`l₃`, `c₃` needed by `final_ineqB`, and a square root `d` of the deflated discriminant in the
sector `3(Re d)² ≤ 5(Im d)²` with `Im d ≥ 0`. -/
structure LocalCertB (a y : ℝ) where
  /-- `v₂ = Qboth 3 ≠ 0` -/
  v2ne : vB (a : ℂ) (I * y) 2 ≠ 0
  /-- `v₃ = Qboth 4 ≠ 0` (the normalisation of the shifted sequence) -/
  v3ne : vB (a : ℂ) (I * y) 3 ≠ 0
  /-- the small root -/
  l3 : ℂ
  /-- `l₃` is a root of the cubic -/
  root : l3 ^ 3 - E1 (a : ℂ) (I * y) * l3 ^ 2 + E2 (a : ℂ) (I * y) * l3
    - E3 (a : ℂ) (I * y) = 0
  /-- `P'(l₃) ≠ 0` -/
  Gne : Gfun a y l3 ≠ 0
  /-- `|Re μ| ≤ 1/1000` -/
  mu_re : |(mufun a y l3).re| ≤ 1 / 1000
  /-- `Im μ ≥ 635/1000` -/
  mu_im : 635 / 1000 ≤ (mufun a y l3).im
  /-- `|Re e| ≤ 58/1000` -/
  e_re : |(efunB a y l3).re| ≤ 58 / 1000
  /-- `217/1000 ≤ Im e` -/
  e_im_lo : 217 / 1000 ≤ (efunB a y l3).im
  /-- `Im e ≤ 223/1000` -/
  e_im_hi : (efunB a y l3).im ≤ 223 / 1000
  /-- `|l₃| ≤ 31/1000` -/
  l3_ub : ‖l3‖ ≤ 31 / 1000
  /-- `|c₃| ≤ 1/50` -/
  c3_ub : ‖c3funB a y l3‖ ≤ 1 / 50
  /-- a square root of the deflated discriminant -/
  d : ℂ
  /-- `d² = δ` -/
  d_sq : d ^ 2 = deltafun a y l3
  /-- `d ≠ 0` -/
  d_ne : d ≠ 0
  /-- `Im d ≥ 0` -/
  d_im : 0 ≤ d.im
  /-- `d` lies in the sector `3 (Re d)² ≤ 5 (Im d)²` -/
  d_sector : 3 * d.re ^ 2 ≤ 5 * d.im ^ 2
  /-- `|d| ≤ 1/50` -/
  d_ub : ‖d‖ ≤ 1 / 50

namespace LocalCertB

/-- `m = ((E₁ + S) - c₃l₃)/(1 - c₃)`, the effective first moment of the dominant pair. -/
noncomputable def mB (a y : ℝ) (l : ℂ) : ℂ :=
  ((E1 (a : ℂ) (I * y) + Sfun a y) - c3funB a y l * l) / (1 - c3funB a y l)

lemma efunB_eq (a y : ℝ) (l : ℂ) : efunB a y l = mB a y l - mufun a y l := rfl

/-- **Reduction.**  A `LocalCertB a y` gives `Qboth a (I*y) L ≠ 0` for every `L ≥ 1`. -/
theorem Qboth_ne_zero {a y : ℝ} (h : LocalCertB a y) :
    ∀ L : ℕ, 1 ≤ L → Qboth (a : ℂ) (I * y) L ≠ 0 := by
  obtain ⟨hv2, hv3, l3, hroot, hGne, hmu_re, hmu_im, here, him1, him2, hl3ub, hc3ub,
    d, hd, hdne, hdim, hdsec, hdub⟩ := h
  obtain ⟨hord, hl3le, hK⟩ :=
    final_ineqB (mu := mufun a y l3) (e := efunB a y l3) (l3 := l3)
      (c3 := c3funB a y l3) (d := d) hmu_re hmu_im here him1 him2 hl3ub hc3ub
      hdne hdim hdsec hdub
  -- the shifted sequence `u m = v_{m+3}/v_3`
  set u : ℕ → ℂ := fun m => vB (a : ℂ) (I * y) (m + 3) / vB (a : ℂ) (I * y) 3 with hu
  have hrec : ∀ n : ℕ, u (n + 3) = E1 (a : ℂ) (I * y) * u (n + 2)
      - E2 (a : ℂ) (I * y) * u (n + 1) + E3 (a : ℂ) (I * y) * u n := by
    intro n
    have h := vB_rec (a : ℂ) (I * y) (n + 3)
    simp only [hu]
    rw [h]
    ring
  have hu0 : u 0 = 1 := by
    simp only [hu]
    exact div_self hv3
  have hu1 : u 1 = E1 (a : ℂ) (I * y) + Sfun a y := by
    simp only [hu, Sfun]
    ring
  have hu2 : u 2 = E1 (a : ℂ) (I * y) * u 1 - E2 (a : ℂ) (I * y) + Tfun a y := by
    simp only [hu, Tfun]
    ring
  have hdec := LocalAlg.decomp (E1 := E1 (a : ℂ) (I * y)) (E2 := E2 (a : ℂ) (I * y))
    (E3 := E3 (a : ℂ) (I * y)) (Sc := Sfun a y) (T0 := Tfun a y)
    (l3 := l3) (d := d) (u := u) hrec hu0 hu1 hu2 (by simpa using hroot)
    (by simpa [deltafun] using hd) hdne (by simpa [Gfun] using hGne)
  obtain ⟨c1, c2, hseq, hsum, hmom⟩ := hdec
  have hS : c1 + c2 = 1 - c3funB a y l3 := by
    have h := hsum
    simp only [c3funB, Gfun] at h ⊢
    linear_combination h
  have hP : c1 * (mufun a y l3 + d / 2) + c2 * (mufun a y l3 - d / 2)
      = E1 (a : ℂ) (I * y) + Sfun a y - c3funB a y l3 * l3 := by
    have h := hmom
    simp only [c3funB, Gfun, mufun] at h ⊢
    linear_combination h
  have hSpos : 0 < ‖1 - c3funB a y l3‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖c3funB a y l3‖ ≤ ‖1 - c3funB a y l3‖ := norm_sub_norm_le _ _
    rw [norm_one] at h1
    linarith
  have hSne : (1 : ℂ) - c3funB a y l3 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hSpos; exact lt_irrefl _ hSpos
  have hmul : (1 - c3funB a y l3) * mB a y l3
      = (E1 (a : ℂ) (I * y) + Sfun a y) - c3funB a y l3 * l3 := by
    unfold mB
    field_simp
  have hc1 : c1 * d = (1 - c3funB a y l3) * (efunB a y l3 + d / 2) := by
    have key : c1 * d = (c1 * (mufun a y l3 + d / 2) + c2 * (mufun a y l3 - d / 2))
        - (mufun a y l3 - d / 2) * (c1 + c2) := by ring
    rw [key, hP, hS, ← hmul, efunB_eq]
    ring
  have hc2 : c2 * d = (1 - c3funB a y l3) * (d / 2 - efunB a y l3) := by
    have key : c2 * d = (mufun a y l3 + d / 2) * (c1 + c2)
        - (c1 * (mufun a y l3 + d / 2) + c2 * (mufun a y l3 - d / 2)) := by ring
    rw [key, hP, hS, ← hmul, efunB_eq]
    ring
  have hn1 : ‖c1‖ * ‖d‖ = ‖1 - c3funB a y l3‖ * ‖efunB a y l3 + d / 2‖ := by
    rw [← norm_mul, hc1, norm_mul]
  have hn2 : ‖c2‖ * ‖d‖ = ‖1 - c3funB a y l3‖ * ‖efunB a y l3 - d / 2‖ := by
    rw [← norm_mul, hc2, norm_mul,
      show d / 2 - efunB a y l3 = -(efunB a y l3 - d / 2) from by ring, norm_neg]
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hdne
  have hc : ‖c2‖ + ‖c3funB a y l3‖ < ‖c1‖ := by
    have hc1eq : ‖c1‖ = ‖1 - c3funB a y l3‖ / ‖d‖ * ‖efunB a y l3 + d / 2‖ := by
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hdpos)]
      exact hn1
    have hc2eq : ‖c2‖ = ‖1 - c3funB a y l3‖ / ‖d‖ * ‖efunB a y l3 - d / 2‖ := by
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hdpos)]
      exact hn2
    rw [hc1eq, hc2eq]
    have hstep : ‖1 - c3funB a y l3‖ / ‖d‖ *
        (‖efunB a y l3 - d / 2‖ + ‖c3funB a y l3‖ / ‖1 - c3funB a y l3‖ * ‖d‖)
        < ‖1 - c3funB a y l3‖ / ‖d‖ * ‖efunB a y l3 + d / 2‖ := by
      apply mul_lt_mul_of_pos_left hK
      positivity
    have e : ‖1 - c3funB a y l3‖ / ‖d‖ *
        (‖efunB a y l3 - d / 2‖ + ‖c3funB a y l3‖ / ‖1 - c3funB a y l3‖ * ‖d‖)
        = ‖1 - c3funB a y l3‖ / ‖d‖ * ‖efunB a y l3 - d / 2‖ + ‖c3funB a y l3‖ := by
      field_simp
      try ring
    rw [e] at hstep
    linarith
  have hl1ne : mufun a y l3 + d / 2 ≠ 0 := by
    intro h0
    have hnorm : ‖mufun a y l3‖ ≤ ‖d / 2‖ := by
      have h1 := norm_sub_le (mufun a y l3 + d / 2) (d / 2)
      rw [show mufun a y l3 + d / 2 - d / 2 = mufun a y l3 by ring, h0, norm_zero,
        zero_add] at h1
      exact h1
    have him : 635 / 1000 ≤ ‖mufun a y l3‖ :=
      le_trans hmu_im (le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
    have hd2 : ‖d / 2‖ ≤ 1 / 100 := by
      rw [norm_div]; norm_num; linarith
    linarith
  intro L hL
  rcases lt_or_ge L 4 with hL4 | hL4
  · interval_cases L
    · have h1 : Qboth (a : ℂ) (I * y) 1 = 1 := by
        have := vB_zero (a : ℂ) (I * y); simpa [vB] using this
      rw [h1]; exact one_ne_zero
    · have h1 : Qboth (a : ℂ) (I * y) 2 = 1 := by
        have := vB_one (a : ℂ) (I * y); simpa [vB] using this
      rw [h1]; exact one_ne_zero
    · have h1 : Qboth (a : ℂ) (I * y) 3 = vB (a : ℂ) (I * y) 2 := by simp [vB]
      rw [h1]; exact hv2
  · obtain ⟨n, hn⟩ : ∃ n, L - 1 = n + 3 := ⟨L - 4, by omega⟩
    have hval : Qboth (a : ℂ) (I * y) L = vB (a : ℂ) (I * y) 3 * u n := by
      have h1 : Qboth (a : ℂ) (I * y) L = vB (a : ℂ) (I * y) (L - 1) := by
        simp [vB, Nat.sub_add_cancel hL]
      rw [h1, hn]
      simp only [hu]
      field_simp
    rw [hval]
    refine mul_ne_zero hv3 ?_
    rw [hseq n]
    exact three_term_ne_zero_le (c1 := c1) (c2 := c2) (c3 := c3funB a y l3)
      (l1 := mufun a y l3 + d / 2) (l2 := mufun a y l3 - d / 2) (l3 := l3)
      (le_of_lt hord) hl3le hc hl1ne

end LocalCertB

/-! ### The position of the critical coupling inside the grid cell -/

/-- `a_c* ≥ 863785056687024/10¹⁵` (the left end of the cover's exclusion tile). -/
lemma gridLoB_le_astar {a0 : ℝ} (h : IsACritical a0) : (gridLoB : ℝ) ≤ a0 := by
  obtain ⟨h0, h1, ho⟩ := h
  obtain ⟨hb1, hb2⟩ := octic_root_bounds (s := a0 ^ 2) (by positivity) ho
  have hs : a0 ^ 2 ∈ Set.Icc (0.746 : ℝ) 0.747 := ⟨by linarith, by linarith⟩
  have hmem0 : (gridLoB : ℝ) ^ 2 ∈ Set.Icc (0.746 : ℝ) 0.747 := by
    constructor
    · rw [gridLoB_cast]; norm_num
    · rw [gridLoB_cast]; norm_num
  have hneg : octic ((gridLoB : ℝ) ^ 2) < 0 := by
    rw [gridLoB_cast]
    unfold octic
    norm_num
  have hsq : (gridLoB : ℝ) ^ 2 < a0 ^ 2 := by
    rcases lt_trichotomy ((gridLoB : ℝ) ^ 2) (a0 ^ 2) with hlt | heq | hgt
    · exact hlt
    · rw [heq] at hneg
      linarith
    · have hmono := octic_strictMonoOn hs hmem0 hgt
      rw [ho] at hmono
      linarith
  have hgl : (0 : ℝ) ≤ gridLoB := by rw [gridLoB_cast]; norm_num
  nlinarith

/-- `a_c* ≤ 863785056687024/10¹⁵ + 10⁻¹⁶` (the right end plus the certified gap). -/
lemma astar_le_gridLoB_add {a0 : ℝ} (h : IsACritical a0) :
    a0 ≤ (gridLoB : ℝ) + 1 / 10000000000000000 := by
  obtain ⟨h0, h1, ho⟩ := h
  obtain ⟨hb1, hb2⟩ := octic_root_bounds (s := a0 ^ 2) (by positivity) ho
  have hs : a0 ^ 2 ∈ Set.Icc (0.746 : ℝ) 0.747 := ⟨by linarith, by linarith⟩
  have hmem0 : ((gridLoB : ℝ) + 1 / 10000000000000000) ^ 2 ∈ Set.Icc (0.746 : ℝ) 0.747 := by
    constructor
    · rw [gridLoB_cast]; norm_num
    · rw [gridLoB_cast]; norm_num
  have hpos : 0 < octic (((gridLoB : ℝ) + 1 / 10000000000000000) ^ 2) := by
    rw [gridLoB_cast]
    unfold octic
    norm_num
  have hsq : a0 ^ 2 < ((gridLoB : ℝ) + 1 / 10000000000000000) ^ 2 := by
    rcases lt_trichotomy (a0 ^ 2) (((gridLoB : ℝ) + 1 / 10000000000000000) ^ 2) with hlt | heq | hgt
    · exact hlt
    · rw [← heq] at hpos
      linarith
    · have hmono := octic_strictMonoOn hmem0 hs hgt
      rw [ho] at hmono
      linarith
  have hgl : (0 : ℝ) ≤ gridLoB := by rw [gridLoB_cast]; norm_num
  nlinarith

/-- Every critical coupling lies in the cover's exclusion `a`-interval `[lo, lo + 10⁻¹⁶]`. -/
lemma a0_memB {a0 : ℝ} (h : IsACritical a0) :
    (gridLoB : ℝ) ≤ a0 ∧ a0 ≤ (gridLoB : ℝ) + 1 / 10000000000000000 :=
  ⟨gridLoB_le_astar h, astar_le_gridLoB_add h⟩

/-! ### The kernel-checked nonzero certificates for `v₂` and `v₃` -/

/-- The `a`-box `[863785/10⁶, 863787/10⁶]`. -/
def Abox : CI := ⟨⟨863785 / 1000000, 863787 / 1000000⟩, ⟨0, 0⟩⟩
/-- The `z`-box `I·[1 - 10⁻⁶, 1 + 10⁻⁶]`. -/
def Zbox : CI := ⟨⟨0, 0⟩, ⟨1 - 1 / 1000000, 1 + 1 / 1000000⟩⟩

lemma Abox_mem {a : ℝ} (h1 : (863785 : ℝ) / 1000000 ≤ a) (h2 : a ≤ (863787 : ℝ) / 1000000) :
    Abox.Mem (a : ℂ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Abox] <;> linarith

lemma Zbox_mem {y : ℝ} (h : |y - 1| ≤ (1 : ℝ) / 1000000) : Zbox.Mem (I * (y : ℂ)) := by
  rw [abs_le] at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Zbox] <;> linarith

theorem v2nsq : 0 < (vTrip Abox Zbox 2).1.nsqLow := by decide +kernel
theorem v3nsq : 0 < (vTrip Abox Zbox 2).2.1.nsqLow := by decide +kernel

/-! ### Extraction of the two sequence-dependent ball bounds -/

section Extraction

variable {ar yr : ℝ} {l : ℂ}

lemma c3B_bound (h1 : (863785 : ℝ)/1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ)/1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ)/1000000) (hl : ‖l - I*((301507:ℝ)/10000000)‖ ≤ 1/100000) :
    ‖c3funB ar yr l - gc (((-7756:ℚ)/1000000000), ((-7195:ℚ)/1000000000))‖ ≤ 1/1000 := by
  have hmem := mem_benv3 (a := (ar:ℂ)) (y := (yr:ℂ)) (l := l) rfl rfl h1 h2 h3 hl
  have := Ex.chk_sound (env3 (ar:ℂ) (yr:ℂ) l) benv3 hmem c3b
    (((-7756:ℚ)/1000000000), ((-7195:ℚ)/1000000000)) (1/1000) chk_c3b
  rw [c3b_eval3] at this
  have hr : ((1/1000 : ℚ) : ℝ) = 1/1000 := by norm_num
  rwa [hr] at this

lemma eB_bound (h1 : (863785 : ℝ)/1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ)/1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ)/1000000) (hl : ‖l - I*((301507:ℝ)/10000000)‖ ≤ 1/100000) :
    ‖efunB ar yr l - gc (((556:ℚ)/10000), ((2198:ℚ)/10000))‖ ≤ 1/500 := by
  have hmem := mem_benv3 (a := (ar:ℂ)) (y := (yr:ℂ)) (l := l) rfl rfl h1 h2 h3 hl
  have := Ex.chk_sound (env3 (ar:ℂ) (yr:ℂ) l) benv3 hmem eb
    (((556:ℚ)/10000), ((2198:ℚ)/10000)) (1/500) chk_eb
  rw [eb_eval3] at this
  have hr : ((1/500 : ℚ) : ℝ) = 1/500 := by norm_num
  rwa [hr] at this

end Extraction

/-! ### The certificate exists on the punctured box -/

/-- **The certificate exists on the punctured box** (both-fixed, shifted by `n₀ = 3`). -/
theorem LocalCertB.of_box {a0 : ℝ} (hcrit : IsACritical a0) {a y : ℝ}
    (ha : a0 ≤ a) (ha2 : a ≤ a0 + 1/1000000000000) (hy : |y - 1| ≤ 1/1000000000000)
    (hne : (a, y) ≠ (a0, 1)) : Nonempty (LocalCertB a y) := by
  obtain ⟨ha0lo, ha0hi⟩ := a0_mem hcrit
  have hlo : (863785:ℝ)/1000000 ≤ a := le_trans ha0lo ha
  have hhi : a ≤ (863787:ℝ)/1000000 := by linarith
  have hy6 : |y - 1| ≤ (1 : ℝ)/1000000 := by
    have h : (1:ℝ)/1000000000000 ≤ 1/1000000 := by norm_num
    linarith
  have hoctic : 0 ≤ octic (a^2) := octic_sq_nonneg hcrit ha (by linarith)
  have h0a : 0 < a := lt_of_lt_of_le hcrit.1 ha
  have ha1 : a < 1 := by linarith
  have hypos : 0 < y := by rw [abs_le] at hy; linarith
  -- `v₂ ≠ 0` and `v₃ ≠ 0` on the box
  have hA : Abox.Mem (a : ℂ) := Abox_mem hlo hhi
  have hZ : Zbox.Mem (I * (y : ℂ)) := Zbox_mem hy6
  have hv2 : vB (a : ℂ) (I * y) 2 ≠ 0 := ne_zero_of_nsqLow (mem_vTrip hA hZ 2).1 v2nsq
  have hv3 : vB (a : ℂ) (I * y) 3 ≠ 0 := ne_zero_of_nsqLow (mem_vTrip hA hZ 2).2.1 v3nsq
  -- the small root
  have hP := P_bound (ar := a) (yr := y) hlo hhi hy6
  have hPd := Pd_bound (ar := a) (yr := y) hlo hhi hy6
  have hPdn : (1/3 : ℝ) ≤ ‖3*(I * ((301507 : ℂ)/10000000))^2
      - 2 * E1 (a:ℂ) (I*y) * (I * ((301507 : ℂ)/10000000)) + E2 (a:ℂ) (I*y)‖ := by
    have hgc : ‖gc (((-3675 : ℚ)/10000), (0:ℚ))‖ = 3675/10000 := by
      rw [show gc (((-3675:ℚ)/10000), (0:ℚ)) = ((-(3675/10000) : ℝ) : ℂ) by
        apply Complex.ext <;> simp [gc] <;> norm_num]
      rw [Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have h1 := norm_sub_norm_le (gc (((-3675 : ℚ)/10000), (0:ℚ)))
      (3*(I * ((301507 : ℂ)/10000000))^2 - 2 * E1 (a:ℂ) (I*y) * (I * ((301507 : ℂ)/10000000))
        + E2 (a:ℂ) (I*y))
    rw [norm_sub_rev] at h1
    linarith [hPd, h1, hgc]
  obtain ⟨l3, hroot, hclose⟩ := LocalAlg.exists_root_near (E1 (a:ℂ) (I*y)) (E2 (a:ℂ) (I*y))
    (E3 (a:ℂ) (I*y)) (I * ((301507 : ℂ)/10000000)) (ε := 1/1000000) (m := 1/3)
    (by norm_num) (by norm_num) hP hPdn
  have hclose' : ‖l3 - I*((301507:ℝ)/10000000)‖ ≤ 1/100000 := by
    refine le_trans hclose ?_
    have h : (3:ℝ) * (1/1000000) / (1/3) = 9/1000000 := by norm_num
    rw [h]
    norm_num
  have hl3n : ‖l3‖ ≤ 31/1000 := by
    have hx : ‖I*((301507:ℝ)/10000000)‖ ≤ 301507/10000000 := by
      rw [norm_mul]
      have hI : ‖(I : ℂ)‖ = 1 := by simp
      rw [hI, one_mul]
      have h : ((301507:ℝ)/10000000 : ℂ) = ((301507/10000000 : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    calc ‖l3‖ ≤ ‖l3 - I*((301507:ℝ)/10000000)‖ + ‖I*((301507:ℝ)/10000000)‖ := by
          have := norm_add_le (l3 - I*((301507:ℝ)/10000000)) (I*((301507:ℝ)/10000000))
          simpa using this
      _ ≤ 1/100000 + 301507/10000000 := by linarith
      _ ≤ 31/1000 := by norm_num
  -- `H` and the sector condition
  have hR := R_bound (ar := a) (yr := y) hlo hhi hy6
  obtain ⟨hRr1, hRr2⟩ := re_bounds hR
  obtain ⟨hRi1, hRi2⟩ := im_bounds hR
  have hRr1' : -(1/100) ≤ (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re := by simpa using hRr1
  have hRr2' : (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re ≤ 1/100 := by simpa using hRr2
  have hRi1' : 7863/1000 - 1/100 ≤ (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im := by simpa using hRi1
  have hRi2' : (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im ≤ 7863/1000 + 1/100 := by simpa using hRi2
  have hHre : -( |(Hfun a y).im| )/10 ≤ (Hfun a y).re := by
    rw [Hfun, re_H, im_H]
    have h4 : |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re| ≤ 1/100 := by
      rw [abs_le]; constructor <;> linarith
    have h3 : |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im| ≤ 7873/1000 := by
      rw [abs_le]; constructor <;> linarith
    have h5 : (y-1) * (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re ≥ -(|y-1| * (1/100)) := by
      have h6 : (y-1) * (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re
          ≥ -(|(y-1) * (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re|) := neg_abs_le _
      rw [abs_mul] at h6
      have h7 : |y-1| * |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re| ≤ |y-1| * (1/100) :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      linarith
    have h6 : |y-1| * (7853/1000) ≤ |y-1| * |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im| := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_pos (by linarith [hRi1'])]
      linarith
    have h7 : |(y-1) * (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im| = |y-1| * |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im| :=
      abs_mul _ _
    rw [h7]
    nlinarith [h3, h5, h6, abs_nonneg (y-1), hoctic]
  have hHne : Hfun a y ≠ 0 := by
    by_cases hy1 : y = 1
    · have hane : a ≠ a0 := by
        intro h; exact hne (by simp [h, hy1])
      have hlt : a0 < a := lt_of_le_of_ne ha (Ne.symm hane)
      have hmem0 : a0^2 ∈ Set.Icc (0.746:ℝ) 0.747 := by
        obtain ⟨hb1, hb2⟩ := octic_root_bounds (s := a0^2) (by positivity) hcrit.2.2
        constructor <;> linarith
      have hmem1 : a^2 ∈ Set.Icc (0.746:ℝ) 0.747 := by
        constructor
        · nlinarith [ha0lo, hcrit.1]
        · nlinarith
      have hsq : a0^2 < a^2 := by nlinarith
      have hlt2 := octic_strictMonoOn hmem0 hmem1 hsq
      rw [hcrit.2.2] at hlt2
      have hHval : Hfun a y = ((4 * octic (a^2) : ℝ) : ℂ) := by
        unfold Hfun
        rw [hy1]
        push_cast
        ring
      rw [hHval]
      simp only [Ne, Complex.ofReal_eq_zero]
      linarith
    · intro h0
      have h1 : (Hfun a y).im = 0 := by rw [h0]; simp
      rw [Hfun, im_H] at h1
      have h2 : (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im ≠ 0 := by linarith [hRi1']
      have h3 : y - 1 ≠ 0 := sub_ne_zero.2 hy1
      exact mul_ne_zero h3 h2 h1
  -- `G` bounds
  have hG := G_bound (ar := a) (yr := y) (l := l3) hlo hhi hy6 hclose'
  obtain ⟨hGr1, hGr2⟩ := re_bounds hG
  obtain ⟨hGi1, hGi2⟩ := im_bounds hG
  have hGr1' : -(3675/10000) - 1/1000 ≤ (Gfun a y l3).re := by
    have e : (Gfun a y l3).re = (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)).re := rfl
    rw [e]; linarith [hGr1]
  have hGr2' : (Gfun a y l3).re ≤ -(3675/10000) + 1/1000 := by
    have e : (Gfun a y l3).re = (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)).re := rfl
    rw [e]; linarith [hGr2]
  have hGi1' : -(1/1000) ≤ (Gfun a y l3).im := by
    have e : (Gfun a y l3).im = (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)).im := rfl
    rw [e]; linarith [hGi1]
  have hGi2' : (Gfun a y l3).im ≤ 1/1000 := by
    have e : (Gfun a y l3).im = (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)).im := rfl
    rw [e]; linarith [hGi2]
  have hGre : (Gfun a y l3).re < 0 := by linarith
  have hGim : |(Gfun a y l3).im| ≤ |(Gfun a y l3).re| / 100 := by
    have h1 : |(Gfun a y l3).re| = -(Gfun a y l3).re := abs_of_neg hGre
    rw [h1]
    have h2 : |(Gfun a y l3).im| ≤ 1/1000 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  -- `delta_sector`
  have hc0neg : (-(y^2*(1-a^2)^2) : ℝ) < 0 := by
    have h1 : 0 < 1 - a^2 := by nlinarith
    have hy2 : 0 < y^2 := pow_pos hypos 2
    have h12 : 0 < (1 - a^2)^2 := pow_pos h1 2
    have := mul_pos hy2 h12
    linarith
  obtain ⟨hδne, hδre⟩ := LocalAlg.delta_sector (δ := deltafun a y l3) (G := Gfun a y l3)
    (H := Hfun a y) (c0 := -(y^2*(1-a^2)^2)) hc0neg (delta_eq a y hroot) hGre hGim hHre hHne
  obtain ⟨d0, hd0⟩ := IsAlgClosed.exists_pow_nat_eq (deltafun a y l3) (n := 2) (by norm_num)
  obtain ⟨d, hdsq, hdim, hdsec, hdn⟩ := LocalAlg.sector hd0 hδre
  have hδb := delta_bound (ar := a) (yr := y) (l := l3) hlo hhi hy6 hclose'
  have hdn' : ‖d‖^2 ≤ 1/2500 := by rw [hdn]; simpa [deltafun] using hδb
  have hdub : ‖d‖ ≤ 1/50 := by
    have h : (‖d‖)^2 ≤ (1/50)^2 := by
      have : ((1:ℝ)/50)^2 = 1/2500 := by norm_num
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h
  -- `μ` bounds
  have hmu_re : |(mufun a y l3).re| ≤ 1/1000 := by
    have he : (mufun a y l3).re = ((1 - y^2) - l3.re)/2 := by
      unfold mufun
      rw [Complex.div_ofNat_re, Complex.sub_re, E1_re]
    have hlr : |l3.re| ≤ 1/100000 := by
      have h1 : |l3.re - 0| ≤ ‖l3 - I*((301507:ℝ)/10000000)‖ := by
        have := Complex.abs_re_le_norm (l3 - I*((301507:ℝ)/10000000))
        simpa using this
      simpa using le_trans h1 hclose'
    have hyb : |1 - y^2| ≤ 21/10000000 := by
      rw [abs_le] at hy6 ⊢
      constructor <;> nlinarith
    rw [he, abs_div]
    have h2 : |(1 - y^2) - l3.re| ≤ 21/10000000 + 1/100000 := by
      have := abs_sub (1 - y^2) l3.re
      linarith [abs_sub (1 - y^2) l3.re, hyb, hlr]
    have : |(1 - y^2) - l3.re| / 2 ≤ 1/1000 := by linarith
    simpa using this
  have hmu_im : 635/1000 ≤ (mufun a y l3).im := by
    have he : (mufun a y l3).im = (a^2*(1+a^2)*y - l3.im)/2 := by
      unfold mufun
      rw [Complex.div_ofNat_im, Complex.sub_im, E1_im]
    have hlr : l3.im ≤ 301507/10000000 + 1/100000 := by
      have h1 : |l3.im - (301507/10000000 : ℝ)| ≤ ‖l3 - I*((301507:ℝ)/10000000)‖ := by
        have := Complex.abs_im_le_norm (l3 - I*((301507:ℝ)/10000000))
        simpa using this
      have h2 : l3.im - 301507/10000000 ≤ 1/100000 := le_trans (le_abs_self _) (le_trans h1 hclose')
      linarith
    rw [he]
    have ha2 : (0.7461 : ℝ) ≤ a^2 := by nlinarith [ha0lo, hcrit.1]
    have hy99 : (0.999999 : ℝ) ≤ y := by rw [abs_le] at hy6; linarith
    have h1 : (1.7461 : ℝ) ≤ 1 + a^2 := by linarith
    have h2 : (0.7461 * 1.7461 : ℝ) ≤ a^2*(1+a^2) :=
      mul_le_mul ha2 h1 (by norm_num) (by positivity)
    have h3 : (0.7461 * 1.7461 * 0.999999 : ℝ) ≤ a^2*(1+a^2)*y := by
      calc (0.7461 * 1.7461 * 0.999999 : ℝ) = (0.7461 * 1.7461) * 0.999999 := by ring
        _ ≤ a^2*(1+a^2) * y := mul_le_mul h2 hy99 (by norm_num) (by positivity)
    have h4 : (0.635:ℝ) * 2 ≤ a^2*(1+a^2)*y - l3.im := by linarith
    linarith
  -- `e` bounds
  have hee := eB_bound (ar := a) (yr := y) (l := l3) hlo hhi hy6 hclose'
  have hEr := re_bounds hee
  have hEi := im_bounds hee
  have hEr1' : (556:ℝ)/10000 - 1/500 ≤ (efunB a y l3).re := by simpa using hEr.1
  have hEr2' : (efunB a y l3).re ≤ (556:ℝ)/10000 + 1/500 := by simpa using hEr.2
  have hEi1' : (2198:ℝ)/10000 - 1/500 ≤ (efunB a y l3).im := by simpa using hEi.1
  have hEi2' : (efunB a y l3).im ≤ (2198:ℝ)/10000 + 1/500 := by simpa using hEi.2
  -- `c₃` bound
  have hc3n : ‖c3funB a y l3‖ ≤ 1/50 := by
    have h1 := c3B_bound (ar := a) (yr := y) (l := l3) hlo hhi hy6 hclose'
    have h5 : (gnb (((-7756:ℚ)/1000000000), ((-7195:ℚ)/1000000000)) : ℝ)
        = 7756/1000000000 + 7195/1000000000 := by
      simp [gnb]
      norm_num
    have h4 := norm_le_of_mem h1
    rw [h5] at h4
    linarith
  have hdne : d ≠ 0 := by
    intro h0
    apply hδne
    rw [← hdsq, h0]
    simp
  have hGne : Gfun a y l3 ≠ 0 := by
    intro h0
    rw [h0] at hGre
    simp at hGre
  exact ⟨⟨hv2, hv3, l3, hroot, hGne, hmu_re, hmu_im,
    by rw [abs_le]; exact ⟨by linarith, by linarith⟩, by linarith, by linarith,
    hl3n, hc3n, d, hdsq, hdne, hdim, hdsec, hdub⟩⟩

/-- **The both-fixed local punctured-box lemma at the exceptional point** (unconditional).

Let `a0` be any real root in `(0,1)` of the octic in `a0²`.  Then for every `a y : ℝ` with
`a0 ≤ a ≤ a0 + 10⁻¹²`, `|y - 1| ≤ 10⁻¹²` and `(a,y) ≠ (a0,1)`, and every `L ≥ 1`,
`Qboth (a : ℂ) (I * y) L ≠ 0`.  The box is closed on all four sides; only the point
`(a0,1)` is removed. -/
theorem Qboth_ne_zero_local_punctured {a0 : ℝ} (hcrit : IsACritical a0) {a y : ℝ}
    (ha : a0 ≤ a) (ha2 : a ≤ a0 + 1/1000000000000) (hy : |y - 1| ≤ 1/1000000000000)
    (hne : (a, y) ≠ (a0, 1)) {L : ℕ} (hL : 1 ≤ L) :
    Qboth (a : ℂ) (I * y) L ≠ 0 := by
  obtain ⟨C⟩ := LocalCertB.of_box hcrit ha ha2 hy hne
  exact C.Qboth_ne_zero L hL

end LocalB
end FixedEndCylinder
end SteinGate
