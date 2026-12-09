/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The exceptional point `(a_c*, y = 1)` of the both-fixed 2×L cylinder

Both-fixed analogue of `LeeYangFixedEndExceptionalPoint`.  At `a = a_c*` (root of `octic (a²)`
in `(0,1)`) and `z = I`, the cubic `λ³ - E1 λ² + E2 λ - E3` has an exact double root
`p ≈ 0.6363` (with simple root `q ≈ 0.0302`).  Rotating by `(-I)^n` makes the recurrence real;
then `w n = (A + B n) pⁿ + C qⁿ` with

  `w₀ = 1`, `w₁ = -i`, `w₂ = -(1-a⁴) - 2a⁴ i`,
  `N = w₂ - 2p w₁ + p² w₀ = (p² - 1 + a⁴) + i(2p - 2a⁴)` (small: `|N| ≤ 0.169`),
  `C = N/(q-p)²`, `A = 1 - C`, `B = (w₁ - Cq)/p - A`,

and explicit rational enclosures give `n |B| > |A| + |C|` for `n ≥ 2`, while `n = 0, 1` are
direct.  Compare `local_both.py` (n₀ = 3 shifts the *local* analysis; the exceptional point
itself uses the unshifted sequence, since the first three terms are explicit).

Main results (no `sorry`, no `native_decide`, no new axiom):
* `Qboth_ne_zero_exceptional`: `IsACritical a → 1 ≤ L → Qboth a I L ≠ 0`;
* `Qboth_ne_zero_exceptional_y`: same with `z = I * ((1:ℝ):ℂ)`.
-/
import SteinGate.LeeYang.LeeYangFixedEndBothSeq
import SteinGate.LeeYang.LeeYangFixedEndExceptionalPoint

set_option maxHeartbeats 1600000

namespace SteinGate
namespace FixedEndCylinder
open Complex

/-! ### The rotated sequence and its recurrence -/

/-- `w n = (-I)^n Qboth a I (n+1)`: the rotation by `(-I)^n` that makes the recurrence real. -/
noncomputable def wseqB (a : ℝ) (n : ℕ) : ℂ := (-I) ^ n * Qboth (a : ℂ) I (n + 1)

lemma Qboth_rec (a z : ℂ) (n : ℕ) :
    Qboth a z (n + 4) = E1 a z * Qboth a z (n + 3) - E2 a z * Qboth a z (n + 2)
      + E3 a z * Qboth a z (n + 1) := by
  have h := vB_rec a z n
  simpa [vB] using h

lemma Qboth_eq_wseqB (a : ℝ) (n : ℕ) : Qboth (a : ℂ) I (n + 1) = I ^ n * wseqB a n := by
  unfold wseqB
  rw [← mul_assoc, ← mul_pow]
  simp

lemma wseqB_rec (a : ℝ) (n : ℕ) :
    wseqB a (n + 3) = (e1r (a ^ 2) : ℂ) * wseqB a (n + 2) - (e2r (a ^ 2) : ℂ) * wseqB a (n + 1)
      + (e3r (a ^ 2) : ℂ) * wseqB a n := by
  have key := Qboth_rec (a : ℂ) I n
  rw [E1_I, E2_I, E3_I] at key
  have k3 : Qboth (a : ℂ) I (n + 4) = I ^ (n + 3) * wseqB a (n + 3) := Qboth_eq_wseqB a (n + 3)
  have k2 : Qboth (a : ℂ) I (n + 3) = I ^ (n + 2) * wseqB a (n + 2) := Qboth_eq_wseqB a (n + 2)
  have k1 : Qboth (a : ℂ) I (n + 2) = I ^ (n + 1) * wseqB a (n + 1) := Qboth_eq_wseqB a (n + 1)
  have k0 : Qboth (a : ℂ) I (n + 1) = I ^ n * wseqB a n := Qboth_eq_wseqB a n
  rw [k3, k2, k1, k0] at key
  apply mul_left_cancel₀ (pow_ne_zero (n + 1) I_ne_zero)
  have hI : I ^ 2 = -1 := I_sq
  have h3 : I ^ 3 = -I := by rw [pow_succ, hI]; ring
  rw [pow_add, h3] at key
  rw [pow_add, pow_add, hI] at key
  rw [pow_add, pow_one]
  linear_combination (-1 : ℂ) * key

lemma wseqB_zero (a : ℝ) : wseqB a 0 = 1 := by
  have h : Qboth (a : ℂ) I 1 = 1 := by
    have := vB_zero (a : ℂ) I
    simpa [vB] using this
  simp [wseqB, h]

lemma wseqB_one (a : ℝ) : wseqB a 1 = -I := by
  have h : Qboth (a : ℂ) I 2 = 1 := by
    have := vB_one (a : ℂ) I
    simpa [vB] using this
  simp [wseqB, h]

lemma wseqB_two (a : ℝ) :
    wseqB a 2 = -((1 - a ^ 4 : ℝ) : ℂ) - ((2 * a ^ 4 : ℝ) : ℂ) * I := by
  have h3 : Qboth (a : ℂ) I (2 + 1) = 1 + 2 * (a : ℂ) ^ 4 * I + (a : ℂ) ^ 4 * I ^ 2 :=
    Qboth_three (a : ℂ) I
  have hIsq : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, I_sq]
  simp only [wseqB]
  rw [hIsq, h3, I_sq]
  push_cast
  ring

/-! ### The main computation -/

set_option maxHeartbeats 3200000 in
lemma wseqB_ne_zero {a : ℝ} (h : IsACritical a) (n : ℕ) : wseqB a n ≠ 0 := by
  obtain ⟨ha1, ha2⟩ := a_bounds h
  have ha0 : 0 < a := h.1
  have hs0 : 0 < a ^ 2 := by positivity
  obtain ⟨b1, b2⟩ := octic_root_bounds hs0 h.2.2
  obtain ⟨p, hp1, hp2, hQ', hQ⟩ := double_root hs0 h.2.2
  -- `a⁴ = (a²)²` bounds
  have ha4lo : (0.5566 : ℝ) ≤ a ^ 4 := by
    have h2 := mul_le_mul b1 b1 (by norm_num : (0:ℝ) ≤ 7461 / 10000) hs0.le
    have h4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rw [h4]; nlinarith
  have ha4hi : a ^ 4 ≤ (0.5569 : ℝ) := by
    have h2 := mul_le_mul b2 b2 hs0.le (by norm_num : (0:ℝ) ≤ 7462 / 10000)
    have h4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rw [h4]; nlinarith
  have hp0 : 0 < p := by linarith
  -- the simple root `q` and the identities
  set q : ℝ := e1r (a ^ 2) - 2 * p with hq
  have hq1 : 0 < q := by
    rw [hq]; unfold e1r; nlinarith
  have hq2 : q ≤ 4 / 100 := by
    rw [hq]; unfold e1r; nlinarith
  have hpqlo : (59 / 100 : ℝ) ≤ p - q := by
    rw [hq]; unfold e1r; nlinarith
  have hpqhi : p - q ≤ 62 / 100 := by
    rw [hq]; unfold e1r; nlinarith
  have he2 : e2r (a ^ 2) = p ^ 2 + 2 * p * q := by rw [hq]; linear_combination hQ'
  have he3 : e3r (a ^ 2) = p ^ 2 * q := by
    rw [hq]; linear_combination (-1 : ℝ) * hQ + p * hQ'
  have hrec : ∀ n, wseqB a (n + 3) = (2 * (p : ℂ) + q) * wseqB a (n + 2)
      - ((p : ℂ) ^ 2 + 2 * p * q) * wseqB a (n + 1) + ((p : ℂ) ^ 2 * q) * wseqB a n := by
    intro n
    rw [wseqB_rec, he2, he3]
    have : ((e1r (a ^ 2) : ℝ) : ℂ) = 2 * p + q := by rw [hq]; push_cast; ring
    rw [this]; push_cast; ring
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [wseqB_zero]; exact one_ne_zero
    · rw [wseqB_one]
      intro h0
      have := congrArg Complex.im h0
      simp [Complex.neg_im, Complex.I_im, Complex.zero_im] at this
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hpq : (p : ℂ) ≠ q := by
    intro h'
    have : p = q := by exact_mod_cast h'
    linarith
  have hcl := jordan_closed_form hrec hpC hpq n
  set N : ℂ := wseqB a 2 - 2 * (p : ℂ) * wseqB a 1 + (p : ℂ) ^ 2 * wseqB a 0 with hN
  set C : ℂ := N / ((q : ℂ) - p) ^ 2 with hC
  -- `|N| ≤ 169/1000`
  have hNform : N = ((p ^ 2 - 1 + a ^ 4 : ℝ) : ℂ) + ((2 * p - 2 * a ^ 4 : ℝ) : ℂ) * I := by
    rw [hN, wseqB_zero, wseqB_one, wseqB_two]
    push_cast
    ring
  have hp2lo : (634 / 1000 : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by norm_num) hp1 2
  have hp2hi : p ^ 2 ≤ (638 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hp2 2
  have hNre : |N.re| ≤ 42 / 1000 := by
    rw [hNform]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [abs_le]
    constructor <;> linarith
  have hNim : |N.im| ≤ 163 / 1000 := by
    rw [hNform]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    rw [abs_le]
    constructor <;> linarith
  have hNn : ‖N‖ ≤ 169 / 1000 := by
    have h1 : ‖N‖ ^ 2 = N.re ^ 2 + N.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : N.re ^ 2 ≤ (42 / 1000) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hNre 2
    have h3 : N.im ^ 2 ≤ (163 / 1000) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hNim 2
    have h4 : ‖N‖ ^ 2 ≤ (169 / 1000) ^ 2 := by
      rw [h1]
      exact le_trans (add_le_add h2 h3) (by norm_num)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h4
  -- `C`, `A`, `B` bounds
  have hpq2 : (34 / 100 : ℝ) ≤ (p - q) ^ 2 := by nlinarith
  have hD : ‖((q : ℂ) - p) ^ 2‖ = (p - q) ^ 2 := by
    have : ((q : ℂ) - p) ^ 2 = (((p - q) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hCn : ‖C‖ ≤ 1 / 2 := by
    rw [hC, norm_div, hD, div_le_iff₀ (by linarith)]
    linarith [hNn, hpq2]
  have hAn : ‖wseqB a 0 - C‖ ≤ 3 / 2 := by
    rw [wseqB_zero]
    have h1 : ‖(1 : ℂ) - C‖ ≤ ‖(1 : ℂ)‖ + ‖C‖ := norm_sub_le _ _
    norm_num at h1 ⊢
    linarith
  -- the key identity for `B`
  have hBp : ((wseqB a 1 - C * q) / p - (wseqB a 0 - C)) * p = (wseqB a 1 - p) + C * (p - q) := by
    rw [wseqB_zero, wseqB_one]
    field_simp
    ring
  have hw1 : ‖wseqB a 1 - p‖ = Real.sqrt (1 + p ^ 2) := by
    rw [wseqB_one]
    have e : (-I : ℂ) - p = -(I + (p : ℂ)) := by ring
    rw [e, norm_neg]
    have h1 : ‖I + (p : ℂ)‖ ^ 2 = 1 + p ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hCnq : ‖C * ((p : ℂ) - q)‖ ≤ 31 / 100 := by
    rw [norm_mul]
    have e : ‖((p : ℂ) - q)‖ = p - q := by
      rw [show ((p : ℂ) - q) = ((p - q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [e]
    calc ‖C‖ * (p - q) ≤ 1 / 2 * (62 / 100) :=
          mul_le_mul hCn hpqhi (by linarith) (by norm_num)
      _ ≤ 31 / 100 := by norm_num
  have hBn : (27 / 20 : ℝ) ≤ ‖(wseqB a 1 - C * q) / p - (wseqB a 0 - C)‖ := by
    have h4 : (1.184 : ℝ) ≤ Real.sqrt (1 + p ^ 2) := by
      have h5 : (1.184 : ℝ) ≤ Real.sqrt (1 + (634 / 1000) ^ 2) := by
        rw [show (1.184 : ℝ) = Real.sqrt (1.184 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact le_trans h5 (Real.sqrt_le_sqrt (by gcongr))
    have htri : (874 / 1000 : ℝ) ≤ ‖(wseqB a 1 - p) + C * (p - q)‖ := by
      have h2 : ‖wseqB a 1 - p‖ - ‖C * (p - q)‖ ≤ ‖(wseqB a 1 - p) + C * (p - q)‖ := by
        have := norm_sub_le ((wseqB a 1 - p) + C * (p - q)) (C * (p - q))
        rw [add_sub_cancel_right] at this
        linarith
      rw [hw1] at h2
      linarith
    have hmul : ‖((wseqB a 1 - C * q) / p - (wseqB a 0 - C)) * p‖
        = ‖(wseqB a 1 - p) + C * (p - q)‖ := by rw [hBp]
    have hnorm : ‖((wseqB a 1 - C * q) / p - (wseqB a 0 - C)) * p‖
        = ‖(wseqB a 1 - C * q) / p - (wseqB a 0 - C)‖ * p := by
      rw [norm_mul, show ‖(p : ℂ)‖ = p by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]]
    have hkey : (27 / 20 : ℝ) * p ≤ ‖(wseqB a 1 - C * q) / p - (wseqB a 0 - C)‖ * p := by
      rw [← hnorm, hmul]
      calc (27 / 20 : ℝ) * p ≤ (27 / 20) * (638 / 1000) :=
            mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        _ ≤ 874 / 1000 := by norm_num
        _ ≤ _ := htri
    exact le_of_mul_le_mul_right hkey hp0
  rw [hcl]
  set A : ℂ := wseqB a 0 - C with hA
  set B : ℂ := (wseqB a 1 - C * q) / p - A with hB
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn : 0 < p ^ n := pow_pos hp0 n
  have hqn : q ^ n ≤ p ^ n := pow_le_pow_left₀ hq1.le (by linarith) n
  have hAB : (2 * (27 / 20) - 3 / 2 : ℝ) ≤ ‖A + B * (n : ℂ)‖ := by
    have h1 : ‖B * (n : ℂ)‖ - ‖A‖ ≤ ‖A + B * (n : ℂ)‖ := by
      have := norm_sub_le (A + B * (n : ℂ)) A
      rw [add_sub_cancel_left] at this
      linarith
    rw [norm_mul, Complex.norm_natCast] at h1
    have hBn2 : (27 / 20 : ℝ) * 2 ≤ ‖B‖ * n :=
      mul_le_mul hBn hnR (by norm_num) (norm_nonneg _)
    linarith
  have hpnorm : ‖(p : ℂ) ^ n‖ = p ^ n := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]
  have hqnorm : ‖(q : ℂ) ^ n‖ = q ^ n := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq1]
  intro h0
  have h1 : ‖(A + B * (n : ℂ)) * (p : ℂ) ^ n‖ = ‖C * (q : ℂ) ^ n‖ := by
    have : (A + B * (n : ℂ)) * (p : ℂ) ^ n = -(C * (q : ℂ) ^ n) := by linear_combination h0
    rw [this, norm_neg]
  rw [norm_mul, norm_mul, hpnorm, hqnorm] at h1
  nlinarith [mul_le_mul_of_nonneg_left hqn (norm_nonneg C),
    mul_le_mul_of_nonneg_right hAB hpn.le]

/-- **The exceptional point (both-fixed).**  At `a = a_c*` (the root of the octic in `(0,1)`)
and `z = I` (`y = 1`), `Qboth a I L ≠ 0` for every `L ≥ 1`. -/
theorem Qboth_ne_zero_exceptional {a : ℝ} (h : IsACritical a) {L : ℕ} (hL : 1 ≤ L) :
    Qboth (a : ℂ) I L ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [Qboth_eq_wseqB]
  exact mul_ne_zero (pow_ne_zero _ I_ne_zero) (wseqB_ne_zero h n)

/-- Same, in the form `z = I * y` with `y = 1`. -/
theorem Qboth_ne_zero_exceptional_y {a : ℝ} (h : IsACritical a) {L : ℕ} (hL : 1 ≤ L) :
    Qboth (a : ℂ) (I * ((1 : ℝ) : ℂ)) L ≠ 0 := by
  simpa using Qboth_ne_zero_exceptional h hL

end FixedEndCylinder
end SteinGate
