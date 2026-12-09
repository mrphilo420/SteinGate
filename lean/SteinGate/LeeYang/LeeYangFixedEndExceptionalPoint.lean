/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The exceptional point `(a_c*, y = 1)` of the left-fixed 2×L cylinder

At `a = a_c*` (root of `octic (a²)` in `(0,1)`) and `z = I`, the cubic `λ³ - E1 λ² + E2 λ - E3`
has an exact double root (its discriminant is `-(4/27)(s-1)² · octic s`, `disc_identity`).
Rotating by `(-I)^n` makes the recurrence real; then `w n = (A + B n) pⁿ + C qⁿ`
(`jordan_closed_form`) with `p ≈ 0.6363`, `q ≈ 0.0302`, and explicit rational enclosures give
`n |B| > |A| + |C|` for `n ≥ 2`, while `n = 0, 1` are direct.

Main results (no `sorry`, no `native_decide`, no new axiom):
* `Qleft_ne_zero_exceptional`: `IsACritical a → 1 ≤ L → Qleft a I L ≠ 0`;
* `Qleft_ne_zero_exceptional_y`: same with `z = I * ((1:ℝ):ℂ)`;
* `exists_IsACritical`: such an `a` exists.
-/
import SteinGate.LeeYang.LeeYangFixedEndKInequality
import SteinGate.LeeYang.LeeYangFixedEndUniformDominance

namespace SteinGate
namespace FixedEndCylinder

lemma octic_pos_of_ge (s : ℝ) (h : 7462 / 10000 ≤ s) : 0 < octic s := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ s = 7462 / 10000 + t := ⟨s - 7462/10000, by linarith, by ring⟩
  unfold octic
  ring_nf
  positivity

lemma octic_neg_of_le (s : ℝ) (h0 : 0 ≤ s) (h : s ≤ 7461 / 10000) : octic s < 0 := by
  unfold octic
  have h2 : 0 ≤ s^2 := sq_nonneg s
  have h3 : 0 ≤ s^3 := pow_nonneg h0 3
  have h4 : 0 ≤ s^4 := pow_nonneg h0 4
  have h5 : 0 ≤ s^5 := pow_nonneg h0 5
  have h6 : 0 ≤ s^6 := pow_nonneg h0 6
  have h7 : 0 ≤ s^7 := pow_nonneg h0 7
  have h8 : 0 ≤ s^8 := pow_nonneg h0 8
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h), mul_nonneg h2 (sub_nonneg.2 h), mul_nonneg h3 (sub_nonneg.2 h),
    mul_nonneg h4 (sub_nonneg.2 h), mul_nonneg h5 (sub_nonneg.2 h), mul_nonneg h6 (sub_nonneg.2 h),
    mul_nonneg h7 (sub_nonneg.2 h)]


/-- `e1 = s(1+s)`. -/
def e1r (s : ℝ) : ℝ := s * (1 + s)
def e2r (s : ℝ) : ℝ := 1 - s ^ 2
def e3r (s : ℝ) : ℝ := s * (1 - s) ^ 3
noncomputable def rhoR (s : ℝ) : ℝ := 2 / 3 * e2r s - 2 / 9 * e1r s ^ 2
noncomputable def sigR (s : ℝ) : ℝ := e1r s * e2r s / 9 - e3r s

lemma rhoR_neg {s : ℝ} (h1 : 7461 / 10000 ≤ s) (_h2 : s ≤ 7462 / 10000) : rhoR s < 0 := by
  unfold rhoR e1r e2r
  nlinarith [sq_nonneg (s - 7461 / 10000)]

lemma sig_rho_lo {s : ℝ} (h1 : 7461 / 10000 ≤ s) (h2 : s ≤ 7462 / 10000) :
    0 < sigR s + 634 / 1000 * rhoR s := by
  unfold sigR rhoR e1r e2r e3r
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1)]

lemma sig_rho_hi {s : ℝ} (h1 : 7461 / 10000 ≤ s) (h2 : s ≤ 7462 / 10000) :
    sigR s + 638 / 1000 * rhoR s < 0 := by
  unfold sigR rhoR e1r e2r e3r
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1)]

lemma disc_identity (s : ℝ) :
    rhoR s ^ 2 * e2r s / 3 + rhoR s * sigR s * (2 * e1r s / 3) + sigR s ^ 2
      = -(4 / 27) * (s - 1) ^ 2 * octic s := by
  unfold rhoR sigR e1r e2r e3r octic; ring


lemma octic_root_bounds {s : ℝ} (h0 : 0 < s) (h : octic s = 0) :
    7461 / 10000 ≤ s ∧ s ≤ 7462 / 10000 := by
  constructor
  · by_contra hc
    have := octic_neg_of_le s h0.le (by linarith)
    linarith
  · by_contra hc
    have := octic_pos_of_ge s (by linarith)
    linarith

lemma a_bounds {a : ℝ} (h : IsACritical a) : 8637 / 10000 ≤ a ∧ a ≤ 8639 / 10000 := by
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨b1, b2⟩ := octic_root_bounds (s := a ^ 2) (by positivity) h2
  constructor
  · by_contra hc; nlinarith
  · by_contra hc; nlinarith

/-- the exact double root of the real cubic, at the critical coupling -/
lemma double_root {s : ℝ} (h0 : 0 < s) (h : octic s = 0) :
    ∃ p : ℝ, 634 / 1000 ≤ p ∧ p ≤ 638 / 1000 ∧
      3 * p ^ 2 - 2 * e1r s * p + e2r s = 0 ∧ p ^ 3 - e1r s * p ^ 2 + e2r s * p - e3r s = 0 := by
  obtain ⟨b1, b2⟩ := octic_root_bounds h0 h
  have hr := rhoR_neg b1 b2
  have hl := sig_rho_lo b1 b2
  have hh := sig_rho_hi b1 b2
  have hD := disc_identity s
  rw [h, mul_zero] at hD
  have hne := hr.ne
  set p := -sigR s / rhoR s with hpdef
  have hp : rhoR s * p + sigR s = 0 := by rw [hpdef]; field_simp; ring
  have hs : sigR s = -(rhoR s * p) := by linarith
  have hQ' : 3 * p ^ 2 - 2 * e1r s * p + e2r s = 0 := by
    have h1 : rhoR s ^ 2 * (3 * p ^ 2 - 2 * e1r s * p + e2r s) = 0 := by
      rw [hs] at hD; linear_combination 3 * hD
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.1 h) hne
    · exact h
  refine ⟨p, ?_, ?_, hQ', ?_⟩
  · rw [hpdef, le_div_iff_of_neg hr]; linarith
  · rw [hpdef, div_le_iff_of_neg hr]; linarith
  · have e : p ^ 3 - e1r s * p ^ 2 + e2r s * p - e3r s
        = (p / 3 - e1r s / 9) * (3 * p ^ 2 - 2 * e1r s * p + e2r s) + (rhoR s * p + sigR s) := by
      unfold rhoR sigR e1r e2r e3r; ring
    rw [e, hQ', hp]; ring


/-! ### The Jordan closed form for a double root -/

/-- Closed form of a third-order recurrence with a double root `p` and a simple root `q`. -/
theorem jordan_closed_form {w : ℕ → ℂ} {p q : ℂ}
    (hrec : ∀ n, w (n + 3) = (2 * p + q) * w (n + 2) - (p ^ 2 + 2 * p * q) * w (n + 1)
      + (p ^ 2 * q) * w n)
    (hp : p ≠ 0) (hpq : p ≠ q) :
    ∀ n : ℕ, w n =
      ((w 0 - (w 2 - 2 * p * w 1 + p ^ 2 * w 0) / (q - p) ^ 2)
        + (((w 1 - (w 2 - 2 * p * w 1 + p ^ 2 * w 0) / (q - p) ^ 2 * q) / p
            - (w 0 - (w 2 - 2 * p * w 1 + p ^ 2 * w 0) / (q - p) ^ 2)) * n)) * p ^ n
      + ((w 2 - 2 * p * w 1 + p ^ 2 * w 0) / (q - p) ^ 2) * q ^ n := by
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  set C := (w 2 - 2 * p * w 1 + p ^ 2 * w 0) / (q - p) ^ 2 with hC
  set A := w 0 - C with hA
  set B := (w 1 - C * q) / p - A with hB
  have b0 : w 0 = (A + B * (0 : ℕ)) * p ^ 0 + C * q ^ 0 := by
    simp [hA]
  have b1 : w 1 = (A + B * (1 : ℕ)) * p ^ 1 + C * q ^ 1 := by
    simp only [hB, hA, Nat.cast_one, pow_one]; field_simp; ring
  have b2 : w 2 = (A + B * (2 : ℕ)) * p ^ 2 + C * q ^ 2 := by
    simp only [hB, hA, hC, Nat.cast_ofNat]; field_simp; ring
  have key : ∀ n, w n = (A + B * (n : ℕ)) * p ^ n + C * q ^ n ∧
      w (n + 1) = (A + B * ((n + 1 : ℕ) : ℂ)) * p ^ (n + 1) + C * q ^ (n + 1) ∧
      w (n + 2) = (A + B * ((n + 2 : ℕ) : ℂ)) * p ^ (n + 2) + C * q ^ (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨b0, by simpa using b1, by simpa using b2⟩
    | succ k ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      refine ⟨i1, i2, ?_⟩
      rw [show k + 1 + 2 = k + 3 by ring, hrec, i0, i1, i2]
      push_cast
      ring
  exact fun n => (key n).1


open Complex

lemma E1_I (a : ℝ) : E1 (a : ℂ) I = I * ((e1r (a ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [E1, e1r, pow_succ]

lemma E2_I (a : ℝ) : E2 (a : ℂ) I = -((e2r (a ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [E2, e2r, pow_succ]
  all_goals ring

lemma E3_I (a : ℝ) : E3 (a : ℂ) I = -(I * ((e3r (a ^ 2) : ℝ) : ℂ)) := by
  apply Complex.ext <;> simp [E3, e3r, pow_succ]

lemma Sc_I (a : ℝ) : Sc (a : ℂ) I = ((1 - a ^ 2 : ℝ) : ℂ) - I * ((a ^ 2 * (1 - a) ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Sc, pow_succ] <;> ring

lemma T0_I (a : ℝ) : T0 (a : ℂ) I = -(I * ((a ^ 2 * (1 - a) ^ 3 * (1 + a) : ℝ) : ℂ)) := by
  apply Complex.ext <;> simp [T0, pow_succ]


lemma ReN_bd {a p : ℝ} (ha1 : 8637 / 10000 ≤ a) (ha2 : a ≤ 8639 / 10000)
    (hp1 : 634 / 1000 ≤ p) (hp2 : p ≤ 638 / 1000) :
    |2 * a ^ 7 + 2 * a ^ 5 + a ^ 4 - 1 - 4 * p * a ^ 3 + p ^ 2| ≤ 6 / 1000 := by
  have a3l : (8637 / 10000 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha1 3
  have a3u : a ^ 3 ≤ (8639 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ha2 3
  have a4l : (8637 / 10000 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha1 4
  have a4u : a ^ 4 ≤ (8639 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) ha2 4
  have a5l : (8637 / 10000 : ℝ) ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ (by norm_num) ha1 5
  have a5u : a ^ 5 ≤ (8639 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ha2 5
  have a7l : (8637 / 10000 : ℝ) ^ 7 ≤ a ^ 7 := pow_le_pow_left₀ (by norm_num) ha1 7
  have a7u : a ^ 7 ≤ (8639 / 10000 : ℝ) ^ 7 := pow_le_pow_left₀ (by linarith) ha2 7
  norm_num at a3l a3u a4l a4u a5l a5u a7l a7u
  rw [abs_le]
  constructor <;>
  nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 a3l), mul_nonneg (sub_nonneg.2 hp2) (sub_nonneg.2 a3u),
    mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 a3u), mul_nonneg (sub_nonneg.2 hp2) (sub_nonneg.2 a3l),
    mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hp2)]

lemma ImN_bd {a p : ℝ} (ha1 : 8637 / 10000 ≤ a) (ha2 : a ≤ 8639 / 10000)
    (hp1 : 634 / 1000 ≤ p) (hp2 : p ≤ 638 / 1000) :
    |2 * a ^ 5 - 2 * a ^ 3 + 2 * p * (1 - a ^ 2)| ≤ 7 / 1000 := by
  have a2l : (8637 / 10000 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha1 2
  have a2u : a ^ 2 ≤ (8639 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) ha2 2
  have a3l : (8637 / 10000 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha1 3
  have a3u : a ^ 3 ≤ (8639 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ha2 3
  have a5l : (8637 / 10000 : ℝ) ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ (by norm_num) ha1 5
  have a5u : a ^ 5 ≤ (8639 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ha2 5
  norm_num at a2l a2u a3l a3u a5l a5u
  rw [abs_le]
  constructor <;>
  nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 a2l), mul_nonneg (sub_nonneg.2 hp2) (sub_nonneg.2 a2u),
    mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 a2u), mul_nonneg (sub_nonneg.2 hp2) (sub_nonneg.2 a2l)]


/-! ### The rotated sequence `w n = (-I)^n Qleft a I (n+1)` has real recurrence coefficients -/

noncomputable def wseq (a : ℝ) (n : ℕ) : ℂ := (-I) ^ n * Qleft (a : ℂ) I (n + 1)

lemma Qleft_eq_wseq (a : ℝ) (n : ℕ) : Qleft (a : ℂ) I (n + 1) = I ^ n * wseq a n := by
  unfold wseq; rw [← mul_assoc, ← mul_pow]; simp

lemma wseq_rec (a : ℝ) (n : ℕ) :
    wseq a (n + 3) = (e1r (a ^ 2) : ℂ) * wseq a (n + 2) - (e2r (a ^ 2) : ℂ) * wseq a (n + 1)
      + (e3r (a ^ 2) : ℂ) * wseq a n := by
  have key := Qleft_rec (a : ℂ) I n
  rw [E1_I, E2_I, E3_I] at key
  have k3 : Qleft (a : ℂ) I (n + 4) = I ^ (n + 3) * wseq a (n + 3) := Qleft_eq_wseq a (n + 3)
  have k2 : Qleft (a : ℂ) I (n + 3) = I ^ (n + 2) * wseq a (n + 2) := Qleft_eq_wseq a (n + 2)
  have k1 : Qleft (a : ℂ) I (n + 2) = I ^ (n + 1) * wseq a (n + 1) := Qleft_eq_wseq a (n + 1)
  have k0 : Qleft (a : ℂ) I (n + 1) = I ^ n * wseq a n := Qleft_eq_wseq a n
  rw [k3, k2, k1, k0] at key
  apply mul_left_cancel₀ (pow_ne_zero (n + 1) I_ne_zero)
  have hI : I ^ 2 = -1 := I_sq
  have h3 : I ^ 3 = -I := by rw [pow_succ, hI]; ring
  rw [pow_add, h3] at key
  rw [pow_add, pow_add, hI] at key
  rw [pow_add, pow_one]
  linear_combination (-1 : ℂ) * key

lemma wseq_zero (a : ℝ) : wseq a 0 = 1 := by simp [wseq, Qleft_one]

lemma wseq_one (a : ℝ) :
    wseq a 1 = ((2 * a ^ 3 : ℝ) : ℂ) + ((a ^ 2 - 1 : ℝ) : ℂ) * I := by
  unfold wseq
  rw [pow_one, show (1 : ℕ) + 1 = 2 from rfl, Qleft_two', E1_I, Sc_I]
  apply Complex.ext <;> simp [e1r, pow_succ]
  all_goals ring

lemma wseq_two (a : ℝ) :
    wseq a 2 = ((2 * a ^ 7 + 2 * a ^ 5 + a ^ 4 - 1 : ℝ) : ℂ) + ((2 * a ^ 5 - 2 * a ^ 3 : ℝ) : ℂ) * I := by
  unfold wseq
  rw [show (2 : ℕ) + 1 = 3 from rfl, Qleft_three, Qleft_two', E1_I, Sc_I, E2_I, T0_I]
  apply Complex.ext <;> simp [e1r, e2r, pow_succ] <;> ring


lemma re_form (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
lemma im_form (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

set_option maxHeartbeats 1600000 in
lemma wseq_ne_zero {a : ℝ} (h : IsACritical a) (n : ℕ) : wseq a n ≠ 0 := by
  obtain ⟨ha1, ha2⟩ := a_bounds h
  have ha0 : 0 < a := h.1
  have hs0 : 0 < a ^ 2 := by positivity
  obtain ⟨b1, b2⟩ := octic_root_bounds hs0 h.2.2
  obtain ⟨p, hp1, hp2, hQ', hQ⟩ := double_root hs0 h.2.2
  have e1b1 : 13027 / 10000 ≤ e1r (a ^ 2) := by unfold e1r; nlinarith
  have e1b2 : e1r (a ^ 2) ≤ 13031 / 10000 := by
    unfold e1r; nlinarith [mul_nonneg (sub_nonneg.2 b2) (by linarith : (0:ℝ) ≤ 7462 / 10000 + a ^ 2)]
  set q : ℝ := e1r (a ^ 2) - 2 * p with hq
  have hq1 : 0 < q := by rw [hq]; linarith
  have hq2 : q ≤ 4 / 100 := by rw [hq]; linarith
  have he2 : e2r (a ^ 2) = p ^ 2 + 2 * p * q := by rw [hq]; linear_combination hQ'
  have he3 : e3r (a ^ 2) = p ^ 2 * q := by rw [hq]; linear_combination (-1 : ℝ) * hQ + p * hQ'
  have hrec : ∀ n, wseq a (n + 3) = (2 * (p : ℂ) + q) * wseq a (n + 2)
      - ((p : ℂ) ^ 2 + 2 * p * q) * wseq a (n + 1) + ((p : ℂ) ^ 2 * q) * wseq a n := by
    intro n
    rw [wseq_rec, he2, he3]
    have : ((e1r (a ^ 2) : ℝ) : ℂ) = 2 * p + q := by rw [hq]; push_cast; ring
    rw [this]; push_cast; ring
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [wseq_zero]; exact one_ne_zero
    · rw [wseq_one]
      intro h0
      have := congrArg Complex.im h0
      rw [im_form, Complex.zero_im] at this
      nlinarith
  have hp0 : 0 < p := by linarith
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hpq : (p : ℂ) ≠ q := by
    intro h'
    have : p = q := by exact_mod_cast h'
    linarith
  have hcl := jordan_closed_form hrec hpC hpq n
  set N : ℂ := wseq a 2 - 2 * (p : ℂ) * wseq a 1 + (p : ℂ) ^ 2 * wseq a 0 with hN
  set C : ℂ := N / ((q : ℂ) - p) ^ 2 with hC
  have hNform : N = ((2 * a ^ 7 + 2 * a ^ 5 + a ^ 4 - 1 - 4 * p * a ^ 3 + p ^ 2 : ℝ) : ℂ)
      + ((2 * a ^ 5 - 2 * a ^ 3 + 2 * p * (1 - a ^ 2) : ℝ) : ℂ) * I := by
    rw [hN, wseq_zero, wseq_one, wseq_two]
    apply Complex.ext <;> simp <;> ring
  have hNn : ‖N‖ ≤ 13 / 1000 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im N
    have hre : N.re = 2 * a ^ 7 + 2 * a ^ 5 + a ^ 4 - 1 - 4 * p * a ^ 3 + p ^ 2 := by
      rw [hNform, re_form]
    have him : N.im = 2 * a ^ 5 - 2 * a ^ 3 + 2 * p * (1 - a ^ 2) := by
      rw [hNform, im_form]
    rw [hre, him] at h1
    have := ReN_bd ha1 ha2 hp1 hp2
    have := ImN_bd ha1 ha2 hp1 hp2
    linarith
  have hD : ‖((q : ℂ) - p) ^ 2‖ = (p - q) ^ 2 := by
    have : ((q : ℂ) - p) ^ 2 = (((p - q) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hDpos : 35 / 100 ≤ (p - q) ^ 2 := by nlinarith
  have hCn : ‖C‖ ≤ 4 / 100 := by
    rw [hC, norm_div, hD, div_le_iff₀ (by linarith)]
    nlinarith
  have hCnn : 0 ≤ ‖C‖ := norm_nonneg _
  -- A and B
  have hAn : ‖wseq a 0 - C‖ ≤ 1 + ‖C‖ := by
    rw [wseq_zero]
    calc ‖(1 : ℂ) - C‖ ≤ ‖(1 : ℂ)‖ + ‖C‖ := norm_sub_le _ _
      _ = 1 + ‖C‖ := by simp
  have hBp : ((wseq a 1 - C * q) / p - (wseq a 0 - C)) * p = (wseq a 1 - p) + C * (p - q) := by
    rw [wseq_zero]; field_simp; ring
  have hw1 : 65 / 100 ≤ ‖wseq a 1 - p‖ := by
    have h1 := Complex.abs_re_le_norm (wseq a 1 - p)
    have hre : (wseq a 1 - p).re = 2 * a ^ 3 - p := by rw [wseq_one, Complex.sub_re, re_form]; simp
    rw [hre] at h1
    have a3l : (8637 / 10000 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha1 3
    norm_num at a3l
    have : 0 ≤ 2 * a ^ 3 - p := by linarith
    rw [abs_of_nonneg this] at h1
    linarith
  have hBn : 97 / 100 ≤ ‖(wseq a 1 - C * q) / p - (wseq a 0 - C)‖ := by
    have h1 : ‖(wseq a 1 - p) + C * (p - q)‖ ≥ ‖wseq a 1 - p‖ - ‖C * (p - q)‖ := by
      have := norm_sub_le ((wseq a 1 - p) + C * (p - q)) (C * (p - q))
      rw [add_sub_cancel_right] at this
      linarith
    have h2 : ‖C * ((p : ℂ) - q)‖ ≤ 4 / 100 * (p - q) := by
      rw [norm_mul]
      have : ‖((p : ℂ) - q)‖ = p - q := by
        rw [show ((p : ℂ) - q) = ((p - q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [this]
      exact mul_le_mul_of_nonneg_right hCn (by linarith)
    have h3 : ‖((wseq a 1 - C * q) / p - (wseq a 0 - C)) * p‖ = ‖(wseq a 1 - C * q) / p - (wseq a 0 - C)‖ * p := by
      rw [norm_mul, show ‖(p : ℂ)‖ = p by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]]
    rw [hBp] at h3
    by_contra hcon
    push Not at hcon
    nlinarith
  rw [hcl]
  set A : ℂ := wseq a 0 - C with hA
  set B : ℂ := (wseq a 1 - C * q) / p - A with hB
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn : 0 < p ^ n := pow_pos hp0 n
  have hqn : q ^ n ≤ p ^ n := pow_le_pow_left₀ hq1.le (by linarith) n
  have hAB : (2 * (97 / 100) - (1 + 4 / 100) : ℝ) ≤ ‖A + B * (n : ℂ)‖ := by
    have h1 : ‖B * (n : ℂ)‖ - ‖A‖ ≤ ‖A + B * (n : ℂ)‖ := by
      have := norm_sub_le (A + B * (n : ℂ)) A
      rw [add_sub_cancel_left] at this
      linarith
    rw [norm_mul, Complex.norm_natCast] at h1
    nlinarith
  have hpnorm : ‖(p : ℂ) ^ n‖ = p ^ n := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]
  have hqnorm : ‖(q : ℂ) ^ n‖ = q ^ n := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq1]
  intro h0
  have h1 : ‖(A + B * (n : ℂ)) * (p : ℂ) ^ n‖ = ‖C * (q : ℂ) ^ n‖ := by
    have : (A + B * (n : ℂ)) * (p : ℂ) ^ n = -(C * (q : ℂ) ^ n) := by linear_combination h0
    rw [this, norm_neg]
  rw [norm_mul, norm_mul, hpnorm, hqnorm] at h1
  nlinarith [mul_le_mul_of_nonneg_left hqn hCnn, mul_le_mul_of_nonneg_right hAB hpn.le]


/-- **The exceptional point.**  At `a = a_c*` (the root of the octic in `(0,1)`) and `z = I`
(`y = 1`), `Qleft a I L ≠ 0` for every `L ≥ 1`. -/
theorem Qleft_ne_zero_exceptional {a : ℝ} (h : IsACritical a) {L : ℕ} (hL : 1 ≤ L) :
    Qleft (a : ℂ) I L ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [Qleft_eq_wseq]
  exact mul_ne_zero (pow_ne_zero _ I_ne_zero) (wseq_ne_zero h n)

/-- Direct form of the exceptional-point theorem: every real root `a ∈ (0,1)` of the
octic in `a²` makes `Qleft a I L` nonzero at every width. -/
theorem Qleft_ne_zero_of_octic_root {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ho : octic (a ^ 2) = 0) {L : ℕ} (hL : 1 ≤ L) :
    Qleft (a : ℂ) I L ≠ 0 :=
  Qleft_ne_zero_exceptional ⟨ha0, ha1, ho⟩ hL

/-- Same, in the form `z = I * y` with `y = 1` used by `LeadingDominanceAbove`. -/
theorem Qleft_ne_zero_exceptional_y {a : ℝ} (h : IsACritical a) {L : ℕ} (hL : 1 ≤ L) :
    Qleft (a : ℂ) (I * ((1 : ℝ) : ℂ)) L ≠ 0 := by
  simpa using Qleft_ne_zero_exceptional h hL

/-- `a_c*` exists: the octic changes sign on `[0.7461, 0.7462]`. -/
theorem exists_IsACritical : ∃ a : ℝ, IsACritical a := by
  have hc : Continuous octic := by unfold octic; fun_prop
  have hlo : octic (7461 / 10000) < 0 := by unfold octic; norm_num
  have hhi : 0 < octic (7462 / 10000) := by unfold octic; norm_num
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (show (7461 / 10000 : ℝ) ≤ 7462 / 10000 by norm_num)
    hc.continuousOn ⟨hlo.le, hhi.le⟩
  refine ⟨Real.sqrt s, Real.sqrt_pos.2 (by linarith [hs.1]), ?_, ?_⟩
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith [hs.1]) (by linarith [hs.2])
  · rw [Real.sq_sqrt (by linarith [hs.1])]; exact hs0

end FixedEndCylinder
end SteinGate
