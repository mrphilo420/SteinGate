/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# `UniformDominance (9/10) 25 (1/2)` for the fixed-end 2×L cylinder

Proves the hypothesis `UniformDominance a0 K ρ` of `LeeYangFixedEndCylinder` for
`a0 = 9/10`, `K = 25`, `ρ = 1/2`: for every real `a ∈ [9/10, 1]` and `y`, the sequence
`n ↦ Qleft a (I*y) (n+1)` is a three-term exponential sum with a dominant mode.

Proof: the swap-symmetric 3x3 block has characteristic polynomial
`λ³ - E1 λ² + E2 λ - E3` and `Qleft (n+1)` satisfies the corresponding recurrence. Writing
`λ = E1 μ`, the inequalities `|E2| ≤ (4/25)|E1|²`, `9|E3||E1| ≤ |E2|²`, `|Sc| ≤ |E1|/5`,
`50|T0| ≤ |E2|` (valid for `a ≥ 9/10`) force a hierarchical root structure
(one root near `1`, two small roots separated), whence explicit Lagrange coefficients.
No `sorry`, no `native_decide`.
-/
import SteinGate.LeeYang.LeeYangFixedEndCylinder
namespace SteinGate
open Complex Matrix
namespace FixedEndCylinder

lemma dichotomy {ε2 ε3 m : ℂ} (h2 : ‖ε2‖ ≤ 4 / 25) (h3 : ‖ε3‖ ≤ ‖ε2‖ ^ 2 / 9)
    (hm : m ^ 3 - m ^ 2 + ε2 * m - ε3 = 0) : ‖m‖ < 1 / 4 ∨ ‖1 - m‖ ≤ 11 / 50 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hM, hN⟩ := hcon
  have e : m ^ 2 * (1 - m) = ε2 * m - ε3 := by linear_combination (-1 : ℂ) * hm
  have e3 : ‖ε3‖ ≤ 16 / 5625 := by
    have : ‖ε2‖ ^ 2 ≤ (4 / 25) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  have key : ‖m‖ ^ 2 * ‖1 - m‖ ≤ 4 / 25 * ‖m‖ + 16 / 5625 := by
    calc ‖m‖ ^ 2 * ‖1 - m‖ = ‖m ^ 2 * (1 - m)‖ := by rw [norm_mul, norm_pow]
      _ = ‖ε2 * m - ε3‖ := by rw [e]
      _ ≤ ‖ε2 * m‖ + ‖ε3‖ := norm_sub_le _ _
      _ ≤ 4 / 25 * ‖m‖ + 16 / 5625 := by
        rw [norm_mul]
        have := mul_le_mul_of_nonneg_right h2 (norm_nonneg m)
        linarith
  have n1 : 1 - ‖m‖ ≤ ‖1 - m‖ := by
    have := norm_sub_norm_le (1 : ℂ) m
    simpa using this
  have n2 : ‖m‖ - 1 ≤ ‖1 - m‖ := by
    have := norm_sub_norm_le m (1 : ℂ)
    rw [norm_sub_rev] at this
    simpa using this
  set M := ‖m‖
  set N := ‖1 - m‖
  have hM2 : 0 < M ^ 2 := by positivity
  rcases le_or_gt M (3 / 4) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left n1 hM2.le, mul_nonneg (sub_nonneg.2 hM) (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hM) (sub_nonneg.2 h)) (sub_nonneg.2 hM)]
  · nlinarith [mul_lt_mul_of_pos_left hN hM2]

lemma one_big {ε2 ε3 a b c : ℂ} (h2 : ‖ε2‖ ≤ 4 / 25) (h3 : ‖ε3‖ ≤ ‖ε2‖ ^ 2 / 9)
    (hs : a + b + c = 1) (hp : a * b + a * c + b * c = ε2) (hq : a * b * c = ε3)
    (ha : ‖1 - a‖ ≤ 11 / 50) (hb : ‖b‖ < 1 / 4) (hc : ‖c‖ < 1 / 4) :
    39 / 50 ≤ ‖a‖ ∧ ‖a‖ ≤ 61 / 50 ∧ ‖b‖ ≤ 6 / 5 * ‖1 - a‖ ∧ ‖c‖ ≤ 6 / 5 * ‖1 - a‖ ∧
      ‖b * c‖ ≤ ‖1 - a‖ ^ 2 / 6 ∧ ‖1 - a‖ / 2 ≤ ‖b - c‖ := by
  have hw : b + c = 1 - a := by linear_combination hs
  have n1 : 1 - ‖a‖ ≤ ‖1 - a‖ := by simpa using norm_sub_norm_le (1 : ℂ) a
  have n2 : ‖a‖ - 1 ≤ ‖1 - a‖ := by
    have := norm_sub_norm_le a (1 : ℂ)
    rw [norm_sub_rev] at this
    simpa using this
  set σ := ‖1 - a‖ with hσ
  set m := ‖a‖ with hm
  set P := ‖b * c‖ with hP
  set e := ‖ε2‖ with he
  have hσ0 : 0 ≤ σ := norm_nonneg _
  have hP0 : 0 ≤ P := norm_nonneg _
  have he0 : 0 ≤ e := norm_nonneg _
  have hm1 : 39 / 50 ≤ m := by linarith
  have hm2 : m ≤ 61 / 50 := by linarith
  have hε3 : ‖ε3‖ = m * P := by rw [← hq, mul_assoc, norm_mul]
  have hε2 : ε2 = a * (1 - a) + b * c := by
    rw [← hp, ← hw]; ring
  have he1 : e ≤ m * σ + P := by
    calc e = ‖a * (1 - a) + b * c‖ := by rw [he, hε2]
      _ ≤ ‖a * (1 - a)‖ + ‖b * c‖ := norm_add_le _ _
      _ = m * σ + P := by rw [norm_mul]
  have hmP : m * P ≤ e ^ 2 / 9 := by rw [← hε3]; exact h3
  have hP1 : P ≤ e / 40 := by
    have h4 : e ^ 2 ≤ e * (4 / 25) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm1 hP0]
  have he2 : e ≤ 40 / 39 * (m * σ) := by linarith
  have hP2 : m * P ≤ m * (1600 / 13689 * m * σ ^ 2) := by
    have h5 : e ^ 2 ≤ (40 / 39 * (m * σ)) ^ 2 := pow_le_pow_left₀ he0 he2 2
    nlinarith
  have hP2' : P ≤ 1600 / 13689 * m * σ ^ 2 := le_of_mul_le_mul_left hP2 (by linarith)
  have hP3 : P ≤ σ ^ 2 / 6 := by nlinarith [sq_nonneg σ, mul_nonneg hσ0 hσ0]
  have hquad : ∀ x y : ℂ, x + y = 1 - a → x * y = b * c → ‖x‖ ≤ 6 / 5 * σ := by
    intro x y hxy hxy2
    have : x ^ 2 = (1 - a) * x - x * y := by rw [← hxy]; ring
    have h6 : ‖x‖ ^ 2 ≤ σ * ‖x‖ + P := by
      calc ‖x‖ ^ 2 = ‖x ^ 2‖ := by rw [norm_pow]
        _ = ‖(1 - a) * x - x * y‖ := by rw [this]
        _ ≤ ‖(1 - a) * x‖ + ‖x * y‖ := norm_sub_le _ _
        _ = σ * ‖x‖ + P := by rw [norm_mul (1 - a) x, hxy2]
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (show 0 < ‖x‖ - σ by nlinarith) (show 0 < ‖x‖ - 6/5*σ by linarith)]
  refine ⟨hm1, hm2, hquad b c hw rfl, hquad c b (by rw [← hw]; ring) (mul_comm c b), hP3, ?_⟩
  have hsq : (b - c) ^ 2 = (1 - a) ^ 2 - 4 * (b * c) := by rw [← hw]; ring
  have h7 : σ ^ 2 ≤ ‖b - c‖ ^ 2 + 4 * P := by
    calc σ ^ 2 = ‖(1 - a) ^ 2‖ := by rw [norm_pow]
      _ = ‖(b - c) ^ 2 + 4 * (b * c)‖ := by rw [hsq]; ring_nf
      _ ≤ ‖(b - c) ^ 2‖ + ‖4 * (b * c)‖ := norm_add_le _ _
      _ = ‖b - c‖ ^ 2 + 4 * P := by
        rw [norm_pow, norm_mul]
        have h4 : ‖(4 : ℂ)‖ = 4 := by simpa using Complex.norm_natCast 4
        rw [h4]
  by_contra hcon
  push Not at hcon
  have hbc0 : 0 ≤ ‖b - c‖ := norm_nonneg _
  nlinarith [mul_self_nonneg (σ / 2 - ‖b - c‖)]

lemma exists_three_roots (ε2 ε3 : ℂ) :
    ∃ a b c : ℂ, a + b + c = 1 ∧ a * b + a * c + b * c = ε2 ∧ a * b * c = ε3 := by
  have hdeg : 0 < (Polynomial.C (1 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (-1 : ℂ) * Polynomial.X ^ 2
      + Polynomial.C ε2 * Polynomial.X + Polynomial.C (-ε3)).degree := by
    rw [Polynomial.degree_cubic one_ne_zero]; norm_num
  obtain ⟨a, ha⟩ := Complex.exists_root hdeg
  have ha' : a ^ 3 - a ^ 2 + ε2 * a - ε3 = 0 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at ha
    linear_combination ha
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((1 - a) ^ 2 - 4 * (a ^ 2 - a + ε2)) (n := 2)
    (by norm_num)
  refine ⟨a, ((1 - a) + r) / 2, ((1 - a) - r) / 2, by ring, ?_, ?_⟩
  · linear_combination (-1 / 4 : ℂ) * hr
  · linear_combination (1 / 4 : ℂ) * (-a) * hr + ha'

lemma two_big {x y z : ℂ} {ε2 ε3 : ℂ} (hs : x + y + z = 1) (hx : ‖1 - x‖ ≤ 11 / 50)
    (hy : ‖1 - y‖ ≤ 11 / 50) (hz : ‖z‖ < 1 / 4 ∨ ‖1 - z‖ ≤ 11 / 50) : False := by
  rcases hz with hz | hz
  · have e : z + 1 = (1 - x) + (1 - y) := by linear_combination hs
    have h1 : ‖z + 1‖ ≤ 11 / 50 + 11 / 50 := by
      rw [e]; exact (norm_add_le _ _).trans (by linarith)
    have h2 : 1 - ‖z‖ ≤ ‖z + 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-z)
      rw [norm_neg, sub_neg_eq_add, add_comm] at this
      simpa using this
    linarith
  · have e : (1 - x) + (1 - y) + (1 - z) = 2 := by linear_combination -hs
    have h1 : ‖(1 - x) + (1 - y) + (1 - z)‖ ≤ 11 / 50 + 11 / 50 + 11 / 50 :=
      (norm_add_le _ _).trans (by
        have := norm_add_le (1 - x) (1 - y)
        linarith)
    rw [e] at h1
    have : ‖(2 : ℂ)‖ = 2 := by simpa using Complex.norm_natCast 2
    linarith

lemma all_small {x y z : ℂ} (hs : x + y + z = 1) (hx : ‖x‖ < 1 / 4) (hy : ‖y‖ < 1 / 4)
    (hz : ‖z‖ < 1 / 4) : False := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le _ _).trans (by have := norm_add_le x y; linarith)
  rw [hs] at h1
  simp at h1
  linarith

lemma root_structure {ε2 ε3 : ℂ} (h2 : ‖ε2‖ ≤ 4 / 25) (h3 : ‖ε3‖ ≤ ‖ε2‖ ^ 2 / 9) :
    ∃ a b c : ℂ, a + b + c = 1 ∧ a * b + a * c + b * c = ε2 ∧ a * b * c = ε3 ∧
      (39 / 50 ≤ ‖a‖ ∧ ‖a‖ ≤ 61 / 50 ∧ ‖b‖ ≤ 6 / 5 * ‖1 - a‖ ∧ ‖c‖ ≤ 6 / 5 * ‖1 - a‖ ∧
      ‖b * c‖ ≤ ‖1 - a‖ ^ 2 / 6 ∧ ‖1 - a‖ / 2 ≤ ‖b - c‖) ∧ ‖1 - a‖ ≤ 11 / 50 := by
  obtain ⟨a, b, c, hs, hp, hq⟩ := exists_three_roots ε2 ε3
  have cub : ∀ x, x ^ 3 - x ^ 2 + ε2 * x - ε3 = (x - a) * (x - b) * (x - c) := by
    intro x
    rw [← hp, ← hq]
    linear_combination (x ^ 2) * hs
  have da := dichotomy h2 h3 (m := a) (by rw [cub]; ring)
  have db := dichotomy h2 h3 (m := b) (by rw [cub]; ring)
  have dc := dichotomy h2 h3 (m := c) (by rw [cub]; ring)
  rcases da with da | da
  · rcases db with db | db
    · rcases dc with dc | dc
      · exact (all_small hs da db dc).elim
      · exact ⟨c, a, b, by linear_combination hs, by linear_combination hp, by linear_combination hq,
          one_big h2 h3 (by linear_combination hs) (by linear_combination hp)
            (by linear_combination hq) dc da db, dc⟩
    · rcases dc with dc | dc
      · exact ⟨b, a, c, by linear_combination hs, by linear_combination hp, by linear_combination hq,
          one_big h2 h3 (by linear_combination hs) (by linear_combination hp)
            (by linear_combination hq) db da dc, db⟩
      · exact (two_big (ε2 := ε2) (ε3 := ε3) (x := b) (y := c) (z := a) (by linear_combination hs)
          db dc (Or.inl da)).elim
  · rcases db with db | db
    · rcases dc with dc | dc
      · exact ⟨a, b, c, hs, hp, hq,
          one_big h2 h3 hs hp hq da db dc, da⟩
      · exact (two_big (ε2 := ε2) (ε3 := ε3) (x := a) (y := c) (z := b) (by linear_combination hs)
          da dc (Or.inl db)).elim
    · exact (two_big (ε2 := ε2) (ε3 := ε3) (x := a) (y := b) (z := c) hs da db
          dc).elim

lemma small_coef {m1 x y s t : ℂ} (hm1 : 39 / 50 ≤ ‖m1‖) (hσ : ‖1 - m1‖ ≤ 11 / 50)
    (hx : ‖x‖ ≤ 6 / 5 * ‖1 - m1‖) (hsep : ‖1 - m1‖ / 2 ≤ ‖x - y‖) (hpos : 0 < ‖1 - m1‖)
    (hs : ‖s‖ ≤ 1 / 5) (ht : ‖t‖ ≤ 1 / 25 * ‖1 - m1‖) :
    ‖(x ^ 2 + s * x + t) / ((x - m1) * (x - y))‖ ≤ 5 / 2 := by
  set σ := ‖1 - m1‖ with hσdef
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hd1 : 39 / 50 - 6 / 5 * σ ≤ ‖x - m1‖ := by
    have := norm_sub_norm_le m1 x
    rw [norm_sub_rev] at this
    linarith
  have hd1' : 129 / 250 ≤ ‖x - m1‖ := by linarith
  have hnum : ‖x ^ 2 + s * x + t‖ ≤ 3 / 5 * σ := by
    have h1 : ‖x ^ 2 + s * x + t‖ ≤ ‖x‖ ^ 2 + ‖s‖ * ‖x‖ + ‖t‖ := by
      calc _ ≤ ‖x ^ 2 + s * x‖ + ‖t‖ := norm_add_le _ _
        _ ≤ ‖x ^ 2‖ + ‖s * x‖ + ‖t‖ := by gcongr; exact norm_add_le _ _
        _ = _ := by rw [norm_pow, norm_mul]
    have h2 : ‖x‖ ^ 2 ≤ (6 / 5 * σ) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    have h3 : ‖s‖ * ‖x‖ ≤ 1 / 5 * (6 / 5 * σ) := mul_le_mul hs hx hx0 (by norm_num)
    nlinarith
  rw [norm_div, norm_mul, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have hd : 129 / 250 * (σ / 2) ≤ ‖x - m1‖ * ‖x - y‖ :=
    mul_le_mul hd1' hsep (by linarith) (norm_nonneg _)
  nlinarith

lemma big_coef {m1 m2 m3 s t : ℂ} (hm1 : 39 / 50 ≤ ‖m1‖) (hm1' : ‖m1‖ ≤ 61 / 50)
    (hσ : ‖1 - m1‖ ≤ 11 / 50) (hb : ‖m2‖ ≤ 6 / 5 * ‖1 - m1‖) (hc : ‖m3‖ ≤ 6 / 5 * ‖1 - m1‖)
    (hs : ‖s‖ ≤ 1 / 5) (ht : ‖t‖ ≤ 1 / 25 * ‖1 - m1‖)
    (hne : (m1 - m2) * (m1 - m3) ≠ 0) :
    1 / 5 ≤ ‖(m1 ^ 2 + s * m1 + t) / ((m1 - m2) * (m1 - m3))‖ := by
  have hσ0 : 0 ≤ ‖1 - m1‖ := norm_nonneg _
  have hd2 : ‖m1 - m2‖ ≤ 371 / 250 := by
    have := norm_sub_le m1 m2
    linarith
  have hd3 : ‖m1 - m3‖ ≤ 371 / 250 := by
    have := norm_sub_le m1 m3
    linarith
  have hprod : ‖m1 - m2‖ * ‖m1 - m3‖ ≤ 371 / 250 * (371 / 250) :=
    mul_le_mul hd2 hd3 (norm_nonneg _) (by norm_num)
  have hnum : 443 / 1000 ≤ ‖m1 ^ 2 + s * m1 + t‖ := by
    have h1 : ‖m1‖ ^ 2 ≤ ‖m1 ^ 2 + s * m1 + t‖ + ‖s‖ * ‖m1‖ + ‖t‖ := by
      have : m1 ^ 2 = (m1 ^ 2 + s * m1 + t) - s * m1 - t := by ring
      calc ‖m1‖ ^ 2 = ‖m1 ^ 2‖ := by rw [norm_pow]
        _ = ‖(m1 ^ 2 + s * m1 + t) - s * m1 - t‖ := by rw [← this]
        _ ≤ ‖(m1 ^ 2 + s * m1 + t) - s * m1‖ + ‖t‖ := norm_sub_le _ _
        _ ≤ ‖m1 ^ 2 + s * m1 + t‖ + ‖s * m1‖ + ‖t‖ := by gcongr; exact norm_sub_le _ _
        _ = _ := by rw [norm_mul]
    have h3 : ‖s‖ * ‖m1‖ ≤ 1 / 5 * ‖m1‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    nlinarith
  rw [norm_div, norm_mul, le_div_iff₀ (by
    have := norm_pos_iff.2 hne
    rwa [norm_mul] at this)]
  nlinarith

/-- the interpolating quadratic -/
def Aq (u0 u1 u2 e1 e2 x : ℂ) : ℂ := u0 * x ^ 2 + (u1 - e1 * u0) * x + (u2 - e1 * u1 + e2 * u0)

theorem closed_form {u : ℕ → ℂ} {m1 m2 m3 : ℂ}
    (hrec : ∀ n, u (n + 3) = (m1 + m2 + m3) * u (n + 2) - (m1 * m2 + m1 * m3 + m2 * m3) * u (n + 1)
      + (m1 * m2 * m3) * u n)
    (h12 : m1 ≠ m2) (h13 : m1 ≠ m3) (h23 : m2 ≠ m3) :
    ∀ n, u n =
      (Aq (u 0) (u 1) (u 2) (m1 + m2 + m3) (m1 * m2 + m1 * m3 + m2 * m3) m1 /
          ((m1 - m2) * (m1 - m3))) * m1 ^ n
      + (Aq (u 0) (u 1) (u 2) (m1 + m2 + m3) (m1 * m2 + m1 * m3 + m2 * m3) m2 /
          ((m2 - m1) * (m2 - m3))) * m2 ^ n
      + (Aq (u 0) (u 1) (u 2) (m1 + m2 + m3) (m1 * m2 + m1 * m3 + m2 * m3) m3 /
          ((m3 - m1) * (m3 - m2))) * m3 ^ n := by
  have a12 : m1 - m2 ≠ 0 := sub_ne_zero.2 h12
  have a13 : m1 - m3 ≠ 0 := sub_ne_zero.2 h13
  have a23 : m2 - m3 ≠ 0 := sub_ne_zero.2 h23
  have a21 : m2 - m1 ≠ 0 := sub_ne_zero.2 h12.symm
  have a31 : m3 - m1 ≠ 0 := sub_ne_zero.2 h13.symm
  have a32 : m3 - m2 ≠ 0 := sub_ne_zero.2 h23.symm
  set c1 := Aq (u 0) (u 1) (u 2) (m1 + m2 + m3) (m1 * m2 + m1 * m3 + m2 * m3) m1 /
          ((m1 - m2) * (m1 - m3)) with hc1
  set c2 := Aq (u 0) (u 1) (u 2) (m1 + m2 + m3) (m1 * m2 + m1 * m3 + m2 * m3) m2 /
          ((m2 - m1) * (m2 - m3)) with hc2
  set c3 := Aq (u 0) (u 1) (u 2) (m1 + m2 + m3) (m1 * m2 + m1 * m3 + m2 * m3) m3 /
          ((m3 - m1) * (m3 - m2)) with hc3
  have b0 : u 0 = c1 * m1 ^ 0 + c2 * m2 ^ 0 + c3 * m3 ^ 0 := by
    simp only [hc1, hc2, hc3, Aq, pow_zero]; field_simp; ring
  have b1 : u 1 = c1 * m1 ^ 1 + c2 * m2 ^ 1 + c3 * m3 ^ 1 := by
    simp only [hc1, hc2, hc3, Aq, pow_one]; field_simp; ring
  have b2 : u 2 = c1 * m1 ^ 2 + c2 * m2 ^ 2 + c3 * m3 ^ 2 := by
    simp only [hc1, hc2, hc3, Aq]; field_simp; ring
  have key : ∀ n, u n = c1 * m1 ^ n + c2 * m2 ^ n + c3 * m3 ^ n ∧
      u (n + 1) = c1 * m1 ^ (n + 1) + c2 * m2 ^ (n + 1) + c3 * m3 ^ (n + 1) ∧
      u (n + 2) = c1 * m1 ^ (n + 2) + c2 * m2 ^ (n + 2) + c3 * m3 ^ (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨b0, b1, b2⟩
    | succ k ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      refine ⟨i1, i2, ?_⟩
      rw [show k + 1 + 2 = k + 3 by ring, hrec, i0, i1, i2]
      ring
  exact fun n => (key n).1

theorem normalized_decomp {ε2 ε3 s t : ℂ} (h2 : ‖ε2‖ ≤ 4 / 25) (h3 : ‖ε3‖ ≤ ‖ε2‖ ^ 2 / 9)
    (hs : ‖s‖ ≤ 1 / 5) (ht : ‖t‖ ≤ ‖ε2‖ / 50) (v : ℕ → ℂ) (hv0 : v 0 = 1) (hv1 : v 1 = 1 + s)
    (hv2 : v 2 = 1 + s - ε2 + t)
    (hrec : ∀ n, v (n + 3) = v (n + 2) - ε2 * v (n + 1) + ε3 * v n) :
    ∃ m1 m2 m3 c1 c2 c3 : ℂ, (∀ n, v n = c1 * m1 ^ n + c2 * m2 ^ n + c3 * m3 ^ n) ∧
      1 / 5 ≤ ‖c1‖ ∧ ‖c2‖ + ‖c3‖ ≤ 5 ∧ 39 / 50 ≤ ‖m1‖ ∧ ‖m2‖ ≤ 1 / 2 * ‖m1‖ ∧
      ‖m3‖ ≤ 1 / 2 * ‖m1‖ := by
  by_cases hε : ε2 = 0
  · have hε3 : ε3 = 0 := by
      subst hε
      have : ‖ε3‖ ≤ 0 := by simpa using h3
      exact norm_le_zero_iff.1 this
    have ht0 : t = 0 := by
      subst hε
      simpa using ht
    subst hε hε3 ht0
    have hv : ∀ n, v (n + 1) = 1 + s := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        match n with
        | 0 => simpa using hv1
        | 1 => simpa using hv2
        | 2 => rw [show 2 + 1 = 0 + 3 by rfl, hrec, show 0 + 2 = 1 + 1 by rfl, ih 1 (by omega)]; simp
        | k + 3 =>
          rw [show k + 3 + 1 = (k + 1) + 3 by ring, hrec, show k + 1 + 2 = (k + 2) + 1 by ring,
            ih (k + 2) (by omega)]
          simp
    refine ⟨1, 0, 0, 1 + s, -s, 0, ?_, ?_, ?_, by norm_num, by simp, by simp⟩
    · intro n
      cases n with
      | zero => simp [hv0]
      | succ k => rw [hv k]; simp
    · have : 1 - ‖s‖ ≤ ‖1 + s‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-s)
        rw [norm_neg, sub_neg_eq_add] at this
        simpa using this
      linarith
    · simp; linarith
  · obtain ⟨m1, m2, m3, hsum, hp, hq, ⟨hm1, hm1', hb, hc, hP, hsep⟩, hσ⟩ := root_structure h2 h3
    have hσpos : 0 < ‖1 - m1‖ := by
      by_contra hcon
      have h0 : ‖1 - m1‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
      have hm2 : m2 = 0 := by
        have : ‖m2‖ ≤ 0 := by rw [h0] at hb; linarith
        exact norm_le_zero_iff.1 this
      have hm3 : m3 = 0 := by
        have : ‖m3‖ ≤ 0 := by rw [h0] at hc; linarith
        exact norm_le_zero_iff.1 this
      apply hε
      rw [← hp, hm2, hm3]; ring
    have hσ0 := hσpos.le
    have ht' : ‖t‖ ≤ 1 / 25 * ‖1 - m1‖ := by
      have e2 : ε2 = m1 * (1 - m1) + m2 * m3 := by
        rw [← hp]
        have : m2 + m3 = 1 - m1 := by linear_combination hsum
        linear_combination m1 * this
      have : ‖ε2‖ ≤ ‖m1‖ * ‖1 - m1‖ + ‖m2 * m3‖ := by
        rw [e2]; exact (norm_add_le _ _).trans (by rw [norm_mul])
      have h5 : ‖m1‖ * ‖1 - m1‖ ≤ 61 / 50 * ‖1 - m1‖ := mul_le_mul_of_nonneg_right hm1' hσ0
      nlinarith
    have hn12 : m1 - m2 ≠ 0 := by
      intro h
      have : m1 = m2 := sub_eq_zero.1 h
      rw [← this] at hb
      linarith
    have hn13 : m1 - m3 ≠ 0 := by
      intro h
      have : m1 = m3 := sub_eq_zero.1 h
      rw [← this] at hc
      linarith
    have hn23 : m2 - m3 ≠ 0 := by
      intro h
      rw [h, norm_zero] at hsep
      linarith
    have hrec' : ∀ n, v (n + 3) = (m1 + m2 + m3) * v (n + 2) -
        (m1 * m2 + m1 * m3 + m2 * m3) * v (n + 1) + (m1 * m2 * m3) * v n := by
      intro n; rw [hsum, hp, hq, one_mul]; exact hrec n
    have cf := closed_form hrec' (sub_ne_zero.1 hn12) (sub_ne_zero.1 hn13) (sub_ne_zero.1 hn23)
    have hA : ∀ x, Aq (v 0) (v 1) (v 2) (m1 + m2 + m3) (m1 * m2 + m1 * m3 + m2 * m3) x
        = x ^ 2 + s * x + t := by
      intro x
      simp only [Aq, hv0, hv1, hv2, hsum, hp]; ring
    refine ⟨m1, m2, m3, (m1 ^ 2 + s * m1 + t) / ((m1 - m2) * (m1 - m3)),
      (m2 ^ 2 + s * m2 + t) / ((m2 - m1) * (m2 - m3)),
      (m3 ^ 2 + s * m3 + t) / ((m3 - m1) * (m3 - m2)), ?_, ?_, ?_, hm1, ?_, ?_⟩
    · intro n
      have := cf n
      simp only [hA] at this
      exact this
    · exact big_coef hm1 hm1' hσ hb hc hs ht' (mul_ne_zero hn12 hn13)
    · have e2 : ‖(m2 ^ 2 + s * m2 + t) / ((m2 - m1) * (m2 - m3))‖ ≤ 5 / 2 :=
        small_coef hm1 hσ hb hsep hσpos hs ht'
      have e3 : ‖(m3 ^ 2 + s * m3 + t) / ((m3 - m1) * (m3 - m2))‖ ≤ 5 / 2 := by
        apply small_coef hm1 hσ hc _ hσpos hs ht'
        rw [norm_sub_rev m3 m2]; exact hsep
      linarith
    · linarith
    · linarith

noncomputable def vL (a z : ℂ) : Fin 4 → ℂ :=
  Matrix.diagonal (colWeight a z) *ᵥ fun _ => (1 : ℂ)

lemma Qleft_succ (a z : ℂ) (n : ℕ) : Qleft a z (n + 1) = ((T a z) ^ n *ᵥ vL a z) 0 := by
  simp [Qleft, vL]

/-- trace of the swap-symmetric block -/
def E1 (a z : ℂ) : ℂ := 1 + a ^ 2 * (1 + a ^ 2) * z + z ^ 2
/-- second elementary symmetric function of the block eigenvalues -/
def E2 (a z : ℂ) : ℂ := z * (1 - a ^ 2) * (a ^ 2 * (z ^ 2 + z + 1) + z)
/-- determinant of the block -/
def E3 (a z : ℂ) : ℂ := a ^ 2 * z ^ 3 * (1 - a ^ 2) ^ 3
def Sc (a z : ℂ) : ℂ := -(z * (1 - a) * ((1 + a) * z + a ^ 2 * (1 - a)))
def T0 (a z : ℂ) : ℂ := a ^ 2 * z ^ 3 * (1 - a) ^ 3 * (1 + a)

lemma T_cubic (a z : ℂ) :
    (T a z) *ᵥ ((T a z) *ᵥ ((T a z) *ᵥ vL a z)) =
      E1 a z • ((T a z) *ᵥ ((T a z) *ᵥ vL a z)) - E2 a z • ((T a z) *ᵥ vL a z)
        + E3 a z • vL a z := by
  ext i
  fin_cases i <;>
  simp [T, colWeight, colCoupling, bit0, bit1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.mul_apply, Matrix.diagonal_apply, vL, E1, E2, E3] <;> ring

lemma T_pow_succ_mulVec (a z : ℂ) (n : ℕ) (w : Fin 4 → ℂ) :
    (T a z) ^ (n + 1) *ᵥ w = (T a z) ^ n *ᵥ ((T a z) *ᵥ w) := by
  rw [pow_succ, ← Matrix.mulVec_mulVec]

lemma Qleft_rec (a z : ℂ) (n : ℕ) :
    Qleft a z (n + 4) = E1 a z * Qleft a z (n + 3) - E2 a z * Qleft a z (n + 2)
      + E3 a z * Qleft a z (n + 1) := by
  have key : (T a z) ^ (n + 3) *ᵥ vL a z =
      E1 a z • ((T a z) ^ (n + 2) *ᵥ vL a z) - E2 a z • ((T a z) ^ (n + 1) *ᵥ vL a z)
        + E3 a z • ((T a z) ^ n *ᵥ vL a z) := by
    rw [T_pow_succ_mulVec a z (n + 2), T_pow_succ_mulVec a z (n + 1), T_pow_succ_mulVec a z n,
      T_pow_succ_mulVec a z (n + 1), T_pow_succ_mulVec a z n, T_pow_succ_mulVec a z n,
      T_cubic]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have := congrFun key 0
  rw [show n + 4 = (n + 3) + 1 from rfl, Qleft_succ, this]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [show n + 3 = (n + 2) + 1 from rfl, show n + 2 = (n + 1) + 1 from rfl]
  simp only [Qleft_succ]

lemma Qleft_one (a z : ℂ) : Qleft a z 1 = 1 := by
  simp [Qleft, colWeight, bit0, bit1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.diagonal_apply]

lemma Qleft_two' (a z : ℂ) : Qleft a z 2 = E1 a z + Sc a z := by
  rw [Qleft_two]; simp only [E1, Sc]; ring

lemma Qleft_three (a z : ℂ) :
    Qleft a z 3 = E1 a z * Qleft a z 2 - E2 a z + T0 a z := by
  have h : Qleft a z 3 = ((T a z) *ᵥ ((T a z) *ᵥ vL a z)) 0 := by
    rw [Qleft_succ a z 2, pow_two, ← Matrix.mulVec_mulVec]
  rw [h, Qleft_two]
  simp [T, colWeight, colCoupling, bit0, bit1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.mul_apply, Matrix.diagonal_apply, vL, E1, E2, T0]
  ring

lemma normsq_mk (x w : ℝ) : ‖(⟨x, w⟩ : ℂ)‖ ^ 2 = x ^ 2 + w ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

lemma E1_eq (a y : ℝ) : E1 (a : ℂ) (I * y) = ⟨1 - y ^ 2, a ^ 2 * (1 + a ^ 2) * y⟩ := by
  apply Complex.ext <;> simp [E1, pow_succ] <;> ring

lemma E2_eq (a y : ℝ) : E2 (a : ℂ) (I * y) =
    ⟨-((1 - a ^ 2) * y ^ 2 * (a ^ 2 + 1)), (1 - a ^ 2) * y * (a ^ 2 * (1 - y ^ 2))⟩ := by
  apply Complex.ext <;> simp [E2, pow_succ] <;> ring

lemma E3_eq (a y : ℝ) : E3 (a : ℂ) (I * y) = ⟨0, -(a ^ 2 * y ^ 3 * (1 - a ^ 2) ^ 3)⟩ := by
  apply Complex.ext <;> simp [E3, pow_succ] <;> ring

lemma Sc_eq (a y : ℝ) : Sc (a : ℂ) (I * y) =
    ⟨(1 - a) * (1 + a) * y ^ 2, -((1 - a) ^ 2 * a ^ 2 * y)⟩ := by
  apply Complex.ext <;> simp [Sc, pow_succ] <;> ring

lemma T0_eq (a y : ℝ) : T0 (a : ℂ) (I * y) = ⟨0, -(a ^ 2 * y ^ 3 * (1 - a) ^ 3 * (1 + a))⟩ := by
  apply Complex.ext <;> simp [T0, pow_succ] <;> ring

lemma normsq_E1 (a y : ℝ) : ‖E1 (a : ℂ) (I * y)‖ ^ 2 =
    (1 - y ^ 2) ^ 2 + (a ^ 2 * (1 + a ^ 2) * y) ^ 2 := by
  rw [E1_eq, normsq_mk]

lemma normsq_E2 (a y : ℝ) : ‖E2 (a : ℂ) (I * y)‖ ^ 2 =
    ((1 - a ^ 2) * y ^ 2 * (a ^ 2 + 1)) ^ 2 + ((1 - a ^ 2) * y * (a ^ 2 * (1 - y ^ 2))) ^ 2 := by
  rw [E2_eq, normsq_mk]; ring

lemma normsq_E3 (a y : ℝ) : ‖E3 (a : ℂ) (I * y)‖ ^ 2 = (a ^ 2 * y ^ 3 * (1 - a ^ 2) ^ 3) ^ 2 := by
  rw [E3_eq, normsq_mk]; ring

lemma normsq_Sc (a y : ℝ) : ‖Sc (a : ℂ) (I * y)‖ ^ 2 =
    ((1 - a) * (1 + a) * y ^ 2) ^ 2 + ((1 - a) ^ 2 * a ^ 2 * y) ^ 2 := by
  rw [Sc_eq, normsq_mk]; ring

lemma E3_T0 (a z : ℂ) : E3 a z = T0 a z * (1 + a) ^ 2 := by
  simp only [E3, T0]; ring

lemma ineq1 (t Y : ℝ) (ht : 81 / 100 ≤ t) (ht1 : t ≤ 1) (hY : 0 ≤ Y) :
    (1 - t) ^ 2 * Y * (t ^ 2 * (1 - Y) ^ 2 + (1 + t) ^ 2 * Y) ≤
      16 / 625 * ((1 - Y) ^ 2 + t ^ 2 * (1 + t) ^ 2 * Y) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hN : t ^ 2 * (t ^ 2 * (1 - Y) ^ 2 + (1 + t) ^ 2 * Y) ≤ (1 - Y) ^ 2 + t ^ 2 * (1 + t) ^ 2 * Y := by
    have : 0 ≤ (1 - t ^ 4) * (1 - Y) ^ 2 := mul_nonneg (by nlinarith [pow_le_one₀ ht0.le ht1 (n := 4)]) (sq_nonneg _)
    nlinarith
  have hE : t ^ 2 * (1 + t) ^ 2 * Y ≤ (1 - Y) ^ 2 + t ^ 2 * (1 + t) ^ 2 * Y := by nlinarith [sq_nonneg (1 - Y)]
  have h1 : 1 - t ≤ 4 / 25 * (t ^ 2 * (1 + t)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht), mul_nonneg (sub_nonneg.2 ht) ht0.le]
  have h2 : (1 - t) ^ 2 ≤ (4 / 25 * (t ^ 2 * (1 + t))) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have key : (1 - t) ^ 2 * Y ≤ 16 / 625 * t ^ 2 * ((1 - Y) ^ 2 + t ^ 2 * (1 + t) ^ 2 * Y) := by
    have h3 : (1 - t) ^ 2 * Y ≤ (4 / 25 * (t ^ 2 * (1 + t))) ^ 2 * Y := mul_le_mul_of_nonneg_right h2 hY
    have h4 : 16 / 625 * t ^ 2 * (t ^ 2 * (1 + t) ^ 2 * Y) ≤
        16 / 625 * t ^ 2 * ((1 - Y) ^ 2 + t ^ 2 * (1 + t) ^ 2 * Y) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    nlinarith
  set E := (1 - Y) ^ 2 + t ^ 2 * (1 + t) ^ 2 * Y with hEdef
  set N := t ^ 2 * (1 - Y) ^ 2 + (1 + t) ^ 2 * Y with hNdef
  have hE0 : 0 ≤ E := by positivity
  have h5 : t ^ 2 * ((1 - t) ^ 2 * Y * N) ≤ (1 - t) ^ 2 * Y * E := by
    have : 0 ≤ (1 - t) ^ 2 * Y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hN this]
  have h6 : (1 - t) ^ 2 * Y * E ≤ 16 / 625 * t ^ 2 * E * E := mul_le_mul_of_nonneg_right key hE0
  have h7 : t ^ 2 * ((1 - t) ^ 2 * Y * N) ≤ t ^ 2 * (16 / 625 * E ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h7 (by positivity)

lemma ineq2 (t Y : ℝ) (ht : 81 / 100 ≤ t) (ht1 : t ≤ 1) (hY : 0 ≤ Y) :
    81 * t ^ 2 * (1 - t) ^ 2 * Y * ((1 - Y) ^ 2 + t ^ 2 * (1 + t) ^ 2 * Y) ≤
      (t ^ 2 * (1 - Y) ^ 2 + (1 + t) ^ 2 * Y) ^ 2 := by
  have ht0 : 0 < t := by linarith
  set E := (1 - Y) ^ 2 + t ^ 2 * (1 + t) ^ 2 * Y with hEdef
  set N := t ^ 2 * (1 - Y) ^ 2 + (1 + t) ^ 2 * Y with hNdef
  have hE0 : 0 ≤ E := by positivity
  have hN1 : t ^ 2 * E ≤ N := by
    have : 0 ≤ (1 + t) ^ 2 * Y * (1 - t ^ 4) :=
      mul_nonneg (by positivity) (by nlinarith [pow_le_one₀ ht0.le ht1 (n := 4)])
    nlinarith
  have hN2 : (1 + t) ^ 2 * Y ≤ N := by nlinarith [sq_nonneg (1 - Y), sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg (1 - Y))]
  have hN3 : (t ^ 2 * E) * ((1 + t) ^ 2 * Y) ≤ N * N :=
    mul_le_mul hN1 hN2 (by positivity) (by positivity)
  have h81 : 81 * (1 - t) ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
  have : 81 * t ^ 2 * (1 - t) ^ 2 * Y * E ≤ (t ^ 2 * E) * ((1 + t) ^ 2 * Y) := by
    have h := mul_le_mul_of_nonneg_left h81 (show 0 ≤ t ^ 2 * Y * E by positivity)
    nlinarith
  nlinarith

lemma ineq3 (a Y : ℝ) (ha : 9 / 10 ≤ a) (ha1 : a ≤ 1) (hY : 0 ≤ Y) :
    25 * (((1 - a) * (1 + a)) ^ 2 * Y ^ 2 + ((1 - a) ^ 2 * a ^ 2) ^ 2 * Y) ≤
      (1 - Y) ^ 2 + (a ^ 2 * (1 + a ^ 2)) ^ 2 * Y := by
  have hb : (1 - a) * (1 + a) ≤ 19 / 100 := by nlinarith
  have hb0 : 0 ≤ (1 - a) * (1 + a) := mul_nonneg (by linarith) (by linarith)
  have hb2 : ((1 - a) * (1 + a)) ^ 2 ≤ (19 / 100) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have hd : (1 - a) ^ 2 * a ^ 2 ≤ 1 / 100 := by nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha1)]
  have hd0 : 0 ≤ (1 - a) ^ 2 * a ^ 2 := by positivity
  have hd2 : ((1 - a) ^ 2 * a ^ 2) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have hc : 2 ≤ (a ^ 2 * (1 + a ^ 2)) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha)]
  have h1 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg Y)
  have h2 := mul_le_mul_of_nonneg_right hd2 hY
  have h3 := mul_le_mul_of_nonneg_right hc hY
  nlinarith [sq_nonneg Y]

lemma normsq_T0 (a y : ℝ) : ‖T0 (a : ℂ) (I * y)‖ ^ 2 = (a ^ 2 * y ^ 3 * (1 - a) ^ 3 * (1 + a)) ^ 2 := by
  rw [T0_eq, normsq_mk]; ring

lemma c_two {a : ℝ} (ha : 9 / 10 ≤ a) : 2 ≤ (a ^ 2 * (1 + a ^ 2)) ^ 2 := by
  have ht : 81 / 100 ≤ a ^ 2 := by nlinarith
  have hu : 146 / 100 ≤ a ^ 2 * (1 + a ^ 2) := by nlinarith
  nlinarith

lemma hyp_E1' {a : ℝ} (ha : 9 / 10 ≤ a) (y : ℝ) :
    (y ^ 2) ^ 2 + 1 ≤ ‖E1 (a : ℂ) (I * y)‖ ^ 2 := by
  rw [normsq_E1]
  have := mul_le_mul_of_nonneg_right (c_two ha) (sq_nonneg y)
  nlinarith [sq_nonneg (1 - y ^ 2)]

lemma hyp1 {a : ℝ} (ha : 9 / 10 ≤ a) (ha1 : a ≤ 1) (y : ℝ) :
    ‖E2 (a : ℂ) (I * y)‖ ≤ 4 / 25 * ‖E1 (a : ℂ) (I * y)‖ ^ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  have h := ineq1 (a ^ 2) (y ^ 2) (by nlinarith) (by nlinarith) (sq_nonneg y)
  have e2 := normsq_E2 a y
  have e1 := normsq_E1 a y
  have : (4 / 25 * ‖E1 (a : ℂ) (I * y)‖ ^ 2) ^ 2 = 16 / 625 * (‖E1 (a : ℂ) (I * y)‖ ^ 2) ^ 2 := by ring
  rw [this, e2, e1]
  nlinarith [h]

lemma hyp2 {a : ℝ} (ha : 9 / 10 ≤ a) (ha1 : a ≤ 1) (y : ℝ) :
    ‖E3 (a : ℂ) (I * y)‖ * ‖E1 (a : ℂ) (I * y)‖ ≤ ‖E2 (a : ℂ) (I * y)‖ ^ 2 / 9 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  have h := ineq2 (a ^ 2) (y ^ 2) (by nlinarith) (by nlinarith) (sq_nonneg y)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (1 - a ^ 2) ^ 4 * (y ^ 2) ^ 2 by positivity)
  have e2 := normsq_E2 a y
  have e1 := normsq_E1 a y
  have e3 := normsq_E3 a y
  rw [mul_pow, e3, e1, div_pow, ← pow_mul, show 2 * 2 = 4 by rfl]
  have : ‖E2 (a : ℂ) (I * y)‖ ^ 4 = (‖E2 (a : ℂ) (I * y)‖ ^ 2) ^ 2 := by ring
  rw [this, e2]
  nlinarith [h']

lemma hyp3 {a : ℝ} (ha : 9 / 10 ≤ a) (ha1 : a ≤ 1) (y : ℝ) :
    ‖Sc (a : ℂ) (I * y)‖ ≤ ‖E1 (a : ℂ) (I * y)‖ / 5 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  have h := ineq3 a (y ^ 2) ha ha1 (sq_nonneg y)
  rw [div_pow, normsq_Sc, normsq_E1]
  nlinarith [h]

lemma hyp4 {a : ℝ} (ha : 9 / 10 ≤ a) (ha1 : a ≤ 1) (y : ℝ) :
    50 * ‖T0 (a : ℂ) (I * y)‖ ≤ ‖E2 (a : ℂ) (I * y)‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
  rw [mul_pow, normsq_T0, normsq_E2]
  have hN : (a ^ 2 * y ^ 2) ^ 2 ≤ y ^ 2 * (a ^ 2 + 1) ^ 2 + a ^ 4 * (1 - y ^ 2) ^ 2 := by
    have h1 : 0 ≤ y ^ 2 * ((a ^ 2 + 1) ^ 2 - 2 * a ^ 4) :=
      mul_nonneg (sq_nonneg y) (by have : a ^ 4 ≤ 1 := pow_le_one₀ (by linarith) ha1; nlinarith [sq_nonneg a])
    nlinarith [sq_nonneg (a ^ 2)]
  have hd : 2500 * (1 - a) ^ 4 ≤ 1 := by
    have h1 : 1 - a ≤ 1 / 10 := by linarith
    have h2 : (1 - a) ^ 4 ≤ (1 / 10) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    nlinarith
  have hfac : 0 ≤ (1 - a ^ 2) ^ 2 * y ^ 2 := by positivity
  have key : 2500 * (a ^ 2 * y ^ 3 * (1 - a) ^ 3 * (1 + a)) ^ 2 =
      (1 - a ^ 2) ^ 2 * y ^ 2 * (2500 * ((1 - a) ^ 4 * (a ^ 2 * y ^ 2) ^ 2)) := by ring
  have hmain : 2500 * ((1 - a) ^ 4 * (a ^ 2 * y ^ 2) ^ 2) ≤
      y ^ 2 * (a ^ 2 + 1) ^ 2 + a ^ 4 * (1 - y ^ 2) ^ 2 := by
    have h0 : 0 ≤ (a ^ 2 * y ^ 2) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_right hd h0
    nlinarith
  have := mul_le_mul_of_nonneg_left hmain hfac
  nlinarith [this]

theorem uniformDominance_nine_tenths : UniformDominance (9 / 10) 25 (1 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a ha y
  obtain ⟨ha0, ha1⟩ := ha
  have hE1sq := hyp_E1' ha0 y
  have hn1 : 0 < ‖E1 (a : ℂ) (I * y)‖ := by
    have : 0 ≤ ‖E1 (a : ℂ) (I * y)‖ := norm_nonneg _
    by_contra h
    have h0 : ‖E1 (a : ℂ) (I * y)‖ = 0 := le_antisymm (not_lt.1 h) this
    rw [h0] at hE1sq
    nlinarith [sq_nonneg (y ^ 2)]
  have hE1ne : E1 (a : ℂ) (I * y) ≠ 0 := norm_pos_iff.1 hn1
  have h1 := hyp1 ha0 ha1 y
  have h2 := hyp2 ha0 ha1 y
  have h3 := hyp3 ha0 ha1 y
  have h4 := hyp4 ha0 ha1 y
  generalize hz : (I * (y : ℂ)) = z at *
  generalize he1 : E1 (a : ℂ) z = e1 at *
  have n1pos := hn1
  set n1 := ‖e1‖ with hn1def
  have hq2 : ‖E2 (a : ℂ) z / e1 ^ 2‖ ≤ 4 / 25 := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    linarith
  have hq3 : ‖E3 (a : ℂ) z / e1 ^ 3‖ ≤ ‖E2 (a : ℂ) z / e1 ^ 2‖ ^ 2 / 9 := by
    rw [norm_div, norm_div, norm_pow, norm_pow, div_pow, ← pow_mul]
    have e : ‖E3 (a : ℂ) z‖ / n1 ^ 3 = (‖E3 (a : ℂ) z‖ * n1) / n1 ^ 4 := by
      field_simp
    rw [e]
    calc (‖E3 (a : ℂ) z‖ * n1) / n1 ^ 4 ≤ (‖E2 (a : ℂ) z‖ ^ 2 / 9) / n1 ^ 4 := by gcongr
      _ = _ := by rw [show 2 * 2 = 4 from rfl]; ring
  have hqs : ‖Sc (a : ℂ) z / e1‖ ≤ 1 / 5 := by
    rw [norm_div, div_le_iff₀ n1pos]; linarith
  have hqt : ‖T0 (a : ℂ) z / e1 ^ 2‖ ≤ ‖E2 (a : ℂ) z / e1 ^ 2‖ / 50 := by
    rw [norm_div, norm_div, norm_pow]
    have : ‖E2 (a : ℂ) z‖ / n1 ^ 2 / 50 = (‖E2 (a : ℂ) z‖ / 50) / n1 ^ 2 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hv0 : Qleft (a : ℂ) z 1 / e1 ^ 0 = 1 := by rw [Qleft_one]; simp
  have hv1 : Qleft (a : ℂ) z (1 + 1) / e1 ^ 1 = 1 + Sc (a : ℂ) z / e1 := by
    rw [show 1 + 1 = 2 from rfl, Qleft_two', ← he1]
    rw [he1]; field_simp
  have hv2 : Qleft (a : ℂ) z (2 + 1) / e1 ^ 2 =
      1 + Sc (a : ℂ) z / e1 - E2 (a : ℂ) z / e1 ^ 2 + T0 (a : ℂ) z / e1 ^ 2 := by
    rw [show 2 + 1 = 3 from rfl, Qleft_three, Qleft_two', he1]
    field_simp
  have hrec : ∀ n : ℕ, Qleft (a : ℂ) z (n + 3 + 1) / e1 ^ (n + 3) =
      Qleft (a : ℂ) z (n + 2 + 1) / e1 ^ (n + 2)
        - E2 (a : ℂ) z / e1 ^ 2 * (Qleft (a : ℂ) z (n + 1 + 1) / e1 ^ (n + 1))
        + E3 (a : ℂ) z / e1 ^ 3 * (Qleft (a : ℂ) z (n + 1) / e1 ^ n) := by
    intro n
    have := Qleft_rec (a : ℂ) z n
    rw [he1] at this
    rw [show n + 3 + 1 = n + 4 from rfl, this, show n + 2 + 1 = n + 3 from rfl,
      show n + 1 + 1 = n + 2 from rfl]
    field_simp
    ring
  obtain ⟨m1, m2, m3, c1, c2, c3, hv, hc1, hc23, hm1, hm2, hm3⟩ :=
    normalized_decomp hq2 hq3 hqs hqt (fun n => Qleft (a : ℂ) z (n + 1) / e1 ^ n)
      (by simpa using hv0) (by simpa using hv1) (by simpa using hv2) (by simpa using hrec)
  refine ⟨c1, c2, c3, e1 * m1, e1 * m2, e1 * m3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have := hv n
    have e : Qleft (a : ℂ) z (n + 1) = e1 ^ n * (Qleft (a : ℂ) z (n + 1) / e1 ^ n) := by
      field_simp
    rw [e, this, mul_pow, mul_pow, mul_pow]
    ring
  · intro h; rw [h, norm_zero] at hc1; norm_num at hc1
  · have : 0 < ‖e1 * m1‖ := by rw [norm_mul]; exact mul_pos hn1 (by linarith)
    exact norm_pos_iff.1 this
  · rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hm2 (norm_nonneg e1)]
  · rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hm3 (norm_nonneg e1)]
  · linarith

/-- **No imaginary-axis zeros for left-fixed cylinders of width at least six at `a ≥ 9/10`.**
For every real `a ∈ [9/10, 1]`, every real `y` and every `L ≥ 6`, `Qleft a (I*y) L ≠ 0`.
This is `Qleft_ne_zero_of_uniformDominance` instantiated at `K = 25`, `ρ = 1/2`
(`25 * (1/2)^(L-1) ≤ 25/32 < 1` for `L ≥ 6`). It does not by itself give `Re ζ < 0`; that step
(continuity of the zeros in `a`, from `Qleft 1 = (1+ζ)^(2(L-1))`) is not formalized here. -/
theorem Qleft_ne_zero_nine_tenths {L : ℕ} (hL : 6 ≤ L) :
    ∀ a : ℝ, a ∈ Set.Icc (9 / 10 : ℝ) 1 → ∀ y : ℝ, Qleft a (I * y) L ≠ 0 := by
  refine Qleft_ne_zero_of_uniformDominance uniformDominance_nine_tenths (by omega) ?_
  have h : (1 / 2 : ℝ) ^ (L - 1) ≤ (1 / 2) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc (25 : ℝ) * (1 / 2) ^ (L - 1) ≤ 25 * (1 / 2) ^ 5 := by gcongr
    _ < 1 := by norm_num

end FixedEndCylinder
end SteinGate
