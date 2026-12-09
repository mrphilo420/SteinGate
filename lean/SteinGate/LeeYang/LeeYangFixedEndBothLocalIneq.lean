/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Both-fixed local punctured box: the final numerical inequality

Analogue of `LocalAlg.final_ineq` for the shifted (`n₀ = 3`) both-fixed sequence.  The
numerical shape of the shifted sequence is different from the left-fixed one: at the
exceptional point the effective coefficient is `e ≈ 0.0556 + 0.2198 i` (left: `≈ 0.268 + 0.651 i`),
while `μ ≈ 0.6363 i`, `l₃ ≈ 0.0302 i`, `c₃ ≈ 0` are the same.  The three conclusions are

* `‖μ - d/2‖ < ‖μ + d/2‖` (`Re(conj μ d) > 0`),
* `‖l₃‖ ≤ ‖μ + d/2‖`,
* `‖e - d/2‖ + ‖c₃‖/‖1 - c₃‖ · ‖d‖ < ‖e + d/2‖` (the `|c₁| > |c₂| + |c₃|` reduction).

The constants are chosen with slack: `|Re e| ≤ 58/1000`, `217/1000 ≤ Im e` are what the
rational-ball enclosures of `LeeYangFixedEndBothLocalData` deliver.

No `sorry`, no `native_decide`, no new axiom.
-/
import SteinGate.LeeYang.LeeYangFixedEndLocalAlgebra

namespace SteinGate
namespace FixedEndCylinder
namespace LocalB

open Complex

/-- The three inequalities needed by the three-term non-vanishing criterion, for the
both-fixed numerical profile. -/
lemma final_ineqB {mu e l3 c3 d : ℂ}
    (hmu_re : |mu.re| ≤ 1 / 1000) (hmu_im : 635 / 1000 ≤ mu.im)
    (he_re : |e.re| ≤ 58 / 1000)
    (he_im : 217 / 1000 ≤ e.im) (he_im' : e.im ≤ 223 / 1000)
    (hl3 : ‖l3‖ ≤ 31 / 1000) (hc3 : ‖c3‖ ≤ 1 / 50)
    (hd0 : d ≠ 0) (hdim : 0 ≤ d.im) (hsec : 3 * d.re ^ 2 ≤ 5 * d.im ^ 2)
    (hdn : ‖d‖ ≤ 1 / 50) :
    ‖mu - d / 2‖ < ‖mu + d / 2‖ ∧ ‖l3‖ ≤ ‖mu + d / 2‖ ∧
      ‖e - d / 2‖ + ‖c3‖ / ‖1 - c3‖ * ‖d‖ < ‖e + d / 2‖ := by
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hdsq := LocalAlg.normsq_eq d
  set X := d.re with hX
  set Y := d.im with hY
  have hXY : |X| ≤ 13 / 10 * Y := by
    apply abs_le_of_sq_le_sq _ (by linarith)
    nlinarith
  have hYd : ‖d‖ ≤ 17 / 10 * Y := by
    have : ‖d‖ ^ 2 ≤ (17 / 10 * Y) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (by norm_num)).1 this
  have hYpos : 0 < Y := by linarith
  have hX1 := (abs_le.1 hXY).1
  have hX2 := (abs_le.1 hXY).2
  have hmuim : mu.im ≤ ‖mu‖ := le_trans (le_abs_self _) (Complex.abs_im_le_norm mu)
  have hmun : 635 / 1000 ≤ ‖mu‖ := le_trans hmu_im hmuim
  have hmX : -(1 / 1000 * (13 / 10 * Y)) ≤ mu.re * X := by
    have h1 : |mu.re * X| ≤ 1 / 1000 * (13 / 10 * Y) := by
      rw [abs_mul]
      exact mul_le_mul hmu_re hXY (abs_nonneg _) (by norm_num)
    exact (abs_le.1 h1).1
  have hmY : 635 / 1000 * Y ≤ mu.im * Y := mul_le_mul_of_nonneg_right hmu_im hYpos.le
  refine ⟨?_, ?_, ?_⟩
  · apply LocalAlg.lt_of_sq_lt (norm_nonneg _) (norm_nonneg _)
    rw [LocalAlg.normsq_eq, LocalAlg.normsq_eq]
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    have hkey : ((mu.re + X / 2) ^ 2 + (mu.im + Y / 2) ^ 2)
        - ((mu.re - X / 2) ^ 2 + (mu.im - Y / 2) ^ 2) = 2 * (mu.re * X + mu.im * Y) := by
      ring
    linarith
  · have h1 : ‖mu‖ - ‖d / 2‖ ≤ ‖mu + d / 2‖ := by
      have := norm_sub_norm_le mu (-(d / 2))
      rw [norm_neg, sub_neg_eq_add] at this
      exact this
    rw [LocalAlg.norm_half] at h1
    linarith
  · have hκ : ‖c3‖ / ‖1 - c3‖ ≤ 1 / 49 := by
      have h1 : 49 / 50 ≤ ‖1 - c3‖ := by
        have := norm_sub_norm_le (1 : ℂ) c3
        simp at this
        linarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hΔ : 141 / 1000 * Y ≤ e.re * X + e.im * Y := by
      have h1 : -(58 / 1000 * (13 / 10 * Y)) ≤ e.re * X := by
        have h2 : |e.re * X| ≤ 58 / 1000 * (13 / 10 * Y) := by
          rw [abs_mul]
          exact mul_le_mul he_re hXY (abs_nonneg _) (by norm_num)
        exact (abs_le.1 h2).1
      have h3 : 217 / 1000 * Y ≤ e.im * Y := mul_le_mul_of_nonneg_right he_im hYpos.le
      linarith
    have heN : ‖e‖ ≤ 24 / 100 := by
      have h1 : e.re ^ 2 ≤ (58 / 1000) ^ 2 := by
        have := (abs_le.1 he_re); nlinarith
      have h2 : e.im ^ 2 ≤ (223 / 1000) ^ 2 := by
        have h3 : |e.im| ≤ 223 / 1000 := by
          rw [abs_le]; constructor <;> linarith
        have := (abs_le.1 h3); nlinarith
      have h3 : ‖e‖ ^ 2 ≤ (24 / 100) ^ 2 := by rw [LocalAlg.normsq_eq]; nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h3
    have hNp : ‖e + d / 2‖ ≤ 25 / 100 := by
      have := norm_add_le e (d / 2); rw [LocalAlg.norm_half] at this; linarith
    have hNm : ‖e - d / 2‖ ≤ 25 / 100 := by
      have := norm_sub_le e (d / 2); rw [LocalAlg.norm_half] at this; linarith
    have hdiff : ‖e + d / 2‖ ^ 2 - ‖e - d / 2‖ ^ 2 = 2 * (e.re * X + e.im * Y) := by
      rw [LocalAlg.normsq_eq, LocalAlg.normsq_eq]
      simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring
    have hp := norm_nonneg (e + d / 2)
    have hm := norm_nonneg (e - d / 2)
    have hprod : (‖e + d / 2‖ - ‖e - d / 2‖) * (‖e + d / 2‖ + ‖e - d / 2‖) ≥ 141 / 500 * Y := by
      have h4 : (‖e + d / 2‖ - ‖e - d / 2‖) * (‖e + d / 2‖ + ‖e - d / 2‖)
          = ‖e + d / 2‖ ^ 2 - ‖e - d / 2‖ ^ 2 := by ring
      rw [h4, hdiff]; linarith
    have hgp : 0 ≤ ‖e + d / 2‖ - ‖e - d / 2‖ := by
      by_contra h2
      push Not at h2
      have : (‖e + d / 2‖ - ‖e - d / 2‖) * (‖e + d / 2‖ + ‖e - d / 2‖) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h2.le (add_nonneg hp hm)
      linarith
    have hgap : ‖e + d / 2‖ - ‖e - d / 2‖ ≥ 141 / 250 * Y := by
      by_contra hcon
      push Not at hcon
      have hS : ‖e + d / 2‖ + ‖e - d / 2‖ ≤ 1 / 2 := by linarith
      have h1 := mul_le_mul_of_nonneg_left hS hgp
      linarith
    have h49 : ‖c3‖ / ‖1 - c3‖ * ‖d‖ ≤ 1 / 49 * ‖d‖ := mul_le_mul_of_nonneg_right hκ hdpos.le
    have hYd' : ‖d‖ ≤ 17 / 10 * Y := hYd
    linarith

end LocalB
end FixedEndCylinder
end SteinGate
