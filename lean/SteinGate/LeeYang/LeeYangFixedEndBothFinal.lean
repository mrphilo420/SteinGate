/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Final assembly of the both-fixed theorem: `Qboth a (I*y) L ≠ 0` for `a ∈ [a_c*, 1]`, all real `y`

Assembles
* the coverage lemma `Qboth_ne_zero_cover` (global part, on `[gridLoB,1] × [0,∞) \ E`),
* the local punctured-box lemma `LocalB.Qboth_ne_zero_local_punctured` (`n₀ = 3`),
* the exceptional-point theorem `Qboth_ne_zero_exceptional_y`,
* `y < 0` (complex conjugation; `y = 0` is already inside the cover since `InEB` forces
  `y ≥ 1 - 10⁻¹² > 0`).

and records the passage to the threshold `a_both(L) = sSup (SigmaBoth L)`: every imaginary-axis
zero of `Qboth_L` has `a < a_c*`, hence `a_both(L) ≤ a_c*`; strictness follows as soon as the
supremum is attained (the "last crossing" property, `aFBoth_lt_of_mem`).

No `sorry`, no `native_decide`, no new axiom.
-/
import SteinGate.LeeYang.LeeYangFixedEndBothCoverAll
import SteinGate.LeeYang.LeeYangFixedEndBothLocalLemma
import SteinGate.LeeYang.LeeYangFixedEndBothExceptional
import SteinGate.LeeYang.LeeYangFixedEndCriterion
import SteinGate.LeeYang.LeeYangFixedEndCriterionThresholds

namespace SteinGate
namespace FixedEndCylinder
open Complex Polynomial

/-! ### Conjugation symmetry and `y = 0` -/

/-- Conjugation commutes with evaluation of a real polynomial. -/
lemma conj_eval₂ (p : ℝ[X]) (z : ℂ) :
    (starRingEnd ℂ) (p.eval₂ (algebraMap ℝ ℂ) z) = p.eval₂ (algebraMap ℝ ℂ) ((starRingEnd ℂ) z) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  simp only [map_sum, map_mul, map_pow]
  simp

/-- **Conjugation symmetry (both-fixed).**  For real `a, y`:
`Qboth a (I*(-y)) L = conj (Qboth a (I*y) L)`. -/
theorem Qboth_neg_y (a y : ℝ) (L : ℕ) :
    Qboth (a : ℂ) (I * ((-y : ℝ) : ℂ)) L = (starRingEnd ℂ) (Qboth (a : ℂ) (I * y) L) := by
  rw [Criterion.Qboth_eq_eval₂, Criterion.Qboth_eq_eval₂]
  rw [conj_eval₂]
  congr 1
  apply Complex.ext <;> simp

/-- `Qboth a z 0 = 1` (width `0` is the empty product, whose `(0,0)` entry is `1`). -/
theorem Qboth_L_zero (a z : ℂ) : Qboth a z 0 = 1 := by
  simp [Qboth, colWeight, bit0, bit1]

/-- `Qboth a 0 L = 1` (the `v = 0` column of the transfer matrix has weight `1`). -/
theorem Qboth_zero_z (a : ℂ) (L : ℕ) : Qboth a 0 L = 1 := by
  have key : ∀ n, vB a 0 n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => exact vB_zero a 0
      | 1 => exact vB_one a 0
      | 2 => rw [vB_two]; simp
      | n + 3 =>
        rw [vB_rec, ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]
        simp [E1, E2, E3]
  match L with
  | 0 => simp [Qboth, colWeight, bit0, bit1]
  | L + 1 => simpa [vB] using key L

/-! ### Nonnegative `y` -/

/-- **Both-fixed theorem, nonnegative `y`.**  For a critical coupling `a0 ≤ a ≤ 1` and `y ≥ 0`,
`Qboth a (I*y) L ≠ 0` for every `L ≥ 1`. -/
theorem Qboth_ne_zero_nonneg {a0 : ℝ} (hcrit : IsACritical a0) {a y : ℝ}
    (ha : a0 ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y) {L : ℕ} (hL : 1 ≤ L) :
    Qboth (a : ℂ) (I * y) L ≠ 0 := by
  obtain ⟨hlo, hhi⟩ := LocalB.a0_memB hcrit
  by_cases hE : InEB a y
  · obtain ⟨e1, e2, e3, e4⟩ := hE
    rw [gridRhoB_cast] at e2 e3 e4
    by_cases hp : (a, y) = (a0, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact Qboth_ne_zero_exceptional_y hcrit hL
    · refine LocalB.Qboth_ne_zero_local_punctured hcrit ha ?_ ?_ hp hL
      · linarith
      · rw [abs_le]; constructor <;> linarith
  · exact Qboth_ne_zero_cover (by linarith) ha1 hy hE L hL

/-- **The both-fixed theorem.**  For every critical coupling `a0` (root of the octic in `(0,1)`),
every `a ∈ [a0, 1]`, every real `y` and every width `L ≥ 1`, `Qboth a (I*y) L ≠ 0`. -/
theorem Qboth_ne_zero_all {a0 : ℝ} (hcrit : IsACritical a0) {a y : ℝ}
    (ha : a0 ≤ a) (ha1 : a ≤ 1) {L : ℕ} (hL : 1 ≤ L) :
    Qboth (a : ℂ) (I * y) L ≠ 0 := by
  rcases le_or_gt 0 y with hy | hy
  · exact Qboth_ne_zero_nonneg hcrit ha ha1 hy hL
  · have h := Qboth_ne_zero_nonneg hcrit ha ha1 (y := -y) (by linarith) hL
    have e := Qboth_neg_y a (-y) L
    rw [neg_neg] at e
    rw [e]
    intro h0
    exact h (by simpa using h0)

/-- The same statement with the cover's own lower bound `gridLoB ≤ a` as the hypothesis
(the cover half only needs `gridLoB ≤ a`; the local half needs `a_c* ≤ a`). -/
theorem Qboth_ne_zero_all_of_grid {a0 : ℝ} (hcrit : IsACritical a0) {a y : ℝ}
    (_hgrid : (gridLoB : ℝ) ≤ a) (ha : a0 ≤ a) (ha1 : a ≤ 1) {L : ℕ} (hL : 1 ≤ L) :
    Qboth (a : ℂ) (I * y) L ≠ 0 :=
  Qboth_ne_zero_all hcrit ha ha1 hL

/-! ### The passage to the threshold `a_both(L)` -/

/-- **Every imaginary-axis zero lies below `a_c*`.**  If `Qboth_L` has a purely imaginary zero at
coupling `a ∈ (0,1)`, then `a < a0` for every critical coupling `a0`. -/
theorem SigmaBoth_subset_lt {a0 : ℝ} (hcrit : IsACritical a0) (L : ℕ) :
    Criterion.SigmaBoth L ⊆ {a : ℝ | a < a0} := by
  intro a ha
  obtain ⟨h0, h1, z, hzre, hz⟩ := ha
  rcases L with _ | L
  · exfalso
    rw [Qboth_L_zero] at hz
    exact one_ne_zero hz
  · by_contra hcon
    have hcon' : a0 ≤ a := le_of_not_gt hcon
    have hz' : Qboth (a : ℂ) (I * (z.im : ℂ)) (L + 1) = 0 := by
      have e : z = I * (z.im : ℂ) := by
        apply Complex.ext <;> simp [hzre]
      rwa [e] at hz
    exact Qboth_ne_zero_all hcrit hcon' (le_of_lt h1) (Nat.succ_le_succ (Nat.zero_le _)) hz'

/-- **`a_both(L) ≤ a_c*`.**  The last imaginary-axis crossing is at most the critical coupling. -/
theorem aFBoth_le {a0 : ℝ} (hcrit : IsACritical a0) (L : ℕ) :
    Criterion.aFBoth L ≤ a0 := by
  unfold Criterion.aFBoth
  rcases (Criterion.SigmaBoth L).eq_empty_or_nonempty with hem | hne
  · rw [hem, Real.sSup_empty]
    linarith [hcrit.1]
  · exact csSup_le hne (fun a ha => le_of_lt (SigmaBoth_subset_lt hcrit L ha))

/-- **A concrete unconditional instance: `a_both(4) < a_c*`.**

`Qboth_4` has exactly one imaginary-axis crossing, at the root `a₁ ≈ 0.7373527057` of
`F₂ = 2(a⁶+a⁴+a²-1)` (`SigmaBoth_four_eq`), which is far below `a_c* ≥ gridLoB`.-/
theorem aFBoth_four_lt {a0 : ℝ} (hcrit : IsACritical a0) : Criterion.aFBoth 4 < a0 := by
  obtain ⟨a1, hl, hh, hF, hu⟩ := Criterion.F2_root
  have h0 : 0 < a1 := lt_trans (by norm_num) hl
  have h1 : a1 < 1 := lt_trans hh (by norm_num)
  have hSigma := Criterion.SigmaBoth_four_eq h0 h1 hF hu
  have haF : Criterion.aFBoth 4 = a1 := by simp [Criterion.aFBoth, hSigma]
  have ha0lo : (863785 : ℝ) / 1000000 ≤ a0 := (LocalIndep.a0_mem hcrit).1
  rw [haF]
  linarith

/-- **`a_both(L) < a_c*` from the last-crossing property.**  If the supremum `a_both(L)` is
itself an imaginary-axis crossing (the "last crossing" is attained, which is the content of the
paper's `thm:last` converse), then it is strictly below `a_c*`. -/
theorem aFBoth_lt_of_mem {a0 : ℝ} (hcrit : IsACritical a0) (L : ℕ)
    (hmem : Criterion.aFBoth L ∈ Criterion.SigmaBoth L) : Criterion.aFBoth L < a0 :=
  SigmaBoth_subset_lt hcrit L hmem

end FixedEndCylinder
end SteinGate
