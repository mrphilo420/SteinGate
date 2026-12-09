/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Final assembly of Theorem 7.2 (paper 19): `Qleft a (I*y) L ≠ 0` for `a ∈ [a_c*, 1]`, all real `y`

Assembles
* the coverage lemma `Cover.ne_zero` (global part, on `[lo,1] × [0,∞) \ E`),
* the local punctured-box lemma `LocalIndep.Qleft_ne_zero_local_punctured`,
* the exceptional-point theorem `Qleft_ne_zero_exceptional_y`,
* `y = 0` (`Qleft a 0 L = 1`) and `y < 0` (complex conjugation).

The cover is an explicit hypothesis `cv : Cover I` (to be instantiated by the concrete list of
certified boxes); `I : M2Iface D` carries the (separately proved) soundness of the M2 checker.
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverTree
import SteinGate.LeeYang.LeeYangFixedEndLocalIndependent

namespace SteinGate
namespace FixedEndCylinder
open Complex

/-! ### Conjugation symmetry and `y = 0` -/

section Conj

lemma E1_conj (a z : ℂ) : E1 ((starRingEnd ℂ) a) ((starRingEnd ℂ) z) = (starRingEnd ℂ) (E1 a z) := by
  simp [E1]
lemma E2_conj (a z : ℂ) : E2 ((starRingEnd ℂ) a) ((starRingEnd ℂ) z) = (starRingEnd ℂ) (E2 a z) := by
  simp [E2]
lemma E3_conj (a z : ℂ) : E3 ((starRingEnd ℂ) a) ((starRingEnd ℂ) z) = (starRingEnd ℂ) (E3 a z) := by
  simp [E3]
lemma Sc_conj (a z : ℂ) : Sc ((starRingEnd ℂ) a) ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Sc a z) := by
  simp [Sc]
lemma T0_conj (a z : ℂ) : T0 ((starRingEnd ℂ) a) ((starRingEnd ℂ) z) = (starRingEnd ℂ) (T0 a z) := by
  simp [T0]

lemma uSeq_conj (a z : ℂ) (n : ℕ) :
    uSeq ((starRingEnd ℂ) a) ((starRingEnd ℂ) z) n = (starRingEnd ℂ) (uSeq a z n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [uSeq_zero]
    | 1 => rw [uSeq_one, uSeq_one, E1_conj, Sc_conj]; simp
    | 2 =>
      rw [uSeq_two, uSeq_two, E1_conj, Sc_conj, E2_conj, T0_conj]; simp
    | n + 3 =>
      rw [uSeq_rec, uSeq_rec, ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega),
        E1_conj, E2_conj, E3_conj]
      simp

/-- **Conjugation symmetry.**  `Qleft (conj a) (conj z) L = conj (Qleft a z L)` for `L ≥ 1`. -/
lemma Qleft_conj (a z : ℂ) {L : ℕ} (hL : 1 ≤ L) :
    Qleft ((starRingEnd ℂ) a) ((starRingEnd ℂ) z) L = (starRingEnd ℂ) (Qleft a z L) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  exact uSeq_conj a z n

/-- For real `a, y`: `Qleft a (I*(-y)) L = conj (Qleft a (I*y) L)`. -/
theorem Qleft_neg_y (a y : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    Qleft (a : ℂ) (I * ((-y : ℝ) : ℂ)) L = (starRingEnd ℂ) (Qleft (a : ℂ) (I * y) L) := by
  have h := Qleft_conj (a : ℂ) (I * y) hL
  have e1 : (starRingEnd ℂ) (a : ℂ) = a := Complex.conj_ofReal a
  have e2 : (starRingEnd ℂ) (I * (y : ℂ)) = I * ((-y : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  rw [e1, e2] at h
  exact h

/-- `y = 0`: `Qleft a 0 L = 1`. -/
theorem Qleft_zero_z (a : ℂ) (L : ℕ) (hL : 1 ≤ L) : Qleft a 0 L = 1 := by
  have key : ∀ n, uSeq a 0 n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => exact uSeq_zero a 0
      | 1 => rw [uSeq_one]; simp [E1, Sc]
      | 2 => rw [uSeq_two]; simp [E1, Sc, E2, T0]
      | n + 3 =>
        rw [uSeq_rec, ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]
        simp [E1, E2, E3]
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  exact key n

theorem Qleft_ne_zero_y_zero (a : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    Qleft (a : ℂ) (I * ((0 : ℝ) : ℂ)) L ≠ 0 := by
  simp [Qleft_zero_z _ _ hL]

end Conj

/-! ### Final assembly -/

theorem gridLo_cast : ((gridLo : ℚ) : ℝ) = 863785 / 1000000 := by
  simp [gridLo]
theorem gridRho_cast : ((gridRho : ℚ) : ℝ) = 1 / 1000000 := by
  simp [gridRho]

/-- Non-negative `y`. -/
theorem Qleft_ne_zero_left_nonneg {D : Type} {I : M2Iface D} (cv : Cover I) {a0 : ℝ}
    (hcrit : IsACritical a0) {a y : ℝ} (ha : a0 ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y)
    {L : ℕ} (hL : 1 ≤ L) : Qleft (a : ℂ) (Complex.I * y) L ≠ 0 := by
  obtain ⟨hlo, hhi⟩ := LocalIndep.a0_mem hcrit
  rw [← gridLo_cast] at hlo
  by_cases hE : InE a y
  · obtain ⟨_, hE2, hE3, hE4⟩ := hE
    rw [gridRho_cast] at hE3 hE4
    rw [gridLo_cast, gridRho_cast] at hE2
    by_cases hp : (a, y) = (a0, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact Qleft_ne_zero_exceptional_y hcrit hL
    · refine LocalIndep.Qleft_ne_zero_local_punctured hcrit ha ?_ ?_ hp hL
      · rw [gridLo_cast] at hlo; linarith
      · rw [abs_le]; constructor <;> linarith
  · exact cv.ne_zero (by linarith) ha1 hy hE L hL

/-- **Theorem 7.2 (paper 19), assembled.**  Given the certified cover `cv`, for every critical
coupling `a0`, every `a ∈ [a0, 1]`, every real `y` and every width `L ≥ 1`,
`Qleft a (I*y) L ≠ 0`. -/
theorem Qleft_ne_zero_left_ge_astar {D : Type} {I : M2Iface D} (cv : Cover I) {a0 : ℝ}
    (hcrit : IsACritical a0) {a : ℝ} (ha : a0 ≤ a) (ha1 : a ≤ 1) (y : ℝ) {L : ℕ}
    (hL : 1 ≤ L) : Qleft (a : ℂ) (Complex.I * y) L ≠ 0 := by
  rcases le_or_gt 0 y with hy | hy
  · exact Qleft_ne_zero_left_nonneg cv hcrit ha ha1 hy hL
  · have h := Qleft_ne_zero_left_nonneg cv hcrit ha ha1 (y := -y) (by linarith) hL
    have e := Qleft_neg_y a (-y) hL
    rw [neg_neg] at e
    rw [e]
    simpa using h

end FixedEndCylinder
end SteinGate
