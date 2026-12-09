/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Left-fixed cylinders: assembly of the limit theorem (paper 19, Theorem A)

`afl L = sup Σ_L` (paper 19, Section 3).  This file proves, from the Lean-proved
`Qleft_ne_zero_left_ge_astar_all`:  `afl L ≤ a0` for every `L` (`a0 = a_c*`), and
`afl L < 1`.

Both hypotheses the original draft carried are now theorems elsewhere:

* `LastCrossing` is proved in `LeeYangFixedEndLastCrossing.lean` (`lastCrossing`);
* `TwoModeWindow a0 δ` is proved in `LeeYangFixedEndTwoModeWindow.lean` (`twoModeWindow`),
  which yields the unconditional `tendsto_afl_unconditional` in
  `LeeYangFixedEndLimitUnconditional.lean`.

This file also identifies the `sigmaSet`-based threshold with the `Criterion.aFLeft`
threshold (the two differ only in whether the imaginary-axis zero is written `I*y` or as a
complex number with zero real part).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverAll
import SteinGate.LeeYang.LeeYangFixedEndCriterion
import SteinGate.LeeYang.LeeYangFixedEndLimitStep4

namespace SteinGate
namespace FixedEndCylinder

open Complex Filter Topology

/-- Σ_L: couplings `a ∈ (0,1)` at which `Qleft L` has a zero on the imaginary axis. -/
def sigmaSet (L : ℕ) : Set ℝ := {a | 0 < a ∧ a < 1 ∧ ∃ y : ℝ, Qleft (a : ℂ) (I * y) L = 0}

/-- `a_f(L) = sup Σ_L` (and `0` if `Σ_L` is empty, as `sSup ∅ = 0` in `ℝ`). -/
noncomputable def afl (L : ℕ) : ℝ := sSup (sigmaSet L)

/-- **Hypothesis `thm:last` (interface predicate; proved unconditionally in
`LeeYangFixedEndLastCrossing.lean` as `SteinGate.FixedEndCylinder.lastCrossing`).**
Above `afl L` all zeros are in `Re < 0`. -/
def LastCrossing : Prop :=
  ∀ (L : ℕ) (a : ℝ), afl L < a → a ≤ 1 → ∀ z : ℂ, Qleft (a : ℂ) z L = 0 → z.re < 0

/-- **Hypothesis (analytic two-mode data on a window below `a0`; proved unconditionally in
`LeeYangFixedEndTwoModeWindow.lean` as `SteinGate.FixedEndCylinder.twoModeWindow`).** -/
def TwoModeWindow (a0 δ : ℝ) : Prop :=
  ∀ a : ℝ, a0 - δ < a → a < a0 →
    ∃ zs : ℂ, TwoModeData (fun n z => Qleft (a : ℂ) z (n + 1)) zs

/-- The two definitions of the left-fixed threshold agree: quantifying over `y : ℝ` with
`z = I*y` is the same as quantifying over all `z : ℂ` with `z.re = 0`. -/
theorem sigmaSet_eq_SigmaLeft (L : ℕ) : sigmaSet L = Criterion.SigmaLeft L := by
  ext a
  constructor
  · rintro ⟨h0, h1, y, hy⟩
    exact ⟨h0, h1, Complex.I * (y : ℂ), by simp, hy⟩
  · rintro ⟨h0, h1, z, hz, hQ⟩
    refine ⟨h0, h1, z.im, ?_⟩
    rw [show z = Complex.I * (z.im : ℂ) from ?_] at hQ
    · exact hQ
    · apply Complex.ext <;> simp [hz]

/-- `afl` is the paper's `a_f` from the resultant criterion (`Criterion.aFLeft`). -/
theorem afl_eq_aFLeft (L : ℕ) : afl L = Criterion.aFLeft L := by
  rw [afl, Criterion.aFLeft, sigmaSet_eq_SigmaLeft]

/-- Unconditional upper bound `afl L ≤ a0` from the Lean-proved Theorem 7.2. -/
theorem afl_le {a0 : ℝ} (hcrit : IsACritical a0) (L : ℕ) (hL : 1 ≤ L) : afl L ≤ a0 := by
  apply Real.sSup_le _ hcrit.1.le
  rintro a ⟨ha0, ha1, y, hy⟩
  by_contra hlt
  push Not at hlt
  exact Qleft_ne_zero_left_ge_astar_all hcrit hlt.le ha1.le y hL hy

/-- `a_f(L) < 1`: the last crossing is strictly below `1` (paper 19, Theorem `thm:last`,
first clause). -/
theorem afl_lt_one {a0 : ℝ} (hcrit : IsACritical a0) (L : ℕ) (hL : 1 ≤ L) : afl L < 1 :=
  lt_of_le_of_lt (afl_le hcrit L hL) hcrit.2.1

/-- A right-half-plane zero at coupling `a ≤ 1` forces `a ≤ afl L` (uses `LastCrossing`). -/
theorem le_afl_of_zero (hlast : LastCrossing) {L : ℕ} {a : ℝ} (ha : a ≤ 1) {z : ℂ}
    (hz : 0 < z.re) (hQ : Qleft (a : ℂ) z L = 0) : a ≤ afl L := by
  by_contra h
  push Not at h
  have := hlast L a h ha z hQ
  linarith

/-- **Theorem A, lower bound (conditional).**  For every `a < a0` there is `N` with
`a ≤ afl L` for all `L ≥ N`. -/
theorem eventually_le_afl {a0 δ : ℝ} (hcrit : IsACritical a0) (hδ : 0 < δ)
    (hlast : LastCrossing) (hwin : TwoModeWindow a0 δ) {a : ℝ} (ha : a < a0) :
    ∃ N : ℕ, ∀ L ≥ N, a ≤ afl L := by
  obtain ⟨a', ha'1, ha'2, ha'3⟩ : ∃ a' : ℝ, a ≤ a' ∧ a0 - δ < a' ∧ a' < a0 :=
    ⟨max a (a0 - δ / 2), le_max_left _ _,
      lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt ha (by linarith)⟩
  obtain ⟨zs, hzs⟩ := hwin a' ha'2 ha'3
  obtain ⟨N, hN⟩ := step4_zero_in_right_half_plane hzs
  refine ⟨N + 1, fun L hL => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  obtain ⟨z, hz, hQ⟩ := hN n (by omega)
  exact ha'1.trans (le_afl_of_zero hlast (by linarith [hcrit.2.1]) hz hQ)

/-- **Theorem A (conditional): `afl L → a0 = a_c*`.** -/
theorem tendsto_afl {a0 δ : ℝ} (hcrit : IsACritical a0) (hδ : 0 < δ)
    (hlast : LastCrossing) (hwin : TwoModeWindow a0 δ) :
    Tendsto afl atTop (𝓝 a0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    obtain ⟨N, hN⟩ := eventually_le_afl hcrit hδ hlast hwin hb
    exact eventually_atTop.2 ⟨N, fun L hL => lt_of_lt_of_le hab (hN L hL)⟩
  · intro a ha
    exact eventually_atTop.2 ⟨1, fun L hL => lt_of_le_of_lt (afl_le hcrit L hL) ha⟩

end FixedEndCylinder
end SteinGate
