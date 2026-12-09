/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Step 5 of the outer-probability combinator theorem

`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`, §3.5:
for a bounded, sup-norm-uniformly-continuous test functional `h : (CvMIndex d → ℝ) → ℝ`, the
outer expectation of `|h(cvmPath) - h(cvmPathNet)|` is controlled by `h`'s own modulus of
continuity plus the outer probability of the "bad" (oscillation exceeds `ρ`) event — the
quantity Step H's `cvmOscillationModulus_asymptoticEquicontinuity` already bounds. Assembles
`abs_cvmPath_sub_cvmPathNet_le` (`CvMPathNet.lean`, step 4) with
`outerExpectation_const_add_const_mul_indicator_le` (`CvMOuterExpectation.lean`, step 5's
bridge lemma) via a pointwise "good event / bad event" case split.
-/
import Mathlib
import SteinGate.CvM.CvMOuterExpectation
import SteinGate.CvM.CvMPathNet

namespace SteinGate

open MeasureTheory
open scoped ENNReal

/-- **Step 5 of the outer-probability combinator theorem**: for a bounded, sup-norm-uniformly-
continuous test functional `h`, the outer expectation of `|h(cvmPath) - h(cvmPathNet)|` is
controlled by `h`'s own modulus of continuity plus the outer probability of the "bad"
(oscillation exceeds `ρ`) event — the quantity Step H's `cvmOscillationModulus_asymptoticEquicontinuity`
bounds. -/
theorem outerExpectation_h_diff_le {d : ℕ} (l0 : CvMIndex d) (n m : ℕ) (hm : 0 < m)
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (_hC : 0 ≤ C) (hh_bdd : ∀ f, |h f| ≤ C)
    {ρ ε_h : ℝ} (_hε_h : 0 ≤ ε_h)
    (hh_uc : ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδnet : Real.sqrt ((d:ℝ) / m) < δ) :
    outerExpectation (cvmSampleMeasure d n)
        (fun ω => ENNReal.ofReal |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|)
      ≤ ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) *
          (cvmSampleMeasure d n) {ω | ρ < cvmOscillationModulus l0 δ hδ0 ω} := by
  set bad : Set (Fin n → (Fin d → ℝ)) := {ω | ρ < cvmOscillationModulus l0 δ hδ0 ω} with hbaddef
  have hpointwise : ∀ ω, ENNReal.ofReal |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|
      ≤ ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) * bad.indicator (fun _ => (1:ℝ≥0∞)) ω := by
    intro ω
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      have hb1 : |h (cvmPath l0 n ω)| ≤ C := hh_bdd _
      have hb2 : |h (cvmPathNet l0 n m ω)| ≤ C := hh_bdd _
      have hdiff : |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)| ≤ 2 * C := by
        have htri : |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|
            ≤ |h (cvmPath l0 n ω) - 0| + |0 - h (cvmPathNet l0 n m ω)| :=
          abs_sub_le _ 0 _
        simp only [sub_zero, zero_sub, abs_neg] at htri
        calc |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|
            ≤ |h (cvmPath l0 n ω)| + |h (cvmPathNet l0 n m ω)| := htri
          _ ≤ C + C := add_le_add hb1 hb2
          _ = 2 * C := by ring
      calc ENNReal.ofReal |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|
          ≤ ENNReal.ofReal (2 * C) := ENNReal.ofReal_le_ofReal hdiff
        _ ≤ ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) * 1 := by
            rw [mul_one]; exact le_add_self
    · rw [show bad.indicator (fun _ => (1:ℝ≥0∞)) ω = 0 by simp [hω],
        mul_zero, add_zero]
      have hosc : cvmOscillationModulus l0 δ hδ0 ω ≤ ρ := by
        rw [hbaddef, Set.mem_ofPred_eq, not_lt] at hω
        exact hω
      have hclose : ∀ j, |cvmPath l0 n ω j - cvmPathNet l0 n m ω j| ≤ ρ := fun j =>
        (abs_cvmPath_sub_cvmPathNet_le l0 n m hm hδ0 hδnet ω j).trans hosc
      exact ENNReal.ofReal_le_ofReal (hh_uc _ _ hclose)
  calc outerExpectation (cvmSampleMeasure d n)
        (fun ω => ENNReal.ofReal |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|)
      ≤ outerExpectation (cvmSampleMeasure d n)
          (fun ω => ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) *
            bad.indicator (fun _ => (1:ℝ≥0∞)) ω) :=
        outerExpectation_mono (cvmSampleMeasure d n) hpointwise
    _ ≤ ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) * (cvmSampleMeasure d n) bad :=
        outerExpectation_const_add_const_mul_indicator_le (cvmSampleMeasure d n) bad
          (ENNReal.ofReal ε_h) (ENNReal.ofReal (2 * C))

end SteinGate
