/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# GAUSSIAN-TAIL-NONSTRICT: `P(M ≤ |Z|) ≤ 2 exp(-M²/2)`

Ledger item 12.21c, stage 4.  `gaussianReal_tail_le`
(`GaussianIntervalMass.lean`) bounds `P(M < |Z|)`; the shortcut cell events
contain the boundary points `±M`, so the non-strict form is needed.  The
boundary `{|Z| = M}` is the two-point set `{M, -M}`, null for `gaussianReal`.

## Roadmap

- ✔ `gaussianReal_abs_tail_le` — the non-strict tail bound.
-/
import SteinGate.Numerics.GaussianIntervalMass
import SteinGate.Numerics.ExpRationalBound

open MeasureTheory ProbabilityTheory
open scoped NNReal
open SteinGate

namespace SteinGate

/-- **Non-strict Gaussian tail bound.** `P(M ≤ |Z|) ≤ 2·exp(-M²/2)` for `M ≥ 0`.
The strict version is `gaussianReal_tail_le`; the difference is the null
two-point set `{|Z| = M}`. -/
theorem gaussianReal_abs_tail_le (M : ℝ) (hM : 0 ≤ M) :
    (gaussianReal 0 1).real {x : ℝ | M ≤ |x|} ≤ 2 * Real.exp (-(M ^ 2) / 2) := by
  haveI : NullSingletonClass (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hsing : (gaussianReal 0 1).real {x : ℝ | |x| = M} = 0 := by
    have h2 : {x : ℝ | |x| = M} ⊆ ({M} : Set ℝ) ∪ {-M} := by
      intro x hx
      rcases (abs_eq hM).mp hx with h | h
      · exact Or.inl h
      · exact Or.inr h
    have h3 : (gaussianReal 0 1).real (({M} : Set ℝ) ∪ {-M}) = 0 := by
      rw [measureReal_union_null]
      · have hz : (gaussianReal 0 1) ({M} : Set ℝ) = 0 := measure_singleton M
        simp [MeasureTheory.Measure.real, hz]
      · have hz : (gaussianReal 0 1) ({-M} : Set ℝ) = 0 := measure_singleton (-M)
        simp [MeasureTheory.Measure.real, hz]
    exact measureReal_mono_null h2 h3 (by finiteness)
  have hsub : {x : ℝ | M ≤ |x|} ⊆ {x : ℝ | M < |x|} ∪ {x : ℝ | |x| = M} := by
    intro x hx
    have hx' : M ≤ |x| := hx
    rcases lt_or_eq_of_le hx' with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  calc (gaussianReal 0 1).real {x : ℝ | M ≤ |x|}
      ≤ (gaussianReal 0 1).real ({x : ℝ | M < |x|} ∪ {x : ℝ | |x| = M}) :=
        measureReal_mono hsub (by finiteness)
    _ ≤ (gaussianReal 0 1).real {x : ℝ | M < |x|}
          + (gaussianReal 0 1).real {x : ℝ | |x| = M} := measureReal_union_le _ _
    _ = (gaussianReal 0 1).real {x : ℝ | M < |x|} := by rw [hsing, add_zero]
    _ ≤ 2 * Real.exp (-(M ^ 2) / 2) := gaussianReal_tail_le M hM

end SteinGate
