/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The direct numerical-threshold corollary of Phase 5 (Galerkin/Nystrom, numerical layer 6B)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, step 2 of the recommended architecture. Kept **separate** from the
abstract Phase 5 file (`CvMGalerkinCriticalValue.lean`): that file's headline
`cvmCriticalValue_mem_galerkinInterval` builds its enclosure endpoints from the
*noncomputable* finite quantile `cvmGalerkinCriticalValue` (built on
`CvMQuantileGrid.quantile`, itself a `sInf` over an infinite level set) — exactly the kind
of object a numerical checker must never be asked to construct. This file supplies a
corollary that takes the enclosure endpoints as *externally supplied* real numbers `qlo`,
`qhi` (in practice, values an external generator computes from the exact rational matrix
data of `CvMGalerkinExactMatrix.lean`) and a **rational-arithmetic-checkable** form of the
continuum-error hypothesis, so the only work left to a `native_decide`-style checker is
comparing rational numbers.

## Route

The continuum-error side condition `2√(d/4^K)/η ≤ ρ` (irrational, since it involves a
square root) is equivalent — since `ρ, η > 0` make both sides of the squared inequality
nonnegative — to the purely rational-arithmetic condition `4·(d/4^K) ≤ (ρη)²`
(`Real.sqrt_le_sqrt` + `Real.sqrt_sq` unwind the equivalence, monotone squaring). Given
that, the proof simply reruns the same two ingredients Phase 5 already established generic
versions of:

* the coupling inequalities (`cvmLimitProcess_real_limitQ_gt_le`,
  `cvmLimitProcess_real_galerkinQuadratic_gt_le`), applied directly at the *given* `qlo`,
  `qhi` rather than at `cvmGalerkinCriticalValue`-derived points;
* the same `sInf`-of-level-set membership/lower-bound argument
  (`CvMQuantileGrid.quantile_cdf_ge`, `cdf`'s monotonicity) identifying `cvmCriticalValue`
  with `sInf {x | 1-α ≤ cdf (cvmNullLaw d hd) x}`.

No new mathematical content beyond Phase 5's; this is purely a reformulation whose
hypotheses are exactly what an external rational-arithmetic generator can certify.

## What this closes

* **`cvmCriticalValue_mem_interval_of_galerkin_tail_bounds`** — **the headline**: given
  `Pr(Q_{d,K} > qlo+η) > α+ρ`, `Pr(Q_{d,K} > qhi-η) ≤ α-ρ`, and `4(d/4^K) ≤ (ρη)²`, then
  `qlo ≤ q_{d,α} ≤ qhi`.

## What remains open

Everything from `CvMGalerkinExactMatrix.lean` onward in the recommended numerical
architecture (exact rational matrix data, the `RationalLDLT` inertia certificate, the
Gaussian/weighted-chi-square tail checkers, the head–tail compression certificate, and the
final `CvMGalerkinCriticalCertificate` structure) — none of it is started here. This file
only removes the *quantile-construction* obstacle from the numerical side of Phase 5.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinCriticalValue

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

variable {d : ℕ}

/-- **Direct numerical-threshold corollary of Phase 5.** Avoids the noncomputable finite
quantile `cvmGalerkinCriticalValue` entirely: given ANY two thresholds `qlo`, `qhi` whose
*directly computed* tail probabilities under `Q_{d,K}` straddle `α` by margin `ρ`, and the
rational-arithmetic-checkable continuum-error condition `4·(d/4^K) ≤ (ρη)²` (equivalent to
`2√(d/4^K)/η ≤ ρ`), the continuum critical value `q_{d,α}` is sandwiched between them. -/
theorem cvmCriticalValue_mem_interval_of_galerkin_tail_bounds {hd : 1 ≤ d}
    [Nonempty (CvMIndex d)] (K : ℕ) {α η ρ qlo qhi : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hρ0 : 0 < ρ) (hρα : ρ < min α (1 - α))
    (hδbound : 4 * ((d : ℝ) / 4 ^ K) ≤ (ρ * η) ^ 2)
    (hlo : α + ρ < (cvmLimitProcess d).real
        {ω : CvMIndex d → ℝ | qlo + η < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω})
    (hhi : (cvmLimitProcess d).real
        {ω : CvMIndex d → ℝ | qhi - η < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω} ≤ α - ρ) :
    qlo ≤ cvmCriticalValue d hd α ∧ cvmCriticalValue d hd α ≤ qhi := by
  set μ := cvmIndexMeasure d
  have hρα' : ρ < α := lt_of_lt_of_le hρα (min_le_left _ _)
  have hρ1α : ρ < 1 - α := lt_of_lt_of_le hρα (min_le_right _ _)
  have hρη_pos : 0 < ρ * η := mul_pos hρ0 hη
  have hρbound : (cvmLimitProcess d).real
      {ω : CvMIndex d → ℝ | η ≤ |cvmLimitQ μ ω - cvmGalerkinQuadratic μ K ω|} ≤ ρ := by
    have h1 := measureReal_abs_cvmLimitQ_sub_galerkinQuadratic_ge_le (hd := hd) K hη
    have h2 : 2 * Real.sqrt ((d : ℝ) / 4 ^ K) ≤ ρ * η := by
      have hstep : Real.sqrt (4 * ((d : ℝ) / 4 ^ K)) ≤ Real.sqrt ((ρ * η) ^ 2) :=
        Real.sqrt_le_sqrt hδbound
      rwa [Real.sqrt_sq hρη_pos.le, show (4 : ℝ) * ((d : ℝ) / 4 ^ K)
          = 2 ^ 2 * ((d : ℝ) / 4 ^ K) by norm_num, Real.sqrt_mul (by positivity),
        show Real.sqrt (2 ^ 2 : ℝ) = 2 by
          rw [show (2 : ℝ) ^ 2 = (2 : ℝ) * (2 : ℝ) by ring]; exact Real.sqrt_mul_self (by norm_num)]
        at hstep
    have h3 : 2 * Real.sqrt ((d : ℝ) / 4 ^ K) / η ≤ ρ := by
      rw [div_le_iff₀ hη]; linarith
    linarith [h1, h3]
  set S : Set ℝ := {x : ℝ | (1 - α) ≤ cdf (cvmNullLaw d hd) x} with hSdef
  have hSne : S.Nonempty := levelSet_nonempty (by linarith : (0:ℝ) < 1 - α)
    (by linarith : (1:ℝ) - α < 1)
  have hSbdd : BddBelow S := levelSet_bddBelow (by linarith : (0:ℝ) < 1 - α)
  have hqd_eq : cvmCriticalValue d hd α = sInf S := rfl
  constructor
  · -- qlo ≤ q_{d,α}
    have hcoup := cvmLimitProcess_real_galerkinQuadratic_gt_le (hd := hd) K qlo η
    have htail_d : α < (cvmLimitProcess d).real {ω : CvMIndex d → ℝ | qlo < cvmLimitQ μ ω} := by
      linarith
    have hcdf_lo : cdf (cvmNullLaw d hd) qlo < 1 - α := by
      have hsum := measureReal_Iic_add_Ioi_eq_one (ν := cvmNullLaw d hd) qlo
      rw [cvmNullLaw_real_Ioi_eq] at hsum
      have := cdf_eq_real (μ := cvmNullLaw d hd) qlo
      linarith
    by_contra hcon
    push Not at hcon
    have hle : cvmCriticalValue d hd α ≤ qlo := hcon.le
    have hcdfmono : cdf (cvmNullLaw d hd) (cvmCriticalValue d hd α)
        ≤ cdf (cvmNullLaw d hd) qlo := (cdf (cvmNullLaw d hd)).mono hle
    have hge : (1 - α) ≤ cdf (cvmNullLaw d hd) (cvmCriticalValue d hd α) :=
      quantile_cdf_ge (u := 1 - α) (by linarith) (by linarith)
    linarith
  · -- q_{d,α} ≤ qhi
    have hmemS : qhi ∈ S := by
      have hcoup := cvmLimitProcess_real_limitQ_gt_le (hd := hd) K qhi η
      have htail_d : (cvmLimitProcess d).real
          {ω : CvMIndex d → ℝ | qhi < cvmLimitQ μ ω} ≤ α := by
        have := hcoup.trans (add_le_add hhi hρbound)
        linarith
      show (1 - α) ≤ cdf (cvmNullLaw d hd) qhi
      have hsum := measureReal_Iic_add_Ioi_eq_one (ν := cvmNullLaw d hd) qhi
      rw [cvmNullLaw_real_Ioi_eq] at hsum
      have := cdf_eq_real (μ := cvmNullLaw d hd) qhi
      linarith
    calc cvmCriticalValue d hd α = sInf S := hqd_eq
      _ ≤ qhi := csInf_le hSbdd hmemS

end SteinGate
