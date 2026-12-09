/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The general-`d` CvM critical value

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, stage 2/4 ("quantiles").
Packages the weighted chi-square null law `cvmNullLaw` (`CvMWeightedChiSquareAtomless.lean`)
into a critical value via the existing `CvMQuantileGrid.quantile` implementation, and proves
the exact null tail probability at that critical value using atomlessness — no separate
theorem asserting continuity of the cdf is needed, since `quantile_cdf_ge` and
`measureReal_Iio_quantile_le` already sandwich the closed/open left tails, and atomlessness
(`cvmNullLaw_nullSingletonClass`) equates them.
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.CvM.CvMWeightedChiSquareAtomless
import SteinGate.CvM.CvMQuantileGrid

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter

variable {d : ℕ}

/-- Measurability of the full weighted chi-square series. -/
theorem measurable_cvmWeightedChiSquare (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    Measurable (cvmWeightedChiSquare hd) := by
  unfold cvmWeightedChiSquare
  exact Measurable.tsum (fun p => measurable_const.mul
    ((measurable_cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p).pow_const 2))

instance cvmNullLaw_isProbabilityMeasure (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    IsProbabilityMeasure (cvmNullLaw d hd) := by
  unfold cvmNullLaw
  exact Measure.isProbabilityMeasure_map (measurable_cvmWeightedChiSquare hd).aemeasurable

/-- **The general-`d` CvM critical value at level `α`.** The `(1-α)`-quantile of the
weighted chi-square null law. -/
noncomputable def cvmCriticalValue (d : ℕ) (hd : 1 ≤ d) [Nonempty (CvMIndex d)] (α : ℝ) : ℝ :=
  quantile (cvmNullLaw d hd) (1 - α)

/-- **Exact null size at the critical value.** For `0 < α < 1`, the null law places mass
exactly `α` above `cvmCriticalValue d hd α`. Combines `quantile_cdf_ge` and
`measureReal_Iio_quantile_le` (sandwiching the closed/open left tails between `1-α` and
themselves) with atomlessness (equating the closed and open left tails) to pin the left
tail at exactly `1-α`, then complements. -/
theorem cvmNullLaw_Ioi_criticalValue (hd : 1 ≤ d) [Nonempty (CvMIndex d)] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (cvmNullLaw d hd).real (Set.Ioi (cvmCriticalValue d hd α)) = α := by
  set ν := cvmNullLaw d hd
  set q := cvmCriticalValue d hd α with hqdef
  have hu0 : 0 < 1 - α := by linarith
  have hu1 : 1 - α < 1 := by linarith
  haveI := cvmNullLaw_nullSingletonClass hd
  have hge : (1 - α) ≤ cdf ν q := quantile_cdf_ge hu0 hu1
  have hcdf_eq : cdf ν q = ν.real (Set.Iic q) := cdf_eq_real (μ := ν) q
  have hIic_ge : (1 - α) ≤ ν.real (Set.Iic q) := hcdf_eq ▸ hge
  have hIio_le : ν.real (Set.Iio q) ≤ 1 - α :=
    measureReal_Iio_quantile_le hu0 hu1
  have hatomless : ν.real (Set.Iic q) = ν.real (Set.Iio q) := by
    have hsplit : Set.Iic q = Set.Iio q ∪ {q} := (Set.Iio_union_right).symm
    have hdisj : Disjoint (Set.Iio q) ({q} : Set ℝ) := by
      rw [Set.disjoint_singleton_right]; simp
    rw [hsplit, measureReal_union' hdisj measurableSet_Iio]
    simp [Measure.real, measure_singleton]
  have hIic_eq : ν.real (Set.Iic q) = 1 - α := le_antisymm (hatomless ▸ hIio_le) hIic_ge
  have hcompl : (Set.Iic q)ᶜ = Set.Ioi q := Set.compl_Iic
  rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iic, hIic_eq]
  ring

end SteinGate
