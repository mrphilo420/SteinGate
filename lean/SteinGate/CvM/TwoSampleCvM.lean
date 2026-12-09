/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-2S: two-sample origin-invariant Cramér–von Mises statistic (candidate)

This file starts the two-sample CvM test family identified in
`docs/cvm_test_family_scope.md` as the best reuse of the existing chain. It
consumes `CvM/GeneralDCvM.lean` (`Corner`, `edf`, `unitCube`, `zimmermanAvg`)
and defines the corner-oriented difference of two empirical CDFs, its
per-corner squared L² functional, and the origin-invariant average over the
`2^d` corners.

The null is that the two samples have the same law on the unit cube. This file
does **not** claim an asymptotic null law, a two-sample Donsker/tightness
theorem, a computing formula, or calibration. Those are separate obligations in
`OPEN_OBLIGATIONS.md`; the limit theory needs its own covariance kernel.

## Roadmap

- ✔ `twoSampleEdfDiff` — corner-oriented difference of the two empirical CDFs
- ✔ `twoSampleCvmAtCorner` — per-corner squared L² functional
- ✔ `omegaBarSqDTwoSample` — average over all `2^d` corners
- ✔ `twoSampleCvmAtCorner_nonneg` — the per-corner functional is nonnegative
- ✔ `twoSampleCvmAtCorner_comm` — swapping the samples leaves it unchanged
- ✔ `twoSampleCvmAtCorner_self` — identical samples give zero
- ✔ `omegaBarSqDTwoSample_self` — identical samples give zero
- ✔ `omegaBarSqDTwoSample_nonneg` — the averaged statistic is nonnegative
- ✔ `omegaBarSqDTwoSample_comm` — the averaged statistic is symmetric
- ⏳ computing formula, null centering, permutation/bootstrap calibration
- ✗ asymptotic null law and two-sample Donsker/tightness — not formalized here
-/

import Mathlib
import SteinGate.CvM.GeneralDCvM

open MeasureTheory

namespace SteinGate

/-- The corner-oriented difference of two empirical CDFs: `edf c X x - edf c Y x`.
    A positive value means the `X` sample puts more mass on the `c`-side of `x`. -/
noncomputable def twoSampleEdfDiff {d n m : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  edf c X x - edf c Y x

/-- The per-corner two-sample Cramér–von Mises functional: the squared L²
    distance between the two corner-oriented empirical CDFs, integrated over
    the unit cube. -/
noncomputable def twoSampleCvmAtCorner {d n m : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) : ℝ :=
  ∫ x in unitCube d, (twoSampleEdfDiff c X Y x) ^ 2

/-- The origin-invariant two-sample CvM statistic: the mean of the per-corner
    functionals over all `2^d` corners, i.e. `zimmermanAvg` applied to the
    two-sample corner functional. -/
noncomputable def omegaBarSqDTwoSample {d n m : ℕ}
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) : ℝ :=
  zimmermanAvg (fun c => twoSampleCvmAtCorner c X Y)

/-- The per-corner two-sample functional is nonnegative. -/
theorem twoSampleCvmAtCorner_nonneg {d n m : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) :
    0 ≤ twoSampleCvmAtCorner c X Y := by
  unfold twoSampleCvmAtCorner
  exact MeasureTheory.integral_nonneg (fun x => sq_nonneg _)

/-- Swapping the two samples does not change the per-corner functional. -/
theorem twoSampleCvmAtCorner_comm {d n m : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) :
    twoSampleCvmAtCorner c X Y = twoSampleCvmAtCorner c Y X := by
  unfold twoSampleCvmAtCorner twoSampleEdfDiff
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  ring

/-- The origin-invariant two-sample statistic is nonnegative. -/
theorem omegaBarSqDTwoSample_nonneg {d n m : ℕ}
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) :
    0 ≤ omegaBarSqDTwoSample X Y := by
  unfold omegaBarSqDTwoSample zimmermanAvg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun c _ => twoSampleCvmAtCorner_nonneg c X Y)
  · positivity

/-- Two identical samples give the zero per-corner functional. -/
theorem twoSampleCvmAtCorner_self {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) :
    twoSampleCvmAtCorner c X X = 0 := by
  unfold twoSampleCvmAtCorner twoSampleEdfDiff
  simp

/-- Two identical samples give the zero origin-invariant statistic. -/
theorem omegaBarSqDTwoSample_self {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    omegaBarSqDTwoSample X X = 0 := by
  unfold omegaBarSqDTwoSample zimmermanAvg
  simp [twoSampleCvmAtCorner_self]

/-- Swapping the two samples does not change the origin-invariant statistic. -/
theorem omegaBarSqDTwoSample_comm {d n m : ℕ}
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) :
    omegaBarSqDTwoSample X Y = omegaBarSqDTwoSample Y X := by
  unfold omegaBarSqDTwoSample zimmermanAvg
  apply congrArg (fun s => s / 2 ^ d)
  apply Finset.sum_congr rfl
  intro c _
  exact twoSampleCvmAtCorner_comm c X Y

end SteinGate
