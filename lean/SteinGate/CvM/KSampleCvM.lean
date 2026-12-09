/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-KS: `k`-sample origin-invariant Cramér–von Mises statistic (candidate)

The `k`-sample sibling of `CvM/TwoSampleCvM.lean`. It consumes the corner
geometry and empirical CDF of `CvM/GeneralDCvM.lean` and defines the pooled-EDF
discrepancy

    ∑ i, ∫ x in unitCube d, (edf c (X i) x - meanEDF c X x)²

then averages over the `2^d` corners. The null is that all `k` samples have the
same law. The pooled mean makes the statistic permutation-invariant by
construction.

This file does **not** claim an asymptotic null law, a `k`-sample
Donsker/tightness theorem, a computing formula, or calibration. Those are
separate obligations in `OPEN_OBLIGATIONS.md`.

## Roadmap

- ✔ `kSampleEdfMean` — pooled empirical CDF
- ✔ `kSampleCvmAtCorner` — per-corner pooled discrepancy
- ✔ `omegaBarSqDKSample` — corner average
- ✔ `kSampleEdfMean_perm` — the pooled mean is permutation-invariant
- ✔ `kSampleCvmAtCorner_nonneg` — nonnegative
- ✔ `kSampleCvmAtCorner_const` — identical samples give zero (for `k > 0`)
- ✔ `kSampleCvmAtCorner_perm` — permutation-invariant
- ✔ `omegaBarSqDKSample_nonneg` — nonnegative
- ✔ `omegaBarSqDKSample_const` — identical samples give zero (for `k > 0`)
- ✔ `omegaBarSqDKSample_perm` — permutation-invariant
- ⏳ computing formula, null centering, calibration
- ✗ asymptotic null law and `k`-sample Donsker/tightness — not formalized here
-/

import Mathlib
import SteinGate.CvM.TwoSampleCvM

open MeasureTheory

namespace SteinGate

/-- The pooled empirical CDF of `k` samples, all of size `n`. For `k = 0` the
    value is the junk value `0`; the theorems that use it assume `0 < k`. -/
noncomputable def kSampleEdfMean {d n k : ℕ} (c : Corner d)
    (X : Fin k → Fin n → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin k, edf c (X i) x) / (k : ℝ)

/-- The per-corner `k`-sample Cramér–von Mises functional: the sum over samples
    of the squared L² distance between each sample's empirical CDF and the
    pooled empirical CDF, integrated over the unit cube. -/
noncomputable def kSampleCvmAtCorner {d n k : ℕ} (c : Corner d)
    (X : Fin k → Fin n → Fin d → ℝ) : ℝ :=
  ∑ i : Fin k,
    ∫ x in unitCube d, (edf c (X i) x - kSampleEdfMean c X x) ^ 2

/-- The origin-invariant `k`-sample CvM statistic: the mean of the per-corner
    functionals over all `2^d` corners. -/
noncomputable def omegaBarSqDKSample {d n k : ℕ}
    (X : Fin k → Fin n → Fin d → ℝ) : ℝ :=
  zimmermanAvg (fun c => kSampleCvmAtCorner c X)

/-- The pooled empirical CDF is invariant under a permutation of the samples. -/
theorem kSampleEdfMean_perm {d n k : ℕ} (c : Corner d)
    (X : Fin k → Fin n → Fin d → ℝ) (σ : Equiv.Perm (Fin k)) (x : Fin d → ℝ) :
    kSampleEdfMean c (fun i => X (σ i)) x = kSampleEdfMean c X x := by
  unfold kSampleEdfMean
  congr 1
  exact Equiv.sum_comp σ (fun i => edf c (X i) x)

/-- The per-corner `k`-sample functional is nonnegative. -/
theorem kSampleCvmAtCorner_nonneg {d n k : ℕ} (c : Corner d)
    (X : Fin k → Fin n → Fin d → ℝ) :
    0 ≤ kSampleCvmAtCorner c X := by
  unfold kSampleCvmAtCorner
  exact Finset.sum_nonneg (fun i _ => MeasureTheory.integral_nonneg (fun x => sq_nonneg _))

/-- If all `k` samples are the same, the per-corner functional vanishes. -/
theorem kSampleCvmAtCorner_const {d n k : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (hk : 0 < k) :
    kSampleCvmAtCorner c (fun _ : Fin k => X) = 0 := by
  unfold kSampleCvmAtCorner
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hmean : ∀ x : Fin d → ℝ,
      kSampleEdfMean c (fun _ : Fin k => X) x = edf c X x := by
    intro x
    unfold kSampleEdfMean
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk0]
  apply Finset.sum_eq_zero
  intro i _
  have hzero : ∀ x : Fin d → ℝ,
      edf c X x - kSampleEdfMean c (fun _ : Fin k => X) x = 0 := by
    intro x
    rw [hmean x]
    ring
  simp [hzero]

/-- The per-corner `k`-sample functional is invariant under a permutation of the
    samples. -/
theorem kSampleCvmAtCorner_perm {d n k : ℕ} (c : Corner d)
    (X : Fin k → Fin n → Fin d → ℝ) (σ : Equiv.Perm (Fin k)) :
    kSampleCvmAtCorner c (fun i => X (σ i)) = kSampleCvmAtCorner c X := by
  unfold kSampleCvmAtCorner
  have hmean : kSampleEdfMean c (fun i => X (σ i)) = kSampleEdfMean c X := by
    funext x
    exact kSampleEdfMean_perm c X σ x
  rw [hmean]
  exact Equiv.sum_comp σ (fun i => ∫ x in unitCube d,
    (edf c (X i) x - kSampleEdfMean c X x) ^ 2)

/-- The origin-invariant `k`-sample statistic is nonnegative. -/
theorem omegaBarSqDKSample_nonneg {d n k : ℕ}
    (X : Fin k → Fin n → Fin d → ℝ) :
    0 ≤ omegaBarSqDKSample X := by
  unfold omegaBarSqDKSample zimmermanAvg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun c _ => kSampleCvmAtCorner_nonneg c X)
  · positivity

/-- If all samples are the same, the origin-invariant statistic vanishes. -/
theorem omegaBarSqDKSample_const {d n k : ℕ} (X : Fin n → Fin d → ℝ) (hk : 0 < k) :
    omegaBarSqDKSample (fun _ : Fin k => X) = 0 := by
  unfold omegaBarSqDKSample zimmermanAvg
  have hzero : ∀ c : Corner d, kSampleCvmAtCorner c (fun _ : Fin k => X) = 0 :=
    fun c => kSampleCvmAtCorner_const c X hk
  simp [hzero]

/-- The origin-invariant `k`-sample statistic is permutation-invariant. -/
theorem omegaBarSqDKSample_perm {d n k : ℕ}
    (X : Fin k → Fin n → Fin d → ℝ) (σ : Equiv.Perm (Fin k)) :
    omegaBarSqDKSample (fun i => X (σ i)) = omegaBarSqDKSample X := by
  unfold omegaBarSqDKSample zimmermanAvg
  apply congrArg (fun s => s / 2 ^ d)
  apply Finset.sum_congr rfl
  intro c _
  exact kSampleCvmAtCorner_perm c X σ

end SteinGate
