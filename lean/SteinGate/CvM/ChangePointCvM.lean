/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-CP: fixed-split change-point Cramér–von Mises statistic (candidate)

**Purpose.** `docs/cvm_test_family_scope.md` lists "sequential / change-point CvM"
(null: the law of the observations changes at some unknown time; missing:
sequential boundary, maximal inequality for the CvM process, stopping rule;
size L) as a candidate test family. This file formalizes the first, purely
*statistical* slice of that family: a change-point statistic at one
**prespecified** split `k`, obtained by running the two-sample corner-oriented
CvM functional of `CvM/TwoSampleCvM.lean` on the prefix `X 0 … X (k-1)` and the
suffix `X k … X (N-1)`.

**Positioning.** It consumes `CvM/TwoSampleCvM.lean` and nothing else. The
sample `X : Fin N → Fin d → ℝ` is cut into `prefixSample X k hk : Fin k → …`
and `suffixSample X k hk : Fin (N - k) → …`, and

    changePointCvmAtCorner c hk X
      = twoSampleCvmAtCorner c (prefixSample X k hk) (suffixSample X k hk)

is the per-corner squared `L²` distance between the two within-split empirical
CDFs, integrated over the unit cube; `omegaBarSqDChangePoint` averages over the
`2^d` corners exactly as the CSR, two-sample and `k`-sample statistics do.

**This is a fixed-split statistic.** Everything here is conditional on a single
`k`; the statistic does not look for the change point. What is deliberately
**not** claimed:

* **No scan.** The maximally-selected statistic `sup_k` (or a weighted scan
  `max_k w_k · statistic k`) is not defined here. That needs its own definition,
  a family of candidate splits, and a normalization that makes the split
  values comparable across `k`.
* **No null law.** The null is that all `N` observations are i.i.d. on the unit
  cube; under it the prefix and suffix are independent samples of sizes `k` and
  `N - k`, but no limit theorem is proved here. The two-sample covariance
  kernel, its KL/weighted-chi-square expansion, and the scan's
  maximum-of-process limit are all open.
* **No calibration.** No permutation, bootstrap or asymptotic critical value is
  provided, and no size/power statement is made.
* **No computing formula**, no sample-size scaling and no dependence handling.
  As in `TwoSampleCvM.lean`, the functional is the raw squared `L²`
  discrepancy; the split sizes enter only through the two EDFs.
* **Junk-value convention at degenerate splits.** At `k = 0` (or `k = N`) one
  side is an empty sample. Lean's `0 / 0 = 0` convention makes that side's EDF
  identically zero, so the split value is a one-sided functional, not a
  two-sample test. `changePointCvmAtCorner_zero_split` records the `k = 0`
  case explicitly instead of pretending the value vanishes.

## Roadmap

- ✔ `prefixSample` — the first `k` observations
- ✔ `suffixSample` — the last `N - k` observations
- ✔ `prefixSample_apply`, `suffixSample_apply` — the indexing equations
- ✔ `changePointCvmAtCorner` — per-corner two-sample functional at split `k`
- ✔ `omegaBarSqDChangePoint` — average over all `2^d` corners
- ✔ `changePointCvmAtCorner_nonneg` — the per-corner split value is nonnegative
- ✔ `omegaBarSqDChangePoint_nonneg` — the corner average is nonnegative
- ✔ `changePointCvmAtCorner_swap` — the split value is symmetric in prefix/suffix
  (inherited from `twoSampleCvmAtCorner_comm`)
- ✔ `changePointCvmAtCorner_zero_split` — at `k = 0` the empty prefix has EDF
  zero, so the value is the squared `L²` norm of the suffix EDF
- ⏳ scan / maximum over candidate splits — a separate definition and proof
- ⏳ null law (two-sample kernel, scan maximum) and calibration — open
- ✗ sequential boundary, stopping rule and change-point consistency — not
  formalized here

Status markers: `✔` formalized and building clean, `✗` deliberately not
formalized, `⏳` pending (a downstream file owns it).
-/
import Mathlib
import SteinGate.CvM.TwoSampleCvM

open MeasureTheory

namespace SteinGate

/-- The prefix of a sample at split `k`: observations `0, …, k-1`, reindexed by
    `Fin k`. -/
def prefixSample {d N : ℕ} (X : Fin N → Fin d → ℝ) (k : ℕ) (hk : k ≤ N) :
    Fin k → Fin d → ℝ :=
  fun i => X (Fin.castLE hk i)

/-- The suffix of a sample at split `k`: observations `k, …, N-1`, reindexed by
    `Fin (N - k)`. -/
def suffixSample {d N : ℕ} (X : Fin N → Fin d → ℝ) (k : ℕ) (hk : k ≤ N) :
    Fin (N - k) → Fin d → ℝ :=
  fun i => X (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k i))

@[simp] theorem prefixSample_apply {d N : ℕ} (X : Fin N → Fin d → ℝ) (k : ℕ)
    (hk : k ≤ N) (i : Fin k) :
    prefixSample X k hk i = X (Fin.castLE hk i) := rfl

@[simp] theorem suffixSample_apply {d N : ℕ} (X : Fin N → Fin d → ℝ) (k : ℕ)
    (hk : k ≤ N) (i : Fin (N - k)) :
    suffixSample X k hk i =
      X (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k i)) := rfl

/-- The fixed-split change-point Cramér–von Mises functional at corner `c`: the
    two-sample corner functional applied to the prefix and the suffix of `X` at
    split `k`. -/
noncomputable def changePointCvmAtCorner {d N k : ℕ} (c : Corner d) (hk : k ≤ N)
    (X : Fin N → Fin d → ℝ) : ℝ :=
  twoSampleCvmAtCorner c (prefixSample X k hk) (suffixSample X k hk)

/-- The origin-invariant fixed-split change-point statistic: the mean of the
    per-corner split functionals over all `2^d` corners. -/
noncomputable def omegaBarSqDChangePoint {d N k : ℕ} (hk : k ≤ N)
    (X : Fin N → Fin d → ℝ) : ℝ :=
  zimmermanAvg (fun c => changePointCvmAtCorner c hk X)

/-- The per-corner fixed-split functional is nonnegative. -/
theorem changePointCvmAtCorner_nonneg {d N k : ℕ} (c : Corner d) (hk : k ≤ N)
    (X : Fin N → Fin d → ℝ) :
    0 ≤ changePointCvmAtCorner c hk X := by
  unfold changePointCvmAtCorner
  exact twoSampleCvmAtCorner_nonneg c (prefixSample X k hk) (suffixSample X k hk)

/-- The corner-averaged fixed-split statistic is nonnegative. -/
theorem omegaBarSqDChangePoint_nonneg {d N k : ℕ} (hk : k ≤ N)
    (X : Fin N → Fin d → ℝ) :
    0 ≤ omegaBarSqDChangePoint hk X := by
  unfold omegaBarSqDChangePoint zimmermanAvg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun c _ => changePointCvmAtCorner_nonneg c hk X)
  · positivity

/-- The split value is symmetric in the two sides: it equals the two-sample
    functional with the prefix and suffix interchanged. -/
theorem changePointCvmAtCorner_swap {d N k : ℕ} (c : Corner d) (hk : k ≤ N)
    (X : Fin N → Fin d → ℝ) :
    changePointCvmAtCorner c hk X =
      twoSampleCvmAtCorner c (suffixSample X k hk) (prefixSample X k hk) := by
  unfold changePointCvmAtCorner
  exact twoSampleCvmAtCorner_comm c (prefixSample X k hk) (suffixSample X k hk)

/-- At `k = 0` the prefix is empty, so its empirical CDF is identically the
    junk value `0`; the split value is therefore the squared `L²` norm of the
    suffix EDF, not zero. -/
theorem changePointCvmAtCorner_zero_split {d N : ℕ} (c : Corner d) (hk : 0 ≤ N)
    (X : Fin N → Fin d → ℝ) :
    changePointCvmAtCorner (k := 0) c hk X =
      ∫ x in unitCube d, (edf c (suffixSample X 0 hk) x) ^ 2 := by
  unfold changePointCvmAtCorner twoSampleCvmAtCorner twoSampleEdfDiff
  have hzero : ∀ x : Fin d → ℝ, edf c (prefixSample X 0 hk) x = 0 := by
    intro x
    unfold edf
    simp
  simp [hzero]

end SteinGate
