/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-ISO: toroidal-shift stationarity Cramér–von Mises statistic (candidate)

**Purpose.** A first formal slice of the *isotropy / stationarity* CvM test listed
as a candidate in `docs/cvm_test_family_scope.md` ("Field law is invariant under
rotations/translations"). It reuses two existing assets unchanged: the
corner-oriented empirical CDF `edf` and the `2^d`-corner average `zimmermanAvg`
from `CvM/GeneralDCvM.lean`, and the toroidal shift `toroidalShiftDataset` from
`Spatial/ToroidalShiftBootstrap.lean`.

**Statistic.** For a corner `c`, data `X : Fin n → Fin d → ℝ` and a finite set `S`
of shift vectors,

    stationarityCvmAtCorner c X S
      = ∑ s ∈ S, ∫ x in unitCube d, (edf c X x − edf c (X ⊕ s) x)²,

the squared L² distance between the empirical CDF of the data and that of each
toroidal translate, summed over the shifts. `omegaBarSqDStationarity` then averages
over the `2^d` corners, exactly as `omegaBarSqD` does for the CSR statistic.

**Positioning — what this is and is not.** This is a *finite toroidal-shift*
stationarity statistic: the acting object is the finite set `S` of translations of
the torus `T^d = [0,1)^d`, and the discrepancy is measured on the corner-oriented
CDF. It is **not** a rotation-isotropy test: `S` contains no rotations, and nothing
here treats `SO(d)` or the full translation group. It is also not a test yet: no
null law, critical value, size or power statement is claimed. What is proved is the
algebra a calibration must stand on — nonnegativity, degeneracy at the empty shift
set, monotonicity in `S`, additivity over disjoint shift blocks, and the zero-shift
degeneracy for data already in `[0,1)^d`.

The last point is the honest limitation recorded by
`stationarityCvmAtCorner_singleton_zero`: a shift set containing only the zero
shift yields the value `0` on *every* in-cube data set, so such a shift set carries
no information. A usable test needs `S` to contain nonzero shifts, plus a
calibration for the resulting statistic.

## Roadmap

- ✔ `stationarityCvmAtCorner` — per-corner shift discrepancy functional
- ✔ `omegaBarSqDStationarity` — average over the `2^d` corners
- ✔ `stationarityCvmAtCorner_nonneg`, `omegaBarSqDStationarity_nonneg` — nonnegativity
- ✔ `stationarityCvmAtCorner_empty`, `omegaBarSqDStationarity_empty` — the empty shift set gives `0`
- ✔ `stationarityCvmAtCorner_mono` — monotone in the shift set
- ✔ `stationarityCvmAtCorner_union` — additive over disjoint shift blocks
- ✔ `stationarityCvmAtCorner_singleton_zero` — the zero shift alone gives `0` for in-cube data
- ✔ `omegaBarSqDStationarity_singleton_zero` — the same after the corner average
- ⏳ null law of `omegaBarSqDStationarity` under the toroidal-shift invariance null
- ⏳ calibration (toroidal-shift bootstrap p-value specialised to this statistic, size control)
- ✗ rotation isotropy / general compact-group action — not formalized here
- ✗ consistency and power — not formalized here
-/

import Mathlib
import SteinGate.CvM.GeneralDCvM
import SteinGate.Spatial.ToroidalShiftBootstrap

open MeasureTheory

namespace SteinGate

/-- The per-corner toroidal-shift stationarity functional: for each shift `s` in
    the finite set `S`, the squared L² distance between the corner-`c` empirical
    CDF of the data `X` and that of its toroidal translate `X ⊕ s`, summed over
    `S`. A value near zero says that the corner-oriented CDF is nearly unchanged by
    the shifts in `S`; it is a discrepancy, not a test. -/
noncomputable def stationarityCvmAtCorner {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (S : Finset (Fin d → ℝ)) : ℝ :=
  ∑ s ∈ S, ∫ x in unitCube d,
    (edf c X x - edf c (toroidalShiftDataset X s) x) ^ 2

/-- The origin-invariant toroidal-shift stationarity statistic: the average of the
    per-corner shift functional over all `2^d` corners, i.e. `zimmermanAvg` applied
    to `stationarityCvmAtCorner · X S`. -/
noncomputable def omegaBarSqDStationarity {d n : ℕ}
    (X : Fin n → Fin d → ℝ) (S : Finset (Fin d → ℝ)) : ℝ :=
  zimmermanAvg (fun c => stationarityCvmAtCorner c X S)

/-- The per-corner shift functional is nonnegative: it is a sum of integrals of
    squares. -/
theorem stationarityCvmAtCorner_nonneg {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (S : Finset (Fin d → ℝ)) :
    0 ≤ stationarityCvmAtCorner c X S := by
  unfold stationarityCvmAtCorner
  exact Finset.sum_nonneg (fun s _ => MeasureTheory.integral_nonneg (fun x => sq_nonneg _))

/-- The corner-averaged stationarity statistic is nonnegative. -/
theorem omegaBarSqDStationarity_nonneg {d n : ℕ}
    (X : Fin n → Fin d → ℝ) (S : Finset (Fin d → ℝ)) :
    0 ≤ omegaBarSqDStationarity X S := by
  unfold omegaBarSqDStationarity zimmermanAvg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun c _ => stationarityCvmAtCorner_nonneg c X S)
  · positivity

/-- An empty shift set gives the zero per-corner functional: there is no shift to
    compare against, so the statistic is degenerate by construction. -/
theorem stationarityCvmAtCorner_empty {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) :
    stationarityCvmAtCorner c X ∅ = 0 := by
  unfold stationarityCvmAtCorner
  simp

/-- An empty shift set gives the zero corner-averaged statistic. -/
theorem omegaBarSqDStationarity_empty {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    omegaBarSqDStationarity X ∅ = 0 := by
  unfold omegaBarSqDStationarity zimmermanAvg
  simp [stationarityCvmAtCorner_empty]

/-- The per-corner functional is monotone in the shift set: adding shifts to `S`
    cannot decrease the discrepancy, because every term is nonnegative. -/
theorem stationarityCvmAtCorner_mono {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) {S T : Finset (Fin d → ℝ)} (hST : S ⊆ T) :
    stationarityCvmAtCorner c X S ≤ stationarityCvmAtCorner c X T := by
  unfold stationarityCvmAtCorner
  exact Finset.sum_le_sum_of_subset_of_nonneg hST
    (fun s _ _ => MeasureTheory.integral_nonneg (fun x => sq_nonneg _))

/-- The corner-averaged statistic is monotone in the shift set. -/
theorem omegaBarSqDStationarity_mono {d n : ℕ} (X : Fin n → Fin d → ℝ)
    {S T : Finset (Fin d → ℝ)} (hST : S ⊆ T) :
    omegaBarSqDStationarity X S ≤ omegaBarSqDStationarity X T := by
  unfold omegaBarSqDStationarity zimmermanAvg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun c _ => stationarityCvmAtCorner_mono c X hST)

/-- The per-corner functional is additive over disjoint shift blocks. -/
theorem stationarityCvmAtCorner_union {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) {S T : Finset (Fin d → ℝ)} (hST : Disjoint S T) :
    stationarityCvmAtCorner c X (S ∪ T) =
      stationarityCvmAtCorner c X S + stationarityCvmAtCorner c X T := by
  unfold stationarityCvmAtCorner
  rw [Finset.sum_union hST]

/-- A shift set containing only the zero shift gives the zero per-corner
    functional, *provided the data already lie in the half-open cube* `[0,1)^d`
    (otherwise `Int.fract` may move the points and the two empirical CDFs need not
    agree). This is the degenerate case that motivates using nonzero shifts. -/
theorem stationarityCvmAtCorner_singleton_zero {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (hX : ∀ i k, X i k ∈ Set.Ico (0 : ℝ) 1) :
    stationarityCvmAtCorner c X {(fun _ => (0 : ℝ))} = 0 := by
  unfold stationarityCvmAtCorner
  rw [Finset.sum_singleton, toroidalShiftDataset_zero X hX]
  simp

/-- The corner-averaged statistic vanishes on the zero shift alone, for data in
    `[0,1)^d`. This is the degeneracy statement: `S = {0}` is not a test. -/
theorem omegaBarSqDStationarity_singleton_zero {d n : ℕ}
    (X : Fin n → Fin d → ℝ) (hX : ∀ i k, X i k ∈ Set.Ico (0 : ℝ) 1) :
    omegaBarSqDStationarity X {(fun _ => (0 : ℝ))} = 0 := by
  unfold omegaBarSqDStationarity zimmermanAvg
  have hzero : ∀ c : Corner d,
      stationarityCvmAtCorner c X {(fun _ => (0 : ℝ))} = 0 :=
    fun c => stationarityCvmAtCorner_singleton_zero c X hX
  simp [hzero]

end SteinGate
