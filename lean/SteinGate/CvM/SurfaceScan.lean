/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-SURF: local surface patches and the surface scan statistic

This file extends the surface CvM program from global cover to localized cover
anomalies. A patch is a measurable subset of the parameter square. On a patch
`B`, the null surface law is the conditional measure `μ(· | B)`, and the local
cover statistic compares the label-weighted empirical CDF inside `B` with the
fitted global cover `p̂` times the conditional surface corner CDF.

The scan statistic is the maximum of the local cover CvM over a finite patch
family. The whole-square patch can be included as a reference point, in which
case the scan is pointwise at least the global statistic. That domination is a
sample-path fact, not a power claim: calibrating the maximum is a separate
problem. The local-power section records the noncentrality ingredient: a
positive local cover shift yields a positive squared signal-to-scale ratio,
using the existing `local_power_noncentrality` lemma.

## Roadmap

- ✔ `SurfacePatch` — a measurable patch of the parameter square
- ✔ `wholePatch` — the whole square as a patch
- ✔ `localSurfaceCornerCdf` — the conditional surface corner CDF
- ✔ `localCoverEdf` — the label-weighted empirical CDF restricted to a patch
- ✔ `localCoverCvMAtCorner`, `localCoverCvM` — the local cover CvM
- ✔ `localCoverCvM_nonneg` — local nonnegativity
- ✔ `localCoverCvM_whole` — the whole patch recovers `coverCvM`
- ✔ `surfaceScan` — the maximum local CvM over a nonempty finite patch family
- ✔ `surfaceScan_nonneg` — scan nonnegativity
- ✔ `coverCvM_le_surfaceScan_of_whole` — the scan dominates the global statistic
- ✔ `localCoverShift_pos_of_pos_on_patch` — positive local excess cover gives a positive shift
- ✔ `localCoverShift_noncentrality_pos` — positive shift gives a positive noncentrality
- ⏳ null law for the maximum and critical values
- ⏳ multiple-testing adjustment over the patch family
- ⏳ detection-adjusted patches and occlusion
- ⏳ synthetic size/power study
-/

import Mathlib
import SteinGate.CvM.CvMAnisotropyScan
import SteinGate.CvM.SurfacePermutation

open MeasureTheory
open scoped ENNReal NNReal

namespace SteinGate

/-- A measurable patch of the parameter square. -/
structure SurfacePatch where
  /-- The carrier set of the patch. -/
  carrier : Set (Fin 2 → ℝ)
  /-- The carrier is measurable, so conditional surface measures are defined. -/
  measurableSet : MeasurableSet carrier

/-- The whole parameter square as a patch. -/
def wholePatch : SurfacePatch where
  carrier := unitCube 2
  measurableSet := measurableSet_unitCube_two

/-- The conditional surface corner CDF on a patch: the `μ`-measure of the
    corner box inside the patch, divided by the `μ`-measure of the patch.

    The definition is total (division by zero is zero). The statistical
    interpretation requires `μ B.carrier ≠ 0`. -/
noncomputable def localSurfaceCornerCdf (μ : Measure (Fin 2 → ℝ))
    (B : SurfacePatch) (c : Corner 2) (x : Fin 2 → ℝ) : ℝ :=
  (μ (B.carrier ∩ cornerBox c x)).toReal / (μ B.carrier).toReal

/-- The label-weighted empirical CDF restricted to a patch.

    The denominator is the number of sample points in the patch. The definition
    is total; the statistic is meaningful when that number is positive. -/
noncomputable def localCoverEdf {n : ℕ} (B : SurfacePatch) (C : Fin n → ℝ)
    (X : Fin n → Fin 2 → ℝ) (c : Corner 2) (x : Fin 2 → ℝ) : ℝ := by
  classical
  exact (∑ i, C i * (if X i ∈ B.carrier then (1 : ℝ) else 0) *
      (if cornerLe c (X i) x then (1 : ℝ) else 0)) /
    (∑ i, if X i ∈ B.carrier then (1 : ℝ) else 0)

/-- The per-corner label-weighted CvM on a patch. -/
noncomputable def localCoverCvMAtCorner (μ : Measure (Fin 2 → ℝ))
    (B : SurfacePatch) {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ)
    (c : Corner 2) : ℝ :=
  ∫ x in B.carrier,
    (localCoverEdf B C X c x - coverMean C * localSurfaceCornerCdf μ B c x) ^ 2 ∂μ

/-- The corner-averaged label-weighted CvM on a patch. -/
noncomputable def localCoverCvM (μ : Measure (Fin 2 → ℝ))
    (B : SurfacePatch) {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) : ℝ :=
  zimmermanAvg (fun c => localCoverCvMAtCorner μ B C X c)

/-- The local cover CvM is nonnegative. -/
theorem localCoverCvM_nonneg (μ : Measure (Fin 2 → ℝ))
    (B : SurfacePatch) {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) :
    0 ≤ localCoverCvM μ B C X := by
  unfold localCoverCvM zimmermanAvg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro c _
    unfold localCoverCvMAtCorner
    exact integral_nonneg (fun x => sq_nonneg _)
  · positivity

/-- On the whole square, the local label-weighted empirical CDF is the global
    one, provided every sample point lies in the square. -/
theorem localCoverEdf_whole {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ)
    (hX : ∀ i, X i ∈ unitCube 2) (c : Corner 2) (x : Fin 2 → ℝ) :
    localCoverEdf wholePatch C X c x = coverEdf C X c x := by
  unfold localCoverEdf coverEdf wholePatch
  simp [hX]

/-- On the whole square, the conditional surface corner CDF is the global one. -/
theorem localSurfaceCornerCdf_whole [IsProbabilityMeasure μ]
    (hμ : μ (unitCube 2) = 1) (c : Corner 2) (x : Fin 2 → ℝ) :
    localSurfaceCornerCdf μ wholePatch c x = surfaceCornerCdf μ c x := by
  unfold localSurfaceCornerCdf surfaceCornerCdf wholePatch
  rw [hμ]
  norm_num

/-- **Whole-patch reduction.** The local cover CvM on the whole square is the
    global cover CvM. -/
theorem localCoverCvM_whole [IsProbabilityMeasure μ]
    (hμ : μ (unitCube 2) = 1) {n : ℕ} (C : Fin n → ℝ)
    (X : Fin n → Fin 2 → ℝ) (hX : ∀ i, X i ∈ unitCube 2) :
    localCoverCvM μ wholePatch C X = coverCvM μ C X := by
  unfold localCoverCvM coverCvM zimmermanAvg
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  unfold localCoverCvMAtCorner coverCvMAtCorner
  apply integral_congr_ae
  filter_upwards with x
  rw [localCoverEdf_whole C X hX, localSurfaceCornerCdf_whole hμ]

/-- The normalized surface measure gives the whole square mass one. -/
theorem localCoverCvM_whole_surface (S : GraphSurface) {n : ℕ}
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) (hX : ∀ i, X i ∈ unitCube 2) :
    localCoverCvM (normalizedSurfaceMeasure S) wholePatch C X =
      coverCvM (normalizedSurfaceMeasure S) C X :=
  localCoverCvM_whole (normalizedSurfaceMeasure_unitCube S) C X hX

/-- The maximum local cover CvM over a nonempty finite patch family. -/
noncomputable def surfaceScan (μ : Measure (Fin 2 → ℝ)) {m n : ℕ}
    (B : Fin (m + 1) → SurfacePatch) (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' ⟨0, Finset.mem_univ 0⟩
    (fun j => localCoverCvM μ (B j) C X)

/-- The surface scan is nonnegative. -/
theorem surfaceScan_nonneg (μ : Measure (Fin 2 → ℝ)) {m n : ℕ}
    (B : Fin (m + 1) → SurfacePatch) (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) :
    0 ≤ surfaceScan μ B C X := by
  unfold surfaceScan
  exact le_trans (localCoverCvM_nonneg μ (B 0) C X)
    (Finset.le_sup' (s := (Finset.univ : Finset (Fin (m + 1))))
      (f := fun j => localCoverCvM μ (B j) C X) (b := 0) (Finset.mem_univ 0))

/-- **Scan dominance.** If the whole square is one of the patches, the scan is
    at least the global cover CvM. -/
theorem coverCvM_le_surfaceScan_of_whole [IsProbabilityMeasure μ]
    (hμ : μ (unitCube 2) = 1) {m n : ℕ} (B : Fin (m + 1) → SurfacePatch)
    (hB0 : B 0 = wholePatch) (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ)
    (hX : ∀ i, X i ∈ unitCube 2) :
    coverCvM μ C X ≤ surfaceScan μ B C X := by
  rw [← localCoverCvM_whole hμ C X hX, ← hB0]
  unfold surfaceScan
  exact Finset.le_sup' (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun j => localCoverCvM μ (B j) C X) (b := 0) (Finset.mem_univ 0)

/-- Scan dominance for the normalized surface measure of a graph. -/
theorem coverCvM_le_surfaceScan_of_whole_surface (S : GraphSurface) {m n : ℕ}
    (B : Fin (m + 1) → SurfacePatch) (hB0 : B 0 = wholePatch)
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) (hX : ∀ i, X i ∈ unitCube 2) :
    coverCvM (normalizedSurfaceMeasure S) C X ≤
      surfaceScan (normalizedSurfaceMeasure S) B C X :=
  coverCvM_le_surfaceScan_of_whole (normalizedSurfaceMeasure_unitCube S) B hB0 C X hX

/-! ### Local power ingredient -/

/-- The local cover shift on a patch: the expected excess cover over the
    baseline `p0`, integrated against the surface measure restricted to the
    patch. -/
noncomputable def localCoverShift (μ : Measure (Fin 2 → ℝ)) (B : SurfacePatch)
    (p : (Fin 2 → ℝ) → ℝ) (p0 : ℝ) : ℝ :=
  ∫ x in B.carrier, (p x - p0) ∂μ

/-- A nonnegative local excess cover that is positive on a set of positive
    surface measure gives a positive local cover shift. -/
theorem localCoverShift_pos_of_pos_on_patch
    (μ : Measure (Fin 2 → ℝ)) (B : SurfacePatch)
    (p : (Fin 2 → ℝ) → ℝ) (p0 : ℝ)
    (h_nonneg : ∀ x, 0 ≤ p x - p0)
    (h_int : Integrable (fun x => p x - p0) (μ.restrict B.carrier))
    (hpos : 0 < μ (B.carrier ∩ Function.support (fun x => p x - p0))) :
    0 < localCoverShift μ B p p0 := by
  rw [localCoverShift, integral_pos_iff_support_of_nonneg h_nonneg h_int]
  rw [Measure.restrict_apply' (μ := μ) (s := B.carrier)
    (t := Function.support (fun x => p x - p0)) B.measurableSet]
  rwa [Set.inter_comm]

/-- **Positive local noncentrality.** A positive local cover shift gives a
    positive squared signal-to-scale ratio, the noncentrality ingredient for
    local power. This reuses `local_power_noncentrality` from
    `CvMLocalPower.lean`. -/
theorem localCoverShift_noncentrality_pos
    (μ : Measure (Fin 2 → ℝ)) (B : SurfacePatch)
    (p : (Fin 2 → ℝ) → ℝ) (p0 : ℝ)
    (h_nonneg : ∀ x, 0 ≤ p x - p0)
    (h_int : Integrable (fun x => p x - p0) (μ.restrict B.carrier))
    (hpos : 0 < μ (B.carrier ∩ Function.support (fun x => p x - p0)))
    (σ : ℝ) (hσ : 0 < σ) :
    0 < (localCoverShift μ B p p0 / σ) ^ 2 :=
  local_power_noncentrality _ _ hσ
    (ne_of_gt (localCoverShift_pos_of_pos_on_patch μ B p p0 h_nonneg h_int hpos))

end SteinGate
