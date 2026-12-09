/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-SURF: corner-averaged CvM against a surface measure

This file defines the surface CvM functional. The null law is a probability
measure `μ` on the parameter square — in applications the normalized surface
measure from `SurfaceMeasure.lean`, or the detection-adjusted surface measure.
The corner CDF is the `μ`-measure of the corner box, and the statistic is the
average over the `2^2` corners of the squared `L²(μ)` distance between the
empirical CDF and the surface corner CDF.

Defining the statistic against `μ` itself, rather than against an explicit
area-uniform parameterization, makes the surface-area weighting part of the
definition. The flat-surface theorem shows that this definition reduces exactly
to the existing `omegaBarSqD` statistic on the unit square.

## Roadmap

- ✔ `cornerBox` — the corner box at a point
- ✔ `surfaceCornerCdf` — the surface measure of the corner box
- ✔ `surfaceCvMAtCorner` — the per-corner surface CvM
- ✔ `surfaceCvM` — the corner average
- ✔ `surfaceCvM_nonneg` — nonnegativity
- ✔ `surfaceCvM_flat` — flat-surface reduction to `omegaBarSqD`
- ✔ `surfaceCvM_flatSurface` — the same reduction for the normalized flat graph
- ⏳ explicit area-uniform bridge for non-flat surfaces
- ⏳ asymptotic null law and critical values
- ⏳ cover labels and permutation calibration (`SurfacePermutation.lean`)
-/

import Mathlib
import SteinGate.CvM.SurfaceMeasure
import SteinGate.CvM.PitCalibrationCvM

open MeasureTheory
open scoped ENNReal NNReal

namespace SteinGate

/-- The corner box at `x`: points on the `c`-side of `x` in every coordinate. -/
def cornerBox {d : ℕ} (c : Corner d) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y | cornerLe c y x}

/-- The corner box is measurable. -/
lemma measurableSet_cornerBox {d : ℕ} (c : Corner d) (x : Fin d → ℝ) :
    MeasurableSet (cornerBox c x) := by
  unfold cornerBox cornerLe
  measurability

/-- The corner CDF is nonnegative on the unit cube. -/
lemma cornerCdf_nonneg_of_mem_unitCube {d : ℕ} (c : Corner d) {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) : 0 ≤ cornerCdf c x := by
  unfold cornerCdf
  apply Finset.prod_nonneg
  intro k _
  have hxk : x k ∈ Set.Icc (0 : ℝ) 1 := hx k (Set.mem_univ k)
  by_cases hc : c k
  · simp [hc, sub_nonneg, hxk.2]
  · simp [hc, hxk.1]

/-- The intersection of the unit square with a corner box is a product of
    intervals. -/
lemma unitCube_inter_cornerBox_eq_two (c : Corner 2) {x : Fin 2 → ℝ}
    (hx : x ∈ unitCube 2) :
    unitCube 2 ∩ cornerBox c x =
      Set.pi Set.univ (fun k : Fin 2 =>
        if c k then Set.Icc (x k) 1 else Set.Icc 0 (x k)) := by
  ext y
  simp only [unitCube, cornerBox, cornerLe, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
    true_implies, Set.mem_Icc]
  constructor
  · rintro ⟨hycube, hycorner⟩ k
    have hk := hycorner k
    have hxk : x k ∈ Set.Icc (0 : ℝ) 1 := hx k (Set.mem_univ k)
    by_cases hc : c k
    · simp [hc] at hk ⊢
      exact ⟨hk, (hycube k).2⟩
    · simp [hc] at hk ⊢
      exact ⟨(hycube k).1, hk⟩
  · intro hy
    constructor
    · intro k
      have hk := hy k
      have hxk : x k ∈ Set.Icc (0 : ℝ) 1 := hx k (Set.mem_univ k)
      by_cases hc : c k
      · simp [hc] at hk ⊢
        exact ⟨le_trans hxk.1 hk.1, hk.2⟩
      · simp [hc] at hk ⊢
        exact ⟨hk.1, le_trans hk.2 hxk.2⟩
    · intro k
      have hk := hy k
      by_cases hc : c k
      · simp [hc] at hk ⊢
        exact hk.1
      · simp [hc] at hk ⊢
        exact hk.2

/-- The volume of the unit square intersected with a corner box is the corner
    CDF. -/
lemma volume_unitCube_inter_cornerBox_two (c : Corner 2) {x : Fin 2 → ℝ}
    (hx : x ∈ unitCube 2) :
    volume (unitCube 2 ∩ cornerBox c x) = ENNReal.ofReal (cornerCdf c x) := by
  rw [unitCube_inter_cornerBox_eq_two c hx, volume_pi_pi]
  simp only [cornerCdf]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro k _
    by_cases hc : c k
    · simp [hc]
    · simp [hc]
  · intro k _
    have hxk : x k ∈ Set.Icc (0 : ℝ) 1 := hx k (Set.mem_univ k)
    by_cases hc : c k
    · simp [hc, sub_nonneg, hxk.2]
    · simp [hc, hxk.1]

/-- The surface corner CDF: the `μ`-measure of the corner box at `x`.

    The definition is total. For the statistical interpretation `μ` should be a
    probability measure supported on the unit square, typically
    `normalizedSurfaceMeasure S` from `SurfaceMeasure.lean`. -/
noncomputable def surfaceCornerCdf (μ : Measure (Fin 2 → ℝ))
    (c : Corner 2) (x : Fin 2 → ℝ) : ℝ :=
  (μ (unitCube 2 ∩ cornerBox c x)).toReal

/-- On the flat surface, the surface corner CDF is the classical corner CDF. -/
lemma surfaceCornerCdf_flat (c : Corner 2) {x : Fin 2 → ℝ} (hx : x ∈ unitCube 2) :
    surfaceCornerCdf (volume.restrict (unitCube 2)) c x = cornerCdf c x := by
  unfold surfaceCornerCdf
  rw [Measure.restrict_apply (measurableSet_unitCube_two.inter (measurableSet_cornerBox c x))]
  have h : (unitCube 2 ∩ cornerBox c x) ∩ unitCube 2 = unitCube 2 ∩ cornerBox c x := by
    ext y
    simp only [Set.mem_inter_iff]
    tauto
  rw [h, volume_unitCube_inter_cornerBox_two c hx]
  exact ENNReal.toReal_ofReal (cornerCdf_nonneg_of_mem_unitCube c hx)

/-- The per-corner surface CvM functional: the squared `L²(μ)` distance between
    the empirical CDF and the surface corner CDF. -/
noncomputable def surfaceCvMAtCorner (μ : Measure (Fin 2 → ℝ))
    {n : ℕ} (c : Corner 2)
    (X : Fin n → Fin 2 → ℝ) : ℝ :=
  ∫ x in unitCube 2, (edf c X x - surfaceCornerCdf μ c x) ^ 2 ∂μ

/-- The corner-averaged surface CvM statistic.

    The definition is total; the null law requires `μ` to be a probability
    measure supported on the unit square. -/
noncomputable def surfaceCvM (μ : Measure (Fin 2 → ℝ))
    {n : ℕ} (X : Fin n → Fin 2 → ℝ) : ℝ :=
  zimmermanAvg (fun c => surfaceCvMAtCorner μ c X)

/-- The surface CvM statistic is nonnegative. -/
theorem surfaceCvM_nonneg (μ : Measure (Fin 2 → ℝ))
    {n : ℕ} (X : Fin n → Fin 2 → ℝ) : 0 ≤ surfaceCvM μ X := by
  unfold surfaceCvM zimmermanAvg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro c _
    unfold surfaceCvMAtCorner
    exact integral_nonneg (fun x => sq_nonneg _)
  · positivity

/-- The Lebesgue measure restricted to the unit square is a probability
    measure. -/
instance isProbabilityMeasure_volume_restrict_unitCube_two :
    IsProbabilityMeasure (volume.restrict (unitCube 2)) := by
  constructor
  rw [Measure.restrict_apply_univ, volume_unitCube_two]

/-- **Flat-surface reduction.** On the flat surface, the surface CvM is exactly
    the existing corner-averaged CvM `omegaBarSqD`. -/
theorem surfaceCvM_flat {n : ℕ} (X : Fin n → Fin 2 → ℝ) :
    surfaceCvM (volume.restrict (unitCube 2)) X = omegaBarSqD X := by
  unfold surfaceCvM omegaBarSqD zimmermanAvg
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  unfold surfaceCvMAtCorner cvmAtCorner
  simp only [Measure.restrict_restrict measurableSet_unitCube_two, Set.inter_self]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_unitCube_two] with x hx
  rw [surfaceCornerCdf_flat c hx]

/-- **Flat-surface reduction for the normalized flat graph.** -/
theorem surfaceCvM_flatSurface {n : ℕ} (X : Fin n → Fin 2 → ℝ) :
    surfaceCvM (normalizedSurfaceMeasure flatSurface) X = omegaBarSqD X := by
  rw [normalizedSurfaceMeasure_flat]
  exact surfaceCvM_flat X

end SteinGate
