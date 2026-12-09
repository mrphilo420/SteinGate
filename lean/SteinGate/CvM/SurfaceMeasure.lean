/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-SURF: surface-area measure for graph terrain

This file is the geometric base of the surface CvM program. A terrain surface is
modelled as a `C^1` graph `z = f(u,v)` over the parameter square, and the surface
area element is

`dA = sqrt(1 + ∑ i, (∂_i f)^2) du dv`.

The file builds the area-weighted measure, its total mass, the normalized
probability measure, and the flat-surface specialization. It deliberately does
not construct an explicit area-uniform parameterization: the CvM in
`SurfaceCvM.lean` is defined against the normalized surface measure itself, so
the area-uniform map is a computational bridge rather than a definitional
dependency.

## Roadmap

- ✔ `GraphSurface` — a `C^1` graph over the parameter square
- ✔ `areaDensity` — `sqrt(1 + ∑ i, (∂_i f)^2)`
- ✔ `areaDensity_pos`, `areaDensity_continuous`, `one_le_areaDensity`
- ✔ `surfaceMeasure` — area-weighted restriction of Lebesgue measure
- ✔ `surfaceArea` — total surface area, finite and positive
- ✔ `normalizedSurfaceMeasure` — probability measure
- ✔ `flatSurface`, `surfaceMeasure_flat`, `normalizedSurfaceMeasure_flat`
- ⏳ change-of-variables invariance under reparameterization
- ⏳ explicit area-uniform map / two-dimensional area CDF
- ⏳ mesh surfaces and triangle-wise area elements
-/

import Mathlib
import SteinGate.CvM.GeneralDCvM

open MeasureTheory
open scoped ENNReal NNReal

namespace SteinGate

/-- A terrain surface presented as a `C^1` graph over the two-dimensional
    parameter square. The graph is the map `p ↦ (p, height p)`; the parameter
    coordinates are `p 0` and `p 1`. -/
structure GraphSurface where
  /-- The height function of the graph. -/
  height : (Fin 2 → ℝ) → ℝ
  /-- The graph is continuously differentiable, so the area element is
      continuous. -/
  contDiff : ContDiff ℝ 1 height

/-- The surface-area density of a graph:
    `sqrt(1 + ∑ i, (∂_i f p)^2)`, the Euclidean norm of the gradient. For a flat
    graph this is `1`; for a slope it is the secant of the slope angle.

    The sum-of-squares form is essential: the Pi-type norm on `Fin 2 → ℝ` is
    the sup norm, so `‖fderiv f p‖` is the operator norm under the sup norm,
    not the Euclidean gradient norm. -/
noncomputable def areaDensity (S : GraphSurface) (p : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ i : Fin 2, (fderiv ℝ S.height p (Pi.single i 1)) ^ 2)

/-- The derivative of a `C^1` graph is continuous. -/
lemma continuous_fderiv_height (S : GraphSurface) :
    Continuous (fun p : Fin 2 → ℝ => fderiv ℝ S.height p) :=
  S.contDiff.continuous_fderiv (by norm_num)

/-- A fixed partial derivative of a `C^1` graph is continuous. -/
lemma continuous_partial (S : GraphSurface) (i : Fin 2) :
    Continuous (fun p : Fin 2 → ℝ => fderiv ℝ S.height p (Pi.single i 1)) :=
  (continuous_fderiv_height S).clm_apply continuous_const

/-- The area density is continuous. -/
lemma areaDensity_continuous (S : GraphSurface) : Continuous (areaDensity S) := by
  unfold areaDensity
  apply Real.continuous_sqrt.comp
  apply Continuous.add continuous_const
  exact continuous_finsetSum Finset.univ (fun i _ => (continuous_partial S i).pow 2)

/-- The area density is strictly positive. -/
lemma areaDensity_pos (S : GraphSurface) (p : Fin 2 → ℝ) : 0 < areaDensity S p := by
  unfold areaDensity
  apply Real.sqrt_pos.2
  have h : 0 ≤ ∑ i : Fin 2, (fderiv ℝ S.height p (Pi.single i 1)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

/-- The area density is at least one: the graph area dominates the parameter
    area. -/
lemma one_le_areaDensity (S : GraphSurface) (p : Fin 2 → ℝ) : 1 ≤ areaDensity S p := by
  unfold areaDensity
  calc
    (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ ≤ Real.sqrt (1 + ∑ i : Fin 2, (fderiv ℝ S.height p (Pi.single i 1)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have h : 0 ≤ ∑ i : Fin 2, (fderiv ℝ S.height p (Pi.single i 1)) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      linarith

/-- The surface measure: Lebesgue measure on the parameter square weighted by
    the area density. -/
noncomputable def surfaceMeasure (S : GraphSurface) : Measure (Fin 2 → ℝ) :=
  (volume.restrict (unitCube 2)).withDensity
    (fun p => ENNReal.ofReal (areaDensity S p))

/-- Evaluation of the surface measure on a measurable set. -/
lemma surfaceMeasure_apply (S : GraphSurface) {s : Set (Fin 2 → ℝ)}
    (hs : MeasurableSet s) :
    surfaceMeasure S s = ∫⁻ p in s ∩ unitCube 2, ENNReal.ofReal (areaDensity S p) := by
  rw [surfaceMeasure, withDensity_apply _ hs]
  rw [Measure.restrict_restrict hs]

/-- The total surface area of the graph. -/
noncomputable def surfaceArea (S : GraphSurface) : ℝ≥0∞ :=
  surfaceMeasure S Set.univ

/-- The surface area is the integral of the area density over the parameter
    square. -/
lemma surfaceArea_eq_lintegral (S : GraphSurface) :
    surfaceArea S = ∫⁻ p in unitCube 2, ENNReal.ofReal (areaDensity S p) := by
  unfold surfaceArea
  rw [surfaceMeasure_apply S MeasurableSet.univ]
  simp

/-- The two-dimensional unit cube has volume one. -/
lemma volume_unitCube_two : volume (unitCube 2) = 1 := by
  rw [unitCube, volume_pi_pi]
  simp [Real.volume_Icc]

/-- The two-dimensional unit cube is compact. -/
lemma isCompact_unitCube_two : IsCompact (unitCube 2) := by
  rw [unitCube]
  rw [show (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) =
      Set.Icc (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      from Set.pi_univ_Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ => (1 : ℝ))]
  exact isCompact_Icc

/-- The two-dimensional unit cube is measurable. -/
lemma measurableSet_unitCube_two : MeasurableSet (unitCube 2) := by
  rw [unitCube]
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)

/-- A continuous function on the compact parameter square is bounded there. -/
lemma exists_areaDensity_bound (S : GraphSurface) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ unitCube 2, areaDensity S p ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_unitCube_two.exists_bound_of_continuousOn
    (areaDensity_continuous S).continuousOn
  refine ⟨C, ?_, ?_⟩
  · have h0 : (fun _ : Fin 2 => (0 : ℝ)) ∈ unitCube 2 := by
      intro i
      simp
    have h := hC (fun _ => 0) h0
    have hpos : 0 ≤ areaDensity S (fun _ => 0) := le_of_lt (areaDensity_pos S _)
    calc
      (0 : ℝ) ≤ areaDensity S (fun _ => 0) := hpos
      _ ≤ C := by simpa [Real.norm_eq_abs, abs_of_nonneg hpos] using h
  · intro p hp
    have h := hC p hp
    rwa [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (areaDensity_pos S p))] at h

/-- The surface area is finite. -/
lemma surfaceArea_ne_top (S : GraphSurface) : surfaceArea S ≠ ∞ := by
  rw [surfaceArea_eq_lintegral]
  obtain ⟨C, _, hC⟩ := exists_areaDensity_bound S
  have hae : ∀ᵐ p ∂(volume.restrict (unitCube 2)), p ∈ unitCube 2 :=
    ae_restrict_mem measurableSet_unitCube_two
  have hbdd : ∫⁻ p in unitCube 2, ENNReal.ofReal (areaDensity S p) ≤
      ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ p in unitCube 2, ENNReal.ofReal C := by
        apply lintegral_mono_ae
        filter_upwards [hae] with p hp
        exact ENNReal.ofReal_le_ofReal (hC p hp)
      _ = ENNReal.ofReal C * volume (unitCube 2) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal C := by rw [volume_unitCube_two, mul_one]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbdd

/-- The surface area is positive. -/
lemma surfaceArea_ne_zero (S : GraphSurface) : surfaceArea S ≠ 0 := by
  rw [surfaceArea_eq_lintegral]
  have hmono : ∫⁻ p in unitCube 2, (1 : ℝ≥0∞) ≤
      ∫⁻ p in unitCube 2, ENNReal.ofReal (areaDensity S p) := by
    apply lintegral_mono
    intro p
    exact ENNReal.one_le_ofReal.2 (one_le_areaDensity S p)
  have h1 : ∫⁻ p in unitCube 2, (1 : ℝ≥0∞) = 1 := by
    rw [lintegral_one, Measure.restrict_apply_univ, volume_unitCube_two]
  intro hzero
  have hle : (1 : ℝ≥0∞) ≤ 0 := by
    calc
      (1 : ℝ≥0∞) = ∫⁻ p in unitCube 2, (1 : ℝ≥0∞) := h1.symm
      _ ≤ ∫⁻ p in unitCube 2, ENNReal.ofReal (areaDensity S p) := hmono
      _ = 0 := hzero
  norm_num at hle

/-- The normalized surface measure: the area measure divided by its total
    mass. This is the probability law of a uniform surface sample. -/
noncomputable def normalizedSurfaceMeasure (S : GraphSurface) : Measure (Fin 2 → ℝ) :=
  (surfaceArea S)⁻¹ • surfaceMeasure S

/-- The normalized surface measure is a probability measure. -/
instance isProbabilityMeasure_normalizedSurfaceMeasure (S : GraphSurface) :
    IsProbabilityMeasure (normalizedSurfaceMeasure S) := by
  constructor
  rw [normalizedSurfaceMeasure, Measure.smul_apply]
  change (surfaceArea S)⁻¹ * surfaceArea S = 1
  exact ENNReal.inv_mul_cancel (surfaceArea_ne_zero S) (surfaceArea_ne_top S)

/-- The normalized surface measure gives the whole parameter square mass one. -/
lemma normalizedSurfaceMeasure_unitCube (S : GraphSurface) :
    normalizedSurfaceMeasure S (unitCube 2) = 1 := by
  unfold normalizedSurfaceMeasure
  rw [Measure.smul_apply]
  rw [show surfaceMeasure S (unitCube 2) = surfaceArea S by
    rw [surfaceArea_eq_lintegral, surfaceMeasure_apply S measurableSet_unitCube_two,
      Set.inter_self]]
  exact ENNReal.inv_mul_cancel (surfaceArea_ne_zero S) (surfaceArea_ne_top S)

/-- The flat surface `z = 0`. -/
def flatSurface : GraphSurface where
  height := fun _ => 0
  contDiff := contDiff_const

/-- The flat surface has area density one. -/
lemma areaDensity_flat (p : Fin 2 → ℝ) : areaDensity flatSurface p = 1 := by
  simp [areaDensity, flatSurface]

/-- The flat surface measure is Lebesgue measure on the parameter square. -/
lemma surfaceMeasure_flat : surfaceMeasure flatSurface = volume.restrict (unitCube 2) := by
  unfold surfaceMeasure
  simp [areaDensity_flat]

/-- The flat surface has total area one. -/
lemma surfaceArea_flat : surfaceArea flatSurface = 1 := by
  unfold surfaceArea
  rw [surfaceMeasure_flat, Measure.restrict_apply_univ, volume_unitCube_two]

/-- The normalized flat surface measure is Lebesgue measure on the parameter
    square. -/
lemma normalizedSurfaceMeasure_flat :
    normalizedSurfaceMeasure flatSurface = volume.restrict (unitCube 2) := by
  unfold normalizedSurfaceMeasure
  rw [surfaceArea_flat, surfaceMeasure_flat]
  simp

end SteinGate
