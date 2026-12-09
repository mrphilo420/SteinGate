/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-SURF: inverse-probability-weighted surface CvM

This file combines the IPW cover estimator with the surface CvM. The weighted
empirical canopy-return CDF at a corner is

`ipwEdf c R q X x = (1 / n) * ∑ i, (R i / q i) * 1{X i is on the c-side of x}`,

and the global IPW surface CvM is the corner-averaged squared `L²(μ)` distance
between `ipwEdf` and `ipwCover R q` times the surface corner CDF.

The no-detection reduction recovers the cover-label CvM of
`SurfacePermutation.lean`; the all-canopy no-detection reduction recovers the
location-only surface CvM of `SurfaceCvM.lean`.

## Roadmap

- ✔ `ipwEdf` — the weighted empirical canopy-return CDF
- ✔ `ipwSurfaceCvMAtCorner` — the per-corner IPW surface CvM
- ✔ `ipwSurfaceCvM` — the corner average
- ✔ `ipwSurfaceCvM_nonneg` — nonnegativity
- ✔ `ipwEdf_eq_coverEdf_of_q_one` — no-detection EDF reduction
- ✔ `ipwSurfaceCvM_eq_coverCvM_of_q_one` — no-detection CvM reduction
- ✔ `ipwSurfaceCvM_one` — all-canopy/no-detection reduction to `surfaceCvM`
- ⏳ weighted null law and calibration
- ⏳ variance / confidence bands
- ⏳ integration with the local scan
-/

import Mathlib
import SteinGate.CvM.SurfaceCoverIPW
import SteinGate.CvM.SurfacePermutation

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace SteinGate

/-- The inverse-probability-weighted empirical canopy-return CDF at a corner:
    `(1 / n) * ∑ i, (R i / q i) * 1{X i is on the c-side of x}`. -/
noncomputable def ipwEdf {n : ℕ} (c : Corner 2) (R q : Fin n → ℝ)
    (X : Fin n → Fin 2 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (∑ i, (R i / q i) * if cornerLe c (X i) x then (1 : ℝ) else 0) / n

/-- The per-corner global IPW surface CvM: the squared `L²(μ)` distance between
    the weighted empirical canopy-return CDF and the IPW cover estimate times
    the surface corner CDF. -/
noncomputable def ipwSurfaceCvMAtCorner (μ : Measure (Fin 2 → ℝ))
    (c : Corner 2) {n : ℕ} (R q : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) : ℝ :=
  ∫ x in unitCube 2,
    (ipwEdf c R q X x - ipwCover R q * surfaceCornerCdf μ c x) ^ 2 ∂μ

/-- The corner-averaged global IPW surface CvM. -/
noncomputable def ipwSurfaceCvM (μ : Measure (Fin 2 → ℝ))
    {n : ℕ} (R q : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) : ℝ :=
  zimmermanAvg (fun c => ipwSurfaceCvMAtCorner μ c R q X)

/-- The IPW surface CvM is nonnegative. -/
theorem ipwSurfaceCvM_nonneg (μ : Measure (Fin 2 → ℝ))
    {n : ℕ} (R q : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) :
    0 ≤ ipwSurfaceCvM μ R q X := by
  unfold ipwSurfaceCvM zimmermanAvg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro c _
    unfold ipwSurfaceCvMAtCorner
    exact integral_nonneg (fun x => sq_nonneg _)
  · positivity

/-- With no detection adjustment (`q ≡ 1`), the weighted empirical
    canopy-return CDF is the label-weighted cover EDF. -/
lemma ipwEdf_eq_coverEdf_of_q_one {n : ℕ} (C : Fin n → ℝ)
    (X : Fin n → Fin 2 → ℝ) (c : Corner 2) (x : Fin 2 → ℝ) :
    ipwEdf c C (fun _ => (1 : ℝ)) X x = coverEdf C X c x := by
  unfold ipwEdf coverEdf
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- **No-detection reduction.** With `q ≡ 1`, the IPW surface CvM is the
    cover-label CvM of `SurfacePermutation.lean`. -/
theorem ipwSurfaceCvM_eq_coverCvM_of_q_one (μ : Measure (Fin 2 → ℝ))
    {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) :
    ipwSurfaceCvM μ C (fun _ => (1 : ℝ)) X = coverCvM μ C X := by
  unfold ipwSurfaceCvM coverCvM zimmermanAvg
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  unfold ipwSurfaceCvMAtCorner coverCvMAtCorner
  apply integral_congr_ae
  filter_upwards with x
  rw [ipwEdf_eq_coverEdf_of_q_one, ipwCover_eq_mean_of_q_one]
  rfl

/-- **All-canopy/no-detection reduction.** With `R ≡ 1` and `q ≡ 1`, the IPW
    surface CvM is the location-only surface CvM. -/
theorem ipwSurfaceCvM_one (μ : Measure (Fin 2 → ℝ)) {n : ℕ} (hn : 0 < n)
    (X : Fin n → Fin 2 → ℝ) :
    ipwSurfaceCvM μ (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) X = surfaceCvM μ X := by
  rw [ipwSurfaceCvM_eq_coverCvM_of_q_one, coverCvM_one μ hn]

end SteinGate
