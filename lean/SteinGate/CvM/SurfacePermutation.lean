/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-SURF: cover labels and permutation orbits

This file adds binary canopy-cover labels to the surface CvM program. The
observed data are surface locations `X i` together with cover labels `C i`
(typically `0` or `1`). The constant-cover null says that the labels are
exchangeable and independent of the locations, with common mean `p`.

The label-weighted empirical CDF at a corner is

`coverEdf C X c x = (∑ i, C i * 1{X i is on the c-side of x}) / n`,

and the statistic compares it with `p̂` times the surface corner CDF, where
`p̂ = (∑ i, C i) / n`. Averaging the squared `L²(μ)` distance over the four
corners gives `coverCvM`.

Two distinct invariance facts are recorded:

* simultaneous relabeling of labels and locations leaves `coverCvM` unchanged
  (`coverCvM_comp_perm`);
* permuting labels alone does not leave the statistic pointwise unchanged, but
  it leaves the *permutation orbit* unchanged (`coverCvMPermOrbit_relabel`).
  This is the combinatorial fact behind a permutation calibration; the
  probabilistic exchangeability argument is the next step.

## Roadmap

- ✔ `coverMean`, `coverEdf` — fitted cover and label-weighted empirical CDF
- ✔ `coverCvMAtCorner`, `coverCvM` — label-weighted surface CvM
- ✔ `coverCvM_nonneg` — nonnegativity
- ✔ `coverMean_comp_perm`, `coverEdf_comp_perm`, `coverCvM_comp_perm` —
  simultaneous relabeling invariance
- ✔ `coverCvMPermOrbit_relabel` — relabeling invariance of the permutation orbit
- ✔ `coverCvM_one` — the all-canopy case reduces to `surfaceCvM`
- ✔ `coverCvM_flatSurface_one` — flat-surface reduction to `omegaBarSqD`
- ⏳ finite-sample exchangeability and p-value validity
- ⏳ area-weighted / detection-adjusted label permutation
- ⏳ local cover scan and hotspot power
-/

import Mathlib
import SteinGate.CvM.SurfaceCvM

open MeasureTheory
open scoped ENNReal NNReal

namespace SteinGate

/-- The fitted constant cover: the sample mean of the cover labels. -/
noncomputable def coverMean {n : ℕ} (C : Fin n → ℝ) : ℝ :=
  (∑ i, C i) / n

/-- The label-weighted empirical CDF at a corner: the average cover label of
    the sample points on the `c`-side of `x`. -/
noncomputable def coverEdf {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ)
    (c : Corner 2) (x : Fin 2 → ℝ) : ℝ :=
  (∑ i, C i * if cornerLe c (X i) x then (1 : ℝ) else 0) / n

/-- The per-corner label-weighted surface CvM: the squared `L²(μ)` distance
    between the label-weighted empirical CDF and the fitted constant cover
    times the surface corner CDF. -/
noncomputable def coverCvMAtCorner (μ : Measure (Fin 2 → ℝ))
    {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) (c : Corner 2) : ℝ :=
  ∫ x in unitCube 2,
    (coverEdf C X c x - coverMean C * surfaceCornerCdf μ c x) ^ 2 ∂μ

/-- The corner-averaged label-weighted surface CvM.

    The definition is total; the constant-cover null requires `μ` to be a
    probability measure and the labels to be exchangeable and independent of
    the locations. -/
noncomputable def coverCvM (μ : Measure (Fin 2 → ℝ))
    {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) : ℝ :=
  zimmermanAvg (fun c => coverCvMAtCorner μ C X c)

/-- The label-weighted surface CvM is nonnegative. -/
theorem coverCvM_nonneg (μ : Measure (Fin 2 → ℝ))
    {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) : 0 ≤ coverCvM μ C X := by
  unfold coverCvM zimmermanAvg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro c _
    unfold coverCvMAtCorner
    exact integral_nonneg (fun x => sq_nonneg _)
  · positivity

/-- Permuting the labels preserves the fitted constant cover. -/
theorem coverMean_comp_perm {n : ℕ} (C : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    coverMean (C ∘ π) = coverMean C := by
  unfold coverMean
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp π C]

/-- Simultaneously permuting labels and locations preserves the label-weighted
    empirical CDF. -/
theorem coverEdf_comp_perm {n : ℕ} (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ)
    (π : Equiv.Perm (Fin n)) (c : Corner 2) (x : Fin 2 → ℝ) :
    coverEdf (C ∘ π) (X ∘ π) c x = coverEdf C X c x := by
  unfold coverEdf
  congr 1
  exact Equiv.sum_comp π (fun i => C i * if cornerLe c (X i) x then (1 : ℝ) else 0)

/-- **Simultaneous relabeling invariance.** Permuting both the labels and the
    locations leaves the label-weighted surface CvM unchanged. -/
theorem coverCvM_comp_perm (μ : Measure (Fin 2 → ℝ)) {n : ℕ} (C : Fin n → ℝ)
    (X : Fin n → Fin 2 → ℝ) (π : Equiv.Perm (Fin n)) :
    coverCvM μ (C ∘ π) (X ∘ π) = coverCvM μ C X := by
  unfold coverCvM zimmermanAvg
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  unfold coverCvMAtCorner
  apply integral_congr_ae
  filter_upwards with x
  rw [coverEdf_comp_perm, coverMean_comp_perm]

/-- The permutation orbit of the label-weighted surface CvM: all statistics
    obtained by permuting the labels while holding the locations fixed. -/
noncomputable def coverCvMPermOrbit {n : ℕ} (μ : Measure (Fin 2 → ℝ))
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) : Set ℝ :=
  Set.range (fun π : Equiv.Perm (Fin n) => coverCvM μ (C ∘ π) X)

/-- **Relabeling invariance of the permutation orbit.** Replacing the observed
    labels by a permutation of them leaves the orbit of statistics unchanged;
    only the indexing of the orbit changes. This is the combinatorial
    invariance behind a permutation calibration. -/
theorem coverCvMPermOrbit_relabel {n : ℕ} (μ : Measure (Fin 2 → ℝ))
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) (τ : Equiv.Perm (Fin n)) :
    coverCvMPermOrbit μ (C ∘ τ) X = coverCvMPermOrbit μ C X := by
  ext t
  constructor
  · rintro ⟨π, rfl⟩
    exact ⟨τ * π, by rfl⟩
  · rintro ⟨π, rfl⟩
    refine ⟨τ.symm * π, ?_⟩
    change coverCvM μ ((C ∘ τ) ∘ (τ.symm * π)) X = coverCvM μ (C ∘ π) X
    rw [show ((C ∘ τ) ∘ (τ.symm * π)) = C ∘ π by
      ext i
      simp]

/-- With all labels equal to one, the label-weighted empirical CDF is the
    ordinary empirical CDF. -/
theorem coverEdf_one {n : ℕ} (X : Fin n → Fin 2 → ℝ) (c : Corner 2)
    (x : Fin 2 → ℝ) :
    coverEdf (fun _ : Fin n => (1 : ℝ)) X c x = edf c X x := by
  unfold coverEdf edf
  congr 1
  simp only [one_mul]
  rw [Finset.sum_boole]

/-- With all labels equal to one, the fitted cover is one (for a nonempty
    sample). -/
theorem coverMean_one {n : ℕ} (hn : 0 < n) :
    coverMean (fun _ : Fin n => (1 : ℝ)) = 1 := by
  unfold coverMean
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  field_simp [hn']
  simp

/-- **All-canopy reduction.** When every label is one, the label-weighted
    surface CvM is the location-only surface CvM. -/
theorem coverCvM_one (μ : Measure (Fin 2 → ℝ)) {n : ℕ} (hn : 0 < n)
    (X : Fin n → Fin 2 → ℝ) :
    coverCvM μ (fun _ => (1 : ℝ)) X = surfaceCvM μ X := by
  unfold coverCvM surfaceCvM zimmermanAvg
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  unfold coverCvMAtCorner surfaceCvMAtCorner
  apply integral_congr_ae
  filter_upwards with x
  rw [coverEdf_one, coverMean_one hn]
  ring

/-- **Flat-surface all-canopy reduction.** On the flat surface with every label
    one, the label-weighted statistic is `omegaBarSqD`. -/
theorem coverCvM_flatSurface_one {n : ℕ} (hn : 0 < n) (X : Fin n → Fin 2 → ℝ) :
    coverCvM (normalizedSurfaceMeasure flatSurface) (fun _ => (1 : ℝ)) X =
      omegaBarSqD X := by
  rw [coverCvM_one _ hn, surfaceCvM_flatSurface]

end SteinGate
