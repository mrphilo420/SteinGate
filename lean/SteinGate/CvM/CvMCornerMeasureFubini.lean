/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Corner-Measure Fubini: the Discrete Half of the `Fin d` Product-Measure Decoupling

This file supplies the first of the two pieces of infrastructure flagged as missing in
`CvMEigenbasisD1.lean` for the general-`d` odd-multi-index Karhunen–Loève tensor theorem: a
`Fin d` Fubini/product-measure decoupling lemma for `cvmIndexMeasure d`. `cvmIndexMeasure d` is
a two-factor `Measure.prod` of `cornerMeasure d` (discrete, uniform over the `2^d` corners) and
`volume` on `Fin d → Set.Icc 0 1` (continuous). This file closes the *discrete* factor;
the *continuous* factor is not new infrastructure at all — mathlib already supplies it exactly,
as `MeasureTheory.integral_fintype_prod_volume_eq_prod` (`Mathlib/MeasureTheory/Integral/Pi.lean`).

## Results

* `cornerMeasure_integral_eq`: integrating against `cornerMeasure d` is literally averaging over
  the `2^d` corners — `∫ c, F c ∂(cornerMeasure d) = (2^d)⁻¹ * ∑ c, F c`.
* `cornerMeasure_integral_prod_eq_prod`: for a per-coordinate product function
  `c ↦ ∏ i, g i (c i)`, this average factors into a product of per-coordinate averages:
  `∫ c, (∏ i, g i (c i)) ∂(cornerMeasure d) = ∏ i, ((g i false + g i true) / 2)`.

## The full general-`d` decoupling and tensor theorem: now assembled

`cornerMeasure_integral_prod_eq_prod` is combined with Mathlib's `integral_fintype_prod_volume_eq_prod`
and ordinary two-factor Fubini into the full decoupling `cvmIndexMeasure_integral_prod_eq_prod` in
`CvMEigenTensorGeneralD.lean`, which — together with the inclusion-exclusion expansion of `CvMCov`
over `Finset (Fin d)` (via Mathlib's `Fintype.prod_add`) — proves the general-`d` odd-multi-index
Karhunen–Loève tensor eigenfunction theorem `cvmEigTensor_eigen_eq` there. See that file's module
docstring for the full proof strategy and what remains open (the even-index sectors).
-/
import Mathlib
import SteinGate.CvM.CornerSymmetrization

namespace SteinGate

open MeasureTheory SteinGate
open scoped ENNReal

/-- The discrete uniform measure over the `2^d` corners: normalize the sum of Dirac masses
at every corner by `(2^d)⁻¹`. This is the missing discrete factor of `cvmIndexMeasure d`
(`cvmIndexMeasure d = (cornerMeasure d).prod volume`) flagged in this file's module
docstring. -/
noncomputable def cornerMeasure (d : ℕ) : Measure (Corner d) :=
  (Fintype.card (Corner d) : ℝ≥0∞)⁻¹ • Measure.sum (fun c : Corner d => Measure.dirac c)

/-- Integrating against `cornerMeasure d` is averaging over the `2^d` corners. -/
lemma cornerMeasure_integral_eq {d : ℕ} (F : Corner d → ℝ) :
    ∫ c, F c ∂(cornerMeasure d) = (Fintype.card (Corner d) : ℝ)⁻¹ * ∑ c, F c := by
  unfold cornerMeasure
  rw [integral_smul_measure]
  have hint : Integrable F (Measure.sum (fun c : Corner d => Measure.dirac c)) := by
    apply Integrable.of_finite
  rw [integral_sum_measure hint]
  have hpt : ∀ c : Corner d, ∫ x, F x ∂(Measure.dirac c) = F c := fun c => by
    rw [integral_dirac]
  simp_rw [hpt]
  rw [tsum_fintype]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

lemma card_corner (d : ℕ) : Fintype.card (Corner d) = 2 ^ d := by
  unfold Corner
  simp

/-- The mass of a single corner under `cornerMeasure d` is `(2^d)⁻¹`. -/
theorem cornerMeasure_singleton (c : Corner d) : cornerMeasure d {c} = (2 ^ d : ℝ≥0∞)⁻¹ := by
  unfold cornerMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ (measurableSet_singleton c)]
  have hpt : ∀ c' : Corner d, Measure.dirac c' {c} = if c' = c then 1 else 0 := by
    intro c'
    rw [Measure.dirac_apply' _ (measurableSet_singleton c)]
    by_cases h : c' = c <;> simp [h, Set.indicator_apply]
  simp_rw [hpt]
  rw [tsum_eq_single c (by intro c' hc'; simp [hc']), ite_eq_left rfl, smul_eq_mul, mul_one,
    card_corner]
  norm_cast

/-- **The discrete half of the `Fin d` product-measure decoupling.** For a per-coordinate
product function `c ↦ ∏ i, g i (c i)`, the average over `cornerMeasure d` factors exactly into
a product of per-coordinate averages over the two corner values. -/
lemma cornerMeasure_integral_prod_eq_prod {d : ℕ} (g : Fin d → Bool → ℝ) :
    ∫ c : Corner d, (∏ i, g i (c i)) ∂(cornerMeasure d) =
      ∏ i, ((g i false + g i true) / 2) := by
  rw [cornerMeasure_integral_eq]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Bool) (f := g)]
  have hsum : (∀ i : Fin d, (∑ b : Bool, g i b) = g i false + g i true) := by
    intro i
    rw [Fintype.sum_bool]
    ring
  simp_rw [hsum]
  rw [card_corner]
  rw [Finset.prod_div_distrib]
  simp
  ring

end SteinGate
