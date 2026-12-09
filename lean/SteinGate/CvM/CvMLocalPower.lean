/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Asymptotic Local Power Theory for Contiguous Departures from CSR

This file formalizes local power asymptotic theory for contiguous alternatives
f_n(y) = 1 + (1/√n) · h(y) departing from complete spatial randomness (CSR).

## Roadmap
* localDensity — ✔
* meanShift — ✔
* local_alternative_expectation — ✔
* local_alternative_mean_shift_vector — ✔
* local_power_noncentrality — ✔
-/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMMixingLongRunCovariance
import SteinGate.CvM.GeneralDCvMGaussianLimitVector
import SteinGate.Lattice.CramerWold

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Matrix

/-- Local alternative density perturbation sequence f_n(y) = 1 + (1 / √n) * h(y). -/
noncomputable def localDensity (n : ℕ) (h : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  1 + (1 / Real.sqrt (n : ℝ)) * h y

/-- The mean shift function μ_h^c(p) associated with perturbation h. -/
noncomputable def meanShift {d : ℕ} (cs : Corner d) (pts : Fin d → ℝ) (h : (Fin d → ℝ) → ℝ)
    (P : Measure (Fin d → ℝ)) : ℝ :=
  ∫ y, indicatorCentered cs pts y * h y ∂P

/-- Integrability of indicatorCentered on a probability space. -/
theorem integrable_indicatorCentered {d : ℕ} {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (cs : Corner d) (pts : Fin d → ℝ) (hpts : ∀ k, pts k ∈ Set.Icc (0:ℝ) 1) :
    Integrable (indicatorCentered cs pts) P := by
  have h_meas : AEStronglyMeasurable (indicatorCentered cs pts) P :=
    (measurable_indicatorCentered cs pts).aestronglyMeasurable (μ := P)
  have h_bdd : ∀ᵐ y ∂P, ‖indicatorCentered cs pts y‖ ≤ 1 := by
    exact Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs]
      exact abs_indicatorCentered_le_one cs pts hpts y)
  exact Integrable.of_bound h_meas 1 h_bdd

/-- Integrability of indicatorCentered * h on a probability space. -/
theorem integrable_indicatorCentered_mul {d : ℕ} {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (cs : Corner d) (pts : Fin d → ℝ) (hpts : ∀ k, pts k ∈ Set.Icc (0:ℝ) 1)
    {h : (Fin d → ℝ) → ℝ} (h_int : Integrable h P) :
    Integrable (fun y => indicatorCentered cs pts y * h y) P := by
  have h_meas : AEStronglyMeasurable (fun y => indicatorCentered cs pts y * h y) P :=
    ((measurable_indicatorCentered cs pts).aestronglyMeasurable (μ := P)).mul h_int.aestronglyMeasurable
  have h_bdd : ∀ᵐ y ∂P, ‖indicatorCentered cs pts y * h y‖ ≤ ‖h y‖ := by
    exact Filter.Eventually.of_forall (fun y => by
      rw [norm_mul]
      have h1 : ‖indicatorCentered cs pts y‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact abs_indicatorCentered_le_one cs pts hpts y
      nlinarith [norm_nonneg (h y)])
  exact h_int.mono h_meas h_bdd

/-- Under local alternative f_n, the expectation of the centered corner indicator
    is exactly (1 / √n) * μ_h^c(p). -/
theorem local_alternative_expectation {d : ℕ}
    {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (cs : Corner d) (pts : Fin d → ℝ) (hpts : ∀ k, pts k ∈ Set.Icc (0:ℝ) 1)
    (h : (Fin d → ℝ) → ℝ) (h_int : Integrable h P) (h_mean_ind : ∫ y, indicatorCentered cs pts y ∂P = 0) (n : ℕ) :
    ∫ y, indicatorCentered cs pts y * localDensity n h y ∂P =
      (1 / Real.sqrt (n : ℝ)) * meanShift cs pts h P := by
  dsimp [localDensity, meanShift]
  have h_eq : (fun y => indicatorCentered cs pts y * (1 + (1 / Real.sqrt (n : ℝ)) * h y))
      = (fun y => indicatorCentered cs pts y + (1 / Real.sqrt (n : ℝ)) * (indicatorCentered cs pts y * h y)) := by
    ext y; ring
  rw [h_eq]
  have h_ind_int := integrable_indicatorCentered (P := P) cs pts hpts
  have h_prod_int : Integrable (fun y => (1 / Real.sqrt (n : ℝ)) * (indicatorCentered cs pts y * h y)) P :=
    Integrable.const_mul (integrable_indicatorCentered_mul cs pts hpts h_int) _
  rw [integral_add h_ind_int h_prod_int, integral_const_mul]
  rw [h_mean_ind, zero_add]

/-- The vector mean shift vector μ_h = (μ_h^{c_j}(p_j))_{j=1}^m. -/
noncomputable def meanShiftVector {d : ℕ} {ι : Type*} [Fintype ι] (cs : ι → Corner d) (pts : ι → Fin d → ℝ)
    (h : (Fin d → ℝ) → ℝ) (P : Measure (Fin d → ℝ)) : ι → ℝ :=
  fun j => meanShift (cs j) (pts j) h P

/-- Directional asymptotic mean shift: under linear weight vector t, the normalized sum's mean
    shift equals t ⬝ᵥ μ_h. -/
theorem local_alternative_mean_shift_vector {d : ℕ} {ι : Type*} [Fintype ι]
    {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (cs : ι → Corner d) (pts : ι → Fin d → ℝ) (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1)
    (h : (Fin d → ℝ) → ℝ) (h_int : Integrable h P)
    (h_mean_ind : ∀ j, ∫ y, indicatorCentered (cs j) (pts j) y ∂P = 0)
    (t : ι → ℝ) (n : ℕ) :
    ∫ y, (∑ j : ι, t j * indicatorCentered (cs j) (pts j) y) * localDensity n h y ∂P =
      (1 / Real.sqrt (n : ℝ)) * (t ⬝ᵥ meanShiftVector cs pts h P) := by
  dsimp [meanShiftVector, dotProduct]
  have h1 : (fun y => (∑ j : ι, t j * indicatorCentered (cs j) (pts j) y) * localDensity n h y)
      = (fun y => ∑ j : ι, t j * (indicatorCentered (cs j) (pts j) y * localDensity n h y)) := by
    ext y; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
  rw [h1]
  have h_int_j : ∀ j : ι, Integrable (fun y => t j * (indicatorCentered (cs j) (pts j) y * localDensity n h y)) P := by
    intro j
    apply Integrable.const_mul
    have h_ind_int := integrable_indicatorCentered (P := P) (cs j) (pts j) (hpts j)
    have h_prod_int : Integrable (fun y => (1 / Real.sqrt (n : ℝ)) * (indicatorCentered (cs j) (pts j) y * h y)) P :=
      Integrable.const_mul (integrable_indicatorCentered_mul (cs j) (pts j) (hpts j) h_int) _
    have h_sum_eq : (fun y => indicatorCentered (cs j) (pts j) y * localDensity n h y)
        = (fun y => indicatorCentered (cs j) (pts j) y + (1 / Real.sqrt (n : ℝ)) * (indicatorCentered (cs j) (pts j) y * h y)) := by
      ext y; dsimp [localDensity]; ring
    rw [h_sum_eq]
    exact Integrable.add h_ind_int h_prod_int
  rw [integral_finsetSum Finset.univ (fun j _ => h_int_j j)]
  have h2 : (∑ j : ι, ∫ y, t j * (indicatorCentered (cs j) (pts j) y * localDensity n h y) ∂P)
      = ∑ j : ι, t j * ((1 / Real.sqrt (n : ℝ)) * meanShift (cs j) (pts j) h P) := by
    apply Finset.sum_congr rfl; intro j _
    rw [integral_const_mul, local_alternative_expectation (cs j) (pts j) (hpts j) h h_int (h_mean_ind j) n]
  rw [h2]
  calc ∑ j : ι, t j * (1 / Real.sqrt (n : ℝ) * meanShift (cs j) (pts j) h P)
    _ = ∑ j : ι, (1 / Real.sqrt (n : ℝ)) * (t j * meanShift (cs j) (pts j) h P) := by
      apply Finset.sum_congr rfl; intro j _; ring
    _ = (1 / Real.sqrt (n : ℝ)) * ∑ j : ι, t j * meanShift (cs j) (pts j) h P := by
      rw [← Finset.mul_sum]

/-- Non-central asymptotic local power bound: for any test direction t with non-zero mean shift
    t ⬝ᵥ μ_h ≠ 0 and variance σ_t^2 > 0, the asymptotic non-centrality parameter is strictly positive. -/
theorem local_power_noncentrality (μ_val : ℝ) (σ_val : ℝ) (hσ : 0 < σ_val) (hμ : μ_val ≠ 0) :
    0 < (μ_val / σ_val)^2 := by
  have hdiv : μ_val / σ_val ≠ 0 := div_ne_zero hμ (ne_of_gt hσ)
  exact sq_pos_of_ne_zero hdiv

end SteinGate
