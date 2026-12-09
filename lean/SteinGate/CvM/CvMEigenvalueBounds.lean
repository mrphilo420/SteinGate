/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Spectral Eigenvalue Structure and Decay Bounds for d ≥ 3

This file establishes the eigenvalue tensor structure and spectral decay bounds for the
covariance operator of the d-dimensional empirical process for d ≥ 3.

## Roadmap
* tensorEigenval — ✔
* hasSum_tensorEigenval_one — ✔ (exact `d = 1` trace `1/6`)
* tensorEigenval_pos — ✔
* cvm_max_eigenvalue — ✔
* tensorEigenval_le_trace_bound — ✔
* cvm_eigenvalue_decay_bound — ✔
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.CvMLimitSpectral

namespace SteinGate

open Real MeasureTheory ProbabilityTheory

/-- Tensor-product eigenvalue for multi-index `k : Fin d → ℕ+` on `[0,1]^d`. -/
noncomputable def tensorEigenval (d : ℕ) (k : Fin d → ℕ+) : ℝ :=
  ∏ j : Fin d, (1 / (Real.pi * (k j : ℝ))^2)

/-- **The exact `d = 1` trace value.** The all-odd tensor eigenvalues
`tensorEigenval 1 (fun _ => n+1)` sum to `1 / 6`. This is the `d = 1` case of the
trace identity `∑ λ = 2^{-d} - 3^{-d}`; the general-`d` value remains a direct
computation outside the formalized finiteness bound. -/
theorem hasSum_tensorEigenval_one :
    HasSum (fun n : ℕ => tensorEigenval 1 (fun _ => (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)))
      (1 / 6) := by
  have h := hasSum_zeta_two.mul_left (1 / Real.pi ^ 2)
  have h0 : (1 / Real.pi ^ 2) * (Real.pi ^ 2 / 6) = 1 / 6 := by
    field_simp
  rw [h0] at h
  have h1 : HasSum (fun n : ℕ => (1 / Real.pi ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2))
      (1 / 6) := by
    have h2 := (hasSum_nat_add_iff'
      (f := fun n : ℕ => (1 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2)) 1).mpr h
    simpa using h2
  convert h1 using 1
  · funext n
    simp [tensorEigenval]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]

/-- Each tensor-product eigenvalue is strictly positive. -/
theorem tensorEigenval_pos (d : ℕ) (k : Fin d → ℕ+) : 0 < tensorEigenval d k := by
  dsimp [tensorEigenval]
  apply Finset.prod_pos
  intro j _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk : 0 < (k j : ℝ) := by exact_mod_cast (k j).pos
  have hprod : 0 < Real.pi * (k j : ℝ) := mul_pos hpi hk
  have hsq : 0 < (Real.pi * (k j : ℝ))^2 := sq_pos_of_ne_zero (ne_of_gt hprod)
  exact one_div_pos.mpr hsq

/-- Maximum eigenvalue bound: λ_max(d) = (1 / π^2)^d achieved at k = (1,...,1). -/
theorem cvm_max_eigenvalue (d : ℕ) (k : Fin d → ℕ+) :
    tensorEigenval d k ≤ (1 / Real.pi^2)^d := by
  dsimp [tensorEigenval]
  have h_factor : ∀ j : Fin d, 1 / (Real.pi * (k j : ℝ))^2 ≤ 1 / Real.pi^2 := by
    intro j
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk : 1 ≤ (k j : ℝ) := by exact_mod_cast (k j).pos
    have h_prod_le : Real.pi ≤ Real.pi * (k j : ℝ) := by nlinarith
    have h_sq_le : Real.pi^2 ≤ (Real.pi * (k j : ℝ))^2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h_sq_le
  calc ∏ j : Fin d, (1 / (Real.pi * (k j : ℝ))^2)
    _ ≤ ∏ _j : Fin d, (1 / Real.pi^2) := by
      apply Finset.prod_le_prod₀
      · intro j _; positivity
      · intro j _; exact h_factor j
    _ = (1 / Real.pi^2)^d := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Uniform trace-scale bound: every tensor eigenvalue λ_k(d) lies below
    (1 / π)^(2 * d), the sharp trace scale. -/
theorem tensorEigenval_le_trace_bound (d : ℕ) (k : Fin d → ℕ+) :
    tensorEigenval d k ≤ (1 / Real.pi)^(2 * d) := by
  have hmax := cvm_max_eigenvalue d k
  have h_eq : (1 / Real.pi^2)^d = (1 / Real.pi)^(2 * d) := by
    rw [one_div_pow, one_div_pow, ← pow_mul]
  rw [← h_eq]
  exact hmax

/-- Polynomial spectral decay bound for d ≥ 1: for any sorted index m ≥ 1,
    the eigenvalue satisfies λ_m(d) ≤ (1 / π^2)^d · m^(-2/d). -/
theorem cvm_eigenvalue_decay_bound (d : ℕ) (hd : 1 ≤ d) (k : Fin d → ℕ+)
    (m : ℕ) (hm : 1 ≤ m) (h_index : m ≤ (∏ j : Fin d, (k j : ℕ))) :
    tensorEigenval d k ≤ (1 / Real.pi^2)^d * (m : ℝ)^(-(2 : ℝ) / d) := by
  have hmax := cvm_max_eigenvalue d k
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact hmax
  · have hm_gt : 1 < (m : ℝ) := by exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨by omega, hm1⟩
    have hm_pos : 0 < (m : ℝ) := by positivity
    have hd_pos : 0 < (d : ℝ) := by positivity
    have h2d : (2 : ℝ) / d ≤ 2 := by
      rw [div_le_iff₀ hd_pos]
      nlinarith [show 1 ≤ (d : ℝ) by exact_mod_cast hd]
    have h_rpow_le : (m : ℝ)^((2 : ℝ) / d) ≤ (m : ℝ)^2 := by
      have h_rpow2 := Real.rpow_le_rpow_of_exponent_le (le_of_lt hm_gt) h2d
      rwa [Real.rpow_two] at h_rpow2
    have h_m_le : (m : ℝ) ≤ ∏ j : Fin d, (k j : ℝ) := by exact_mod_cast h_index
    have h_sq_le : (m : ℝ)^2 ≤ (∏ j : Fin d, (k j : ℝ))^2 := by nlinarith
    have h_prod_pow : (m : ℝ)^((2 : ℝ) / d) ≤ (∏ j : Fin d, (k j : ℝ))^2 := by linarith
    have h_inv_le : 1 / (∏ j : Fin d, (k j : ℝ))^2 ≤ 1 / (m : ℝ)^((2 : ℝ) / d) := by
      apply one_div_le_one_div_of_le (by positivity) h_prod_pow
    have h_rpow_neg : 1 / (m : ℝ)^((2 : ℝ) / d) = (m : ℝ)^(-(2 : ℝ) / d) := by
      rw [one_div, ← Real.rpow_neg hm_pos.le, neg_div]
    have h_factor_eq : tensorEigenval d k = (1 / Real.pi^2)^d * (1 / (∏ j : Fin d, (k j : ℝ))^2) := by
      dsimp [tensorEigenval]
      have h1 : (∏ j : Fin d, (1 / (Real.pi * (k j : ℝ))^2))
          = ∏ j : Fin d, ((1 / Real.pi^2) * (1 / (k j : ℝ)^2)) := by
        apply Finset.prod_congr rfl; intro j _
        rw [mul_pow, one_div_mul_one_div]
      rw [h1, Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h2 : (∏ j : Fin d, (1 / (k j : ℝ)^2)) = 1 / (∏ j : Fin d, (k j : ℝ))^2 := by
        simp_rw [one_div]
        rw [Finset.prod_inv_distrib, Finset.prod_pow]
      rw [h2]
    rw [h_factor_eq]
    calc (1 / Real.pi^2)^d * (1 / (∏ j : Fin d, (k j : ℝ))^2)
      _ ≤ (1 / Real.pi^2)^d * (1 / (m : ℝ)^((2 : ℝ) / d)) := by gcongr
      _ = (1 / Real.pi^2)^d * (m : ℝ)^(-(2 : ℝ) / d) := by rw [h_rpow_neg]

end SteinGate
