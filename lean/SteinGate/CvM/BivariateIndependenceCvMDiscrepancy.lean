/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12 discrepancy: the raw CvM process and the exact Hoeffding linearization

**Plan-id:** paper 12 (`preprints/12_bivariate_independence_cvm`), "P12 asymptotic null law",
population-functional slice, algebraic core.

## What this closes

- `cvmRawProcess_quadrant_eq` — the raw CvM process at `(x,y)` is
  `√n (jointEdf − x·y)`.
- `jointEdf_one_eq_margEdfX/Y`, `cvmRawProcess_quadrant_one_eq/eq'` — the `(x,1)` and `(1,y)`
  components are the marginal empirical processes.
- `p12_discrepancy_linearization` — the exact identity
  `√n D_n(x,y) = Λ(F)(x,y) − n^{-1/2} F(x,1)F(1,y)`.
- `p12_discrepancy_sq_decomposition` — the squared three-term decomposition used by the
  population `bkrStat` limit.

## What remains

The population functional `∫ Λ² dν`, its CMT/quadrature assembly, the Gaussian `L²`-norm law,
and the Tier-2 empirical-vs-population equivalence for the literal `bkrStat`.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMTransport
import SteinGate.CvM.BivariateIndependenceCvM

namespace SteinGate
open MeasureTheory ProbabilityTheory

/-- The raw CvM process at a quadrant index is `√n` times the empirical joint-EDF discrepancy
from the product CDF. -/
theorem cvmRawProcess_quadrant_eq {n : ℕ} (x y : Set.Icc (0 : ℝ) 1)
    (ω : Fin n → Fin 2 → ℝ) :
    cvmRawProcess n (quadrantIndex x y) ω
      = Real.sqrt n *
          (jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ (x : ℝ) (y : ℝ) ω
            - (x : ℝ) * (y : ℝ)) := by
  unfold cvmRawProcess jointEdf
  rw [Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ i, (cvmInd (quadrantIndex x y) (ω i)
        - cornerCdf (quadrantIndex x y).1 (quadrantIndex x y).pt))
      = (∑ i, (if (ω i) 0 ≤ (x : ℝ) then (1 : ℝ) else 0)
          * (if (ω i) 1 ≤ (y : ℝ) then (1 : ℝ) else 0))
        - (n : ℝ) * ((x : ℝ) * (y : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, cornerCdf_quadrantIndex]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [cvmInd_quadrantIndex]
    unfold jointIndicator
    by_cases h1 : (ω i) 0 ≤ (x : ℝ) <;> by_cases h2 : (ω i) 1 ≤ (y : ℝ) <;>
      simp [h1, h2]
  rw [hsum]
  by_cases hn : n = 0
  · subst hn
    simp [cvmRawProcess]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := hnpos.ne'
    have hr : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hnpos
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hnpos.le
    rw [Real.sqrt_inv]
    field_simp [hn', hr]
    ring_nf
    have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := by rw [pow_two, hsq]
    rw [hsq2]
    ring

end SteinGate

namespace SteinGate

/-- At threshold `(x,1)`, the joint EDF is the `X`-marginal EDF. -/
theorem jointEdf_one_eq_margEdfX {n : ℕ} (x : ℝ) (ω : Fin n → Fin 2 → ℝ)
    (hω : ∀ i, (ω i) 1 ≤ 1) :
    jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x 1 ω
      = margEdfX (fun i _ => ω i 0) Finset.univ x ω := by
  unfold jointEdf margEdfX
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : (if (ω i) 1 ≤ (1 : ℝ) then (1 : ℝ) else 0) = 1 := by
    rw [if_pos (hω i)]
  rw [h, mul_one]

/-- At threshold `(1,y)`, the joint EDF is the `Y`-marginal EDF. -/
theorem jointEdf_one_eq_margEdfY {n : ℕ} (y : ℝ) (ω : Fin n → Fin 2 → ℝ)
    (hω : ∀ i, (ω i) 0 ≤ 1) :
    jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ 1 y ω
      = margEdfY (fun i _ => ω i 1) Finset.univ y ω := by
  unfold jointEdf margEdfY
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : (if (ω i) 0 ≤ (1 : ℝ) then (1 : ℝ) else 0) = 1 := by
    rw [if_pos (hω i)]
  rw [h, one_mul]

end SteinGate

namespace SteinGate

/-- The raw process at `(x,1)` is the `X`-marginal empirical process. -/
theorem cvmRawProcess_quadrant_one_eq {n : ℕ} (x : Set.Icc (0 : ℝ) 1)
    (ω : Fin n → Fin 2 → ℝ) (hω : ∀ i, (ω i) 1 ≤ 1) :
    cvmRawProcess n (quadrantIndex x ⟨1, by norm_num⟩) ω
      = Real.sqrt n *
          (margEdfX (fun i _ => ω i 0) Finset.univ (x : ℝ) ω - (x : ℝ)) := by
  rw [cvmRawProcess_quadrant_eq]
  rw [jointEdf_one_eq_margEdfX (x : ℝ) ω hω]
  norm_num

/-- The raw process at `(1,y)` is the `Y`-marginal empirical process. -/
theorem cvmRawProcess_quadrant_one_eq' {n : ℕ} (y : Set.Icc (0 : ℝ) 1)
    (ω : Fin n → Fin 2 → ℝ) (hω : ∀ i, (ω i) 0 ≤ 1) :
    cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ y) ω
      = Real.sqrt n *
          (margEdfY (fun i _ => ω i 1) Finset.univ (y : ℝ) ω - (y : ℝ)) := by
  rw [cvmRawProcess_quadrant_eq]
  rw [jointEdf_one_eq_margEdfY (y : ℝ) ω hω]
  norm_num

end SteinGate

namespace SteinGate

/-- **The exact Hoeffding linearization of the P12 discrepancy.** -/
theorem p12_discrepancy_linearization {n : ℕ} (x y : Set.Icc (0 : ℝ) 1)
    (ω : Fin n → Fin 2 → ℝ)
    (hω0 : ∀ i, (ω i) 0 ≤ 1) (hω1 : ∀ i, (ω i) 1 ≤ 1) :
    Real.sqrt n *
        (jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ (x : ℝ) (y : ℝ) ω
          - margEdfX (fun i _ => ω i 0) Finset.univ (x : ℝ) ω
            * margEdfY (fun i _ => ω i 1) Finset.univ (y : ℝ) ω)
      = (cvmRawProcess n (quadrantIndex x y) ω
          - (y : ℝ) * cvmRawProcess n (quadrantIndex x ⟨1, by norm_num⟩) ω
          - (x : ℝ) * cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ y) ω)
        - (1 / Real.sqrt n)
            * (cvmRawProcess n (quadrantIndex x ⟨1, by norm_num⟩) ω)
            * (cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ y) ω) := by
  rw [cvmRawProcess_quadrant_eq, cvmRawProcess_quadrant_one_eq x ω hω1,
    cvmRawProcess_quadrant_one_eq' y ω hω0]
  by_cases hn : n = 0
  · subst hn
    simp [cvmRawProcess]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hr : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hnpos
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hnpos.le
    field_simp [hr]
    ring_nf

end SteinGate

namespace SteinGate

/-- **The squared decomposition.** Squaring the exact linearization gives the three-term
identity behind the population `bkrStat` limit. -/
theorem p12_discrepancy_sq_decomposition {n : ℕ} (x y : Set.Icc (0 : ℝ) 1)
    (ω : Fin n → Fin 2 → ℝ)
    (hω0 : ∀ i, (ω i) 0 ≤ 1) (hω1 : ∀ i, (ω i) 1 ≤ 1) :
    (n : ℝ) *
        (jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ (x : ℝ) (y : ℝ) ω
          - margEdfX (fun i _ => ω i 0) Finset.univ (x : ℝ) ω
            * margEdfY (fun i _ => ω i 1) Finset.univ (y : ℝ) ω) ^ 2
      = (cvmRawProcess n (quadrantIndex x y) ω
          - (y : ℝ) * cvmRawProcess n (quadrantIndex x ⟨1, by norm_num⟩) ω
          - (x : ℝ) * cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ y) ω) ^ 2
        - (2 / Real.sqrt n)
            * (cvmRawProcess n (quadrantIndex x y) ω
              - (y : ℝ) * cvmRawProcess n (quadrantIndex x ⟨1, by norm_num⟩) ω
              - (x : ℝ) * cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ y) ω)
            * (cvmRawProcess n (quadrantIndex x ⟨1, by norm_num⟩) ω)
            * (cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ y) ω)
        + (1 / n)
            * (cvmRawProcess n (quadrantIndex x ⟨1, by norm_num⟩) ω) ^ 2
            * (cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ y) ω) ^ 2 := by
  set D : ℝ := jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ (x : ℝ) (y : ℝ) ω
      - margEdfX (fun i _ => ω i 0) Finset.univ (x : ℝ) ω
        * margEdfY (fun i _ => ω i 1) Finset.univ (y : ℝ) ω
  set L : ℝ := cvmRawProcess n (quadrantIndex x y) ω
      - (y : ℝ) * cvmRawProcess n (quadrantIndex x ⟨1, by norm_num⟩) ω
      - (x : ℝ) * cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ y) ω
  set F1 : ℝ := cvmRawProcess n (quadrantIndex x ⟨1, by norm_num⟩) ω
  set F2 : ℝ := cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ y) ω
  have hD : Real.sqrt (n : ℝ) * D = L - (1 / Real.sqrt (n : ℝ)) * F1 * F2 := by
    simpa [D, L, F1, F2] using p12_discrepancy_linearization x y ω hω0 hω1
  by_cases hn : n = 0
  · subst hn
    simp [D, L, F1, F2, cvmRawProcess]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hr : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hnpos
    have hn' : (n : ℝ) ≠ 0 := hnpos.ne'
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
    calc (n : ℝ) * D ^ 2 = (Real.sqrt (n : ℝ) * D) ^ 2 := by
          rw [mul_pow, hsq]
      _ = (L - (1 / Real.sqrt (n : ℝ)) * F1 * F2) ^ 2 := by rw [hD]
      _ = L ^ 2 - (2 / Real.sqrt (n : ℝ)) * L * F1 * F2
            + (1 / (n : ℝ)) * F1 ^ 2 * F2 ^ 2 := by
          field_simp [hr, hn']
          ring_nf
          rw [hsq]
          ring

end SteinGate