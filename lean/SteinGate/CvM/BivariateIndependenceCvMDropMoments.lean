/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMTier2

/-! # Bivariate Independence CvM — Pair Cross-Moments & Leave-One-Out EDF Transfers

Paper 12 Tier 2 foundations under the product null measure `cvmSampleMeasure 2 n`:

- Pairwise cross-moment factorizations (`p12_pair_cross_XY`, `p12_pair_cross_XX`,
  `p12_pair_cross_YY`, `p12_pair_cross_JJ`) via coordinate independence (`iIndepFun_pi`).
- Exact null product expectation `E[F̂_n(x) Ĝ_n(y)] = x y` (`integral_margEdfX_mul_margEdfY`)
  and exact null centering of the empirical discrepancy `E[D_n(x, y)] = 0`
  (`integral_p12EmpDisc_eq_zero`), plus the leave-one-out version `integral_p12EmpDisc_drop_eq_zero`.
- Leave-one-out EDF variance transfers (`integral_jointEdf_drop_sub_sq`,
  `integral_margEdfX_drop_sub_sq`, `integral_margEdfY_drop_sub_sq`) via `p12_integral_drop`.
- Second-moment `O(n⁻²)` bounds for the single-coordinate update `p12Delta`
  (`p12_delta_one_sq_integral_le`) and the leave-one-out discrepancy increment
  (`p12EmpDisc_sub_drop_sq_integral_le`).

Roadmap:
- ✔ `p12_eval_integral`, `p12_pair_integral_eq`: general coordinate/pair integral identities.
- ✔ `p12_pair_cross_XY`, `p12_pair_cross_XX`, `p12_pair_cross_YY`, `p12_pair_cross_JJ`.
- ✔ `integral_jointEdf`, `integral_margEdfX_mul_margEdfY`, `integral_p12EmpDisc_eq_zero`.
- ✔ `integral_p12EmpDisc_drop_eq_zero`, leave-one-out EDF variance transfers.
- ✔ `p12_delta_one_sq_integral_le`, `p12EmpDisc_sub_drop_sq_integral_le`.
-/

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section Measurability

lemma measurable_p12_indX (x : ℝ) :
    Measurable (fun a : Fin 2 → ℝ => (if a 0 ≤ x then (1 : ℝ) else 0)) :=
  p12_az_meas x

lemma measurable_p12_indY (y : ℝ) :
    Measurable (fun a : Fin 2 → ℝ => (if a 1 ≤ y then (1 : ℝ) else 0)) :=
  p12_bz_meas y

lemma measurable_p12EmpDisc_fixed {n : ℕ} (x y : ℝ) :
    Measurable (fun ω : Fin n → Fin 2 → ℝ => p12EmpDisc n ω x y) := by
  unfold p12EmpDisc
  exact (measurable_jointEdf_fixed x y).sub
    ((measurable_margEdfX_fixed x).mul (measurable_margEdfY_fixed y))

end Measurability

section PairMoments

/-- Marginal coordinate expectation on `cvmSampleMeasure 2 n`. -/
theorem p12_eval_integral {n : ℕ} (i : Fin n) {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω : Fin n → Fin 2 → ℝ, f (ω i) ∂(cvmSampleMeasure 2 n) = ∫ a, f a ∂(cvmP 2) := by
  have hmap : Measure.map (fun ω : Fin n → Fin 2 → ℝ => ω i) (cvmSampleMeasure 2 n) = cvmP 2 :=
    (measurePreserving_eval (μ := fun _ : Fin n => (cvmP 2 : Measure (Fin 2 → ℝ))) i).map_eq
  have hi := MeasureTheory.integral_map_of_stronglyMeasurable
    (φ := fun ω : Fin n → Fin 2 → ℝ => ω i) (μ := cvmSampleMeasure 2 n)
    (measurable_pi_apply i) hf.stronglyMeasurable
  simpa [hmap] using hi.symm

/-- Distinct-coordinate pair expectation factorization under `cvmSampleMeasure 2 n`. -/
theorem p12_pair_integral_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {f g : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫ ω : Fin n → Fin 2 → ℝ, f (ω i) * g (ω j) ∂(cvmSampleMeasure 2 n)
      = (∫ a, f a ∂(cvmP 2)) * (∫ a, g a ∂(cvmP 2)) := by
  have hind : iIndepFun (fun k (ω : Fin n → Fin 2 → ℝ) => ω k) (cvmSampleMeasure 2 n) :=
    iIndepFun_pi (μ := fun _ : Fin n => (cvmP 2 : Measure (Fin 2 → ℝ))) (fun _ => aemeasurable_id)
  have hind_fg : IndepFun (fun ω : Fin n → Fin 2 → ℝ => f (ω i))
      (fun ω : Fin n → Fin 2 → ℝ => g (ω j)) (cvmSampleMeasure 2 n) :=
    (hind.indepFun hij).comp hf hg
  have hmul := hind_fg.integral_mul_eq_mul_integral
    (hf.comp (measurable_pi_apply i)).aestronglyMeasurable
    (hg.comp (measurable_pi_apply j)).aestronglyMeasurable
  change ∫ ω, f (ω i) * g (ω j) ∂(cvmSampleMeasure 2 n)
    = (∫ ω, f (ω i) ∂(cvmSampleMeasure 2 n)) * (∫ ω, g (ω j) ∂(cvmSampleMeasure 2 n)) at hmul
  rw [hmul, p12_eval_integral i hf, p12_eval_integral j hg]

/-- Cross-moment of distinct `X` and `Y` threshold indicators. -/
theorem p12_pair_cross_XY {n : ℕ} {i j : Fin n} (hij : i ≠ j) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω j 1 ≤ y then (1 : ℝ) else 0)
      ∂(cvmSampleMeasure 2 n) = x * y := by
  rw [p12_pair_integral_eq hij (measurable_p12_indX x) (measurable_p12_indY y),
    integral_p12X hx, integral_p12Y hy]

/-- Cross-moment of distinct `X` threshold indicators. -/
theorem p12_pair_cross_XX {n : ℕ} {i j : Fin n} (hij : i ≠ j) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (if ω i 0 ≤ x₁ then (1 : ℝ) else 0) * (if ω j 0 ≤ x₂ then (1 : ℝ) else 0)
      ∂(cvmSampleMeasure 2 n) = x₁ * x₂ := by
  rw [p12_pair_integral_eq hij (measurable_p12_indX x₁) (measurable_p12_indX x₂),
    integral_p12X hx₁, integral_p12X hx₂]

/-- Cross-moment of distinct `Y` threshold indicators. -/
theorem p12_pair_cross_YY {n : ℕ} {i j : Fin n} (hij : i ≠ j) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (if ω i 1 ≤ y₁ then (1 : ℝ) else 0) * (if ω j 1 ≤ y₂ then (1 : ℝ) else 0)
      ∂(cvmSampleMeasure 2 n) = y₁ * y₂ := by
  rw [p12_pair_integral_eq hij (measurable_p12_indY y₁) (measurable_p12_indY y₂),
    integral_p12Y hy₁, integral_p12Y hy₂]

/-- Cross-moment of distinct joint quadrant indicators `p12J`. -/
theorem p12_pair_cross_JJ {n : ℕ} {i j : Fin n} (hij : i ≠ j) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ, p12J x₁ y₁ (ω i) * p12J x₂ y₂ (ω j) ∂(cvmSampleMeasure 2 n)
      = (x₁ * y₁) * (x₂ * y₂) := by
  rw [p12_pair_integral_eq hij (p12J_meas x₁ y₁) (p12J_meas x₂ y₂),
    integral_p12J hx₁ hy₁, integral_p12J hx₂ hy₂]

end PairMoments

section NullExpectations

private lemma integrable_ind_prod {n : ℕ} (i j : Fin n) (x y : ℝ) :
    Integrable (fun ω : Fin n → Fin 2 → ℝ =>
        (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω j 1 ≤ y then (1 : ℝ) else 0))
      (cvmSampleMeasure 2 n) := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ (fun ω => ?_))
  · exact ((measurable_p12_indX x |>.comp (measurable_pi_apply i)).mul
      (measurable_p12_indY y |>.comp (measurable_pi_apply j))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 : |if ω i 0 ≤ x then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |if ω j 1 ≤ y then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    simpa only [one_mul] using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one

private lemma integrable_jointEdf_fixed {n : ℕ} (x y : ℝ) :
    Integrable (fun ω : Fin n → Fin 2 → ℝ =>
      jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω)
      (cvmSampleMeasure 2 n) := by
  refine Integrable.of_bound (measurable_jointEdf_fixed x y).aestronglyMeasurable 1
    (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_eq_abs]
  unfold jointEdf
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [abs_mul, abs_inv, Nat.abs_cast]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    calc (n : ℝ)⁻¹ * |∑ i : Fin n,
          (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            |(if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) (by positivity)
          split_ifs <;> norm_num
      _ = 1 := by simp [hn]

private lemma integrable_margEdfX_mul_margEdfY {n : ℕ} (x y : ℝ) :
    Integrable (fun ω : Fin n → Fin 2 → ℝ =>
        margEdfX (fun i _ => ω i 0) Finset.univ x ω
          * margEdfY (fun i _ => ω i 1) Finset.univ y ω)
      (cvmSampleMeasure 2 n) := by
  refine Integrable.of_bound
    ((measurable_margEdfX_fixed x).mul (measurable_margEdfY_fixed y)).aestronglyMeasurable
    1 (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have hx := margEdfX_mem_Icc ω x
  have hy := margEdfY_mem_Icc ω y
  rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]
  simpa only [one_mul] using mul_le_mul hx.2 hy.2 hy.1 zero_le_one

/-- Exact expectation of `jointEdf` at `(x, y)` under the null sample measure. -/
theorem integral_jointEdf {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω
      ∂(cvmSampleMeasure 2 n) = x * y := by
  unfold jointEdf
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => integrable_ind_prod i i x y)]
  have hterm : ∀ i : Fin n,
      (∫ ω : Fin n → Fin 2 → ℝ,
          (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0)
        ∂(cvmSampleMeasure 2 n)) = x * y := by
    intro i
    change ∫ ω : Fin n → Fin 2 → ℝ, p12J x y (ω i) ∂(cvmSampleMeasure 2 n) = x * y
    rw [p12_eval_integral i (p12J_meas x y), integral_p12J hx hy]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Exact expectation `E[F̂_n(x) Ĝ_n(y)] = x * y` under the null sample measure, combining
diagonal (`p12J`) and off-diagonal (`p12_pair_cross_XY`) terms. -/
theorem integral_margEdfX_mul_margEdfY {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        margEdfX (fun i _ => ω i 0) Finset.univ x ω
          * margEdfY (fun i _ => ω i 1) Finset.univ y ω
      ∂(cvmSampleMeasure 2 n) = x * y := by
  have hexp : (fun ω : Fin n → Fin 2 → ℝ =>
        margEdfX (fun i _ => ω i 0) Finset.univ x ω
          * margEdfY (fun i _ => ω i 1) Finset.univ y ω)
      = fun ω => ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ∑ i : Fin n, ∑ j : Fin n,
          (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω j 1 ≤ y then (1 : ℝ) else 0) := by
    ext ω
    unfold margEdfX margEdfY
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  rw [hexp, integral_const_mul, integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => integrable_ind_prod i j x y))]
  have hinner : ∀ i : Fin n,
      (∫ ω : Fin n → Fin 2 → ℝ, ∑ j : Fin n,
          (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω j 1 ≤ y then (1 : ℝ) else 0)
        ∂(cvmSampleMeasure 2 n)) = (n : ℝ) * (x * y) := by
    intro i
    rw [integral_finsetSum Finset.univ (fun j _ => integrable_ind_prod i j x y)]
    have hcell : ∀ j : Fin n,
        (∫ ω : Fin n → Fin 2 → ℝ,
            (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω j 1 ≤ y then (1 : ℝ) else 0)
          ∂(cvmSampleMeasure 2 n)) = x * y := by
      intro j
      by_cases hij : i = j
      · subst hij
        change ∫ ω : Fin n → Fin 2 → ℝ, p12J x y (ω i) ∂(cvmSampleMeasure 2 n) = x * y
        rw [p12_eval_integral i (p12J_meas x y), integral_p12J hx hy]
      · exact p12_pair_cross_XY hij hx hy
    simp_rw [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- The empirical discrepancy `D_n(x, y) = Ĥ_n(x, y) - F̂_n(x) Ĝ_n(y)` is exact-mean zero
for every `n ≥ 1` and `(x, y) ∈ [0, 1]²`. -/
theorem integral_p12EmpDisc_eq_zero {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ, p12EmpDisc n ω x y ∂(cvmSampleMeasure 2 n) = 0 := by
  unfold p12EmpDisc
  rw [integral_sub (integrable_jointEdf_fixed x y) (integrable_margEdfX_mul_margEdfY x y),
    integral_jointEdf hn hx hy, integral_margEdfX_mul_margEdfY hn hx hy, sub_self]

end NullExpectations

section LeaveOneOutTransfers

private theorem p12_drop_integral_transfer {n : ℕ} (hn : 1 ≤ n) (m : Fin n)
    {f : (Fin (n - 1) → Fin 2 → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω : Fin n → Fin 2 → ℝ, f (fun i => ω (p12Drop n m i)) ∂(cvmSampleMeasure 2 n)
      = ∫ η : Fin (n - 1) → Fin 2 → ℝ, f η ∂(cvmSampleMeasure 2 (n - 1)) := by
  have hmap := p12_integral_drop n hn m
  have hmeas : Measurable (fun ω : Fin n → Fin 2 → ℝ => fun i : Fin (n - 1) => ω (p12Drop n m i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply _)
  have hi := MeasureTheory.integral_map_of_stronglyMeasurable hmeas hf.stronglyMeasurable
    (μ := cvmSampleMeasure 2 n)
  simpa [hmap] using hi.symm

/-- Exact mean-zero property for the leave-one-out empirical discrepancy `D_{n-1}(ω^{(-m)}, x, y)`. -/
theorem integral_p12EmpDisc_drop_eq_zero {n : ℕ} (hn : 2 ≤ n) (m : Fin n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        p12EmpDisc (n - 1) (fun i => ω (p12Drop n m i)) x y
      ∂(cvmSampleMeasure 2 n) = 0 := by
  rw [p12_drop_integral_transfer (by omega) m (measurable_p12EmpDisc_fixed x y)]
  exact integral_p12EmpDisc_eq_zero (by omega) hx hy

/-- Leave-one-out variance transfer for the joint EDF. -/
theorem integral_jointEdf_drop_sub_sq {n : ℕ} (hn : 2 ≤ n) (m : Fin n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (jointEdf (fun i _ => ω (p12Drop n m i) 0) (fun i _ => ω (p12Drop n m i) 1)
            Finset.univ x y (fun i => ω (p12Drop n m i)) - x * y) ^ 2
      ∂(cvmSampleMeasure 2 n) = (x * y - (x * y) ^ 2) / ((n - 1 : ℕ) : ℝ) := by
  have hmeas : Measurable (fun η : Fin (n - 1) → Fin 2 → ℝ =>
      (jointEdf (fun i _ => η i 0) (fun i _ => η i 1) Finset.univ x y η - x * y) ^ 2) :=
    ((measurable_jointEdf_fixed x y).sub measurable_const).pow_const 2
  rw [p12_drop_integral_transfer (by omega) m hmeas]
  exact integral_jointEdf_sub_sq (by omega) hx hy

/-- Leave-one-out variance transfer for the `X`-marginal EDF. -/
theorem integral_margEdfX_drop_sub_sq {n : ℕ} (hn : 2 ≤ n) (m : Fin n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (margEdfX (fun i _ => ω (p12Drop n m i) 0)
            Finset.univ x (fun i => ω (p12Drop n m i)) - x) ^ 2
      ∂(cvmSampleMeasure 2 n) = (x - x ^ 2) / ((n - 1 : ℕ) : ℝ) := by
  have hmeas : Measurable (fun η : Fin (n - 1) → Fin 2 → ℝ =>
      (margEdfX (fun i _ => η i 0) Finset.univ x η - x) ^ 2) :=
    ((measurable_margEdfX_fixed x).sub measurable_const).pow_const 2
  rw [p12_drop_integral_transfer (by omega) m hmeas]
  exact integral_margEdfX_sub_sq (by omega) hx

/-- Leave-one-out variance transfer for the `Y`-marginal EDF. -/
theorem integral_margEdfY_drop_sub_sq {n : ℕ} (hn : 2 ≤ n) (m : Fin n) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (margEdfY (fun i _ => ω (p12Drop n m i) 1)
            Finset.univ y (fun i => ω (p12Drop n m i)) - y) ^ 2
      ∂(cvmSampleMeasure 2 n) = (y - y ^ 2) / ((n - 1 : ℕ) : ℝ) := by
  have hmeas : Measurable (fun η : Fin (n - 1) → Fin 2 → ℝ =>
      (margEdfY (fun i _ => η i 1) Finset.univ y η - y) ^ 2) :=
    ((measurable_margEdfY_fixed y).sub measurable_const).pow_const 2
  rw [p12_drop_integral_transfer (by omega) m hmeas]
  exact integral_margEdfY_sub_sq (by omega) hy

end LeaveOneOutTransfers

section DeltaSecondMoments

/-- Uniform `9 / n²` second-moment bound for the single-coordinate discrepancy increment
`p12Delta`. -/
theorem p12_delta_one_sq_integral_le {n : ℕ} (k : Fin n) (x y : ℝ) :
    ∫ ω : Fin n → Fin 2 → ℝ, ∫ z : Fin 2 → ℝ,
        (p12Delta n k ω z x y) ^ 2 ∂(cvmP 2) ∂(cvmSampleMeasure 2 n) ≤ 9 / (n : ℝ) ^ 2 := by
  have hc9 : (3 * (n : ℝ)⁻¹) ^ 2 = 9 / (n : ℝ) ^ 2 := by ring
  have hinner : ∀ ω : Fin n → Fin 2 → ℝ,
      ∫ z : Fin 2 → ℝ, (p12Delta n k ω z x y) ^ 2 ∂(cvmP 2) ≤ 9 / (n : ℝ) ^ 2 := by
    intro ω
    calc ∫ z : Fin 2 → ℝ, (p12Delta n k ω z x y) ^ 2 ∂(cvmP 2)
        ≤ ∫ _z : Fin 2 → ℝ, (9 / (n : ℝ) ^ 2) ∂(cvmP 2) := by
          refine integral_mono_of_nonneg (ae_of_all _ (fun z => sq_nonneg _))
            (integrable_const _) (ae_of_all _ (fun z => ?_))
          have hsq := p12_sq_le_sq_of_abs_le (by positivity) (abs_p12Delta_le k ω z x y)
          linarith [hc9]
      _ = 9 / (n : ℝ) ^ 2 := by simp
  calc ∫ ω : Fin n → Fin 2 → ℝ, ∫ z : Fin 2 → ℝ,
        (p12Delta n k ω z x y) ^ 2 ∂(cvmP 2) ∂(cvmSampleMeasure 2 n)
      ≤ ∫ _ω : Fin n → Fin 2 → ℝ, (9 / (n : ℝ) ^ 2) ∂(cvmSampleMeasure 2 n) :=
        integral_mono_of_nonneg (ae_of_all _ (fun ω => integral_nonneg (fun z => sq_nonneg _)))
          (integrable_const _) (ae_of_all _ hinner)
    _ = 9 / (n : ℝ) ^ 2 := by simp

/-- Uniform `9 / n²` second-moment bound for the leave-one-out discrepancy increment
`D_n(ω, x, y) - D_{n-1}(ω^{(-m)}, x, y)`. -/
theorem p12EmpDisc_sub_drop_sq_integral_le {n : ℕ} (hn : 1 ≤ n) (m : Fin n) (x y : ℝ) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (p12EmpDisc n ω x y - p12EmpDisc (n - 1) (fun i => ω (p12Drop n m i)) x y) ^ 2
      ∂(cvmSampleMeasure 2 n) ≤ 9 / (n : ℝ) ^ 2 := by
  have hc9 : (3 * (n : ℝ)⁻¹) ^ 2 = 9 / (n : ℝ) ^ 2 := by ring
  calc ∫ ω : Fin n → Fin 2 → ℝ,
        (p12EmpDisc n ω x y - p12EmpDisc (n - 1) (fun i => ω (p12Drop n m i)) x y) ^ 2
        ∂(cvmSampleMeasure 2 n)
      ≤ ∫ _ω : Fin n → Fin 2 → ℝ, (9 / (n : ℝ) ^ 2) ∂(cvmSampleMeasure 2 n) := by
        refine integral_mono_of_nonneg (ae_of_all _ (fun ω => sq_nonneg _))
          (integrable_const _) (ae_of_all _ (fun ω => ?_))
        have hsq := p12_sq_le_sq_of_abs_le (by positivity) (abs_p12EmpDisc_sub_drop_le hn m ω x y)
        linarith [hc9]
    _ = 9 / (n : ℝ) ^ 2 := by simp

end DeltaSecondMoments

end SteinGate
