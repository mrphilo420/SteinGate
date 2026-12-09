/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-P11-M2: Multivariate Empirical Process Joint CLT under α-Mixing

This module establishes the joint asymptotic normality of the multivariate empirical
process under α-mixing.

## Roadmap
* longRunCovMatrix_psd — ✔
* cvmMixingJointCLT — ✔
-/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMMixingLongRunCovariance
import SteinGate.CvM.GeneralDCvMMixingEmbedding
import SteinGate.CvM.GeneralDCvMMixingEmbeddingVector
import SteinGate.CvM.CvMMixingVarianceLimit
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.Mixing
import SteinGate.Lattice.CramerWold

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology SteinGate Matrix

/-- Long-run covariance matrix for index set ι. -/
noncomputable def longRunCovMatrix {ι : Type*} [Fintype ι] (γ : ι → ι → ℤ → ℝ) : Matrix ι ι ℝ :=
  fun j l => ∑' r : ℤ, γ j l r

/-- The long-run covariance matrix is positive semidefinite. -/
theorem longRunCovMatrix_psd
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    (cs : ι → Corner d) (pts : ι → Fin d → ℝ) (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1)
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (_hmix : ∀ i j : ℕ, i ≠ j →
        @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
          ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    (γ : ι → ι → ℤ → ℝ)
    (_h_stat : ∀ (j l : ι) (i k : ℕ),
        (∫ ω, indicatorCentered (cs j) (pts j) (Y i ω)
               * indicatorCentered (cs l) (pts l) (Y k ω) ∂P)
        - (∫ ω, indicatorCentered (cs j) (pts j) (Y i ω) ∂P)
          * (∫ ω, indicatorCentered (cs l) (pts l) (Y k ω) ∂P)
        = γ j l ((k:ℤ) - (i:ℤ)))
    (h_summable_jl : ∀ j l : ι, Summable (fun r : ℤ => |γ j l r|))
    (h_herm : (longRunCovMatrix γ).IsHermitian) :
    (longRunCovMatrix γ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun x => ?_⟩
  -- Define the variance sequence for linear combination
  let Z := fun (i : ℕ) (ω : Ω) => ∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω)
  -- The lag-r covariance of Z is γ_x r := ∑ j, ∑ l, x j * x l * γ j l r
  let γ_x := fun (r : ℤ) => ∑ j : ι, ∑ l : ι, x j * x l * γ j l r
  have h_stat_Z : ∀ i k : ℕ,
      (∫ ω, Z i ω * Z k ω ∂P) - (∫ ω, Z i ω ∂P) * (∫ ω, Z k ω ∂P) = γ_x ((k:ℤ) - (i:ℤ)) := by
    intro i k
    dsimp [Z, γ_x]
    have hZ_i : ∀ j, Integrable (fun ω => x j * indicatorCentered (cs j) (pts j) (Y i ω)) P := by
      intro j
      apply Integrable.const_mul
      exact integrable_of_bounded _
        (((measurable_indicatorCentered (cs j) (pts j)).comp (hYm i)).aestronglyMeasurable) 1
        (fun ω => abs_indicatorCentered_le_one (cs j) (pts j) (hpts j) (Y i ω))
    have hZ_k : ∀ j, Integrable (fun ω => x j * indicatorCentered (cs j) (pts j) (Y k ω)) P := by
      intro j
      apply Integrable.const_mul
      exact integrable_of_bounded _
        (((measurable_indicatorCentered (cs j) (pts j)).comp (hYm k)).aestronglyMeasurable) 1
        (fun ω => abs_indicatorCentered_le_one (cs j) (pts j) (hpts j) (Y k ω))
    have hZ_ik : ∀ j l, Integrable (fun ω => (x j * indicatorCentered (cs j) (pts j) (Y i ω))
        * (x l * indicatorCentered (cs l) (pts l) (Y k ω))) P := by
      intro j l
      have h_bdd : ∀ ω, |(x j * indicatorCentered (cs j) (pts j) (Y i ω))
          * (x l * indicatorCentered (cs l) (pts l) (Y k ω))| ≤ |x j| * |x l| := by
        intro ω
        have h1 : |indicatorCentered (cs j) (pts j) (Y i ω)| ≤ 1 :=
          abs_indicatorCentered_le_one (cs j) (pts j) (hpts j) (Y i ω)
        have h2 : |indicatorCentered (cs l) (pts l) (Y k ω)| ≤ 1 :=
          abs_indicatorCentered_le_one (cs l) (pts l) (hpts l) (Y k ω)
        calc |(x j * indicatorCentered (cs j) (pts j) (Y i ω)) * (x l * indicatorCentered (cs l) (pts l) (Y k ω))|
          _ = |x j| * |x l| * (|indicatorCentered (cs j) (pts j) (Y i ω)| * |indicatorCentered (cs l) (pts l) (Y k ω)|) := by
            simp only [abs_mul]; ring
          _ ≤ |x j| * |x l| * (1 * 1) := by
            gcongr
          _ = |x j| * |x l| := by ring
      apply integrable_of_bounded _ _ (|x j| * |x l|) h_bdd
      apply AEStronglyMeasurable.mul
      · exact (((measurable_indicatorCentered (cs j) (pts j)).comp (hYm i)).const_mul (x j)).aestronglyMeasurable
      · exact (((measurable_indicatorCentered (cs l) (pts l)).comp (hYm k)).const_mul (x l)).aestronglyMeasurable
    have h_cov_sum : (∫ ω, (∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω))
        * (∑ l : ι, x l * indicatorCentered (cs l) (pts l) (Y k ω)) ∂P)
        - (∫ ω, ∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω) ∂P)
          * (∫ ω, ∑ l : ι, x l * indicatorCentered (cs l) (pts l) (Y k ω) ∂P)
        = ∑ j : ι, ∑ l : ι, ((∫ ω, (x j * indicatorCentered (cs j) (pts j) (Y i ω))
            * (x l * indicatorCentered (cs l) (pts l) (Y k ω)) ∂P) -
          (∫ ω, x j * indicatorCentered (cs j) (pts j) (Y i ω) ∂P) * (∫ ω, x l * indicatorCentered (cs l) (pts l) (Y k ω) ∂P)) := by
      have h1 : (∫ ω, (∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω)) * (∑ l : ι, x l * indicatorCentered (cs l) (pts l) (Y k ω)) ∂P)
          = ∑ j : ι, ∑ l : ι, ∫ ω, (x j * indicatorCentered (cs j) (pts j) (Y i ω)) * (x l * indicatorCentered (cs l) (pts l) (Y k ω)) ∂P := by
        have h_prod : (fun ω => (∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω)) * (∑ l : ι, x l * indicatorCentered (cs l) (pts l) (Y k ω)))
            = (fun ω => ∑ j : ι, ∑ l : ι, (x j * indicatorCentered (cs j) (pts j) (Y i ω)) * (x l * indicatorCentered (cs l) (pts l) (Y k ω))) := by
          funext ω; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
        rw [h_prod, integral_finsetSum Finset.univ (fun j _ => integrable_finsetSum Finset.univ (fun l _ => hZ_ik j l))]
        apply Finset.sum_congr rfl; intro j _
        rw [integral_finsetSum Finset.univ (fun l _ => hZ_ik j l)]
      have h2 : (∫ ω, ∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω) ∂P) * (∫ ω, ∑ l : ι, x l * indicatorCentered (cs l) (pts l) (Y k ω) ∂P)
          = ∑ j : ι, ∑ l : ι, (∫ ω, x j * indicatorCentered (cs j) (pts j) (Y i ω) ∂P) * (∫ ω, x l * indicatorCentered (cs l) (pts l) (Y k ω) ∂P) := by
        rw [integral_finsetSum Finset.univ (fun j _ => hZ_i j), integral_finsetSum Finset.univ (fun j _ => hZ_k j)]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_sub_distrib]
    rw [h_cov_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    have h_cov_jl : (∫ ω, (x j * indicatorCentered (cs j) (pts j) (Y i ω))
        * (x l * indicatorCentered (cs l) (pts l) (Y k ω)) ∂P)
        - (∫ ω, x j * indicatorCentered (cs j) (pts j) (Y i ω) ∂P)
          * (∫ ω, x l * indicatorCentered (cs l) (pts l) (Y k ω) ∂P)
        = x j * x l * γ j l ((k:ℤ) - (i:ℤ)) := by
      have h1 : (∫ ω, (x j * indicatorCentered (cs j) (pts j) (Y i ω))
          * (x l * indicatorCentered (cs l) (pts l) (Y k ω)) ∂P)
          = x j * x l * (∫ ω, indicatorCentered (cs j) (pts j) (Y i ω)
              * indicatorCentered (cs l) (pts l) (Y k ω) ∂P) := by
        have : (fun ω => (x j * indicatorCentered (cs j) (pts j) (Y i ω))
            * (x l * indicatorCentered (cs l) (pts l) (Y k ω)))
            = (fun ω => (x j * x l) * (indicatorCentered (cs j) (pts j) (Y i ω)
                * indicatorCentered (cs l) (pts l) (Y k ω))) := by
          ext ω; ring
        rw [this, integral_const_mul]
      have h2 : (∫ ω, x j * indicatorCentered (cs j) (pts j) (Y i ω) ∂P)
          = x j * (∫ ω, indicatorCentered (cs j) (pts j) (Y i ω) ∂P) := integral_const_mul (x j) _
      have h3 : (∫ ω, x l * indicatorCentered (cs l) (pts l) (Y k ω) ∂P)
          = x l * (∫ ω, indicatorCentered (cs l) (pts l) (Y k ω) ∂P) := integral_const_mul (x l) _
      rw [h1, h2, h3]
      have h4 : (x j * (∫ ω, indicatorCentered (cs j) (pts j) (Y i ω) ∂P))
          * (x l * (∫ ω, indicatorCentered (cs l) (pts l) (Y k ω) ∂P))
          = x j * x l * ((∫ ω, indicatorCentered (cs j) (pts j) (Y i ω) ∂P)
              * (∫ ω, indicatorCentered (cs l) (pts l) (Y k ω) ∂P)) := by ring
      rw [h4, ← mul_sub]
      rw [_h_stat j l i k]
    exact h_cov_jl

  -- By cvmMixingVarianceLimit, (1/n)·Var(∑_{i<n} Z_i) -> ∑' r, γ_x r
  have h_lim := cvmMixingVarianceLimit Y hYm cs pts hpts x hφ0 hφsum _hmix γ_x h_stat_Z
  -- Since variance is non-negative, the sequence of (1/n)·Var is non-negative
  have h_nonneg : ∀ n : ℕ, 0 ≤ (1 / (n:ℝ)) *
      ((∫ ω, (∑ i ∈ Finset.range n, Z i ω)^2 ∂P) - (∫ ω, ∑ i ∈ Finset.range n, Z i ω ∂P)^2) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · set Zn := fun ω => ∑ i ∈ Finset.range n, Z i ω
      have hZn_bdd : ∀ ω, |Zn ω| ≤ (n : ℝ) * ∑ j : ι, |x j| := by
        intro ω
        dsimp [Zn, Z]
        have h1 : |∑ i ∈ Finset.range n, ∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω)|
            ≤ ∑ i ∈ Finset.range n, |∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω)| := Finset.abs_sum_le_sum_abs _ _
        have h2 : ∀ i ∈ Finset.range n, |∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω)|
            ≤ ∑ j : ι, |x j| := by
          intro i _
          have h2a : |∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω)|
              ≤ ∑ j : ι, |x j * indicatorCentered (cs j) (pts j) (Y i ω)| := Finset.abs_sum_le_sum_abs _ _
          have h2b : (fun j => |x j * indicatorCentered (cs j) (pts j) (Y i ω)|)
              = (fun j => |x j| * |indicatorCentered (cs j) (pts j) (Y i ω)|) := by ext j; rw [abs_mul]
          rw [h2b] at h2a
          have h2c : ∑ j : ι, |x j| * |indicatorCentered (cs j) (pts j) (Y i ω)|
              ≤ ∑ j : ι, |x j| * 1 := by
            apply Finset.sum_le_sum; intro j _
            gcongr
            exact abs_indicatorCentered_le_one (cs j) (pts j) (hpts j) (Y i ω)
          simp only [mul_one] at h2c
          exact h2a.trans h2c
        have h3 : ∑ i ∈ Finset.range n, |∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω)|
            ≤ ∑ i ∈ Finset.range n, (∑ j : ι, |x j|) := Finset.sum_le_sum h2
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
        exact h1.trans h3
      have hZn_meas : AEStronglyMeasurable Zn P := by
        dsimp [Zn, Z]
        have h_eq : (fun ω => ∑ i ∈ Finset.range n, ∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω))
            = ∑ i ∈ Finset.range n, fun ω => ∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω) := by
          ext ω; rw [Finset.sum_apply]
        rw [h_eq]
        apply Finset.aestronglyMeasurable_sum
        intro i _
        have h_eq2 : (fun ω => ∑ j : ι, x j * indicatorCentered (cs j) (pts j) (Y i ω))
            = ∑ j : ι, fun ω => x j * indicatorCentered (cs j) (pts j) (Y i ω) := by
          ext ω; rw [Finset.sum_apply]
        rw [h_eq2]
        apply Finset.aestronglyMeasurable_sum
        intro j _
        apply AEStronglyMeasurable.const_mul
        exact ((measurable_indicatorCentered (cs j) (pts j)).comp (hYm i)).aestronglyMeasurable
      have h_norm_bdd : ∀ᵐ ω ∂P, ‖Zn ω‖ ≤ (n : ℝ) * ∑ j : ι, |x j| := by
        apply Eventually.of_forall
        intro ω
        rw [Real.norm_eq_abs]
        exact hZn_bdd ω
      have h_Lp : MemLp Zn 2 P := MemLp.of_bound (C := (n : ℝ) * ∑ j : ι, |x j|) hZn_meas h_norm_bdd
      have h_nonneg_var : 0 ≤ variance Zn P := variance_nonneg Zn P
      rw [variance_eq_sub h_Lp] at h_nonneg_var
      have h_inv_nonneg : 0 ≤ 1 / (n:ℝ) := by positivity
      exact mul_nonneg h_inv_nonneg h_nonneg_var
  have h_lim_nonneg : 0 ≤ ∑' r : ℤ, γ_x r := ge_of_tendsto' h_lim h_nonneg
  have h_star_x : star x = x := by ext i; exact star_trivial (x i)
  have h_quad_eq : star x ⬝ᵥ (longRunCovMatrix γ *ᵥ x) = ∑' r : ℤ, γ_x r := by
    rw [h_star_x]
    dsimp [longRunCovMatrix, γ_x, dotProduct, mulVec]
    have h1 : (∑ i : ι, x i * ∑ j : ι, (∑' r : ℤ, γ i j r) * x j) = ∑ i : ι, ∑ j : ι, x i * x j * (∑' r : ℤ, γ i j r) := by
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      ring
    rw [h1]
    have h2 : (∑ j : ι, ∑ l : ι, x j * x l * (∑' r : ℤ, γ j l r)) = ∑' r : ℤ, ∑ j : ι, ∑ l : ι, x j * x l * γ j l r := by
      have h_sum_jl : ∀ j l : ι, Summable (fun r : ℤ => x j * x l * γ j l r) := by
        intro j l
        exact (h_summable_jl j l).of_abs.mul_left (x j * x l)
      have h2a : (∑ j : ι, ∑ l : ι, x j * x l * (∑' r : ℤ, γ j l r)) = ∑ j : ι, ∑ l : ι, ∑' r : ℤ, x j * x l * γ j l r := by
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        exact (tsum_mul_left).symm
      rw [h2a]
      have h2b : (∑ j : ι, ∑ l : ι, ∑' r : ℤ, x j * x l * γ j l r) = ∑ j : ι, ∑' r : ℤ, ∑ l : ι, x j * x l * γ j l r := by
        apply Finset.sum_congr rfl; intro j _
        exact (Summable.tsum_finsetSum (fun l _ => h_sum_jl j l)).symm
      rw [h2b]
      have h2c : (∑ j : ι, ∑' r : ℤ, ∑ l : ι, x j * x l * γ j l r) = ∑' r : ℤ, ∑ j : ι, ∑ l : ι, x j * x l * γ j l r := by
        have h_sum_l : ∀ j : ι, Summable (fun r : ℤ => ∑ l : ι, x j * x l * γ j l r) := by
          intro j
          exact summable_sum (fun l _ => h_sum_jl j l)
        exact (Summable.tsum_finsetSum (fun j _ => h_sum_l j)).symm
      exact h2c
    exact h2
  rw [h_quad_eq]
  exact h_lim_nonneg

/-- The joint all-corners mixing CLT with identified covariance matrix. -/
theorem cvmMixingJointCLT
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    (hYlaw : ∀ k, HasLaw (Y k) ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) P)
    (cs : ι → Corner d) (pts : ι → Fin d → ℝ) (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1)
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (_hmix : ∀ i j : ℕ, i ≠ j →
        @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
          ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    (hmix_field : ∀ (t : ι → ℝ) (k : ℕ) (A B : Set (ℤ × ℤ)),
        (∀ p ∈ A, ∀ q ∈ B, k ≤ distInf p q) →
        @alphaMixCoef Ω m0 P
          (fieldSigma (lineEmbedVec Y cs pts t) A)
          (fieldSigma (lineEmbedVec Y cs pts t) B)
          ≤ φ k)
    (γ : ι → ι → ℤ → ℝ)
    (_h_stat : ∀ (j l : ι) (i k : ℕ),
        (∫ ω, indicatorCentered (cs j) (pts j) (Y i ω)
               * indicatorCentered (cs l) (pts l) (Y k ω) ∂P)
        - (∫ ω, indicatorCentered (cs j) (pts j) (Y i ω) ∂P)
          * (∫ ω, indicatorCentered (cs l) (pts l) (Y k ω) ∂P)
        = γ j l ((k:ℤ) - (i:ℤ)))
    (F : (ι → ℝ) → ℕ → Finset (ℤ × ℤ))
    (σ : (ι → ℝ) → ℕ → ℝ) (hσ : ∀ t n, 0 < σ t n)
    (hvar : ∀ (t : ι → ℝ) n,
      ∫ ω, (∑ a ∈ F t n, lineEmbedVec Y cs pts t a ω) ^ 2 ∂P = σ t n ^ 2)
    (m : (ι → ℝ) → ℕ → ℕ)
    (hr3 : ∀ t : ι → ℝ,
      Tendsto (fun n => ((F t n).card : ℝ) * φ (m t n + 1) / σ t n) atTop (𝓝 0))
    (hr2 : ∀ t : ι → ℝ,
      Tendsto (fun n => ((F t n).card : ℝ) * (2 * m t n + 1) ^ 4 / σ t n ^ 3) atTop (𝓝 0))
    (hr1a : ∀ t : ι → ℝ,
      Tendsto (fun n => ((F t n).card : ℝ) * tailT φ (m t n) / σ t n ^ 2) atTop (𝓝 0))
    (hr1b : ∀ t : ι → ℝ,
      Tendsto (fun n =>
        ((F t n).card : ℝ) * ((2 * m t n + 1) ^ 2 / σ t n ^ 2) ^ 2
          * (2 * (6 * m t n + 3) ^ 2 + 96 * tailT φ (m t n))) atTop (𝓝 0))
    (hS : (longRunCovMatrix γ).PosSemidef)
    (ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι))
    (hν : ∀ n, (ν n : Measure (EuclideanSpace ℝ ι)) =
      P.map (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
          (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n,
            ((if cornerLe (cs j) (Y k ω) (pts j) then (1:ℝ) else 0) -
              cornerCdf (cs j) (pts j)))))
    (h_dir_clt : ∀ t : EuclideanSpace ℝ ι,
      Tendsto (fun n => (ν n).map (fun ω => inner ℝ ω t))
        atTop (𝓝 ⟨gaussianReal 0 (t ⬝ᵥ (longRunCovMatrix γ) *ᵥ t).toNNReal, inferInstance⟩)) :
    Tendsto ν atTop (𝓝 ⟨multivariateGaussian 0 (longRunCovMatrix γ), inferInstance⟩) := by
  apply tendsto_multivariateGaussian_edf_allCorners_mixing Y hYm hYlaw cs pts hpts
    hφ0 hφsum hmix_field hS F σ hσ hvar m hr3 hr2 hr1a hr1b ν hν h_dir_clt

end SteinGate
