/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Karhunen--Loève Spectral Mode Decomposition and Post-Hoc Projection

This file formalizes the post-hoc Karhunen--Loève spectral mode decomposition projecting the
empirical process `Z_n` onto orthogonal eigenfunctions `e_k`, establishing the asymptotic
normality of sample projections `Z_n,k`.

Plan-ID: SB-H12

## Roadmap
* cvm_kl_projection_linear — ✔
* cvm_kl_projection_continuous — ✔
* cvm_kl_posthoc_fidi_clt — ✔
-/
import Mathlib
import SteinGate.CvM.CvMLimitSpectral
import SteinGate.CvM.CvMEigenvalueBounds
import SteinGate.CvM.CvMRadonPushforward

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction NNReal

/-- An orthonormal system of eigenfunctions `{e_k}` on a finite grid `J : Finset (CvMIndex d)`. -/
structure KLEigenSystem (d : ℕ) (J : Finset (CvMIndex d)) where
  e : ℕ → CvMIndex d → ℝ
  lambda_k : ℕ → ℝ
  hlambda_pos : ∀ k, 0 < lambda_k k
  orthonormal : ∀ k m, (∑ j ∈ J, (e k j) * (e m j)) = if k = m then 1 else 0

/-- Projection of a path `f : CvMIndex d → ℝ` onto the $k$-th eigenfunction over grid `J`. -/
noncomputable def klProjection {d : ℕ} {J : Finset (CvMIndex d)} (sys : KLEigenSystem d J) (k : ℕ) (f : CvMIndex d → ℝ) : ℝ :=
  (1 / Real.sqrt (sys.lambda_k k)) * ∑ j ∈ J, f j * sys.e k j

/-- Under a linear combination of paths, `klProjection` is linear. -/
theorem cvm_kl_projection_linear {d : ℕ} {J : Finset (CvMIndex d)} (sys : KLEigenSystem d J) (k : ℕ)
    (f g : CvMIndex d → ℝ) (a b : ℝ) :
    klProjection sys k (fun j => a * f j + b * g j) =
      a * klProjection sys k f + b * klProjection sys k g := by
  dsimp [klProjection]
  have h1 : (∑ j ∈ J, (a * f j + b * g j) * sys.e k j) =
      a * (∑ j ∈ J, f j * sys.e k j) + b * (∑ j ∈ J, g j * sys.e k j) := by
    calc ∑ j ∈ J, (a * f j + b * g j) * sys.e k j
        = ∑ j ∈ J, (a * (f j * sys.e k j) + b * (g j * sys.e k j)) := by
          apply Finset.sum_congr rfl; intro j _; ring
      _ = a * (∑ j ∈ J, f j * sys.e k j) + b * (∑ j ∈ J, g j * sys.e k j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1]
  ring

/-- The discrete grid projection `klProjection` is continuous under path supremum norm. -/
theorem cvm_kl_projection_continuous {d : ℕ} {J : Finset (CvMIndex d)} (sys : KLEigenSystem d J) (k : ℕ) :
    ∀ ε > 0, ∃ ρ > 0, ∀ f g : CvMIndex d → ℝ,
      (∀ j, |f j - g j| ≤ ρ) →
      |klProjection sys k f - klProjection sys k g| ≤ ε := by
  intro ε hε
  set Scale := (1 / Real.sqrt (sys.lambda_k k)) with hScale_def
  set SumBound := ∑ j ∈ J, |sys.e k j| with hSumBound_def
  set M := |Scale| * SumBound + 1 with hM_def
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ |Scale| * SumBound := by positivity
    linarith
  refine ⟨ε / M, div_pos hε hM_pos, fun f g hdiff => ?_⟩
  dsimp [klProjection]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h_term : ∀ j ∈ J, |f j * sys.e k j - g j * sys.e k j| ≤ (ε / M) * |sys.e k j| := by
    intro j _
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hdiff j) (abs_nonneg _)
  calc |Scale * ∑ j ∈ J, (f j * sys.e k j - g j * sys.e k j)|
      = |Scale| * |∑ j ∈ J, (f j * sys.e k j - g j * sys.e k j)| := abs_mul _ _
    _ ≤ |Scale| * ∑ j ∈ J, |f j * sys.e k j - g j * sys.e k j| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |Scale| * ∑ j ∈ J, ((ε / M) * |sys.e k j|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_term) (abs_nonneg _)
    _ = |Scale| * (ε / M) * SumBound := by
      dsimp [SumBound]; rw [← Finset.mul_sum]; ring
    _ = (|Scale| * SumBound / M) * ε := by ring
    _ ≤ 1 * ε := by
      have h1 : |Scale| * SumBound ≤ M := by dsimp [M]; linarith
      have h2 : |Scale| * SumBound / M ≤ 1 := (div_le_one hM_pos).mpr h1
      exact mul_le_mul_of_nonneg_right h2 hε.le
    _ = ε := one_mul ε

/-- Post-hoc KL projection weak convergence:
    By continuous mapping transfer from `cvmOuterWeakConvergence`, the sample KL projection
    `klProjection sys k (cvmPath l0 n ω)` converges in outer expectation to `klProjection sys k (cvmLimitHatRel l0 G)`. -/
theorem cvm_kl_posthoc_fidi_clt {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    {k00 : ℕ} (l0 : CvMIndex d) (hl0 : l0 ∈ fixedNet d (4 ^ k00))
    {J : Finset (CvMIndex d)} (sys : KLEigenSystem d J) (k : ℕ)
    (g : ℝ → ℝ) (C_g : ℝ) (hC_g : 0 ≤ C_g) (hg_bdd : ∀ x, |g x| ≤ C_g)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n)
        (fun ω => g (klProjection sys k (cvmPath l0 n ω))) C_g)
      atTop (𝓝 (outerExpectationReal (cvmLimitProcess d)
        (fun G => g (klProjection sys k (cvmLimitHatRel l0 G))) C_g)) := by
  exact outerWeakConvergence_pushforward hd l0 hl0 (klProjection sys k)
    (cvm_kl_projection_continuous sys k)
    g C_g hC_g hg_bdd hg_uc

end SteinGate
