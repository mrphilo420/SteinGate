/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The atomic per-link tail estimate, on the limit side

Steps 2 of the Gaussian-chaining route for Step 7 of the outer-probability combinator
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7): the Gaussian analogue of `CvMLinkTail.lean`'s `cvmLink_tail`, for the limit process
`cvmLimitProcess d` instead of the finite-`n` empirical process.

Unlike the empirical case, no symmetrization/Rademacher indirection or good-event/bad-event
split is needed: `G j - G k` (for `G ~ cvmLimitProcess d`) is *exactly* Gaussian with a
*deterministic* variance `CvMCov j j - 2·CvMCov j k + CvMCov k k`
(`cvmLimitProcess_pair_variance`, `CvMLimitProcessPairVariance.lean`), so a single Chernoff
bound suffices. The three pieces, chained in order:

1. `cvmLimitProcess_pair_map_eq_gaussianReal` — the law of `G j - G k` is exactly
   `gaussianReal 0 v` (via `IsGaussian.map_eq_gaussianReal`, transported down from
   `cvmLimitProcess d` through the same `Finset.restrict`/`EuclideanSpace` wrapping chain
   Step 6's own files already use).
2. `hasSubgaussianMGF_cvmLimitProcess_pair` — `HasSubgaussianMGF (G j - G k) v.toNNReal`,
   via `mgf_id_gaussianReal`/`mgf_id_map` (exact equality, not just an inequality).
3. `cvmLimitLink_tail` — widen the parameter to `ρ²` via `CvMCov_diff_le_cvmDistSq`
   (`CvMBernsteinRadius.lean`, already proven, population-level) and
   `HasSubgaussianMGF.of_le`, then apply `abs_tail_le_of_hasSubgaussianMGF`
   (`SteinGate.GineNickl.GineNicklOssianderConcreteInstance.lean`, already proven
   generically) for the two-sided Chernoff bound.
-/
import Mathlib
import SteinGate.CvM.CvMLimitProcessPairVariance
import SteinGate.CvM.CvMBernsteinRadius
import SteinGate.GineNickl.GineNicklOssianderConcreteInstance

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-- **The law of a pairwise difference of the limit process.** For `G ~ cvmLimitProcess d`,
`G j - G k` is exactly `gaussianReal 0 v` for `v = CvMCov j j - 2·CvMCov j k + CvMCov k k`. -/
theorem cvmLimitProcess_pair_map_eq_gaussianReal {d : ℕ} [Nonempty (CvMIndex d)]
    (j k : CvMIndex d) :
    (cvmLimitProcess d).map (fun G : CvMIndex d → ℝ => G j - G k)
      = gaussianReal 0 (CvMCov j j - 2 * CvMCov j k + CvMCov k k).toNNReal := by
  classical
  set I : Finset (CvMIndex d) := {j, k} with hIdef
  have hjI : j ∈ I := by simp [hIdef]
  have hkI : k ∈ I := by simp [hIdef]
  set jI : I := ⟨j, hjI⟩
  set kI : I := ⟨k, hkI⟩
  set L : EuclideanSpace ℝ I →L[ℝ] ℝ := EuclideanSpace.proj jI - EuclideanSpace.proj kI with hLdef
  have hLapp : ∀ v : EuclideanSpace ℝ I, L v = v jI - v kI := fun v => rfl
  have hf1 : Measurable (fun x : I → ℝ => x jI - x kI) := by fun_prop
  have hf2 : Measurable (Finset.restrict I : (CvMIndex d → ℝ) → (I → ℝ)) :=
    Finset.measurable_restrict I
  have hf3 : Measurable (MeasurableEquiv.toLp 2 (I → ℝ)).symm := by fun_prop
  have hf4 : Measurable L := by fun_prop
  have hmp : MeasurePreserving (Finset.restrict I) (cvmLimitProcess d) (projectiveFamily d I) :=
    ⟨hf2, isProjectiveLimit_cvmLimitProcess d I⟩
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) (projectiveFamily d I) :=
    ⟨hf3, rfl⟩
  have hstepA : (cvmLimitProcess d).map (fun G : CvMIndex d → ℝ => G j - G k)
      = (projectiveFamily d I).map (fun x : I → ℝ => x jI - x kI) := by
    rw [← hmp.map_eq, Measure.map_map hf1 hf2]
    rfl
  have hstepB : (projectiveFamily d I).map (fun x : I → ℝ => x jI - x kI)
      = (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)).map L := by
    rw [← hmp2.map_eq, Measure.map_map hf1 hf3]
    congr 1
  rw [hstepA, hstepB, IsGaussian.map_eq_gaussianReal L]
  have hmean : (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I))[L] = 0 := by
    have hcomm := ContinuousLinearMap.integral_comp_comm L
      (μ := multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) IsGaussian.integrable_id
    simp only [id] at hcomm
    rw [hcomm]
    simp
  have hstep1 : Var[fun G : CvMIndex d → ℝ => G j - G k; cvmLimitProcess d]
      = Var[fun x : I → ℝ => x jI - x kI; projectiveFamily d I] := by
    have := hmp.variance_fun_comp (f := fun x : I → ℝ => x jI - x kI) hf1.aemeasurable
    simpa [Finset.restrict] using this
  have hstep2 : Var[fun x : I → ℝ => x jI - x kI; projectiveFamily d I]
      = Var[fun v : EuclideanSpace ℝ I => v jI - v kI;
          multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)] := by
    have := hmp2.variance_fun_comp (f := fun x : I → ℝ => x jI - x kI) hf1.aemeasurable
    simpa using this.symm
  have hvar : Var[L; multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)]
      = CvMCov j j - 2 * CvMCov j k + CvMCov k k := by
    have heq : Var[L; multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)]
        = Var[fun v : EuclideanSpace ℝ I => v jI - v kI;
            multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)] := rfl
    rw [heq, ← hstep2, ← hstep1]
    exact cvmLimitProcess_pair_variance j k
  rw [hmean, hvar]

/-- **The Gaussian analogue of `hasSubgaussianMGF_radCvmProcessRel`**: `G j - G k` (under
`cvmLimitProcess d`) has sub-Gaussian MGF with the exact population-level variance
parameter `CvMCov j j - 2·CvMCov j k + CvMCov k k`. -/
theorem hasSubgaussianMGF_cvmLimitProcess_pair {d : ℕ} [Nonempty (CvMIndex d)]
    (j k : CvMIndex d) :
    HasSubgaussianMGF (fun G : CvMIndex d → ℝ => G j - G k)
      (CvMCov j j - 2 * CvMCov j k + CvMCov k k).toNNReal (cvmLimitProcess d) := by
  have hlaw := cvmLimitProcess_pair_map_eq_gaussianReal j k
  have hXm : AEMeasurable (fun G : CvMIndex d → ℝ => G j - G k) (cvmLimitProcess d) := by
    fun_prop
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have hg : Integrable (fun x : ℝ => Real.exp (t * x))
        ((cvmLimitProcess d).map (fun G : CvMIndex d → ℝ => G j - G k)) := by
      rw [hlaw]; exact integrable_exp_mul_gaussianReal t
    exact hg.comp_aemeasurable hXm
  · have hmgf : mgf (fun G : CvMIndex d → ℝ => G j - G k) (cvmLimitProcess d) t
        = Real.exp (((CvMCov j j - 2 * CvMCov j k + CvMCov k k).toNNReal : ℝ) * t ^ 2 / 2) := by
      rw [← mgf_id_map hXm, hlaw, mgf_id_gaussianReal]
      simp only [zero_mul, zero_add]
    rw [hmgf]

/-- **The Gaussian analogue of `cvmLink_tail`**: for the limit process, the two-sided tail
of `G j - G k` at threshold `t` is at most `2·exp(-t²/(2ρ²))`, given `cvmDistSq j k ≤ ρ²`. -/
theorem cvmLimitLink_tail {d : ℕ} [Nonempty (CvMIndex d)] (j k : CvMIndex d)
    {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hdist : cvmDistSq j k ≤ ρ ^ 2) :
    (cvmLimitProcess d) {G | t < |G j - G k|}
      ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ρ ^ 2))) := by
  have hbase := hasSubgaussianMGF_cvmLimitProcess_pair j k
  have hcle : CvMCov j j - 2 * CvMCov j k + CvMCov k k ≤ ρ ^ 2 :=
    (CvMCov_diff_le_cvmDistSq j k).trans hdist
  have hwide := SteinGate.HasSubgaussianMGF.of_le hbase (c' := (ρ ^ 2).toNNReal)
    (Real.toNNReal_le_toNNReal hcle)
  have htail := abs_tail_le_of_hasSubgaussianMGF hwide ht
  have hcoe : ((ρ ^ 2).toNNReal : ℝ) = ρ ^ 2 := Real.coe_toNNReal _ (by positivity)
  rwa [hcoe] at htail

end SteinGate
