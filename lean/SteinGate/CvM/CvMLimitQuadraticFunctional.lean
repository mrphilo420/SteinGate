/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Origin-Invariant Quadratic Functional of the Limiting CvM Process

This file defines the origin-invariant quadratic functional of the limiting
Cramér–von Mises Gaussian process and proves its expectation under the limit process.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology Matrix SteinGate
open scoped ENNReal

/-- Evaluate a path `G` at a corner `c` and point `y : Fin d → ℝ` by clamping or checking
    if `y` is in the unit cube. -/
noncomputable def pathAtPoint {d : ℕ} (G : CvMIndex d → ℝ) (c : Corner d) (y : Fin d → ℝ) : ℝ :=
  have : Decidable (y ∈ unitCube d) := Classical.dec _
  if hy : y ∈ unitCube d then
    G (c, fun k => ⟨y k, Set.mem_univ_pi.mp hy k⟩)
  else
    0

/-- The quadratic functional at a single corner `c`: the integral of `(pathAtPoint G c y)^2`
    over the unit cube. -/
noncomputable def cvmLimitAtCorner {d : ℕ} (c : Corner d) (G : CvMIndex d → ℝ) : ℝ :=
  ∫ y in unitCube d, (pathAtPoint G c y)^2

/-- The origin-invariant quadratic functional of the limiting process: the average of
    `cvmLimitAtCorner c G` over all `2^d` corners. -/
noncomputable def limitOmegaBarSq {d : ℕ} (G : CvMIndex d → ℝ) : ℝ :=
  zimmermanAvg (fun c => cvmLimitAtCorner c G)

/-- The variance of the limiting process at any single evaluation index `j` is `CvMCov j j`. -/
theorem cvmLimitProcess_variance {d : ℕ} [Nonempty (CvMIndex d)] (j : CvMIndex d) :
    Var[fun G : CvMIndex d → ℝ => G j; cvmLimitProcess d] = CvMCov j j := by
  classical
  set I : Finset (CvMIndex d) := {j} with hIdef
  have hjI : j ∈ I := by simp [hIdef]
  set jI : I := ⟨j, hjI⟩
  have hmp : MeasurePreserving (Finset.restrict I) (cvmLimitProcess d) (projectiveFamily d I) :=
    ⟨Finset.measurable_restrict I, isProjectiveLimit_cvmLimitProcess d I⟩
  have hstep1 : Var[fun G : CvMIndex d → ℝ => G j; cvmLimitProcess d]
      = Var[fun x : I → ℝ => x jI; projectiveFamily d I] := by
    have := hmp.variance_fun_comp (f := fun x : I → ℝ => x jI) (measurable_pi_apply jI).aemeasurable
    simpa [Finset.restrict] using this
  rw [hstep1]
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) (projectiveFamily d I) :=
    ⟨(by fun_prop), rfl⟩
  have hstep2 : Var[fun x : I → ℝ => x jI; projectiveFamily d I]
      = Var[fun v : EuclideanSpace ℝ I => v jI;
          multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)] := by
    have := hmp2.variance_fun_comp (f := fun x : I → ℝ => x jI) (measurable_pi_apply jI).aemeasurable
    simpa using this.symm
  rw [hstep2]
  have hSpos : (covMatrix I).PosSemidef := covMatrix_posSemidef I
  rw [variance_eval_multivariateGaussian hSpos]
  rfl

/-- The expectation of the limiting process at any single evaluation index `j` is 0. -/
theorem expected_cvmLimitProcess_eval_zero {d : ℕ} [Nonempty (CvMIndex d)] (j : CvMIndex d) :
    (cvmLimitProcess d)[fun G : CvMIndex d → ℝ => G j] = 0 := by
  classical
  set I : Finset (CvMIndex d) := {j} with hIdef
  have hjI : j ∈ I := by simp [hIdef]
  set jI : I := ⟨j, hjI⟩
  have hmp : MeasurePreserving (Finset.restrict I) (cvmLimitProcess d) (projectiveFamily d I) :=
    ⟨Finset.measurable_restrict I, isProjectiveLimit_cvmLimitProcess d I⟩
  have hstep1 : (cvmLimitProcess d)[fun G : CvMIndex d → ℝ => G j]
      = (projectiveFamily d I)[fun x : I → ℝ => x jI] := by
    rw [← hmp.map_eq]
    rw [MeasureTheory.integral_map hmp.measurable.aemeasurable]
    · rfl
    · rw [hmp.map_eq]
      exact (measurable_pi_apply jI).stronglyMeasurable.aestronglyMeasurable
  rw [hstep1]
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) (projectiveFamily d I) :=
    ⟨(by fun_prop), rfl⟩
  have hstep2 : (projectiveFamily d I)[fun x : I → ℝ => x jI]
      = (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I))[fun v : EuclideanSpace ℝ I => v jI] := by
    rw [← hmp2.map_eq]
    rw [MeasureTheory.integral_map hmp2.measurable.aemeasurable]
    · rfl
    · rw [hmp2.map_eq]
      exact (measurable_pi_apply jI).stronglyMeasurable.aestronglyMeasurable
  rw [hstep2]
  set L : (EuclideanSpace ℝ I) →L[ℝ] ℝ := EuclideanSpace.proj jI
  have hcomm := ContinuousLinearMap.integral_comp_comm L
    (μ := multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) IsGaussian.integrable_id
  simp only [id] at hcomm
  change (multivariateGaussian 0 (covMatrix I))[L] = 0
  rw [hcomm]
  simp

/-- The second moment (expected square) of the limiting process at `j` is `CvMCov j j`. -/
theorem expected_cvmLimitProcess_eval_sq {d : ℕ} [Nonempty (CvMIndex d)] (j : CvMIndex d) :
    (cvmLimitProcess d)[fun G : CvMIndex d → ℝ => (G j)^2] = CvMCov j j := by
  classical
  set I : Finset (CvMIndex d) := {j} with hIdef
  have hjI : j ∈ I := by simp [hIdef]
  set jI : I := ⟨j, hjI⟩
  have hmp : MeasurePreserving (Finset.restrict I) (cvmLimitProcess d) (projectiveFamily d I) :=
    ⟨Finset.measurable_restrict I, isProjectiveLimit_cvmLimitProcess d I⟩
  have hstep1 : (cvmLimitProcess d)[fun G : CvMIndex d → ℝ => (G j)^2]
      = (projectiveFamily d I)[fun x : I → ℝ => (x jI)^2] := by
    rw [← hmp.map_eq]
    rw [MeasureTheory.integral_map hmp.measurable.aemeasurable]
    · rfl
    · rw [hmp.map_eq]
      have hmeas : Measurable (fun x : I → ℝ => (x jI)^2) := by fun_prop
      exact hmeas.stronglyMeasurable.aestronglyMeasurable
  rw [hstep1]
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) (projectiveFamily d I) :=
    ⟨(by fun_prop), rfl⟩
  have hstep2 : (projectiveFamily d I)[fun x : I → ℝ => (x jI)^2]
      = (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I))[fun v : EuclideanSpace ℝ I => (v jI)^2] := by
    rw [← hmp2.map_eq]
    rw [MeasureTheory.integral_map hmp2.measurable.aemeasurable]
    · rfl
    · rw [hmp2.map_eq]
      have hmeas : Measurable (fun x : I → ℝ => (x jI)^2) := by fun_prop
      exact hmeas.stronglyMeasurable.aestronglyMeasurable
  rw [hstep2]
  have hSpos : (covMatrix I).PosSemidef := covMatrix_posSemidef I
  have hmemj : MemLp (fun v : EuclideanSpace ℝ I => v jI) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj jI) 2 (by norm_num)
  have hmean : (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I))[fun v : EuclideanSpace ℝ I => v jI] = 0 := by
    set L : (EuclideanSpace ℝ I) →L[ℝ] ℝ := EuclideanSpace.proj jI
    have hcomm := ContinuousLinearMap.integral_comp_comm L
      (μ := multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) IsGaussian.integrable_id
    simp only [id] at hcomm
    change (multivariateGaussian 0 (covMatrix I))[L] = 0
    rw [hcomm]
    simp
  have hvar_eq : Var[fun v : EuclideanSpace ℝ I => v jI; multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)]
      = (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I))[fun v : EuclideanSpace ℝ I => (v jI)^2] := by
    rw [variance_eq_integral hmemj.aestronglyMeasurable.aemeasurable, hmean]
    simp only [sub_zero]
  rw [← hvar_eq]
  rw [variance_eval_multivariateGaussian hSpos]
  rfl

end SteinGate
