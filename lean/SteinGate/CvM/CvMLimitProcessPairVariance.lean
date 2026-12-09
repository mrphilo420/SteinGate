/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The variance of a pairwise difference of `cvmLimitProcess d`

Step 1 of the Gaussian-chaining route for Step 7 of the outer-probability combinator
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7): `cvmLimitProcess d`'s finite-dimensional marginals are literally `multivariateGaussian
0 (covMatrix I)` (`isProjectiveLimit_cvmLimitProcess`), so the variance of `G j - G k` for
`G ~ cvmLimitProcess d` is `CvMCov j j - 2·CvMCov j k + CvMCov k k` — exactly the quantity
`CvMBernsteinRadius.lean`'s `CvMCov_diff_le_cvmDistSq` already bounds by `cvmDistSq j k`.
This is the population-level fact `CvMLimitLinkTail.lean`'s Gaussian tail bound needs.

The proof transports the variance through two measure-preserving maps (`Finset.restrict`,
then `(MeasurableEquiv.toLp 2 _).symm`) down to `multivariateGaussian`'s own
`variance_eval_multivariateGaussian`/`covariance_eval_multivariateGaussian` API, then applies
the standard `Var[X-Y] = Var[X] - 2·Cov[X,Y] + Var[Y]` identity (`variance_fun_sub`).
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-- **The variance of a pairwise difference of the limit process.** For `G ~ cvmLimitProcess
d`, `Var[G j - G k] = CvMCov j j - 2·CvMCov j k + CvMCov k k`. -/
theorem cvmLimitProcess_pair_variance {d : ℕ} [Nonempty (CvMIndex d)] (j k : CvMIndex d) :
    Var[fun G : CvMIndex d → ℝ => G j - G k; cvmLimitProcess d]
      = CvMCov j j - 2 * CvMCov j k + CvMCov k k := by
  classical
  set I : Finset (CvMIndex d) := {j, k} with hIdef
  have hjI : j ∈ I := by simp [hIdef]
  have hkI : k ∈ I := by simp [hIdef]
  set jI : I := ⟨j, hjI⟩
  set kI : I := ⟨k, hkI⟩
  have hmp : MeasurePreserving (Finset.restrict I) (cvmLimitProcess d) (projectiveFamily d I) :=
    ⟨Finset.measurable_restrict I, isProjectiveLimit_cvmLimitProcess d I⟩
  have hstep1 : Var[fun G : CvMIndex d → ℝ => G j - G k; cvmLimitProcess d]
      = Var[fun x : I → ℝ => x jI - x kI; projectiveFamily d I] := by
    have := hmp.variance_fun_comp (f := fun x : I → ℝ => x jI - x kI) (by fun_prop)
    simpa [Finset.restrict] using this
  rw [hstep1]
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) (projectiveFamily d I) :=
    ⟨(by fun_prop), rfl⟩
  have hstep2 : Var[fun x : I → ℝ => x jI - x kI; projectiveFamily d I]
      = Var[fun v : EuclideanSpace ℝ I => v jI - v kI;
          multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)] := by
    have := hmp2.variance_fun_comp (f := fun x : I → ℝ => x jI - x kI) (by fun_prop)
    simpa using this.symm
  rw [hstep2]
  have hSpos : (covMatrix I).PosSemidef := covMatrix_posSemidef I
  have hmemj : MemLp (fun v : EuclideanSpace ℝ I => v jI) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj jI) 2 (by norm_num)
  have hmemk : MemLp (fun v : EuclideanSpace ℝ I => v kI) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj kI) 2 (by norm_num)
  rw [variance_fun_sub hmemj hmemk]
  rw [variance_eval_multivariateGaussian hSpos, variance_eval_multivariateGaussian hSpos,
    covariance_eval_multivariateGaussian hSpos]
  rfl

end SteinGate
