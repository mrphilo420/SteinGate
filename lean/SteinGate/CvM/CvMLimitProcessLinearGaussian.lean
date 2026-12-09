/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Finite linear combinations of `cvmLimitProcess d`'s coordinates are genuinely Gaussian

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, joint
Gaussianity of the KL coordinates via Cramér–Wold. `CvMLimitHatKLCoord.lean`'s "what
remains open" note and `CvMKLJointGaussian.lean`'s docstring both identify the same
missing ingredient: the finite-`K` dyadic approximants `cvmLimitApproxLp μ K ω` are
finite linear combinations of `cvmLimitProcess d`'s own coordinates, and `cvmLimitProcess
d`'s finite-dimensional marginals are already known to be genuinely Gaussian
(`isProjectiveLimit_cvmLimitProcess`) — but no lemma yet extracts, from that marginal
fact, the law of an arbitrary finite *linear combination* of coordinates. This file
supplies exactly that, generalizing the two-term difference already closed by
`CvMLimitLinkTail.cvmLimitProcess_pair_map_eq_gaussianReal` to an arbitrary finite `I`
and weight vector `c`.

## Route

Exactly the `Finset.restrict`/`EuclideanSpace`-wrapping chain
`cvmLimitProcess_pair_map_eq_gaussianReal` already uses, with the two-term difference
`EuclideanSpace.proj jI - EuclideanSpace.proj kI` replaced by the general continuous
linear functional `L = ∑ j : I, c j • EuclideanSpace.proj j`: pushing `cvmLimitProcess d`
forward along `I.restrict` gives `projectiveFamily d I`
(`isProjectiveLimit_cvmLimitProcess`), which is the pushforward of `multivariateGaussian 0
(covMatrix I)` along the canonical `(I → ℝ) ≃ EuclideanSpace ℝ I` identification, so `L`'s
pushforward of `multivariateGaussian 0 (covMatrix I)` is `gaussianReal` by
`IsGaussian.map_eq_gaussianReal`, with mean `0` (linearity) and variance computed via
`CramerWold.variance_linear_combination`'s bilinear expansion against
`cvmLimitProcess_covariance_eval`, matching `c ⬝ᵥ covMatrix I *ᵥ c` by
`CramerWold.dotProduct_mulVec_eq_sum`.

## What this closes

* **`cvmLimitProcess_map_linear_combination_eq_gaussianReal`** — for any finite
  `I : Finset (CvMIndex d)` and `c : I → ℝ`, the pushforward of `cvmLimitProcess d` under
  `ω ↦ ∑ j : I, c j * ω j` is `gaussianReal 0 (c ⬝ᵥ covMatrix I *ᵥ c).toNNReal`.

## What remains open

Expressing a fixed `⟪cvmLimitApproxLp μ K ω, f⟫` (`f : Lp ℝ 2 μ`) as such a finite linear
combination — i.e. identifying the finite range of `fixedRound (4^K) : CvMIndex d →
CvMIndex d` as the index set `I` and computing the corresponding weights `c` as
`μ`-integrals of `f` over `fixedRound`'s fibers — and then combining with
`GaussianL2Limit.gaussianReal_of_tendsto_L1` and `CvMLimitCoordApproxL2.
cvmLimitCoordApprox_tendsto_L1` to pass to the limit, is the concrete next step.
-/
import Mathlib
import SteinGate.CvM.CvMLimitProcessPairVariance
import SteinGate.CvM.CvMLimitHatCoordinateModification
import SteinGate.Lattice.CramerWold

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix

/-- **Finite linear combinations of `cvmLimitProcess d`'s coordinates are Gaussian.** For
any finite `I : Finset (CvMIndex d)` and weights `c : I → ℝ`, the pushforward of
`cvmLimitProcess d` under `ω ↦ ∑ j : I, c j * ω j` is `gaussianReal 0 (c ⬝ᵥ covMatrix I *ᵥ
c)`. -/
theorem cvmLimitProcess_map_linear_combination_eq_gaussianReal {d : ℕ} [Nonempty (CvMIndex d)]
    (I : Finset (CvMIndex d)) (c : I → ℝ) :
    (cvmLimitProcess d).map (fun ω : CvMIndex d → ℝ => ∑ j : I, c j * ω j) =
      gaussianReal 0 (c ⬝ᵥ covMatrix I *ᵥ c).toNNReal := by
  set L : EuclideanSpace ℝ I →L[ℝ] ℝ := ∑ j : I, c j • EuclideanSpace.proj j with hLdef
  have hLapp : ∀ v : EuclideanSpace ℝ I, L v = ∑ j : I, c j * v j := by
    intro v
    simp [hLdef]
  have hf1 : Measurable (fun x : I → ℝ => ∑ j : I, c j * x j) := by fun_prop
  have hf2 : Measurable (Finset.restrict I : (CvMIndex d → ℝ) → (I → ℝ)) :=
    Finset.measurable_restrict I
  have hf3 : Measurable (MeasurableEquiv.toLp 2 (I → ℝ)).symm := by fun_prop
  have hmp : MeasurePreserving (Finset.restrict I) (cvmLimitProcess d) (projectiveFamily d I) :=
    ⟨hf2, isProjectiveLimit_cvmLimitProcess d I⟩
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) (projectiveFamily d I) :=
    ⟨hf3, rfl⟩
  have hstepA : (cvmLimitProcess d).map (fun ω : CvMIndex d → ℝ => ∑ j : I, c j * ω j)
      = (projectiveFamily d I).map (fun x : I → ℝ => ∑ j : I, c j * x j) := by
    rw [← hmp.map_eq, Measure.map_map hf1 hf2]
    rfl
  have hfun_eq : (fun x : I → ℝ => ∑ j : I, c j * x j) ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      = L := by
    funext v
    show (∑ j : I, c j * (MeasurableEquiv.toLp 2 (I → ℝ)).symm v j) = L v
    rw [hLapp]; rfl
  have hstepB : (projectiveFamily d I).map (fun x : I → ℝ => ∑ j : I, c j * x j)
      = (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)).map L := by
    rw [← hmp2.map_eq, Measure.map_map hf1 hf3, hfun_eq]
  rw [hstepA, hstepB, IsGaussian.map_eq_gaussianReal L]
  have hmean : (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I))[L] = 0 := by
    have hcomm := ContinuousLinearMap.integral_comp_comm L
      (μ := multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) IsGaussian.integrable_id
    simp only [id] at hcomm
    rw [hcomm]
    simp
  have hstep1 : Var[fun ω : CvMIndex d → ℝ => ∑ j : I, c j * ω j; cvmLimitProcess d]
      = Var[fun x : I → ℝ => ∑ j : I, c j * x j; projectiveFamily d I] := by
    have := hmp.variance_fun_comp (f := fun x : I → ℝ => ∑ j : I, c j * x j) hf1.aemeasurable
    simpa [Finset.restrict] using this
  have hstep2 : Var[fun x : I → ℝ => ∑ j : I, c j * x j; projectiveFamily d I]
      = Var[L; multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)] := by
    have := hmp2.variance_fun_comp (f := fun x : I → ℝ => ∑ j : I, c j * x j) hf1.aemeasurable
    rw [show (fun v : EuclideanSpace ℝ I => ∑ j : I, c j * (MeasurableEquiv.toLp 2 (I → ℝ)).symm v j)
      = (L : EuclideanSpace ℝ I → ℝ) from funext fun v => (hLapp v).symm] at this
    exact this.symm
  have hvar0 : Var[fun ω : CvMIndex d → ℝ => ∑ j : I, c j * ω j; cvmLimitProcess d]
      = c ⬝ᵥ covMatrix I *ᵥ c := by
    rw [variance_linear_combination c (fun j (ω : CvMIndex d → ℝ) => ω (j : CvMIndex d))
      (fun j => cvmLimitProcess_memLp_eval (j : CvMIndex d)),
      dotProduct_mulVec_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [cvmLimitProcess_covariance_eval (i : CvMIndex d) (j : CvMIndex d)]
    simp only [covMatrix, Matrix.of_apply]
  have hvar : Var[L; multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)]
      = c ⬝ᵥ covMatrix I *ᵥ c := hstep2 ▸ hstep1 ▸ hvar0
  rw [hmean, hvar]

end SteinGate
