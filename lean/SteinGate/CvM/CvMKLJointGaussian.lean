/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Joint Gaussianity of the KL coordinates via Cramér–Wold: the static reduction

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the
remaining piece of the Gaussian-KL-coordinates step (item 6). `SteinGate.CramerWold`
(`lean/SteinGate/LatticeCLT/CramerWold.lean`) already assembles the Cramér–Wold device as a
*sequence*-convergence statement (`tendsto_multivariateGaussian_of_forall_map_inner`):
if every one-dimensional projection of a sequence of laws converges weakly to the right
Gaussian, the sequence itself converges to the target multivariate Gaussian. This file
extracts the **static** (single-law, no sequence) corollary that a finite tuple of KL
coordinates actually needs — exactly the same "collapse a constant sequence" trick
`GaussianL2Limit.lean` used to extract a static scalar closure lemma from
`SteinGate.RomanoWolf`'s truncation-scheme theorem.

## Route

Feed the *constant* sequence `n ↦ P.map X` into
`tendsto_multivariateGaussian_of_forall_map_inner`. Its hypothesis — every projection's law
sequence converges to `N(0, tᵀSt)` — becomes trivial (`tendsto_const_nhds`) once each
projection's law is *already* `gaussianReal 0 (tᵀSt)` for every `n`. Its conclusion — the
constant sequence `P.map X` converges to `multivariateGaussian 0 S` — then forces equality,
by uniqueness of limits in the Hausdorff space `ProbabilityMeasure (EuclideanSpace ℝ ι)`.

## What this closes

* **`law_eq_multivariateGaussian_of_forall_map_inner`** — the static Cramér–Wold reduction:
  if `X : Ω → EuclideanSpace ℝ ι` is measurable and every one-dimensional projection
  `⟪X, t⟫` has law `gaussianReal 0 (tᵀSt)`, then `X` itself has law `multivariateGaussian 0
  S`.

## What remains open

Applying this to a finite tuple of KL coordinates `(cvmLimitHatKLCoord μ i)_{i ∈ s}`
(`s : Finset (CvMKLIndex μ)`) needs, for every direction `t : EuclideanSpace ℝ s`, that the
projection `ω ↦ ∑ i, t i · Z_i(ω) = ⟪cvmLimitHatLp μ ω, ∑ i, t i • eigVec μ i⟫` has law
`gaussianReal 0 (∑ i, (t i)² · eigVal μ i)` (the quadratic form collapses to a sum of
squares since `cvmLimitHatKLCoord_cov_eq`, `CvMKLCoordCovariance.lean`, already gives a
*diagonal* covariance matrix). That single scalar fact is exactly what
`GaussianL2Limit.gaussianReal_of_tendsto_L1` is built to supply, applied to the finite-`K`
approximants of this fixed linear combination — which are genuinely Gaussian by
`cvmLimitProcess d`'s finite-dimensional marginals (`isProjectiveLimit_cvmLimitProcess`,
`multivariateGaussian`/`IsGaussian` machinery) — *provided* the finite-`K` approximants
converge to the target coordinate in `L¹`, and their variances converge to `∑ i, (t
i)²·eigVal μ i`. Neither convergence has been established yet; this is the concrete next
step, not a routine composition of what already exists.
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.Lattice.CramerWold
import SteinGate.CvM.CvMKLCoordCovariance

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace Matrix

/-- **The static Cramér–Wold reduction.** If `X : Ω → EuclideanSpace ℝ ι` is measurable and
every one-dimensional projection `⟪X ·, t⟫` has law `gaussianReal 0 (t ⬝ᵥ S *ᵥ t)`, then the
law of `X` itself is `multivariateGaussian 0 S`. -/
theorem law_eq_multivariateGaussian_of_forall_map_inner
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (X : Ω → EuclideanSpace ℝ ι) (hXm : Measurable X)
    (h : ∀ t : EuclideanSpace ℝ ι,
      P.map (fun ω => ⟪X ω, t⟫) = gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal) :
    P.map X = multivariateGaussian 0 S := by
  have hXprob : IsProbabilityMeasure (P.map X) :=
    Measure.isProbabilityMeasure_map hXm.aemeasurable
  set νX : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι) := fun _ => ⟨P.map X, hXprob⟩ with hνXdef
  have htendsto := tendsto_multivariateGaussian_of_forall_map_inner hS νX
    (fun t => by
      have heq : ∀ n : ℕ,
          (νX n).map (fun x => ⟪x, t⟫)
            = (⟨gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ) := by
        intro n
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map]
        show (P.map X).map (fun x => ⟪x, t⟫) = gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal
        rw [Measure.map_map (measurable_inner_right t) hXm]
        exact h t
      simp_rw [heq]
      exact tendsto_const_nhds)
  have hνXconst : Tendsto νX atTop (𝓝 (νX 0)) := tendsto_const_nhds
  have huniq := tendsto_nhds_unique hνXconst htendsto
  have hval : (νX 0 : Measure (EuclideanSpace ℝ ι)) =
      (⟨multivariateGaussian 0 S, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :=
    congrArg _ huniq
  simpa [hνXdef] using hval

end SteinGate
