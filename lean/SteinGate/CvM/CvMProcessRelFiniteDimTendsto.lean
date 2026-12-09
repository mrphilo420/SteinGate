/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Step 6 of the outer-probability combinator: finite-dimensional convergence of `cvmProcessRel`

Part of the outer-probability weak-convergence combinator theorem for Obligation #11
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`).

This closes the core step-6 lemma: for any fixed `l0` and finite `J ⊆ CvMIndex d`, the
finite-dimensional law of `(cvmProcessRel l0 n j ·)_{j ∈ J}` under `cvmSampleMeasure d n`
converges weakly, as `n → ∞`, to the `J`-marginal of `cvmLimitProcessRel d l0` (the
`l0`-relativized Kolmogorov-extension Gaussian limit process).

The proof composes six previously-built ingredients:
* `tendsto_multivariateGaussian_edf_allCorners_infinitePi` — finite-dimensional CLT for the
  extended index set `insert l0 J`, instantiated against `Measure.infinitePi (fun _ => cvmP d)`.
* `continuous_euclidDiffMap`/`euclidDiffMap` — the continuous linear "subtract the `l0`
  coordinate" map, transported through via the continuous mapping theorem
  (`ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous`).
* `EuclideanSpace.equiv` — a second continuous-mapping-theorem transport, unwrapping the
  `EuclideanSpace` structure back to a plain function space.
* `cvmSampleMeasure_eq_infinitePi_map_restrict` — the finite/infinite sample-measure bridge.
* `cvmProcessRel_restrict_eq_sub`/`sum_finRange_eq_sum_range` — pure algebraic reindexing
  matching the finite-`n` sum formula to the infinite-sequence sum formula.
* `cvmLimitProcessRel_map_restrict` — identifying the limit side's marginal with
  `cvmLimitProcessRel`'s own `J`-restriction.

`measurable_rawVectorFormula` (`CvMExtendedIndexFDConvergence.lean`) supplies the raw
measurability witness needed to flatten the doubly-nested `ProbabilityMeasure.map` structure
produced by the two continuous-mapping-theorem transports down to the single-`Measure.map`
form the bridge/algebra lemmas are stated in.
-/
import Mathlib
import SteinGate.CvM.CvMExtendedIndexFDConvergence
import SteinGate.CvM.CvMEuclidDiffMap
import SteinGate.CvM.CvMProcessRelReindex
import SteinGate.CvM.CvMSampleMeasureInfinitePiBridge
import SteinGate.CvM.CvMLimitProcessRelMarginal

namespace SteinGate

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

/-- **Step 6 (finite-dimensional convergence).** For fixed `l0` and finite `J`, the law of
`(cvmProcessRel l0 n j ·)_{j ∈ J}` under `cvmSampleMeasure d n` converges weakly to the
`J`-marginal of `cvmLimitProcessRel d l0`. -/
theorem cvmProcessRel_finiteDim_tendsto (d : ℕ) [Nonempty (CvMIndex d)] (l0 : CvMIndex d)
    (J : Finset (CvMIndex d)) :
    Tendsto (fun n : ℕ => ProbabilityMeasure.map
        (⟨cvmSampleMeasure d n, inferInstance⟩ : ProbabilityMeasure (Fin n → (Fin d → ℝ)))
        (fun x : Fin n → (Fin d → ℝ) => fun j : J => cvmProcessRel l0 n (j : CvMIndex d) x))
      atTop
      (𝓝 (ProbabilityMeasure.map
        (⟨cvmLimitProcessRel d l0, inferInstance⟩ : ProbabilityMeasure (CvMIndex d → ℝ))
        J.restrict)) := by
  have H1 := tendsto_multivariateGaussian_edf_allCorners_infinitePi d l0 J
  have H2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ H1
    (continuous_euclidDiffMap l0 J)
  have H3 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ H2
    (EuclideanSpace.equiv (↥J) ℝ).continuous
  have hLHS : ∀ (n : ℕ) (ω : ℕ → (Fin d → ℝ)),
      (EuclideanSpace.equiv (↥J) ℝ) (euclidDiffMap l0 J
        ((EuclideanSpace.equiv (↥(insert l0 J)) ℝ).symm (fun j : ↥(insert l0 J) =>
          (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
            ((if cornerLe ((j : CvMIndex d)).1 (ω k) ((j : CvMIndex d)).pt then (1:ℝ) else 0)
              - cornerCdf ((j : CvMIndex d)).1 ((j : CvMIndex d)).pt)))))
      = fun j : J => cvmProcessRel l0 n (j : CvMIndex d) (fun i : Fin n => ω (i : ℕ)) := by
    intro n ω
    funext j
    unfold euclidDiffMap
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [cvmProcessRel_restrict_eq_sub]
  have hLHSmeas : ∀ n : ℕ, (Measure.infinitePi (fun _ : ℕ => cvmP d)).map
      (fun ω : ℕ → (Fin d → ℝ) => (EuclideanSpace.equiv (↥J) ℝ) (euclidDiffMap l0 J
        ((EuclideanSpace.equiv (↥(insert l0 J)) ℝ).symm (fun j : ↥(insert l0 J) =>
          (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
            ((if cornerLe ((j : CvMIndex d)).1 (ω k) ((j : CvMIndex d)).pt then (1:ℝ) else 0)
              - cornerCdf ((j : CvMIndex d)).1 ((j : CvMIndex d)).pt))))))
      = (cvmSampleMeasure d n).map (fun ω : Fin n → (Fin d → ℝ) => fun j : J =>
          cvmProcessRel l0 n (j : CvMIndex d) ω) := by
    intro n
    rw [show (fun ω : ℕ → (Fin d → ℝ) => (EuclideanSpace.equiv (↥J) ℝ) (euclidDiffMap l0 J
          ((EuclideanSpace.equiv (↥(insert l0 J)) ℝ).symm (fun j : ↥(insert l0 J) =>
            (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
              ((if cornerLe ((j : CvMIndex d)).1 (ω k) ((j : CvMIndex d)).pt then (1:ℝ) else 0)
                - cornerCdf ((j : CvMIndex d)).1 ((j : CvMIndex d)).pt))))))
        = fun ω : ℕ → (Fin d → ℝ) => fun j : J => cvmProcessRel l0 n (j : CvMIndex d)
            (fun i : Fin n => ω (i : ℕ)) from funext (hLHS n)]
    rw [cvmSampleMeasure_eq_infinitePi_map_restrict d n,
      Measure.map_map
        (measurable_pi_iff.mpr (fun j : J => cvmProcessRel_meas l0 n (j : CvMIndex d)))
        (measurable_pi_iff.mpr (fun i : Fin n => measurable_pi_apply (i : ℕ)))]
    rfl
  have hRHS : ∀ v : EuclideanSpace ℝ ↥(insert l0 J),
      (EuclideanSpace.equiv (↥J) ℝ) (euclidDiffMap l0 J v)
      = fun j : J => (EuclideanSpace.equiv (↥(insert l0 J)) ℝ) v
          ⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩
        - (EuclideanSpace.equiv (↥(insert l0 J)) ℝ) v ⟨l0, Finset.mem_insert_self l0 J⟩ := by
    intro v
    unfold euclidDiffMap
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hRHSmeas : (multivariateGaussian (0 : EuclideanSpace ℝ ↥(insert l0 J))
        (Matrix.of (fun j l => crossPairProb ((j : CvMIndex d)).1 ((l : CvMIndex d)).1
            ((j : CvMIndex d)).pt ((l : CvMIndex d)).pt
            - cornerCdf ((j : CvMIndex d)).1 ((j : CvMIndex d)).pt
              * cornerCdf ((l : CvMIndex d)).1 ((l : CvMIndex d)).pt))).map
        (fun v : EuclideanSpace ℝ ↥(insert l0 J) => (EuclideanSpace.equiv (↥J) ℝ) (euclidDiffMap l0 J v))
      = (cvmLimitProcessRel d l0).map (Finset.restrict J) := by
    rw [show (fun v : EuclideanSpace ℝ ↥(insert l0 J) =>
          (EuclideanSpace.equiv (↥J) ℝ) (euclidDiffMap l0 J v))
        = (fun v : EuclideanSpace ℝ ↥(insert l0 J) => fun j : J =>
            (EuclideanSpace.equiv (↥(insert l0 J)) ℝ) v ⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩
              - (EuclideanSpace.equiv (↥(insert l0 J)) ℝ) v ⟨l0, Finset.mem_insert_self l0 J⟩)
        from funext hRHS,
      show (fun v : EuclideanSpace ℝ ↥(insert l0 J) => fun j : J =>
          (EuclideanSpace.equiv (↥(insert l0 J)) ℝ) v ⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩
            - (EuclideanSpace.equiv (↥(insert l0 J)) ℝ) v ⟨l0, Finset.mem_insert_self l0 J⟩)
        = (fun w : (↥(insert l0 J) → ℝ) => fun j : J =>
            w ⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩ - w ⟨l0, Finset.mem_insert_self l0 J⟩)
          ∘ (EuclideanSpace.equiv (↥(insert l0 J)) ℝ) from rfl,
      ← Measure.map_map (by fun_prop) (EuclideanSpace.equiv (↥(insert l0 J)) ℝ).continuous.measurable]
    rw [show (multivariateGaussian (0 : EuclideanSpace ℝ ↥(insert l0 J))
          (Matrix.of (fun j l => crossPairProb ((j : CvMIndex d)).1 ((l : CvMIndex d)).1
              ((j : CvMIndex d)).pt ((l : CvMIndex d)).pt
              - cornerCdf ((j : CvMIndex d)).1 ((j : CvMIndex d)).pt
                * cornerCdf ((l : CvMIndex d)).1 ((l : CvMIndex d)).pt))).map
          (EuclideanSpace.equiv (↥(insert l0 J)) ℝ)
        = projectiveFamily d (insert l0 J) from rfl]
    exact (cvmLimitProcessRel_map_restrict l0 J).symm
  convert H3 using 2 with n
  · exact Subtype.ext ((((Measure.map_map (EuclideanSpace.equiv (↥J) ℝ).continuous.measurable
        (continuous_euclidDiffMap l0 J).measurable).trans
      (Measure.map_map
        ((EuclideanSpace.equiv (↥J) ℝ).continuous.measurable.comp
          (continuous_euclidDiffMap l0 J).measurable)
        (measurable_rawVectorFormula d l0 J n))).trans (hLHSmeas n)).symm)
  · exact Subtype.ext (((Measure.map_map (EuclideanSpace.equiv (↥J) ℝ).continuous.measurable
        (continuous_euclidDiffMap l0 J).measurable).trans hRHSmeas).symm)

end SteinGate
