/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `tendsto_multivariateGaussian_edf_allCorners` instantiated against the infinite iid sequence

Part of step 6 of the outer-probability combinator theorem's proof strategy
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`, §3.5):
`tendsto_multivariateGaussian_edf_allCorners` (`GeneralDCvMGaussianLimitAllCorners.lean`) is
stated for an *abstract* infinite iid sequence `X : ℕ → Ω → Fin d → ℝ`. This file supplies the
concrete instantiation this project needs — the coordinate projections of
`Measure.infinitePi (fun _ : ℕ => cvmP d)` (mathlib's infinite iid product measure,
`Mathlib.Probability.ProductMeasure`) — discharging the three hypotheses (`hXm`, `hXlaw`,
`hXindep`) via `Measure.infinitePi_map_eval` (the marginal law of a coordinate projection is the
factor measure) and `iIndepFun_infinitePi` (coordinate projections of an `infinitePi` measure
are independent), both confirmed present in mathlib.

Combined with `CvMSampleMeasureInfinitePiBridge.lean`'s law-equality
(`cvmSampleMeasure_eq_infinitePi_map_restrict`), this is the bridge needed to transport
`tendsto_multivariateGaussian_edf_allCorners`'s conclusion onto `cvmSampleMeasure`-based
statements. Extending the index set by `l0` (via the `insert l0 J` index used here) is what lets
a later step (the difference/continuous-mapping-theorem transport, not yet built) recover the
`l0`-relativized finite-dimensional convergence `cvmProcessRel`/`cvmPathNet` actually need.
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.CvM.GeneralDCvMGaussianLimitAllCorners
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily
import SteinGate.CvM.CvMBernsteinIncrement

namespace SteinGate

open MeasureTheory Filter ProbabilityTheory SteinGate
open scoped Topology

/-- Measurability of the corner-`c` sample-side indicator at a fixed evaluation point.
`GeneralDCvMGaussianLimitAllCorners.lean`'s own copy of this fact is `private`, hence file-scoped
and not callable here — duplicated following this project's own established convention for this
exact situation (see that file's docstring: "Part K's private lemma, duplicated here since
`private` is file-scoped"). -/
private lemma cornerLe_indicator_measurable_dup {d : ℕ} (c : Corner d) (pt : Fin d → ℝ) :
    Measurable (fun a : Fin d → ℝ => if cornerLe c a pt then (1:ℝ) else 0) := by
  have hset_eq : {a : Fin d → ℝ | cornerLe c a pt}
      = Set.pi Set.univ (fun k => if c k then Set.Ici (pt k) else Set.Iic (pt k)) := by
    ext a
    unfold cornerLe
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h k
      have hk := h k
      by_cases hck : c k
      · simpa [hck, Set.mem_Ici] using hk
      · simpa [hck, Set.mem_Iic] using hk
    · intro h k
      have hk := h k
      by_cases hck : c k
      · simpa [hck, Set.mem_Ici] using hk
      · simpa [hck, Set.mem_Iic] using hk
  have hsetmeas : MeasurableSet {a : Fin d → ℝ | cornerLe c a pt} := by
    rw [hset_eq]
    refine MeasurableSet.pi Set.countable_univ (fun k _ => ?_)
    split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic]
  have hindeq : (fun a : Fin d → ℝ => if cornerLe c a pt then (1:ℝ) else 0)
      = Set.indicator {a | cornerLe c a pt} (fun _ => (1:ℝ)) := by
    funext a; simp [Set.indicator_apply]
  rw [hindeq]
  exact measurable_const.indicator hsetmeas

/-- Measurability of the raw `insert l0 J`-indexed vector formula (as a function of the infinite
sample sequence `ω : ℕ → (Fin d → ℝ)`), extracted so downstream files (the step-6 final assembly)
can invoke it directly instead of re-deriving it or re-duplicating `cornerLe_indicator_measurable_dup`
a further time. -/
lemma measurable_rawVectorFormula (d : ℕ) (l0 : CvMIndex d) (J : Finset (CvMIndex d)) (n : ℕ) :
    Measurable (fun ω : ℕ → (Fin d → ℝ) => (EuclideanSpace.equiv ↥(insert l0 J) ℝ).symm
      (fun j : ↥(insert l0 J) => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
        ((if cornerLe ((j : CvMIndex d)).1 (ω k) ((j : CvMIndex d)).pt then (1:ℝ) else 0)
          - cornerCdf ((j : CvMIndex d)).1 ((j : CvMIndex d)).pt)))) := by
  apply (EuclideanSpace.equiv ↥(insert l0 J) ℝ).symm.continuous.measurable.comp
  apply measurable_pi_lambda
  intro j
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact Measurable.sub
    ((cornerLe_indicator_measurable_dup (((j : CvMIndex d)).1) (((j : CvMIndex d)).pt)).comp
      (measurable_pi_apply k))
    measurable_const

/-- **The three `tendsto_multivariateGaussian_edf_allCorners` hypotheses, discharged for the
infinite iid `cvmP d` sequence's coordinate projections.** Packaged as a `have`-producing
tactic block rather than separate named lemmas since the resulting `Tendsto` fact's exact
`ProbabilityMeasure`-wrapped type is unwieldy to restate (it involves the `private`
`vec_measurable_allCorners`'s own measurability proof internally) — callers should use this via
`tendsto_multivariateGaussian_edf_allCorners_infinitePi` directly rather than trying to name the
intermediate hypotheses. -/
theorem tendsto_multivariateGaussian_edf_allCorners_infinitePi (d : ℕ) (l0 : CvMIndex d)
    (J : Finset (CvMIndex d)) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ↥(insert l0 J)))
      (fun n : ℕ => (⟨(Measure.infinitePi (fun _ : ℕ => cvmP d)).map
          (fun ω : ℕ → (Fin d → ℝ) => (EuclideanSpace.equiv ↥(insert l0 J) ℝ).symm
            (fun j : ↥(insert l0 J) => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
              ((if cornerLe ((j : CvMIndex d)).1 (ω k) ((j : CvMIndex d)).pt then (1:ℝ) else 0)
                - cornerCdf ((j : CvMIndex d)).1 ((j : CvMIndex d)).pt)))),
          Measure.isProbabilityMeasure_map (Measurable.aemeasurable (by
            apply (EuclideanSpace.equiv ↥(insert l0 J) ℝ).symm.continuous.measurable.comp
            apply measurable_pi_lambda
            intro j
            apply Measurable.const_mul
            apply Finset.measurable_sum
            intro k _
            exact Measurable.sub
              ((cornerLe_indicator_measurable_dup (((j : CvMIndex d)).1) (((j : CvMIndex d)).pt)).comp
                (measurable_pi_apply k))
              measurable_const))⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ↥(insert l0 J))))
      atTop
      (𝓝 (⟨multivariateGaussian 0
        (Matrix.of (fun j l => crossPairProb ((j : CvMIndex d)).1 ((l : CvMIndex d)).1
            ((j : CvMIndex d)).pt ((l : CvMIndex d)).pt
            - cornerCdf ((j : CvMIndex d)).1 ((j : CvMIndex d)).pt
              * cornerCdf ((l : CvMIndex d)).1 ((l : CvMIndex d)).pt)),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ↥(insert l0 J)))) := by
  have hXm : ∀ k : ℕ, Measurable (fun ω : ℕ → (Fin d → ℝ) => ω k) := fun k => measurable_pi_apply k
  have hXlaw : ∀ k : ℕ, HasLaw (fun ω : ℕ → (Fin d → ℝ) => ω k)
      ((volume : Measure (Fin d → ℝ)).restrict (unitCube d))
      (Measure.infinitePi (fun _ : ℕ => cvmP d)) := fun k =>
    ⟨(hXm k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ => cvmP d) k⟩
  have hXindep : iIndepFun (fun k : ℕ => fun ω : ℕ → (Fin d → ℝ) => ω k)
      (Measure.infinitePi (fun _ : ℕ => cvmP d)) :=
    iIndepFun_infinitePi (Ω := fun _ : ℕ => (Fin d → ℝ)) (X := fun _ => id)
      (fun _ => measurable_id)
  exact tendsto_multivariateGaussian_edf_allCorners
    (Ω := ℕ → (Fin d → ℝ)) (fun (k : ℕ) (ω : ℕ → (Fin d → ℝ)) => ω k) hXm hXlaw hXindep
    (fun j : ↥(insert l0 J) => (j : CvMIndex d).1) (fun j : ↥(insert l0 J) => (j : CvMIndex d).pt)
    (fun j k => (j : CvMIndex d).pt_mem k)

end SteinGate
