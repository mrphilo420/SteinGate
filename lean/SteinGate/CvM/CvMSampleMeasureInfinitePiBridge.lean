/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `cvmSampleMeasure d n` is the law of the first `n` coordinates of an infinite iid sequence

A genuine gap found while starting step 6 of the outer-probability combinator theorem's proof
strategy (`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`,
§3.5): `tendsto_multivariateGaussian_edf_allCorners` (`GeneralDCvMGaussianLimitAllCorners.lean`)
and its predecessor `tendsto_multivariateGaussian_edf` (`GeneralDCvMGaussianLimitVector.lean`)
are stated for an **infinite** iid sequence `X : ℕ → Ω → Fin d → ℝ` on a single fixed `(Ω, P)`,
using its first `n` terms — *not* for `cvmSampleMeasure d n := Measure.pi (fun _ : Fin n =>
cvmP d)`, the **fresh, independent `n`-fold product space per `n`** that
`cvmProcessRel`/`cvmPathNet`/Step H all actually use. Nothing in the tree bridges these two
formalization choices before this file — `tendsto_multivariateGaussian_edf_allCorners` is never
instantiated against any concrete `(Ω, P, X)` anywhere else in the repo.

This file supplies the bridge: `cvmSampleMeasure d n` equals the pushforward of
`Measure.infinitePi (fun _ : ℕ => cvmP d)` (the infinite iid product measure, mathlib
`Mathlib.Probability.ProductMeasure`) under restriction to the first `n` coordinates. Since
`Tendsto` of a sequence of `ProbabilityMeasure`s only depends on the *law* at each `n`, this lets
`tendsto_multivariateGaussian_edf_allCorners`'s conclusion (once instantiated against the
infinite-sequence coordinate projections) transfer to statements about `cvmSampleMeasure d n`
directly.

Proved via `Measure.infinitePi_map_restrict` (restricting the infinite product measure to a
`Finset.range n`-indexed sub-product gives the ordinary finite product measure) composed with
a `Fin n ≃ ↥(Finset.range n)` reindexing (`MeasurableEquiv.piCongrLeft` +
`Measure.pi_map_piCongrLeft`) to match `cvmSampleMeasure d n`'s literal `Fin n` indexing.
-/
import Mathlib
import SteinGate.CvM.CvMBernsteinIncrement

namespace SteinGate

open MeasureTheory

/-- **`cvmSampleMeasure d n` is the law of the first `n` coordinates of an infinite iid
`cvmP d` sequence.** The bridge step 6 of the outer-probability combinator design needs to
connect `tendsto_multivariateGaussian_edf_allCorners`'s infinite-sequence framework to the
finite-`n`-fresh-product framework `cvmProcessRel`/`cvmSampleMeasure` use. -/
theorem cvmSampleMeasure_eq_infinitePi_map_restrict (d n : ℕ) :
    cvmSampleMeasure d n =
      (Measure.infinitePi (fun _ : ℕ => cvmP d)).map
        (fun ω : ℕ → (Fin d → ℝ) => fun i : Fin n => ω (i : ℕ)) := by
  set e : Fin n ≃ (Finset.range n : Finset ℕ) :=
    ⟨fun i => ⟨(i : ℕ), Finset.mem_range.mpr i.isLt⟩, fun j => ⟨(j : ℕ), Finset.mem_range.mp j.2⟩,
      fun i => by ext; simp, fun j => by ext; simp⟩ with hedef
  have hrestrict_eq : (fun ω : ℕ → (Fin d → ℝ) => fun i : Fin n => ω (i : ℕ))
      = (MeasurableEquiv.piCongrLeft (fun _ : (Finset.range n : Finset ℕ) => Fin d → ℝ) e).symm
        ∘ (Finset.range n).restrict := by
    funext ω
    funext i
    set y : ↥(Finset.range n) → (Fin d → ℝ) := (Finset.range n).restrict ω with hydef
    have key := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : (Finset.range n : Finset ℕ) => Fin d → ℝ)
      e ((MeasurableEquiv.piCongrLeft (fun _ : (Finset.range n : Finset ℕ) => Fin d → ℝ) e).symm y) i
    rw [MeasurableEquiv.apply_symm_apply] at key
    rw [Function.comp_apply, ← key, hydef]
    simp [Finset.restrict, hedef]
  set F := MeasurableEquiv.piCongrLeft (fun _ : (Finset.range n : Finset ℕ) => Fin d → ℝ) e
    with hFdef
  have step1 : (Measure.infinitePi (fun _ : ℕ => cvmP d)).map (F.symm ∘ (Finset.range n).restrict)
      = ((Measure.infinitePi (fun _ : ℕ => cvmP d)).map (Finset.range n).restrict).map F.symm :=
    (Measure.map_map F.symm.measurable (Finset.measurable_restrict (Finset.range n))).symm
  have step2 : ((Measure.infinitePi (fun _ : ℕ => cvmP d)).map (Finset.range n).restrict).map F.symm
      = (Measure.pi fun i : (Finset.range n : Finset ℕ) => cvmP d).map F.symm := by
    rw [Measure.infinitePi_map_restrict]
  have hpi : (Measure.pi fun _ : Fin n => cvmP d).map F
      = Measure.pi fun _ : (Finset.range n : Finset ℕ) => cvmP d := by
    have := Measure.pi_map_piCongrLeft (β := fun _ : (Finset.range n : Finset ℕ) => Fin d → ℝ)
      (μ := fun _ : (Finset.range n : Finset ℕ) => cvmP d) e
    simpa [hFdef] using this
  have step3 : (Measure.pi fun i : (Finset.range n : Finset ℕ) => cvmP d).map F.symm
      = cvmSampleMeasure d n := by
    rw [← hpi, Measure.map_map F.symm.measurable F.measurable]
    simp
    rfl
  rw [hrestrict_eq, step1, step2, step3]

end SteinGate
