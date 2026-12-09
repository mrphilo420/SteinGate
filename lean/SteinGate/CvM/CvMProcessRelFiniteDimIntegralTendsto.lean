/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Cylinder-function convergence: an integral form of step 6

`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md` §6
records that the full outer-probability combinator (arbitrary bounded sup-norm-uniformly-
continuous test functionals `h` on the whole path space `CvMIndex d → ℝ`) hit a genuine,
currently-unresolved obstruction at Step 7 (see that section for the full account). This file
records what *is* honestly provable right now: for any **cylinder** test function — bounded
continuous on a *finite*-dimensional restriction `J → ℝ` — Step 6's finite-dimensional
convergence (`cvmProcessRel_finiteDim_tendsto`, `CvMProcessRelFiniteDimTendsto.lean`) already
*is* weak convergence in the classical sense, so mathlib's own characterization of weak
convergence (`ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`) converts it directly into
integral convergence — no additional machinery, no axiom, one line.

This is a strictly weaker conclusion than the full `ℓ∞(CvMIndex d)` combinator (it only covers
test functions depending on finitely many coordinates), but it is a complete, honest,
zero-`sorry` result in its own right, and the natural stopping point given the Step 7
obstruction documented in the design doc.
-/
import Mathlib
import SteinGate.CvM.CvMProcessRelFiniteDimTendsto

namespace SteinGate

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BoundedContinuousFunction

/-- **Cylinder-function convergence.** For any bounded continuous `f` on the finite-dimensional
restriction `J → ℝ`, the expectation of `f` applied to `(cvmProcessRel l0 n j)_{j ∈ J}` under
`cvmSampleMeasure d n` converges to the expectation of `f` under the `J`-marginal of
`cvmLimitProcessRel d l0`. -/
theorem cvmProcessRel_finiteDim_integral_tendsto (d : ℕ) [Nonempty (CvMIndex d)]
    (l0 : CvMIndex d) (J : Finset (CvMIndex d)) (f : (J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂((ProbabilityMeasure.map
        (⟨cvmSampleMeasure d n, inferInstance⟩ : ProbabilityMeasure (Fin n → (Fin d → ℝ)))
        (fun x : Fin n → (Fin d → ℝ) => fun j : J => cvmProcessRel l0 n (j : CvMIndex d) x)
        : ProbabilityMeasure (J → ℝ)) : Measure (J → ℝ)))
      atTop
      (𝓝 (∫ x, f x ∂((ProbabilityMeasure.map
        (⟨cvmLimitProcessRel d l0, inferInstance⟩ : ProbabilityMeasure (CvMIndex d → ℝ))
        J.restrict
        : ProbabilityMeasure (J → ℝ)) : Measure (J → ℝ)))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (cvmProcessRel_finiteDim_tendsto d l0 J) f

end SteinGate
