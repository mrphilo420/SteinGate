/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12 tightness: the quadrant process is a corner component of the CvM process

**Plan-id:** paper 12 (`preprints/12_bivariate_independence_cvm`), "P12 asymptotic null law",
slice 2: *asymptotic equicontinuity / tightness of the quadrant-indexed joint-EDF process*.

## The identification

The bivariate quadrant indicator at `(x,y)` is the `c0` (all-low) corner indicator of the
general-`d` CvM index at `d = 2`:

`cvmInd (quadrantIndex x y) a = jointIndicator x y (a 0, a 1)`,

and `cornerCdf (quadrantIndex x y) = x * y`. Hence the quadrant process
`Z_n(x,y) = √n (Ĥ_n(x,y) − x y)` is the `c0`-corner component of the existing
corner-indexed process `cvmProcessRel` / `cvmRawProcess` on `CvMIndex 2`.

## What this closes

`quadrantOscillation_asymptoticEquicontinuity`: for every `t > 0`, `η > 0` there are `δ > 0`
and `N` such that, for all `n ≥ N`, the `cvmSampleMeasure 2 n`-probability that the quadrant
oscillation over `cvmDist`-close index pairs exceeds `t` is at most `η`.

The proof is a **reduction, not new chaining**. The full `CvMIndex 2` oscillation modulus
already has asymptotic equicontinuity (`cvmOscillationModulus_asymptoticEquicontinuity`, the
General-`d` CvM Step H theorem). The quadrant pairs are a subset of all `CvMIndex 2` pairs, so
the quadrant oscillation is bounded by the full modulus; the event inclusion plus
`measure_mono` transfers the bound.

## Honest scope

This closes the analytic tightness content in the CvM representation: an i.i.d.
`Fin 2 → ℝ` sample with law `cvmP 2 = Uniform([0,1]^2)`. The P12 paper's sample is
`Fin n → ℝ × ℝ` with law `unitSquareMeasure`; it is the same experiment under the
measure-preserving equivalence `(Fin 2 → ℝ) ≃ ℝ × ℝ`, `a ↦ (a 0, a 1)`. The transport of the
statement across that equivalence, and the KL/weighted-χ² expansion, remain separate
bookkeeping/spectral tasks. `cvmProcessRel (lStar 2)` equals the raw process a.s. on cube
samples (`cvmProcessRel_lStar_eq_cvmRawProcess_of_inCube`), so the raw P12 process inherits
the same modulus.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMCovariance
import SteinGate.CvM.CvMAsymptoticEquicontinuity
import SteinGate.CvM.CvMRawProcess

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The `CvMIndex 2` index for the quadrant threshold `(x,y)`: the all-low corner `c0` and
the point `![x,y]`. -/
def quadrantIndex (x y : Set.Icc (0 : ℝ) 1) : CvMIndex 2 :=
  (c0 2, ![x, y])

@[simp] theorem quadrantIndex_fst (x y : Set.Icc (0 : ℝ) 1) :
    (quadrantIndex x y).1 = c0 2 := rfl

/-- The threshold vector `(x,y)` as a function `Fin 2 → ℝ`. -/
def quadrantPoint (x y : Set.Icc (0 : ℝ) 1) : Fin 2 → ℝ :=
  fun k => ((![x, y] k : Set.Icc (0 : ℝ) 1) : ℝ)

/-- **The quadrant indicator is the `c0` corner indicator.** -/
theorem cvmInd_quadrantIndex (x y : Set.Icc (0 : ℝ) 1) (a : Fin 2 → ℝ) :
    cvmInd (quadrantIndex x y) a = jointIndicator (x : ℝ) (y : ℝ) (a 0, a 1) := by
  change (if cornerLe (c0 2) a (quadrantPoint x y) then (1 : ℝ) else 0)
    = jointIndicator (x : ℝ) (y : ℝ) (a 0, a 1)
  rw [← jointIndicator_eq_cornerLe_c0 (quadrantPoint x y) a]
  simp [quadrantPoint]

/-- **The quadrant population mean is the `c0` corner CDF**, i.e. `x * y`. -/
theorem cornerCdf_quadrantIndex (x y : Set.Icc (0 : ℝ) 1) :
    cornerCdf (quadrantIndex x y).1 (quadrantIndex x y).pt = (x : ℝ) * (y : ℝ) := by
  change cornerCdf (c0 2) (quadrantPoint x y) = (x : ℝ) * (y : ℝ)
  rw [cornerCdf_c0_two]
  simp [quadrantPoint]

/-- The quadrant oscillation: the sup of the `cvmProcessRel` differences over quadrant
indices whose `cvmDist` is below `δ`. -/
noncomputable def quadrantOscillation {n : ℕ} (δ : ℝ) (ω : Fin n → (Fin 2 → ℝ)) : ℝ :=
  sSup {x : ℝ | ∃ p q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
    cvmDist (quadrantIndex p.1 p.2) (quadrantIndex q.1 q.2) < δ ∧
    x = |cvmProcessRel (lStar 2) n (quadrantIndex p.1 p.2) ω
        - cvmProcessRel (lStar 2) n (quadrantIndex q.1 q.2) ω|}

/-- **The quadrant oscillation is bounded by the full `CvMIndex 2` oscillation modulus.**
The quadrant pairs form a subset of all `CvMIndex 2` pairs, so the `sSup` can only decrease. -/
theorem quadrantOscillation_le_cvmOscillationModulus {n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (ω : Fin n → (Fin 2 → ℝ)) :
    quadrantOscillation (n := n) δ ω ≤ cvmOscillationModulus (lStar 2) δ hδ.le ω := by
  unfold quadrantOscillation
  apply csSup_le
  · refine ⟨0, ?_⟩
    refine ⟨(⟨0, by norm_num⟩, ⟨0, by norm_num⟩),
      (⟨0, by norm_num⟩, ⟨0, by norm_num⟩), ?_, ?_⟩
    · simpa using hδ
    · simp
  · rintro x ⟨p, q, hpq, rfl⟩
    exact le_csSup (cvmOscillationModulus_bddAbove (lStar 2) δ hδ.le ω)
      ⟨quadrantIndex p.1 p.2, quadrantIndex q.1 q.2, hpq, rfl⟩

/-- **Asymptotic equicontinuity of the quadrant process.** For every `t > 0` and `η > 0`,
there are `δ > 0` and `N` such that for all `n ≥ N` the `cvmSampleMeasure 2 n`-probability
that the quadrant oscillation exceeds `t` is at most `η`.

This is a corollary of the General-`d` CvM Step H theorem
`cvmOscillationModulus_asymptoticEquicontinuity` at `d = 2`, restricted to the `c0` corner. -/
theorem quadrantOscillation_asymptoticEquicontinuity (t : ℝ) (ht : 0 < t) (η : ℝ)
    (hη : 0 < η) :
    ∃ (δ : ℝ) (_hδ : 0 < δ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      (cvmSampleMeasure 2 n) {ω | t < quadrantOscillation (n := n) δ ω}
        ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, N, hN⟩ :=
    cvmOscillationModulus_asymptoticEquicontinuity (d := 2) (by norm_num) (lStar 2) t ht η hη
  refine ⟨δ, hδ, N, fun n hn => ?_⟩
  refine le_trans (measure_mono ?_) (hN n hn)
  intro ω hω
  exact lt_of_lt_of_le hω (quadrantOscillation_le_cvmOscillationModulus δ hδ ω)

end SteinGate
