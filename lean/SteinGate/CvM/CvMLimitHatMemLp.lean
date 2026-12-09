/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# `MemLp (cvmLimitHatMeas G) 2 μ` almost everywhere

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (the
`prop:hilbert-clt` gap; `preprints/13_dependence_robust_cvm/lean_support_index.md`). This
file closes item 4 of the finer step-5 packaging plan: converting the a.e. finiteness of
the `ℝ≥0∞`-valued functional `cvmLimitQENNReal` (`CvMLimitQENNRealFiniteness.lean`) into
the genuine `MemLp` statement needed to view `cvmLimitHatMeas G` as an element of
`Lp ℝ 2 μ`.

## Route

`memLp_two_iff_integrable_sq` reduces `MemLp f 2 μ` (given `AEStronglyMeasurable f μ`) to
`Integrable (fun j => f j ^ 2) μ`. `AEStronglyMeasurable (cvmLimitHatMeas G) μ` is
immediate from the joint measurability `measurable_cvmLimitHatMeas_uncurry`
(`CvMLimitHatJointMeasurable.lean`), curried at `G`. For the finite-integral half,
`hasFiniteIntegral_iff_ofReal` (valid since `(cvmLimitHatMeas G ·) ^ 2 ≥ 0` everywhere)
identifies `HasFiniteIntegral` with exactly the lintegral defining `cvmLimitQENNReal`, so
`cvmLimitQENNReal_ae_lt_top` transfers directly — no new integrability argument needed.

## What this closes

* `cvmLimitHatMeas_measurable_eval` — for fixed `G`, `fun j => cvmLimitHatMeas G j` is
  measurable (curry `measurable_cvmLimitHatMeas_uncurry` at `G`).
* **`cvmLimitHatMeas_memLp_two`** — item 4: `∀ᵐ G ∂(cvmLimitProcess d), MemLp
  (cvmLimitHatMeas G) 2 μ`.

## What remains open

Item 5 of the finer plan: the total `cvmLimitHatLp` representative (zero off the a.e.-good
event) and its almost-sure coefficient identity, packaged in a follow-up file.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatJointMeasurable
import SteinGate.CvM.CvMLimitQENNRealFiniteness

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {d : ℕ}

/-- Fixing `G`, each level-`K` dyadic approximant `j ↦ cvmLimitApprox K G j` is measurable
in `j` alone — the same finite-range-expansion argument as `measurable_cvmLimitApprox_uncurry`
(`CvMLimitHatJointMeasurable.lean`), specialized to constant (rather than `G`-measurable)
coefficients `G a` at each of the finitely many net points. -/
theorem cvmLimitApprox_measurable_fixedG (K : ℕ) (G : CvMIndex d → ℝ) :
    Measurable (fun j : CvMIndex d => cvmLimitApprox K G j) := by
  simp_rw [cvmLimitApprox_eq_sum]
  refine Finset.measurable_sum _ (fun a _ => ?_)
  exact Measurable.ite (measurableSet_fixedRound_eq (4 ^ K) a) measurable_const measurable_const

/-- Fixing `G`, the level-set evaluation `j ↦ cvmLimitHatMeas G j` is measurable —
`Measurable.limsup` applied to the countable family `cvmLimitApprox_measurable_fixedG`. -/
theorem cvmLimitHatMeas_measurable_eval (G : CvMIndex d → ℝ) :
    Measurable (cvmLimitHatMeas G) :=
  Measurable.limsup (fun K => cvmLimitApprox_measurable_fixedG K G)

variable (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **Item 4: `MemLp (cvmLimitHatMeas G) 2 μ` almost everywhere.** The direct input for
item 5's total `Lp`-representative packaging. -/
theorem cvmLimitHatMeas_memLp_two {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d), MemLp (cvmLimitHatMeas G) 2 μ := by
  filter_upwards [cvmLimitQENNReal_ae_lt_top (hd := hd) μ] with G hG
  have hmeasG : Measurable (cvmLimitHatMeas G) := cvmLimitHatMeas_measurable_eval G
  have hae : AEStronglyMeasurable (cvmLimitHatMeas G) μ :=
    hmeasG.stronglyMeasurable.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hae]
  refine ⟨(hmeasG.pow_const 2).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun j => sq_nonneg _))]
  exact hG

end SteinGate
