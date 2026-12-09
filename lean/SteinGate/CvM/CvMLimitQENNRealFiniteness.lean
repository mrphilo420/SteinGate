/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# `Q(G) < ∞` almost everywhere, via an `ℝ≥0∞`-valued functional and Tonelli

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (the
`prop:hilbert-clt` gap; `preprints/13_dependence_robust_cvm/lean_support_index.md`). This
file closes item 3 of the finer step-5 packaging plan (per review): a.e. finiteness of the
squared `L²(μ)` norm of `cvmLimitHatMeas` (`CvMLimitHatJointMeasurable.lean`).

## Route

Lean's Bochner integral is defined even for non-integrable functions (typically returning
`0`), so the real-valued `cvmLimitQ` (`CvMLimitHatJointMeasurable.lean`) is not yet
certified as the genuine squared `L²`-norm — that would beg the question if used to prove
finiteness. Instead, per review, introduce an `ℝ≥0∞`-valued functional
`cvmLimitQENNReal μ G := ∫⁻ j, ENNReal.ofReal (cvmLimitHatMeas G j ^ 2) ∂μ` and apply
Tonelli **unconditionally** (no integrability hypothesis needed for `ℝ≥0∞`-valued
integrals): `E[Q₊(G)] = ∫ CvMCov(j,j) dμ(j) ≤ 1 < ∞`, hence `Q₊(G) < ∞` a.e. by Markov.
Only after `MemLp` is established from this (a later file) should `cvmLimitQENNReal` be
identified with the real-valued `cvmLimitQ`.

## What this closes

* `cvmLimitQENNReal` — the `ℝ≥0∞`-valued squared-`L²`-norm functional.
* `measurable_cvmLimitHatMeas_sq_uncurry`, `measurable_cvmLimitQENNReal` — joint and
  parameter measurability, directly from `measurable_cvmLimitHatMeas_uncurry`
  (`CvMLimitHatJointMeasurable.lean`) via `Measurable.lintegral_prod_right`.
* `cvmLimitHatMeas_sq_lintegral` — the fixed-`j` inner lintegral,
  `∫⁻ G, ofReal(cvmLimitHatMeas(G,j)²) ∂(cvmLimitProcess d) = ofReal(CvMCov(j,j))`, via
  `ofReal_integral_eq_lintegral_ofReal` applied to the real-valued second moment
  (`cvmLimitHatMeas_sq_integral`, `CvMLimitHatSecondMoment.lean`) — integrability
  transported along the a.e. identity `cvmLimitHatMeas G j = G j`
  (`cvmLimitHatMeas_eq_cvmLimitHat`, `cvmLimitHat_eq_eval`) from
  `cvmLimitProcess_memLp_eval j`'s own `MemLp.integrable_sq`.
* `cvmLimitQENNReal_lintegral` — **Tonelli**: `E[cvmLimitQENNReal μ G]
  = ∫⁻ j, ofReal(CvMCov(j,j)) ∂μ`, via `lintegral_lintegral_swap` (unconditional for
  `ℝ≥0∞`) combined with the inner lintegral identity.
* `cvmLimitQENNReal_lintegral_le_one` — the right side is `≤ 1`, from `CvMCov_abs_le_one`
  (`CvMIntegralOperatorLp.lean`) and `μ` a probability measure.
* **`cvmLimitQENNReal_ae_lt_top`** — `∀ᵐ G ∂(cvmLimitProcess d), cvmLimitQENNReal μ G < ∞`,
  via `MeasureTheory.ae_lt_top` (Markov). The direct input item 4's `MemLp 2` theorem
  needs.

## What remains open

Items 4–5 of the finer plan: converting `cvmLimitQENNReal_ae_lt_top` into
`∀ᵐ G, MemLp (cvmLimitHatMeas G) 2 μ`, and the total `cvmLimitHatLp` packaging (zero off
the a.e.-good event) with its a.e. coefficient identity.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatSecondMoment
import SteinGate.CvM.CvMIntegralOperatorLp

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {d : ℕ}

/-- **`Q(G)`, `ℝ≥0∞`-valued**: the squared `L²(μ)` norm of `cvmLimitHatMeas G`, computed as
a lower Lebesgue integral so Tonelli applies with no prior integrability assumption. -/
noncomputable def cvmLimitQENNReal (μ : Measure (CvMIndex d)) (G : CvMIndex d → ℝ) : ℝ≥0∞ :=
  ∫⁻ j, ENNReal.ofReal ((cvmLimitHatMeas G j) ^ 2) ∂μ

theorem measurable_cvmLimitHatMeas_sq_uncurry :
    Measurable (fun p : (CvMIndex d → ℝ) × CvMIndex d =>
      ENNReal.ofReal ((cvmLimitHatMeas p.1 p.2) ^ 2)) :=
  (measurable_cvmLimitHatMeas_uncurry.pow_const 2).ennreal_ofReal

theorem measurable_cvmLimitQENNReal (μ : Measure (CvMIndex d)) [SFinite μ] :
    Measurable (cvmLimitQENNReal μ) :=
  Measurable.lintegral_prod_right measurable_cvmLimitHatMeas_sq_uncurry

variable [Nonempty (CvMIndex d)]

/-- The fixed-`j` inner lintegral: `E[ofReal(cvmLimitHatMeas(G,j)²)] = ofReal(CvMCov(j,j))`. -/
theorem cvmLimitHatMeas_sq_lintegral {hd : 1 ≤ d} (j : CvMIndex d) :
    ∫⁻ G : CvMIndex d → ℝ, ENNReal.ofReal ((cvmLimitHatMeas G j) ^ 2)
      ∂(cvmLimitProcess d) = ENNReal.ofReal (CvMCov j j) := by
  have hae : (fun G : CvMIndex d → ℝ => (cvmLimitHatMeas G j) ^ 2)
      =ᵐ[cvmLimitProcess d] fun G : CvMIndex d → ℝ => (G j) ^ 2 := by
    filter_upwards [cvmLimitHatMeas_eq_cvmLimitHat (hd := hd), cvmLimitHat_eq_eval (hd := hd) j]
      with G h1 h2
    rw [h1 j, h2]
  have hint : Integrable (fun G : CvMIndex d → ℝ => (cvmLimitHatMeas G j) ^ 2)
      (cvmLimitProcess d) :=
    Integrable.congr ((cvmLimitProcess_memLp_eval j).integrable_sq) hae.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun G => sq_nonneg _))]
  rw [cvmLimitHatMeas_sq_integral (hd := hd) j]

/-- **Tonelli**: `E[cvmLimitQENNReal μ G] = ∫⁻ j, ofReal(CvMCov(j,j)) ∂μ`. Unconditional —
no integrability assumption needed for `ℝ≥0∞`-valued integrals. -/
theorem cvmLimitQENNReal_lintegral {hd : 1 ≤ d} (μ : Measure (CvMIndex d)) [SFinite μ] :
    ∫⁻ G, cvmLimitQENNReal μ G ∂(cvmLimitProcess d) = ∫⁻ j, ENNReal.ofReal (CvMCov j j) ∂μ := by
  unfold cvmLimitQENNReal
  rw [lintegral_lintegral_swap measurable_cvmLimitHatMeas_sq_uncurry.aemeasurable]
  exact lintegral_congr (fun j => cvmLimitHatMeas_sq_lintegral (hd := hd) j)

/-- The trace bound: `E[cvmLimitQENNReal μ G] ≤ 1`. -/
theorem cvmLimitQENNReal_lintegral_le_one {hd : 1 ≤ d} (μ : Measure (CvMIndex d))
    [IsProbabilityMeasure μ] :
    ∫⁻ G, cvmLimitQENNReal μ G ∂(cvmLimitProcess d) ≤ 1 := by
  rw [cvmLimitQENNReal_lintegral (hd := hd) μ]
  calc ∫⁻ j, ENNReal.ofReal (CvMCov j j) ∂μ
      ≤ ∫⁻ _j : CvMIndex d, 1 ∂μ := by
        apply lintegral_mono
        intro j
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_of_abs_le (CvMCov_abs_le_one j j))
    _ = 1 := by simp

/-- **Item 3: a.e. finiteness of `Q₊(G)`.** The direct input for item 4's `MemLp 2`
theorem. -/
theorem cvmLimitQENNReal_ae_lt_top {hd : 1 ≤ d} (μ : Measure (CvMIndex d))
    [IsProbabilityMeasure μ] :
    ∀ᵐ G ∂(cvmLimitProcess d), cvmLimitQENNReal μ G < ∞ := by
  apply ae_lt_top (measurable_cvmLimitQENNReal μ)
  exact (lt_of_le_of_lt (cvmLimitQENNReal_lintegral_le_one (hd := hd) μ) ENNReal.one_lt_top).ne

end SteinGate
