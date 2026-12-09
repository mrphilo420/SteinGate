/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The exact double-cell-integral covariance formula (item 12.22b, closing)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.22b.

**What this closes.** `CvMStepHaarGaussianLaw.lean` identified `Cov[⟪e_a,Ĝ⟫,⟪e_b,Ĝ⟫]` as the
operator pairing `⟪cvmCovOperator μ e_a, e_b⟫`, deferring the *exact* closed double-integral
form `∬_{S_a×S_b} CvMCov dν dν` the ledger's spec asks for. This file supplies that rewriting,
unfolding `cvmCovOperator`'s definition (`cvmIntegralOperator μ f j = ∫ l, CvMCov j l · f l ∂μ`,
`CvMLimitSpectral.lean`) against the step basis's pointwise indicator values.

## Route

`⟪cvmCovOperator μ e_a, e_b⟫ = ∫ y in S_b, (cvmCovOperator μ e_a) y ∂μ`
(`L2.inner_indicatorConstLp_one`). Since `cvmCovOperator μ e_a =ᵐ[μ] cvmIntegralOperator μ (⇑e_a)`
(`MemLp.coeFn_toLp`), the outer integral rewrites (`setIntegral_congr_ae`) to
`∫ y in S_b, (∫ l, CvMCov y l · (⇑e_a) l ∂μ) ∂μ`. Since `⇑e_a =ᵐ[μ] S_a.indicator 1`
(`indicatorConstLp_coeFn`) — a *single* a.e. fact, independent of `y` — the inner integral
rewrites (`integral_congr_ae`, applied uniformly under the outer binder since the exceptional
null set doesn't depend on `y`) to `∫ l, CvMCov y l · S_a.indicator 1 l ∂μ`, which is exactly
`∫ l in S_a, CvMCov y l ∂μ` (`integral_indicator`, after collapsing the indicator-times-constant
pointwise). No genuinely new mathematics — just the coercion/Fubini bookkeeping deferred from
`CvMStepHaarGaussianLaw.lean`.

## What this closes

* **`cvmCovOperator_stepBasis_apply_eq_setIntegral`** — the single-cell unfolding:
  `(cvmCovOperator μ e_a) y =ᵐ[μ] ∫ x in S_a, CvMCov y x ∂μ` (as a function of `y`).
* **`cvmCovOperator_stepBasis_inner_eq_doubleIntegral`** — **the headline result**:
  `⟪cvmCovOperator μ e_a, e_b⟫ = ∫ y in S_b, ∫ x in S_a, CvMCov y x ∂μ ∂μ`, the exact
  double-cell integral the ledger's spec (`C_{AB}`) asks for.
-/
import Mathlib
import SteinGate.CvM.CvMStepHaarGaussianLaw

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Classical InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **`cvmCovOperator μ f` coerces (a.e.) to `cvmIntegralOperator μ (⇑f)`**, unpacking
`cvmCovOperator`'s definition through `LinearMap.mkContinuous`/`cvmCovOperatorToFun`. -/
theorem cvmCovOperator_coeFn_ae (f : Lp ℝ (2 : ENNReal) μ) :
    (⇑(cvmCovOperator μ f) : CvMIndex d → ℝ) =ᵐ[μ] cvmIntegralOperator μ (⇑f) :=
  MemLp.coeFn_toLp (memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable f) (integrable_of_Lp2 μ f))

/-- **The pointwise unfolding of `cvmIntegralOperator μ e_a`**: `cvmIntegralOperator μ (⇑e_a) y
= ∫ x in S_{K,a}, CvMCov y x ∂μ`, for every `y`. Collapses the indicator-times-constant inside
the defining integral (`cvmIntegralOperator μ f j = ∫ l, CvMCov j l · f l ∂μ`) against
`indicatorConstLp_coeFn`. -/
theorem cvmIntegralOperator_stepBasis_eq_setIntegral (K : ℕ)
    (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) (y : CvMIndex d) :
    cvmIntegralOperator μ (⇑(cvmStepBasis μ K a)) y =
      ∫ x in {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}, CvMCov y x ∂μ := by
  unfold cvmIntegralOperator cvmStepBasis
  have hind : (⇑(indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
      (measure_ne_top μ _) (1 : ℝ)) : CvMIndex d → ℝ) =ᵐ[μ]
      {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}.indicator fun _ => (1 : ℝ) :=
    indicatorConstLp_coeFn
  have hstep : ∫ l, CvMCov y l *
      (⇑(indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
        (measure_ne_top μ _) (1 : ℝ)) : CvMIndex d → ℝ) l ∂μ =
      ∫ l, CvMCov y l *
        {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}.indicator (fun _ => (1 : ℝ)) l
        ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hind] with l hl
    rw [hl]
  rw [hstep]
  have hcollapse : (fun l => CvMCov y l *
      {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}.indicator (fun _ => (1 : ℝ)) l) =
      {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}.indicator (fun l => CvMCov y l) := by
    funext l
    by_cases hl : l ∈ {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}
    · simp [hl]
    · simp [hl]
  rw [hcollapse, integral_indicator (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))]

/-- **The single-cell unfolding of `cvmCovOperator`**: `(cvmCovOperator μ e_a) y =ᵐ[μ] ∫ x in
S_{K,a}, CvMCov y x ∂μ`. -/
theorem cvmCovOperator_stepBasis_apply_eq_setIntegral (K : ℕ)
    (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    (⇑(cvmCovOperator μ (cvmStepBasis μ K a)) : CvMIndex d → ℝ) =ᵐ[μ]
      fun y => ∫ x in {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}, CvMCov y x ∂μ := by
  filter_upwards [cvmCovOperator_coeFn_ae μ (cvmStepBasis μ K a)] with y hy
  rw [hy, cvmIntegralOperator_stepBasis_eq_setIntegral]

/-- **The headline result: the exact double-cell-integral covariance formula.**
`⟪cvmCovOperator μ e_a, e_b⟫ = ∫ y in S_{K,b}, ∫ x in S_{K,a}, CvMCov y x ∂μ ∂μ` — the exact
double integral `C_{AB}` (up to the `1/√(ν(A)ν(B))` normalization, `CvMStepHaarGaussianLaw.
cvmStepCoord_cov_eq_operator_inner`) the ledger's spec asks for, in place of a grid-point kernel
evaluation. -/
theorem cvmCovOperator_stepBasis_inner_eq_doubleIntegral (K : ℕ)
    (a b : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    ⟪cvmCovOperator μ (cvmStepBasis μ K a), cvmStepBasis μ K b⟫_ℝ =
      ∫ y in {j : CvMIndex d | fixedRound (4 ^ K) j = (b : CvMIndex d)},
        ∫ x in {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}, CvMCov y x ∂μ ∂μ := by
  rw [real_inner_comm (cvmStepBasis μ K b) (cvmCovOperator μ (cvmStepBasis μ K a)), cvmStepBasis,
    L2.inner_indicatorConstLp_one (measurableSet_fixedRound_eq (4 ^ K) (b : CvMIndex d))
      (measure_ne_top μ _)]
  exact setIntegral_congr_ae (measurableSet_fixedRound_eq (4 ^ K) (b : CvMIndex d))
    ((cvmCovOperator_stepBasis_apply_eq_setIntegral μ K a).mono fun y hy _ => hy)

end SteinGate
