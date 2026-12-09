/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP5 closed: the CvM covariance operator as a `ContinuousLinearMap` on `L²(μ)`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 5
(`OPEN_OBLIGATIONS.md` Obligation #13). Closes the last open item of WP5's "construct
`cvmCovOperator : L2 μ →L[ℝ] L2 μ`" deliverable, building on `CvMIntegralOperatorLp.lean`
(the deterministic `|CvMCov j l| ≤ 1` bound) and `CvMCovOperatorMeasurable.lean` (joint
measurability, the pointwise `L¹` bound, and `MemLp` of `cvmIntegralOperator μ f`).

## Construction

* `cvmCovOperatorToFun μ f := (memLp_cvmIntegralOperator …).toLp (cvmIntegralOperator μ ⇑f)`
  — the raw assignment, well-defined on `Lp` equivalence classes because
  `cvmIntegralOperator μ` applied to a.e.-equal inputs gives *exactly* equal outputs
  (`integral_congr_ae` composed pointwise in `j` — the integral itself doesn't see null
  sets, so no genuine a.e.-reasoning survives past this one step).
* `cvmCovOperatorToFun_add` / `cvmCovOperatorToFun_smul` — linearity. The proof pattern in
  both: (1) get an *exact* (`funext`, not `=ᵐ`) equality of the raw functions via
  `Lp.coeFn_add`/`Lp.coeFn_smul` + `integral_congr_ae` + linearity of the Bochner integral
  (`integral_add`/`integral_const_mul`); (2) `MemLp.toLp_congr` to move that equality across
  the dependent `toLp` (a plain `rw` fails here — "motive is not type correct" — because the
  `MemLp` proof term is itself indexed by the raw function); (3) `MemLp.toLp_add` /
  `MemLp.toLp_const_smul` to distribute `toLp` over the sum/scalar.
* `cvmCovOperatorLM : L2 μ →ₗ[ℝ] L2 μ` — the bare `LinearMap` structure.
* `eLpNorm_cvmIntegralOperator_le` / `norm_cvmCovOperatorToFun_le` — the operator-norm bound
  `‖cvmCovOperatorToFun μ f‖ ≤ ‖f‖`, chaining: `eLpNorm_le_of_ae_bound` (bounded ⟹ `eLpNorm`
  bounded by the constant, on a mass-`1` measure) at the constant `C = ‖f‖_{L¹(μ)}`;
  `ofReal_integral_norm_eq_lintegral_enorm` + `eLpNorm_one_eq_lintegral_enorm` to identify
  that constant with `eLpNorm f 1 μ`; `eLpNorm_le_eLpNorm_of_exponent_le` (probability-measure
  `Lᵖ`-nesting at `1 ≤ 2`) to bound `eLpNorm f 1 μ ≤ eLpNorm f 2 μ`.
* `cvmCovOperator : L2 μ →L[ℝ] L2 μ` — `LinearMap.mkContinuous (cvmCovOperatorLM μ) 1 …`,
  the headline WP5 deliverable.

All declarations verified via `lake build` and `#print axioms` (`propext, Classical.choice,
Quot.sound` only, no `sorryAx`).

## What remains open

Self-adjointness (`⟪cvmCovOperator μ f, g⟫ = ⟪f, cvmCovOperator μ g⟫` — a Fubini swap using
`CvMCov j l = CvMCov l j`, now that joint measurability makes Fubini applicable),
positivity (the `⟪T f, f⟫ ≥ 0` feature-function argument from the original work-package
write-up), and compactness are not attempted here — the plan's own recommendation is to
finish these next, in that order, before touching WP6.

## Roadmap
* `measurable_CvMCov_fst`, `integrable_cvmCov_mul` — ✔ per-`j` integrability of the kernel
  times an integrable function
* `cvmCovOperatorToFun`, `cvmCovOperatorToFun_add`, `cvmCovOperatorToFun_smul` — ✔
* `cvmCovOperatorLM` — ✔ the bare `LinearMap`
* `eLpNorm_cvmIntegralOperator_le`, `norm_cvmCovOperatorToFun_le` — ✔ the norm bound
* `cvmCovOperator` — ✔ the `ContinuousLinearMap`, WP5's headline deliverable
* self-adjointness, positivity, compactness — ✗ open, next
-/
import Mathlib
import SteinGate.CvM.CvMCovOperatorMeasurable

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- `CvMCov j` is measurable in its second argument, for fixed `j` — a specialization of the
joint `measurable_CvMCov`. -/
theorem measurable_CvMCov_fst (j : CvMIndex d) : Measurable (fun l : CvMIndex d => CvMCov j l) :=
  measurable_CvMCov.comp measurable_prodMk_left

omit [IsProbabilityMeasure μ] in
/-- `CvMCov j l * f l` is integrable in `l` whenever `f` is, since `|CvMCov j l| ≤ 1`
dominates it by `|f l|`. -/
theorem integrable_cvmCov_mul (j : CvMIndex d) {f : CvMIndex d → ℝ} (hfi : Integrable f μ) :
    Integrable (fun l => CvMCov j l * f l) μ := by
  apply (hfi.abs).mono' ((measurable_CvMCov_fst j).aestronglyMeasurable.mul hfi.1)
  filter_upwards with l
  calc ‖CvMCov j l * f l‖ = |CvMCov j l| * |f l| := by rw [Real.norm_eq_abs, abs_mul]
    _ ≤ 1 * |f l| := mul_le_mul_of_nonneg_right (CvMCov_abs_le_one j l) (abs_nonneg _)
    _ = |f l| := one_mul _

theorem integrable_of_Lp2 (f : Lp ℝ (2 : ENNReal) μ) : Integrable (⇑f) μ :=
  (Lp.memLp f).integrable (by norm_num)

/-- The raw action of the CvM covariance operator on `L²(μ)`, before packaging as a
`ContinuousLinearMap`. -/
noncomputable def cvmCovOperatorToFun (f : Lp ℝ (2 : ENNReal) μ) : Lp ℝ (2 : ENNReal) μ :=
  (memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable f) (integrable_of_Lp2 μ f)).toLp
    (cvmIntegralOperator μ (⇑f))

theorem cvmCovOperatorToFun_add (f g : Lp ℝ (2 : ENNReal) μ) :
    cvmCovOperatorToFun μ (f + g) = cvmCovOperatorToFun μ f + cvmCovOperatorToFun μ g := by
  have hf := memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable f) (integrable_of_Lp2 μ f)
  have hg := memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable g) (integrable_of_Lp2 μ g)
  have heq : cvmIntegralOperator μ (⇑(f + g))
      = cvmIntegralOperator μ (⇑f) + cvmIntegralOperator μ (⇑g) := by
    funext j
    have hfi : Integrable (fun l => CvMCov j l * (⇑f) l) μ :=
      integrable_cvmCov_mul μ j (integrable_of_Lp2 μ f)
    have hgi : Integrable (fun l => CvMCov j l * (⇑g) l) μ :=
      integrable_cvmCov_mul μ j (integrable_of_Lp2 μ g)
    unfold cvmIntegralOperator
    calc ∫ l, CvMCov j l * (⇑(f + g)) l ∂μ
        = ∫ l, CvMCov j l * ((⇑f) l + (⇑g) l) ∂μ := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_add f g] with l hl
          rw [hl, Pi.add_apply]
      _ = ∫ l, (CvMCov j l * (⇑f) l + CvMCov j l * (⇑g) l) ∂μ := by simp_rw [mul_add]
      _ = (∫ l, CvMCov j l * (⇑f) l ∂μ) + ∫ l, CvMCov j l * (⇑g) l ∂μ := integral_add hfi hgi
  unfold cvmCovOperatorToFun
  calc _ = (hf.add hg).toLp (cvmIntegralOperator μ (⇑f) + cvmIntegralOperator μ (⇑g)) :=
        MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq heq)
    _ = hf.toLp (cvmIntegralOperator μ (⇑f)) + hg.toLp (cvmIntegralOperator μ (⇑g)) :=
        MemLp.toLp_add hf hg

theorem cvmCovOperatorToFun_smul (c : ℝ) (f : Lp ℝ (2 : ENNReal) μ) :
    cvmCovOperatorToFun μ (c • f) = c • cvmCovOperatorToFun μ f := by
  have hf := memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable f) (integrable_of_Lp2 μ f)
  have heq : cvmIntegralOperator μ (⇑(c • f)) = c • cvmIntegralOperator μ (⇑f) := by
    funext j
    unfold cvmIntegralOperator
    calc ∫ l, CvMCov j l * (⇑(c • f)) l ∂μ
        = ∫ l, CvMCov j l * (c * (⇑f) l) ∂μ := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul c f] with l hl
          rw [hl, Pi.smul_apply, smul_eq_mul]
      _ = ∫ l, c * (CvMCov j l * (⇑f) l) ∂μ := by
          simp_rw [show ∀ x y : ℝ, x * (c * y) = c * (x * y) from fun x y => by ring]
      _ = c * ∫ l, CvMCov j l * (⇑f) l ∂μ := integral_const_mul c _
      _ = (c • (cvmIntegralOperator μ (⇑f))) j := by
          simp [cvmIntegralOperator, smul_eq_mul]
  unfold cvmCovOperatorToFun
  calc _ = (hf.const_smul c).toLp (c • cvmIntegralOperator μ (⇑f)) :=
        MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq heq)
    _ = c • hf.toLp (cvmIntegralOperator μ (⇑f)) := MemLp.toLp_const_smul c hf

/-- The bare `LinearMap` structure on `L²(μ)`. -/
noncomputable def cvmCovOperatorLM : Lp ℝ (2 : ENNReal) μ →ₗ[ℝ] Lp ℝ (2 : ENNReal) μ where
  toFun := cvmCovOperatorToFun μ
  map_add' := cvmCovOperatorToFun_add μ
  map_smul' := cvmCovOperatorToFun_smul μ

/-- The `eLpNorm` bound behind operator boundedness: `‖cvmIntegralOperator μ f‖_{L²} ≤
‖f‖_{L²}`. Chains a coarse bound by the `L¹`-norm constant `∫|f|dμ` (via
`abs_cvmIntegralOperator_le` and `eLpNorm_le_of_ae_bound` on the mass-`1` measure `μ`)
against the standard `L¹ ≤ L²` probability-measure `Lᵖ`-nesting
(`eLpNorm_le_eLpNorm_of_exponent_le`). -/
theorem eLpNorm_cvmIntegralOperator_le (f : Lp ℝ (2 : ENNReal) μ) :
    eLpNorm (cvmIntegralOperator μ (⇑f)) 2 μ ≤ eLpNorm (⇑f) 2 μ := by
  set C : ℝ := ∫ l, |(⇑f : CvMIndex d → ℝ) l| ∂μ with hCdef
  have hb : ∀ᵐ j ∂μ, ‖cvmIntegralOperator μ (⇑f) j‖ ≤ C :=
    Filter.Eventually.of_forall
      (fun j => abs_cvmIntegralOperator_le μ (⇑f) (integrable_of_Lp2 μ f) j)
  have h1 := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
    (memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable f) (integrable_of_Lp2 μ f)).aestronglyMeasurable
    hb
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h1
  have h2 : ENNReal.ofReal C = eLpNorm (⇑f) 1 μ := by
    rw [hCdef]
    simp_rw [← Real.norm_eq_abs]
    rw [ofReal_integral_norm_eq_lintegral_enorm (integrable_of_Lp2 μ f),
      eLpNorm_one_eq_lintegral_enorm]
    exact Lp.aestronglyMeasurable f
  rw [h2] at h1
  exact h1.trans (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem norm_cvmCovOperatorToFun_le (f : Lp ℝ (2 : ENNReal) μ) :
    ‖cvmCovOperatorToFun μ f‖ ≤ ‖f‖ := by
  unfold cvmCovOperatorToFun
  rw [show ‖(memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable f)
        (integrable_of_Lp2 μ f)).toLp (cvmIntegralOperator μ (⇑f))‖
      = ENNReal.toReal (eLpNorm (cvmIntegralOperator μ (⇑f)) 2 μ) from Lp.norm_toLp _ _,
    Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_cvmIntegralOperator_le μ f)

/-- **WP5's headline deliverable**: the CvM covariance kernel, packaged as a genuine
(norm-`≤ 1`) bounded linear operator on `L²(μ)`. -/
noncomputable def cvmCovOperator : Lp ℝ (2 : ENNReal) μ →L[ℝ] Lp ℝ (2 : ENNReal) μ :=
  LinearMap.mkContinuous (cvmCovOperatorLM μ) 1 (fun f => by
    show ‖cvmCovOperatorToFun μ f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact norm_cvmCovOperatorToFun_le μ f)

end SteinGate
