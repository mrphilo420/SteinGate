/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP5 fully closed: `cvmCovOperator` is compact

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 5
(`OPEN_OBLIGATIONS.md` Obligation #13). Closes the last open WP5 item:
`IsCompactOperator (cvmCovOperator μ)`. Executes Strategy A (factor through bounded
continuous functions, then Arzelà–Ascoli) rather than the finite-net/finite-rank
approximation fallback — the API spike below confirmed every ingredient the strategy needs
is present in this pin, with no invented rate estimate required anywhere.

## API spike (confirms Strategy A is viable end to end)

`CvMIndex d` already has `CompactSpace` (`instCompactSpaceCvMIndex`,
`CvMEigenTensorGeneralD.lean`) and, from `CvMCovKernelContinuous.lean`, `CvMCov` is jointly
`Continuous`. What was missing and is supplied here:

* `BorelSpace (CvMIndex d)` — `Prod.borelSpace` applies directly (product topology + product
  σ-algebra, no extra work).
* `FirstCountableTopology (CvMIndex d)` — needed for `continuous_of_dominated`; `Corner d ×
  Pt` is first countable, but `CvMIndex d` being a `def` (not `abbrev`) over that product
  means the instance must be registered explicitly via `inferInstanceAs` — it does not
  transfer automatically.
* `UniformSpace (CvMIndex d)` (`instUniformSpaceCvMIndex`) — **the one genuine trap**:
  `CvMIndex d` already carries an unrelated `PseudoMetricSpace` instance
  (`instPseudoMetricSpaceCvMIndex`, `CvMIndexMetric.lean`, built for the chaining/Bernstein
  thread) whose induced topology is *not* proved to coincide with
  `instTopologicalSpaceCvMIndex` (the one `continuous_CvMCov` was proved against). Using
  Heine–Cantor (`CompactSpace.uniformContinuous_of_continuous`) via that metric produces a
  genuine topology mismatch at elaboration time ("motive"-style `Application type mismatch`
  between `instTopologicalSpaceProd` and `PseudoMetricSpace.toUniformSpace.toTopologicalSpace`).
  The fix is *not* to prove the two topologies agree — it is to never invoke the metric route
  at all: register `instUniformSpaceCvMIndex` via the *same* `inferInstanceAs` pattern
  already used for `instTopologicalSpaceCvMIndex` itself, so the induced topology is
  definitionally the one `continuous_CvMCov` is stated for.
* `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.toLp`,
  `isCompactOperator_iff_isCompact_closure_image_closedBall`, `IsCompactOperator.clm_comp` —
  all present with the expected signatures, confirmed by direct `#check`.

## Construction

* `cvmCovOperatorBCF μ f : CvMIndex d →ᵇ ℝ` — the operator's output repackaged as a bounded
  continuous function (`BoundedContinuousFunction.mkOfCompact`, using
  `continuous_cvmIntegralOperator`: `j ↦ cvmIntegralOperator μ f j` is continuous via
  `continuous_of_dominated` + joint continuity of `CvMCov` + the dominating bound
  `|CvMCov j l| ≤ 1`). Packaged as `cvmCovOperatorBCFCLM : L²(μ) →L[ℝ] (CvMIndex d →ᵇ ℝ)`
  with norm `≤ 1` (same `L¹ ≤ L²` chain as `CvMCovOperatorContinuous.lean`'s norm bound).
* **Equicontinuity** (`cvmCovOperatorBCF_unitBall_equicontinuous`): the crux estimate is
  `dist (Sf(j₀)) (Sf(j)) ≤ (sup_l |CvMCov j₀ l − CvMCov j l|) · ‖f‖` (`dist_cvmCovOperatorBCF_le`,
  Cauchy–Schwarz-lite via `abs_integral_le_integral_abs`), and the sup-modulus vanishes
  *uniformly in `f`* as `j → j₀` by `Continuous.tendstoUniformly` (`HeineCantor.lean`) applied
  to `↿CvMCov` — no manual continuity-modulus function needed, unlike the general
  `equicontinuous_of_continuity_modulus` route.
* **Arzelà–Ascoli** (`cvmCovOperatorBCF_isCompact`): range containment in `Set.Icc (-1) 1`
  (`cvmCovOperatorBCF_mem_Icc`, via `BoundedContinuousFunction.norm_coe_le_norm` +
  the norm bound) plus the equicontinuity above feed directly into
  `BoundedContinuousFunction.arzela_ascoli`.
* **Compactness of the BCF-valued operator** (`cvmCovOperatorBCF_isCompactOperator`): via
  `isCompactOperator_iff_isCompact_closure_image_closedBall` at `r = 1`.
* **Factoring and conclusion** (`cvmCovOperator_eq_toLp_comp`,
  `cvmCovOperator_isCompactOperator`): `cvmCovOperator μ = (BoundedContinuousFunction.toLp 2 μ
  ℝ) ∘ cvmCovOperatorBCFCLM μ` (both sides agree a.e. with `cvmIntegralOperator μ ⇑f`, hence
  are literally equal `L²` elements via `Lp.ext`), so compactness transfers through
  post-composition (`IsCompactOperator.clm_comp`).

All declarations verified via `lake build` and `#print axioms` (`propext, Classical.choice,
Quot.sound` only, no `sorryAx`).

## WP5 status: fully closed

Boundedness/`ContinuousLinearMap` construction, joint measurability, self-adjointness,
positivity, **and now compactness** are all closed. Per the standing instruction: compact +
positive + self-adjoint does **not** by itself give eigenvalue summability (trace-class-ness)
— that is a separate spectral obligation (WP6's abstract KL expansion needs the compact
self-adjoint spectral theorem, already confirmed present in `Mathlib/Analysis/
InnerProductSpace/Spectrum.lean` per `OPEN_OBLIGATIONS.md`'s Obligation #12 survey; the trace
formula `Σ λₘ = tr(T)` is further work again, not assumed here).

## Roadmap
* `instBorelSpaceCvMIndex`, `instFirstCountableTopologyCvMIndex`, `instUniformSpaceCvMIndex`
  — ✔ the three instance gaps the spike found
* `continuous_cvmIntegralOperator`, `cvmIntegralOperator_add_apply`,
  `cvmIntegralOperator_smul_apply` — ✔
* `cvmCovOperatorBCF`, `cvmCovOperatorBCF_apply`, `cvmCovOperatorBCF_add`,
  `cvmCovOperatorBCF_smul`, `integral_abs_le_norm`, `norm_cvmCovOperatorBCF_le`,
  `cvmCovOperatorBCFLM`, `cvmCovOperatorBCFCLM` — ✔
* `tendstoUniformly_CvMCov`, `dist_cvmCovOperatorBCF_le`,
  `cvmCovOperatorBCF_unitBall_equicontinuous` — ✔
* `cvmCovOperatorBCF_mem_Icc`, `cvmCovOperatorBCF_isCompact`,
  `cvmCovOperatorBCF_isCompactOperator` — ✔
* `cvmCovOperator_eq_toLp_comp`, **`cvmCovOperator_isCompactOperator`** — ✔ **WP5's final
  headline result**
-/
import Mathlib
import SteinGate.CvM.CvMCovOperatorMeasurable
import SteinGate.CvM.CvMCovKernelContinuous

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction Topology Uniformity

instance instBorelSpaceCvMIndex (d : ℕ) : BorelSpace (CvMIndex d) := Prod.borelSpace

instance instFirstCountableTopologyCvMIndex (d : ℕ) : FirstCountableTopology (CvMIndex d) :=
  inferInstanceAs (FirstCountableTopology (Corner d × (Fin d → Set.Icc (0:ℝ) 1)))

noncomputable instance instUniformSpaceCvMIndex (d : ℕ) : UniformSpace (CvMIndex d) :=
  inferInstanceAs (UniformSpace (Corner d × (Fin d → Set.Icc (0:ℝ) 1)))

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- `j ↦ cvmIntegralOperator μ f j` is continuous, via `continuous_of_dominated` (dominating
function `|f|`, using `|CvMCov j l| ≤ 1`) and joint continuity of `CvMCov`. -/
theorem continuous_cvmIntegralOperator (f : Lp ℝ (2 : ENNReal) μ) :
    Continuous (fun j => cvmIntegralOperator μ (⇑f) j) := by
  unfold cvmIntegralOperator
  apply continuous_of_dominated (bound := fun l => |(⇑f) l|)
  · intro j
    exact ((measurable_CvMCov_fst j).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  · intro j
    filter_upwards with l
    calc ‖CvMCov j l * (⇑f) l‖ = |CvMCov j l| * |(⇑f) l| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ 1 * |(⇑f) l| := mul_le_mul_of_nonneg_right (CvMCov_abs_le_one j l) (abs_nonneg _)
      _ = |(⇑f) l| := one_mul _
  · exact (integrable_of_Lp2 μ f).abs
  · filter_upwards with l
    exact (continuous_CvMCov.comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem cvmIntegralOperator_add_apply (j : CvMIndex d) (f g : Lp ℝ (2 : ENNReal) μ) :
    cvmIntegralOperator μ (⇑(f + g)) j
      = cvmIntegralOperator μ (⇑f) j + cvmIntegralOperator μ (⇑g) j := by
  unfold cvmIntegralOperator
  have hfi : Integrable (fun l => CvMCov j l * (⇑f) l) μ :=
    integrable_cvmCov_mul μ j (integrable_of_Lp2 μ f)
  have hgi : Integrable (fun l => CvMCov j l * (⇑g) l) μ :=
    integrable_cvmCov_mul μ j (integrable_of_Lp2 μ g)
  calc ∫ l, CvMCov j l * (⇑(f + g)) l ∂μ
      = ∫ l, CvMCov j l * ((⇑f) l + (⇑g) l) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with l hl
        rw [hl, Pi.add_apply]
    _ = ∫ l, (CvMCov j l * (⇑f) l + CvMCov j l * (⇑g) l) ∂μ := by simp_rw [mul_add]
    _ = (∫ l, CvMCov j l * (⇑f) l ∂μ) + ∫ l, CvMCov j l * (⇑g) l ∂μ := integral_add hfi hgi

theorem cvmIntegralOperator_smul_apply (j : CvMIndex d) (c : ℝ) (f : Lp ℝ (2 : ENNReal) μ) :
    cvmIntegralOperator μ (⇑(c • f)) j = c * cvmIntegralOperator μ (⇑f) j := by
  unfold cvmIntegralOperator
  calc ∫ l, CvMCov j l * (⇑(c • f)) l ∂μ
      = ∫ l, CvMCov j l * (c * (⇑f) l) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with l hl
        rw [hl, Pi.smul_apply, smul_eq_mul]
    _ = ∫ l, c * (CvMCov j l * (⇑f) l) ∂μ := by
        simp_rw [show ∀ x y : ℝ, x * (c * y) = c * (x * y) from fun x y => by ring]
    _ = c * ∫ l, CvMCov j l * (⇑f) l ∂μ := integral_const_mul c _

/-- The operator's output, repackaged as a bounded continuous function on the compact space
`CvMIndex d`. -/
noncomputable def cvmCovOperatorBCF (f : Lp ℝ (2 : ENNReal) μ) : CvMIndex d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun j => cvmIntegralOperator μ (⇑f) j,
    continuous_cvmIntegralOperator μ f⟩

theorem cvmCovOperatorBCF_apply (f : Lp ℝ (2 : ENNReal) μ) (j : CvMIndex d) :
    cvmCovOperatorBCF μ f j = cvmIntegralOperator μ (⇑f) j := rfl

theorem cvmCovOperatorBCF_add (f g : Lp ℝ (2 : ENNReal) μ) :
    cvmCovOperatorBCF μ (f + g) = cvmCovOperatorBCF μ f + cvmCovOperatorBCF μ g := by
  ext j
  simp only [cvmCovOperatorBCF_apply, BoundedContinuousFunction.coe_add, Pi.add_apply]
  exact cvmIntegralOperator_add_apply μ j f g

theorem cvmCovOperatorBCF_smul (c : ℝ) (f : Lp ℝ (2 : ENNReal) μ) :
    cvmCovOperatorBCF μ (c • f) = c • cvmCovOperatorBCF μ f := by
  ext j
  simp only [cvmCovOperatorBCF_apply, BoundedContinuousFunction.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  exact cvmIntegralOperator_smul_apply μ j c f

theorem integral_abs_le_norm (f : Lp ℝ (2 : ENNReal) μ) :
    ∫ l, |(⇑f) l| ∂μ ≤ ‖f‖ := by
  have h1 : ENNReal.ofReal (∫ l, |(⇑f) l| ∂μ) = eLpNorm (⇑f) 1 μ := by
    simp_rw [← Real.norm_eq_abs]
    rw [ofReal_integral_norm_eq_lintegral_enorm (integrable_of_Lp2 μ f),
      eLpNorm_one_eq_lintegral_enorm]
    exact Lp.aestronglyMeasurable f
  have h2 : eLpNorm (⇑f) 1 μ ≤ eLpNorm (⇑f) 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have h3 : (0:ℝ) ≤ ∫ l, |(⇑f) l| ∂μ :=
    integral_nonneg (fun l => abs_nonneg _)
  have h4 : ENNReal.ofReal (∫ l, |(⇑f) l| ∂μ) ≤ eLpNorm (⇑f) 2 μ := h1 ▸ h2
  have h5 : ‖f‖ = ENNReal.toReal (eLpNorm (⇑f) 2 μ) := Lp.norm_def f
  rw [h5]
  have := ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) h4
  rwa [ENNReal.toReal_ofReal h3] at this

theorem norm_cvmCovOperatorBCF_le (f : Lp ℝ (2 : ENNReal) μ) :
    ‖cvmCovOperatorBCF μ f‖ ≤ ‖f‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro j
  rw [cvmCovOperatorBCF_apply, Real.norm_eq_abs]
  exact (abs_cvmIntegralOperator_le μ (⇑f) (integrable_of_Lp2 μ f) j).trans
    (integral_abs_le_norm μ f)

noncomputable def cvmCovOperatorBCFLM : Lp ℝ (2 : ENNReal) μ →ₗ[ℝ] (CvMIndex d →ᵇ ℝ) where
  toFun := cvmCovOperatorBCF μ
  map_add' := cvmCovOperatorBCF_add μ
  map_smul' := cvmCovOperatorBCF_smul μ

noncomputable def cvmCovOperatorBCFCLM : Lp ℝ (2 : ENNReal) μ →L[ℝ] (CvMIndex d →ᵇ ℝ) :=
  LinearMap.mkContinuous (cvmCovOperatorBCFLM μ) 1 (fun f => by
    show ‖cvmCovOperatorBCF μ f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact norm_cvmCovOperatorBCF_le μ f)

/-- The family `j ↦ CvMCov j l` (over all `l`) converges uniformly to `l ↦ CvMCov j₀ l` as `j
→ j₀`, via `Continuous.tendstoUniformly` (Heine–Cantor-adjacent, `HeineCantor.lean`) applied
to the jointly continuous `CvMCov`. This is the analytic engine behind equicontinuity, and
needs no manual continuity-modulus function to be constructed. -/
theorem tendstoUniformly_CvMCov (j₀ : CvMIndex d) :
    TendstoUniformly (fun j l => CvMCov j l) (fun l => CvMCov j₀ l) (𝓝 j₀) :=
  Continuous.tendstoUniformly (fun j l => CvMCov j l) continuous_CvMCov j₀

/-- The Cauchy–Schwarz-lite estimate behind equicontinuity: the operator's output at two
nearby points differs by at most the sup-modulus of `CvMCov`, times `‖f‖`. -/
theorem dist_cvmCovOperatorBCF_le (j₀ j : CvMIndex d) (f : Lp ℝ (2 : ENNReal) μ) {δ : ℝ}
    (hδ : ∀ l, |CvMCov j₀ l - CvMCov j l| ≤ δ) (hδ0 : 0 ≤ δ) :
    dist (cvmCovOperatorBCF μ f j₀) (cvmCovOperatorBCF μ f j) ≤ δ * ‖f‖ := by
  rw [Real.dist_eq, cvmCovOperatorBCF_apply, cvmCovOperatorBCF_apply]
  unfold cvmIntegralOperator
  have hfi : Integrable (fun l => CvMCov j₀ l * (⇑f) l) μ :=
    integrable_cvmCov_mul μ j₀ (integrable_of_Lp2 μ f)
  have hfi' : Integrable (fun l => CvMCov j l * (⇑f) l) μ :=
    integrable_cvmCov_mul μ j (integrable_of_Lp2 μ f)
  calc |(∫ l, CvMCov j₀ l * (⇑f) l ∂μ) - ∫ l, CvMCov j l * (⇑f) l ∂μ|
      = |∫ l, (CvMCov j₀ l - CvMCov j l) * (⇑f) l ∂μ| := by
        rw [← integral_sub hfi hfi']
        congr 1
        apply integral_congr_ae
        filter_upwards with l
        ring
    _ ≤ ∫ l, |(CvMCov j₀ l - CvMCov j l) * (⇑f) l| ∂μ := abs_integral_le_integral_abs
    _ = ∫ l, |CvMCov j₀ l - CvMCov j l| * |(⇑f) l| ∂μ := by simp_rw [abs_mul]
    _ ≤ ∫ l, δ * |(⇑f) l| ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun l => by positivity))
          ((integrable_of_Lp2 μ f).abs.const_mul δ)
        filter_upwards with l
        exact mul_le_mul_of_nonneg_right (hδ l) (abs_nonneg _)
    _ = δ * ∫ l, |(⇑f) l| ∂μ := integral_const_mul δ _
    _ ≤ δ * ‖f‖ := mul_le_mul_of_nonneg_left (integral_abs_le_norm μ f) hδ0

/-- **Equicontinuity of `cvmCovOperatorBCF` on the `L²` unit ball** — the ingredient
Arzelà–Ascoli needs. -/
theorem cvmCovOperatorBCF_unitBall_equicontinuous :
    Equicontinuous (fun x : ↥(cvmCovOperatorBCF μ '' Metric.closedBall (0 : Lp ℝ (2 : ENNReal) μ) 1) =>
      ⇑(x : CvMIndex d →ᵇ ℝ)) := by
  intro j₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have htu := (Metric.tendstoUniformly_iff).mp (tendstoUniformly_CvMCov j₀) (ε / 2) (by linarith)
  filter_upwards [htu] with j hj
  rintro ⟨g, f, hf, rfl⟩
  have hfnorm : ‖f‖ ≤ 1 := by
    have := hf
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this
  have hδ : ∀ l, |CvMCov j₀ l - CvMCov j l| ≤ ε / 2 := fun l => (hj l).le
  set g₀ : CvMIndex d →ᵇ ℝ := cvmCovOperatorBCF μ f
  calc dist (g₀ j₀) (g₀ j)
      ≤ (ε / 2) * ‖f‖ := dist_cvmCovOperatorBCF_le μ j₀ j f hδ (by linarith)
    _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hfnorm (by linarith)
    _ < ε := by linarith

theorem cvmCovOperatorBCF_mem_Icc {f : Lp ℝ (2 : ENNReal) μ}
    (hf : f ∈ Metric.closedBall (0 : Lp ℝ (2 : ENNReal) μ) 1) (j : CvMIndex d) :
    cvmCovOperatorBCF μ f j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : ‖f‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    exact hf
  have h2 : |cvmCovOperatorBCF μ f j| ≤ 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm (cvmCovOperatorBCF μ f) j).trans
      ((norm_cvmCovOperatorBCF_le μ f).trans h1)
  rw [abs_le] at h2
  exact ⟨h2.1, h2.2⟩

/-- **Arzelà–Ascoli**: the image of the `L²` unit ball under `cvmCovOperatorBCF` has compact
closure in `C(CvMIndex d, ℝ)` (sup norm). -/
theorem cvmCovOperatorBCF_isCompact :
    IsCompact (closure (cvmCovOperatorBCF μ '' Metric.closedBall (0 : Lp ℝ (2 : ENNReal) μ) 1)) :=
  BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1:ℝ) 1) isCompact_Icc _
    (fun g x ⟨f, hf, hgf⟩ => hgf ▸ cvmCovOperatorBCF_mem_Icc μ hf x)
    (cvmCovOperatorBCF_unitBall_equicontinuous μ)

theorem cvmCovOperatorBCF_isCompactOperator : IsCompactOperator (cvmCovOperatorBCFCLM μ) := by
  have h := (isCompactOperator_iff_isCompact_closure_image_closedBall
    (cvmCovOperatorBCFCLM μ : Lp ℝ (2 : ENNReal) μ →ₗ[ℝ] (CvMIndex d →ᵇ ℝ)) (r := 1) one_pos).mpr
    (cvmCovOperatorBCF_isCompact μ)
  exact h

/-- `cvmCovOperator` factors through the compact `cvmCovOperatorBCF` and the continuous
inclusion `C(CvMIndex d) ↪ L²(μ)`: both sides agree a.e. with `cvmIntegralOperator μ ⇑f`,
hence are equal as `L²` elements. -/
theorem cvmCovOperator_eq_toLp_comp (f : Lp ℝ (2 : ENNReal) μ) :
    cvmCovOperator μ f
      = BoundedContinuousFunction.toLp (2 : ENNReal) μ ℝ (cvmCovOperatorBCF μ f) := by
  rw [cvmCovOperator_apply]
  unfold cvmCovOperatorToFun
  apply Lp.ext
  have h1 := (memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable f)
    (integrable_of_Lp2 μ f)).coeFn_toLp
  have h2 := BoundedContinuousFunction.coeFn_toLp (2 : ENNReal) μ ℝ (cvmCovOperatorBCF μ f)
  filter_upwards [h1, h2] with j hj1 hj2
  rw [hj1, hj2, cvmCovOperatorBCF_apply]

/-- **WP5's final headline result — `cvmCovOperator` is compact.** Compactness transfers from
`cvmCovOperatorBCF` through post-composition with the continuous linear
`BoundedContinuousFunction.toLp` (`IsCompactOperator.clm_comp`), using the factoring above. -/
theorem cvmCovOperator_isCompactOperator : IsCompactOperator (cvmCovOperator μ) := by
  have hcomp : IsCompactOperator
      (⇑(BoundedContinuousFunction.toLp (2 : ENNReal) μ ℝ) ∘ ⇑(cvmCovOperatorBCFCLM μ)) :=
    (cvmCovOperatorBCF_isCompactOperator μ).clm_comp
      (BoundedContinuousFunction.toLp (2 : ENNReal) μ ℝ)
  have heq : (⇑(cvmCovOperator μ) : Lp ℝ (2 : ENNReal) μ → Lp ℝ (2 : ENNReal) μ)
      = ⇑(BoundedContinuousFunction.toLp (2 : ENNReal) μ ℝ) ∘ ⇑(cvmCovOperatorBCFCLM μ) := by
    funext f
    exact cvmCovOperator_eq_toLp_comp μ f
  rw [heq]
  exact hcomp

end SteinGate
