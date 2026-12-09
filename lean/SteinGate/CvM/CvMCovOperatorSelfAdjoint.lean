/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP5 continued: self-adjointness of `cvmCovOperator`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 5
(`OPEN_OBLIGATIONS.md` Obligation #13). Proves `⟪cvmCovOperator μ f, g⟫ = ⟪f, cvmCovOperator μ
g⟫` for `f g : L²(μ)`, now unblocked by `CvMCovOperatorMeasurable.lean`'s joint measurability
of `CvMCov`.

## Proof

`⟪Tf, g⟫ = ∫_j (∫_l CvMCov j l · f l dμ(l)) · g j dμ(j)`. Fubini-swap the double integral
(`integral_integral_swap`, needing joint integrability of `(j,l) ↦ CvMCov j l · f l · g j` on
`μ.prod μ` — `integrable_cvmCov_prod_mul`, via `Integrable.mul_prod` dominating by
`|g j| · |f l|` and the pre-existing `|CvMCov j l| ≤ 1` bound) to get
`∫_l f l · (∫_j CvMCov j l · g j dμ(j)) dμ(l)`. Apply the kernel's own symmetry
(`cvmCov_symmetric : CvMCov j l = CvMCov l j`, `CvMLimitSpectral.lean`) inside the inner
integral to turn it into `∫_j CvMCov l j · g j dμ(j) = Tg(l)`, giving `∫_l f l · Tg(l) dμ(l)
= ⟪f, Tg⟫`.

The one bookkeeping subtlety: `⇑(cvmCovOperator μ f)` (the `ContinuousLinearMap`'s function
coercion) needs `MemLp.coeFn_toLp` (through `cvmCovOperator_apply`, a `rfl`) to identify it
a.e. with the raw `cvmIntegralOperator μ ⇑f` before the calc can proceed.

All declarations verified via `lake build` and `#print axioms` (`propext, Classical.choice,
Quot.sound` only, no `sorryAx`).

## What remains open

Positivity (`⟪Tf, f⟫ ≥ 0`) and compactness. A full proof sketch for positivity was worked
out this session (the feature-function argument: `CvMCov j l = ∫ φ_j(a) φ_l(a) d(cvmP d)(a)`
where `φ_j(a) = cvmInd j a − cornerCdf j.1 j.pt`, giving `⟪Tf,f⟫ = ∫ Ψ(a)² d(cvmP d)(a) ≥ 0`
for `Ψ(a) = ∫ φ_j(a) f(j) dμ(j)`, via two more `integral_integral_swap` applications) but was
not completed: it needs a *third* joint-measurability construction — this time of `(a, j) ↦
cvmInd j a` on `(Fin d → ℝ) × CvMIndex d`, structurally similar to `measurable_CvMCov` (same
finite-corner-slice trick via `measurable_from_prod_countable_right`) but not directly reusable
since the domain shape differs. Left for a follow-up rather than rushed.

## Roadmap
* `integrable_cvmCov_prod_mul` — ✔ the joint integrability Fubini needs
* `cvmCovOperator_apply` — ✔ trivial unfolding lemma
* `cvmCovOperator_inner_symm` — ✔ self-adjointness, WP5's second-to-last item
* positivity — ✗ open, sketch above
* compactness — ✗ open
-/
import Mathlib
import SteinGate.CvM.CvMCovOperatorContinuous

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- Joint integrability of `CvMCov j l · f l · g j` on `μ.prod μ` — the Fubini prerequisite
for self-adjointness. Dominated by `|g j| · |f l|` (tensor-product integrable, via
`Integrable.mul_prod`) using `|CvMCov j l| ≤ 1`. -/
theorem integrable_cvmCov_prod_mul (f g : Lp ℝ (2 : ENNReal) μ) :
    Integrable (fun p : CvMIndex d × CvMIndex d => CvMCov p.1 p.2 * (⇑f) p.2 * (⇑g) p.1)
      (μ.prod μ) := by
  have hdom : Integrable (fun p : CvMIndex d × CvMIndex d => |(⇑g) p.1| * |(⇑f) p.2|) (μ.prod μ) :=
    (integrable_of_Lp2 μ g).abs.mul_prod (integrable_of_Lp2 μ f).abs
  apply hdom.mono' ?_ ?_
  · have h1 : AEStronglyMeasurable (fun p : CvMIndex d × CvMIndex d => CvMCov p.1 p.2)
        (μ.prod μ) := measurable_CvMCov.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : CvMIndex d × CvMIndex d => (⇑f) p.2) (μ.prod μ) :=
      (Lp.aestronglyMeasurable f).comp_snd
    have h3 : AEStronglyMeasurable (fun p : CvMIndex d × CvMIndex d => (⇑g) p.1) (μ.prod μ) :=
      (Lp.aestronglyMeasurable g).comp_fst
    exact (h1.mul h2).mul h3
  · filter_upwards with p
    calc ‖CvMCov p.1 p.2 * (⇑f) p.2 * (⇑g) p.1‖
        = |CvMCov p.1 p.2| * |(⇑f) p.2| * |(⇑g) p.1| := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
      _ ≤ 1 * |(⇑f) p.2| * |(⇑g) p.1| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (CvMCov_abs_le_one p.1 p.2) (abs_nonneg _))
            (abs_nonneg _)
      _ = |(⇑g) p.1| * |(⇑f) p.2| := by ring

theorem cvmCovOperator_apply (f : Lp ℝ (2 : ENNReal) μ) :
    cvmCovOperator μ f = cvmCovOperatorToFun μ f := rfl

/-- **`cvmCovOperator` is self-adjoint.** -/
theorem cvmCovOperator_inner_symm (f g : Lp ℝ (2 : ENNReal) μ) :
    ⟪cvmCovOperator μ f, g⟫_ℝ = ⟪f, cvmCovOperator μ g⟫_ℝ := by
  have hcoefTf : (⇑(cvmCovOperator μ f) : CvMIndex d → ℝ) =ᵐ[μ] cvmIntegralOperator μ (⇑f) := by
    rw [cvmCovOperator_apply]
    exact (memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable f)
      (integrable_of_Lp2 μ f)).coeFn_toLp
  have hcoefTg : (⇑(cvmCovOperator μ g) : CvMIndex d → ℝ) =ᵐ[μ] cvmIntegralOperator μ (⇑g) := by
    rw [cvmCovOperator_apply]
    exact (memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable g)
      (integrable_of_Lp2 μ g)).coeFn_toLp
  have hjoint := integrable_cvmCov_prod_mul μ f g
  rw [L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  calc ∫ j, (⇑g) j * (⇑(cvmCovOperator μ f)) j ∂μ
      = ∫ j, (⇑g) j * cvmIntegralOperator μ (⇑f) j ∂μ := by
        apply integral_congr_ae
        filter_upwards [hcoefTf] with j hj
        rw [hj]
      _ = ∫ j, cvmIntegralOperator μ (⇑f) j * (⇑g) j ∂μ := by
        apply integral_congr_ae
        filter_upwards with j
        ring
      _ = ∫ j, (∫ l, CvMCov j l * (⇑f) l ∂μ) * (⇑g) j ∂μ := rfl
      _ = ∫ j, ∫ l, CvMCov j l * (⇑f) l * (⇑g) j ∂μ ∂μ := by
          apply integral_congr_ae
          filter_upwards with j
          rw [← integral_mul_const]
      _ = ∫ l, ∫ j, CvMCov j l * (⇑f) l * (⇑g) j ∂μ ∂μ := integral_integral_swap hjoint
      _ = ∫ l, (⇑f) l * ∫ j, CvMCov j l * (⇑g) j ∂μ ∂μ := by
          apply integral_congr_ae
          filter_upwards with l
          rw [← integral_const_mul]
          congr 1
          funext j
          ring
      _ = ∫ l, (⇑f) l * ∫ j, CvMCov l j * (⇑g) j ∂μ ∂μ := by
          apply integral_congr_ae
          filter_upwards with l
          congr 1
          apply integral_congr_ae
          filter_upwards with j
          rw [cvmCov_symmetric]
      _ = ∫ l, (⇑f) l * cvmIntegralOperator μ (⇑g) l ∂μ := rfl
      _ = ∫ l, (⇑f) l * (⇑(cvmCovOperator μ g)) l ∂μ := by
          apply integral_congr_ae
          filter_upwards [hcoefTg] with l hl
          rw [hl]
      _ = ∫ a, (⇑(cvmCovOperator μ g)) a * (⇑f) a ∂μ := by
          apply integral_congr_ae
          filter_upwards with l
          ring

end SteinGate
