/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP5 continued: joint measurability and `MemLp` of the CvM covariance integral operator

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 5
(`OPEN_OBLIGATIONS.md` Obligation #13). Continues `CvMIntegralOperatorLp.lean` (the
deterministic `|CvMCov j l| ≤ 1` bound), closing the two items explicitly left open there:
joint measurability of `CvMCov`, and the resulting well-definedness of `cvmIntegralOperator μ`
as an `L2 μ`-valued (`MemLp`, not yet `Lp`-packaged) map.

## What this file closes

* **Joint measurability of `CvMCov`** (`measurable_CvMCov`). The route that stalled twice in
  the previous session — `Continuous` (blocked on an `OpensMeasurableSpace (CvMIndex d)`
  instance mismatch between two independently-declared instances) and a naive
  `Measurable.ite` case-split on a *still-varying* corner argument — is replaced by
  `measurable_from_prod_countable_right`: `Corner d` is a finite (hence countable) type with
  `MeasurableSingletonClass`, so joint measurability of a function on
  `(Corner d × Corner d) × (Pt × Pt)` reduces to measurability *for each of the finitely many
  fixed corner pairs* — at which point the `if cA = cB then … else …` branches of
  `crossFactorPair` are genuine `by_cases` splits on now-constant Booleans, not a
  `Measurable.ite` on a varying argument, and the base case is ordinary `min`/`max`/affine
  measurability with no topology instances involved at all.
* **The pointwise bound behind Cauchy–Schwarz** (`abs_cvmIntegralOperator_le`): for any
  probability measure `μ` and integrable `f`, `|cvmIntegralOperator μ f j| ≤ ∫ |f| dμ`,
  uniformly in `j` — using only `CvMCov_abs_le_one` and `norm_integral_le_integral_norm`, no
  Cauchy–Schwarz proper needed (the coarser L¹ bound already suffices for boundedness).
* **`MemLp` of the raw operator applied to a function** (`memLp_cvmIntegralOperator`), via
  `AEStronglyMeasurable.integral_prod_right'` (measurability of a parameterized integral) and
  `MemLp.of_bound` (bounded + measurable on a finite measure space).

## What remains open

Packaging `cvmIntegralOperator μ` as a genuine `ContinuousLinearMap L2 μ →L[ℝ] L2 μ`. The
remaining work, with the exact `Mathlib` names identified so a future pass does not need to
re-search for them:

1. `LinearMap` structure on `Lp ℝ 2 μ`: `toFun f := (memLp_cvmIntegralOperator μ
   (Lp.aestronglyMeasurable f) ((Lp.memLp f).integrable (by norm_num))).toLp
   (cvmIntegralOperator μ ⇑f)`.
2. `map_add'`: `Lp.coeFn_add` gives `⇑(f+g) =ᵐ[μ] ⇑f + ⇑g`; since `cvmIntegralOperator μ`
   applied to a.e.-equal inputs gives *exactly* equal outputs (integrals don't see null
   sets — `integral_congr_ae` applied pointwise in `j`, no genuine a.e. reasoning needed
   downstream), combine with `integral_add` (linearity of the integral itself) and
   `MemLp.toLp_add` / `MemLp.toLp_congr`.
3. `map_smul'`: the same route via `Lp.coeFn_smul`.
4. `LinearMap.mkContinuous 1 (bound)`: the norm bound needs `eLpNorm (cvmIntegralOperator μ f)
   2 μ ≤ eLpNorm f 2 μ`. Route: `abs_cvmIntegralOperator_le` gives a uniform bound by the
   constant `∫|f|dμ = ‖f‖_{L¹(μ)}`, so `eLpNorm (cvmIntegralOperator μ f) 2 μ ≤ ‖f‖_{L¹(μ)}`
   for a probability measure (bounded function on a probability space); then
   `‖f‖_{L¹(μ)} ≤ ‖f‖_{L²(μ)}` via `eLpNorm_le_eLpNorm_of_exponent_le` (probability-measure
   `Lᵖ`-nesting, already cited for a different exponent pair in `OPEN_OBLIGATIONS.md`'s
   Rio-covariance thread — same lemma, `1 ≤ 2` instead of `1 ≤ ∞`).

Compactness and self-adjointness (the rest of WP5) are not attempted until this exists.

## Roadmap
* `measurable_CvMCov_slice` — ✔ per-fixed-corner-pair measurability
* `measurable_CvMCov` — ✔ the joint measurability headline result
* `abs_cvmIntegralOperator_le` — ✔ the pointwise L¹ bound
* `aestronglyMeasurable_cvmIntegralOperator` — ✔
* `memLp_cvmIntegralOperator` — ✔
* `ContinuousLinearMap` packaging — ✗ open, see above
-/
import Mathlib
import SteinGate.CvM.CvMIntegralOperatorLp

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter

/-- Measurability of `CvMCov` on `CvMIndex d × CvMIndex d`, restricted to a single **fixed**
corner pair `cc` (only the two continuous point-arguments still vary). With the corner pair
fixed, `crossFactorPair`'s `if cA = cB then … else …` branches are ordinary `by_cases` splits
on constants — no `Measurable.ite` on a varying argument is needed. -/
theorem measurable_CvMCov_slice {d : ℕ} (cc : Corner d × Corner d) :
    Measurable (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
      CvMCov (cc.1, pts.1) (cc.2, pts.2)) := by
  unfold CvMCov crossPairProb cornerCdf CvMIndex.pt
  refine Measurable.sub ?_ ?_
  · refine Finset.measurable_prod Finset.univ
      (f := fun k (pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
        crossFactorPair (cc.1 k) (cc.2 k) (pts.1 k : ℝ) (pts.2 k : ℝ))
      fun k _ => ?_
    show Measurable (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        crossFactorPair (cc.1 k) (cc.2 k) ((pts.1 k : ℝ)) ((pts.2 k : ℝ)))
    have h1 : Measurable (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        (pts.1 k : ℝ)) := measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_fst)
    have h2 : Measurable (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        (pts.2 k : ℝ)) := measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)
    rcases Bool.eq_false_or_eq_true (cc.1 k) with h1k | h1k <;> rw [h1k] <;>
      rcases Bool.eq_false_or_eq_true (cc.2 k) with h2k | h2k <;> rw [h2k] <;>
      simp only [crossFactorPair] <;> norm_num <;> fun_prop
  · refine Measurable.mul ?_ ?_
    · refine Finset.measurable_prod Finset.univ
        (f := fun k (pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
          if cc.1 k then 1 - (pts.1 k : ℝ) else (pts.1 k : ℝ))
        fun k _ => ?_
      have h1 : Measurable (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
          (pts.1 k : ℝ)) := measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_fst)
      show Measurable (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
          if cc.1 k then 1 - (pts.1 k : ℝ) else (pts.1 k : ℝ))
      rcases Bool.eq_false_or_eq_true (cc.1 k) with hck | hck <;> rw [hck] <;>
        norm_num <;> fun_prop
    · refine Finset.measurable_prod Finset.univ
        (f := fun k (pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
          if cc.2 k then 1 - (pts.2 k : ℝ) else (pts.2 k : ℝ))
        fun k _ => ?_
      have h2 : Measurable (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
          (pts.2 k : ℝ)) := measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)
      show Measurable (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
          if cc.2 k then 1 - (pts.2 k : ℝ) else (pts.2 k : ℝ))
      rcases Bool.eq_false_or_eq_true (cc.2 k) with hck | hck <;> rw [hck] <;>
        norm_num <;> fun_prop

/-- **Joint measurability of `CvMCov`** on `CvMIndex d × CvMIndex d`. Assembled from
`measurable_CvMCov_slice` via `measurable_from_prod_countable_right` (`Corner d × Corner d`
is finite, hence countable, with `MeasurableSingletonClass`), transported back along the
obviously-measurable reindexing `CvMIndex d × CvMIndex d ≃
(Corner d × Corner d) × (Pt × Pt)`. -/
theorem measurable_CvMCov {d : ℕ} :
    Measurable (fun p : CvMIndex d × CvMIndex d => CvMCov p.1 p.2) := by
  have hfin : Measurable (fun p :
      (Corner d × Corner d) × ((Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
      CvMCov (p.1.1, p.2.1) (p.1.2, p.2.2)) :=
    measurable_from_prod_countable_right (fun cc => measurable_CvMCov_slice cc)
  have heq : (fun p : CvMIndex d × CvMIndex d => CvMCov p.1 p.2)
      = (fun p :
          (Corner d × Corner d) × ((Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
          CvMCov (p.1.1, p.2.1) (p.1.2, p.2.2))
        ∘ (fun p : CvMIndex d × CvMIndex d => ((p.1.1, p.2.1), (p.1.2, p.2.2))) := rfl
  rw [heq]
  exact hfin.comp (Measurable.prod (Measurable.prod measurable_fst.fst measurable_snd.fst)
    (Measurable.prod measurable_fst.snd measurable_snd.snd))

/-- The pointwise bound behind the operator's boundedness: for a probability measure `μ` and
integrable `f`, `cvmIntegralOperator μ f` is bounded, uniformly in `j`, by `‖f‖_{L¹(μ)}`. The
coarser L¹ (rather than Cauchy–Schwarz L²) bound already suffices, since `|CvMCov j l| ≤ 1`
(`CvMCov_abs_le_one`) makes the domination trivial. -/
theorem abs_cvmIntegralOperator_le {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]
    (f : CvMIndex d → ℝ) (hf : Integrable f μ) (j : CvMIndex d) :
    |cvmIntegralOperator μ f j| ≤ ∫ l, |f l| ∂μ := by
  unfold cvmIntegralOperator
  calc |∫ l, CvMCov j l * f l ∂μ| = ‖∫ l, CvMCov j l * f l ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ l, ‖CvMCov j l * f l‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ l, |CvMCov j l| * |f l| ∂μ := by simp_rw [Real.norm_eq_abs, abs_mul]
    _ ≤ ∫ l, |f l| ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun l => by positivity))
          hf.abs
        filter_upwards with l
        calc |CvMCov j l| * |f l| ≤ 1 * |f l| :=
              mul_le_mul_of_nonneg_right (CvMCov_abs_le_one j l) (abs_nonneg _)
          _ = |f l| := one_mul _

/-- `cvmIntegralOperator μ f` is a.e.-strongly-measurable whenever `f` is — the measurability
half needed for `MemLp`, via `AEStronglyMeasurable.integral_prod_right'` applied to the
jointly-measurable integrand `(j, l) ↦ CvMCov j l * f l`. -/
theorem aestronglyMeasurable_cvmIntegralOperator {d : ℕ} (μ : Measure (CvMIndex d))
    [IsProbabilityMeasure μ] {f : CvMIndex d → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (cvmIntegralOperator μ f) μ := by
  unfold cvmIntegralOperator
  have hjoint : AEStronglyMeasurable (fun p : CvMIndex d × CvMIndex d => CvMCov p.1 p.2 * f p.2)
      (μ.prod μ) := measurable_CvMCov.aestronglyMeasurable.mul hf.comp_snd
  exact hjoint.integral_prod_right'

/-- **`cvmIntegralOperator μ f` is in `L²(μ)`** whenever `f` is a.e.-strongly-measurable and
integrable: bounded (`abs_cvmIntegralOperator_le`) plus measurable
(`aestronglyMeasurable_cvmIntegralOperator`) on the finite measure `μ`. -/
theorem memLp_cvmIntegralOperator {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]
    {f : CvMIndex d → ℝ} (hf : AEStronglyMeasurable f μ) (hfi : Integrable f μ) :
    MemLp (cvmIntegralOperator μ f) 2 μ :=
  MemLp.of_bound (aestronglyMeasurable_cvmIntegralOperator μ hf) (∫ l, |f l| ∂μ)
    (Filter.Eventually.of_forall (fun j => abs_cvmIntegralOperator_le μ f hfi j))

end SteinGate
