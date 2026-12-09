/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Mathlib

namespace SteinGate

open MeasureTheory Filter Topology
open scoped ENNReal

/-! **Handbook of Spatial Statistics, Ch. 6 (Michael Stein), §6.1, "equivalent
Gaussian measures."**

Roadmap:
- ✔ `EquivalentMeasures`: mutual absolute continuity of two probability measures,
  taken as a hypothesis (matching how the book's Theorem 1 uses it — equivalence of
  `G_D(0,K₀)` and `G_D(0,K₁)` is assumed, not derived from covariance-kernel spectral
  conditions), strengthened with a bounded-Radon–Nikodym-derivative witness (see the
  structure docstring for why plain mutual absolute continuity is insufficient for the
  norm-transfer lemma).
- ✔ `EquivalentMeasures.tendsto_norm_of_tendsto_norm`: the Radon–Nikodym transfer
  lemma Theorem 1's proof leans on — an `L²(P₀)`-norm limit transfers to a comparable
  `L²(P₁)`-norm limit under equivalence.
-/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two probability measures are *equivalent* (mutually absolutely continuous) — the
hypothesis Theorem 1 assumes about `G_D(0,K₀)` and `G_D(0,K₁)`.

Beyond the mutual absolute continuity the book states, this structure additionally
carries a **bounded-Radon–Nikodym-derivative** witness (`rnDeriv_bdd_left`,
`rnDeriv_bdd_right`). This strengthening is *necessary*, not cosmetic: mutual absolute
continuity alone does **not** make an `L²(P₀)`-norm limit transfer to an `L²(P₁)`-norm
limit. A sequence can concentrate its `L²` mass on the region where an unbounded density
`dP₁/dP₀` blows up, so that `‖·‖_{L²(P₀)} → 0` while `‖·‖_{L²(P₁)}` stays bounded away
from `0`. Requiring the densities to be a.e. bounded rules this out and makes the
transfer lemma honestly provable. This is still strictly more general than the book's
own concrete 1-D worked example (a constant / bounded spectral-density ratio), so it
faithfully captures the equivalent-Gaussian-measures hypothesis Theorem 1 relies on. -/
structure EquivalentMeasures (P₀ P₁ : Measure Ω) : Prop where
  /-- `P₀` is absolutely continuous with respect to `P₁`. -/
  abs_cont_mp : P₀ ≪ P₁
  /-- `P₁` is absolutely continuous with respect to `P₀`. -/
  abs_cont_mpr : P₁ ≪ P₀
  /-- The density `dP₁/dP₀` is a.e. bounded (by some finite constant). -/
  rnDeriv_bdd_left : ∃ C : NNReal, P₁.rnDeriv P₀ ≤ᵐ[P₀] fun _ => (C : ENNReal)
  /-- The density `dP₀/dP₁` is a.e. bounded (by some finite constant). -/
  rnDeriv_bdd_right : ∃ C : NNReal, P₀.rnDeriv P₁ ≤ᵐ[P₁] fun _ => (C : ENNReal)

/-- `EquivalentMeasures` is symmetric in its two measures — swapping `P₀` and `P₁`
just swaps the `_left`/`_right` fields. Used to get the `P₁ → P₀` transfer direction
for free from the `P₀ → P₁` one proved below, instead of re-deriving the whole
Radon–Nikodym computation. -/
protected theorem EquivalentMeasures.symm {P₀ P₁ : Measure Ω} (h : EquivalentMeasures P₀ P₁) :
    EquivalentMeasures P₁ P₀ where
  abs_cont_mp := h.abs_cont_mpr
  abs_cont_mpr := h.abs_cont_mp
  rnDeriv_bdd_left := h.rnDeriv_bdd_right
  rnDeriv_bdd_right := h.rnDeriv_bdd_left

/-- A fixed bounding constant for `dP₁/dP₀`, extracted once from `h.rnDeriv_bdd_left`
so that repeated uses of the norm bound below (e.g. once per `n` in a sequence) share
the *same* constant, rather than each getting an independently-chosen one. -/
noncomputable def EquivalentMeasures.C_left {P₀ P₁ : Measure Ω} (h : EquivalentMeasures P₀ P₁) :
    NNReal := h.rnDeriv_bdd_left.choose

theorem EquivalentMeasures.rnDeriv_le_C_left {P₀ P₁ : Measure Ω} (h : EquivalentMeasures P₀ P₁) :
    P₁.rnDeriv P₀ ≤ᵐ[P₀] fun _ => (h.C_left : ENNReal) := h.rnDeriv_bdd_left.choose_spec

/-- The mirror-image constant for `dP₀/dP₁`, from `h.rnDeriv_bdd_right`. -/
noncomputable def EquivalentMeasures.C_right {P₀ P₁ : Measure Ω} (h : EquivalentMeasures P₀ P₁) :
    NNReal := h.rnDeriv_bdd_right.choose

theorem EquivalentMeasures.rnDeriv_le_C_right {P₀ P₁ : Measure Ω} (h : EquivalentMeasures P₀ P₁) :
    P₀.rnDeriv P₁ ≤ᵐ[P₁] fun _ => (h.C_right : ENNReal) := h.rnDeriv_bdd_right.choose_spec

/-- **Non-asymptotic Radon–Nikodym norm bound**, the single-pair core of
`tendsto_norm_of_tendsto_norm`: under `EquivalentMeasures P₀ P₁`, if `f : L²(P₀)` and
`g : L²(P₁)` agree a.e., then `‖g‖ ≤ K · ‖f‖` for a *fixed* constant `K`
(`= √(h.C_left)`) depending only on `h`, not on `f`/`g`. This is the exact fact behind
`SteinAsymptoticEquivalence.stein_ratio_bounded`: because `K` cannot be forced below `1`
in general and does not shrink with more data, chaining this bound in both directions
gives only a *fixed* multiplicative ratio sandwich, never a `→ 1` limit — this is the
precise, provable reason the book's literal ratio-`→ 1` conclusion needs strictly more
than bounded-density equivalence (see that theorem's docstring). -/
theorem EquivalentMeasures.norm_le
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : EquivalentMeasures P₀ P₁) {f : Lp ℝ 2 P₀} {g : Lp ℝ 2 P₁}
    (hfg : (f : Ω → ℝ) =ᵐ[P₀] (g : Ω → ℝ)) :
    ‖g‖ ≤ ((h.C_left : ENNReal) ^ (1 / 2 : ℝ)).toReal * ‖f‖ := by
  set C := h.C_left
  set r := P₁.rnDeriv P₀ with hr_def
  have hC : r ≤ᵐ[P₀] fun _ => (C : ENNReal) := h.rnDeriv_le_C_left
  have hr_aem : AEMeasurable r P₀ := (Measure.measurable_rnDeriv P₁ P₀).aemeasurable
  have hr_lt : ∀ᵐ x ∂P₀, r x < ∞ := P₁.rnDeriv_lt_top P₀
  have hP₁ : P₀.withDensity r = P₁ := Measure.withDensity_rnDeriv_eq P₁ P₀ h.abs_cont_mpr
  have key : eLpNorm g 2 P₁ ≤ (C : ENNReal) ^ (1 / 2 : ℝ) * eLpNorm f 2 P₀ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    swap; exact Lp.aestronglyMeasurable f
    swap; exact Lp.aestronglyMeasurable g
    simp only [ENNReal.toReal_ofNat]
    set G := fun x => ‖(g : Ω → ℝ) x‖ₑ ^ (2 : ℝ) with hG
    set F := fun x => ‖(f : Ω → ℝ) x‖ₑ ^ (2 : ℝ) with hF
    have hlin : (∫⁻ x, G x ∂P₁) ≤ (C : ENNReal) * ∫⁻ x, F x ∂P₀ := by
      rw [← hP₁, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ P₀ hr_aem hr_lt]
      calc ∫⁻ x, (r * G) x ∂P₀
          = ∫⁻ x, r x * F x ∂P₀ := by
            apply lintegral_congr_ae
            filter_upwards [hfg] with x hx
            simp only [hG, hF, Pi.mul_apply]
            rw [hx]
        _ ≤ ∫⁻ x, (C : ENNReal) * F x ∂P₀ := by
            apply lintegral_mono_ae
            filter_upwards [hC] with x hx
            gcongr
        _ = (C : ENNReal) * ∫⁻ x, F x ∂P₀ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    calc (∫⁻ x, G x ∂P₁) ^ (1 / 2 : ℝ)
        ≤ ((C : ENNReal) * ∫⁻ x, F x ∂P₀) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hlin (by norm_num)
      _ = (C : ENNReal) ^ (1 / 2 : ℝ) * (∫⁻ x, F x ∂P₀) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono _ key
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
    (Lp.eLpNorm_ne_top f)

/-- The mirror-image (`P₁ → P₀`) direction of `norm_le`, obtained for free via
`EquivalentMeasures.symm`. -/
theorem EquivalentMeasures.norm_le'
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : EquivalentMeasures P₀ P₁) {f : Lp ℝ 2 P₁} {g : Lp ℝ 2 P₀}
    (hfg : (f : Ω → ℝ) =ᵐ[P₁] (g : Ω → ℝ)) :
    ‖g‖ ≤ ((h.C_right : ENNReal) ^ (1 / 2 : ℝ)).toReal * ‖f‖ :=
  h.symm.norm_le hfg

/-- **Radon–Nikodym norm transfer.** Under `EquivalentMeasures P₀ P₁`, if a sequence
`f n : L²(P₀)` and a sequence `g n : L²(P₁)` are a.e. equal (as functions on `Ω`) and
`‖f n‖ → 0` in `L²(P₀)`, then `‖g n‖ → 0` in `L²(P₁)`. Derived from the non-asymptotic
`norm_le` bound, applied pointwise, via `squeeze_zero`. -/
theorem EquivalentMeasures.tendsto_norm_of_tendsto_norm
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : EquivalentMeasures P₀ P₁) {f : ℕ → Lp ℝ 2 P₀} {g : ℕ → Lp ℝ 2 P₁}
    (hfg : ∀ n, (f n : Ω → ℝ) =ᵐ[P₀] (g n : Ω → ℝ))
    (hf : Tendsto (fun n => ‖f n‖) atTop (nhds 0)) :
    Tendsto (fun n => ‖g n‖) atTop (nhds 0) := by
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => h.norm_le (hfg n)) ?_
  simpa using hf.const_mul ((h.C_left : ENNReal) ^ (1 / 2 : ℝ)).toReal

/-- The mirror-image (`P₁ → P₀`) direction of `tendsto_norm_of_tendsto_norm`, obtained
for free via `EquivalentMeasures.symm` and `rnDeriv_bdd_right`. -/
theorem EquivalentMeasures.tendsto_norm_of_tendsto_norm'
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : EquivalentMeasures P₀ P₁) {f : ℕ → Lp ℝ 2 P₁} {g : ℕ → Lp ℝ 2 P₀}
    (hfg : ∀ n, (f n : Ω → ℝ) =ᵐ[P₁] (g n : Ω → ℝ))
    (hf : Tendsto (fun n => ‖f n‖) atTop (nhds 0)) :
    Tendsto (fun n => ‖g n‖) atTop (nhds 0) :=
  h.symm.tendsto_norm_of_tendsto_norm hfg hf

/-- Under equivalence, a.e.-equality transfers between the two measures: mutual
absolute continuity forces `P₀` and `P₁` to have the same null sets, so `f =ᵐ[P₁] g`
and `f =ᵐ[P₀] g` are interchangeable. Convenience wrapper around
`MeasureTheory.AbsolutelyContinuous.ae_eq`, used throughout
`SteinAsymptoticEquivalence.lean` to move a.e.-equalities between the two sides. -/
theorem EquivalentMeasures.ae_eq_of_ae_eq_left
    {P₀ P₁ : Measure Ω} (h : EquivalentMeasures P₀ P₁) {f g : Ω → ℝ}
    (hfg : f =ᵐ[P₀] g) : f =ᵐ[P₁] g :=
  h.abs_cont_mpr.ae_eq hfg

theorem EquivalentMeasures.ae_eq_of_ae_eq_right
    {P₀ P₁ : Measure Ω} (h : EquivalentMeasures P₀ P₁) {f g : Ω → ℝ}
    (hfg : f =ᵐ[P₁] g) : f =ᵐ[P₀] g :=
  h.abs_cont_mp.ae_eq hfg

end SteinGate
