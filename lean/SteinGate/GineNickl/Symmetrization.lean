/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M4: the symmetrization lemma (measurable case)

**Main result.** *Formalize Ossiander (1987), Lemma 3.1 (the symmetrization lemma, cited there
to Pollard 1982), the second of the four pieces M4's Donsker-tightness residual decomposes
into: for independent, identically-distributed random elements `X, Y` of a normed space, with
`Y`'s tail controlled by a Chebyshev-type bound `μ{‖Y‖>ε} ≤ θ²/ε²`,*
```
  μ{‖X‖>η} ≤ ε²/(ε²-θ²) · μ{‖X-Y‖>η-ε}      (0 ≤ θ < ε).
```
*This lets a tightness argument replace tail bounds on the original process by tail bounds on
the symmetrized (difference) process, whose covariance structure matches the original exactly.*

**Scope: measurable case only.** Ossiander states this for `‖·‖_S := sup_{s∈S} |·(s)|`, the
sup-norm of a stochastic process indexed by a possibly-**uncountable** set `S` — a quantity
that is generally *non-measurable*, forcing the whole argument into Hoffmann-Jørgensen's outer-
probability (`P*`) framework throughout. This file proves the **measurable** special case
(`X`, `Y` themselves measurable, e.g. valid whenever `S` is countable — see
`SteinGate.measurableSet_lt_iSup_of_countable` in `OuterProbability.lean`) via the classical
elementary argument: reconstructed from first principles (an independence + Chebyshev
argument), not reproduced from Pollard 1982 directly (unavailable in a machine-readable form
this session). **The genuinely uncountable-index, outer-probability case is now ALSO
kernel-proved** (2026-07-06, `symmetrization_chebyshev_outer` below): on a product space
`μ ⊗ ν` — the canonical model of an independent pair, and Ossiander's own symmetrized-copy
setting — the classical argument runs verbatim in `P*` with **no measurability hypotheses at
all**, because outer probability multiplies on arbitrary rectangles
(`outerProb_prod` in `OuterProbability.lean`, from Mathlib's arbitrary-set
`Measure.prod_prod`) and the complement/Chebyshev step only needs the set-level duality
`innerProb ≤ outerProb`. The function-level measurable envelope
(`lean/SteinGate/MeasurableEnvelope.lean`, same day) additionally converts every `P*` tail set
appearing here into an ordinary probability of a measurable envelope-exceedance event
(`outerProb_exists_abs_lt_eq_measure_envelope`).

**Proof idea.** On `{‖X‖>η}∩{‖Y‖≤ε}`, the triangle inequality gives `‖X-Y‖ ≥ ‖X‖-‖Y‖ > η-ε`, so
this event is contained in `{‖X-Y‖>η-ε}`. By independence,
`μ({‖X‖>η}∩{‖Y‖≤ε}) = μ{‖X‖>η}·μ{‖Y‖≤ε}`, giving `measurable_symmetrization`. Combining with a
Chebyshev bound `μ{‖Y‖>ε}≤θ²/ε²` (so `μ{‖Y‖≤ε}≥1-θ²/ε²=(ε²-θ²)/ε²`) and dividing through gives
the full lemma, `symmetrization_chebyshev`, matching Ossiander's eq. (3.3) exactly.

**Keystones.**
- `symm_inclusion` — the elementary set inclusion from the triangle inequality.
- `measurable_symmetrization` — the independence step (`IndepFun.measure_inter_preimage_eq_mul`).
- `symmetrization_chebyshev` — the full lemma, Ossiander's eq. (3.3).

**Reference.** M. Ossiander (1987), "A Central Limit Theorem Under Metric Entropy with L²
Bracketing," *Ann. Probab.* 15(3), 897–919, Lemma 3.1 (p. 904).
-/
import Mathlib
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] in
/-- **Core symmetrization inclusion**: on the event `{‖X‖>η} ∩ {‖Y‖≤ε}`, the triangle
inequality gives `‖X-Y‖ ≥ ‖X‖-‖Y‖ > η-ε`. -/
theorem symm_inclusion (X Y : Ω → E) (η ε : ℝ) :
    {ω | η < ‖X ω‖} ∩ {ω | ‖Y ω‖ ≤ ε} ⊆ {ω | η - ε < ‖X ω - Y ω‖} := by
  intro ω hω
  obtain ⟨h1, h2⟩ := hω
  simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
  have htri : ‖X ω‖ - ‖Y ω‖ ≤ ‖X ω - Y ω‖ := norm_sub_norm_le (X ω) (Y ω)
  linarith

omit [IsProbabilityMeasure μ] in
/-- **Measurable symmetrization lemma** (Ossiander 1987 Lemma 3.1 / Pollard 1982, measurable
special case): for independent `X, Y : Ω → E` (e.g. `Y` an independent copy of `X`), the tail
probability of `X` is controlled by that of `X - Y`, weighted by how concentrated `Y` is. -/
theorem measurable_symmetrization (X Y : Ω → E) (_hX : Measurable X) (_hY : Measurable Y)
    (hindep : IndepFun X Y μ) (η ε : ℝ) :
    μ {ω | η < ‖X ω‖} * μ {ω | ‖Y ω‖ ≤ ε} ≤ μ {ω | η - ε < ‖X ω - Y ω‖} := by
  have hsub := symm_inclusion X Y η ε
  have hmeasA : MeasurableSet {x : E | η < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hmeasB : MeasurableSet {y : E | ‖y‖ ≤ ε} :=
    measurableSet_le measurable_norm measurable_const
  have hpre : {ω | η < ‖X ω‖} ∩ {ω | ‖Y ω‖ ≤ ε}
      = X ⁻¹' {x : E | η < ‖x‖} ∩ Y ⁻¹' {y : E | ‖y‖ ≤ ε} := rfl
  have hindepAB := hindep.measure_inter_preimage_eq_mul {x : E | η < ‖x‖} {y : E | ‖y‖ ≤ ε}
    hmeasA hmeasB
  calc μ {ω | η < ‖X ω‖} * μ {ω | ‖Y ω‖ ≤ ε}
      = μ ({ω | η < ‖X ω‖} ∩ {ω | ‖Y ω‖ ≤ ε}) := by rw [hpre]; exact hindepAB.symm
    _ ≤ μ {ω | η - ε < ‖X ω - Y ω‖} := measure_mono hsub

/-- **The full symmetrization lemma** (Ossiander 1987, eq. (3.3)), measurable case: if `Y` has
a second-moment (Chebyshev) tail bound `μ{‖Y‖>ε} ≤ θ²/ε²` for `0 ≤ θ < ε`, then
`μ{‖X‖>η} ≤ ε²/(ε²-θ²) · μ{‖X-Y‖>η-ε}`. -/
theorem symmetrization_chebyshev (X Y : Ω → E) (hX : Measurable X) (hY : Measurable Y)
    (hindep : IndepFun X Y μ) (η ε θ : ℝ) (hθ0 : 0 ≤ θ) (hθε : θ < ε)
    (hcheby : μ {ω | ε < ‖Y ω‖} ≤ ENNReal.ofReal (θ ^ 2 / ε ^ 2)) :
    μ {ω | η < ‖X ω‖} ≤ ENNReal.ofReal (ε ^ 2 / (ε ^ 2 - θ ^ 2)) * μ {ω | η - ε < ‖X ω - Y ω‖} := by
  have hε0 : (0 : ℝ) < ε := lt_of_le_of_lt hθ0 hθε
  have hden0 : (0 : ℝ) < ε ^ 2 - θ ^ 2 := by nlinarith
  have hmain := measurable_symmetrization X Y hX hY hindep η ε
  have hmeasYc : MeasurableSet {ω | ε < ‖Y ω‖} := measurableSet_lt measurable_const hY.norm
  have hcompl : {ω | ‖Y ω‖ ≤ ε} = {ω | ε < ‖Y ω‖}ᶜ := by ext ω; simp [not_lt]
  have hYcheby : (1 : ℝ≥0∞) - ENNReal.ofReal (θ ^ 2 / ε ^ 2) ≤ μ {ω | ‖Y ω‖ ≤ ε} := by
    rw [hcompl, measure_compl hmeasYc (measure_ne_top μ _), measure_univ]
    exact tsub_le_tsub_left hcheby 1
  have hstep1 : μ {ω | η < ‖X ω‖} * (1 - ENNReal.ofReal (θ ^ 2 / ε ^ 2))
      ≤ μ {ω | η - ε < ‖X ω - Y ω‖} := by
    calc μ {ω | η < ‖X ω‖} * (1 - ENNReal.ofReal (θ ^ 2 / ε ^ 2))
        ≤ μ {ω | η < ‖X ω‖} * μ {ω | ‖Y ω‖ ≤ ε} := mul_le_mul_right hYcheby _
      _ ≤ _ := hmain
  have hratio_pos : (0 : ℝ) < 1 - θ ^ 2 / ε ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hcoeff_eq : (1 : ℝ≥0∞) - ENNReal.ofReal (θ ^ 2 / ε ^ 2)
      = ENNReal.ofReal (1 - θ ^ 2 / ε ^ 2) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  rw [hcoeff_eq] at hstep1
  have hfinal : μ {ω | η < ‖X ω‖}
      ≤ μ {ω | η - ε < ‖X ω - Y ω‖} / (ENNReal.ofReal (1 - θ ^ 2 / ε ^ 2)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
    exact hstep1
  rw [ENNReal.div_eq_inv_mul] at hfinal
  have hcoeff2 : (ENNReal.ofReal (1 - θ ^ 2 / ε ^ 2))⁻¹
      = ENNReal.ofReal (ε ^ 2 / (ε ^ 2 - θ ^ 2)) := by
    rw [← ENNReal.ofReal_inv_of_pos hratio_pos]
    congr 1
    field_simp
  rwa [hcoeff2] at hfinal

/-! ## The uncountable-index case, in outer probability

Ossiander states Lemma 3.1 for `‖·‖_S = sup_{s∈S} |·(s)|` over a possibly-**uncountable** `S`,
where the sup-exceedance events are non-measurable in general and the whole statement lives in
Hoffmann-Jørgensen's `P*`. With `outerProb_prod` (outer probability multiplies on *arbitrary*
rectangles of a product measure) the classical argument runs verbatim in outer probability on
a product space, with no measurability hypotheses whatsoever: independence of `X` and `Y` is
expressed structurally by placing them on the two factors of `μ ⊗ ν` — the canonical model of
an independent pair, and exactly Ossiander's own setting (a symmetrized copy on a product
space). The sup-exceedance events are phrased in their `∃`-form, matching
`AndersenDobric.lean`'s tail sets and `MeasurableEnvelope.lean`'s consumer bridge. -/

/-- **Process-level symmetrization inclusion**: if some coordinate of `X` exceeds `η` in
absolute value while *every* coordinate of `Y` is bounded by `ε`, then some coordinate of
`X - Y` exceeds `η - ε` — the pointwise triangle inequality, uniformly in the index. -/
theorem symm_inclusion_process {Ω₁ Ω₂ T : Type*} (X : Ω₁ → T → ℝ) (Y : Ω₂ → T → ℝ)
    (η ε : ℝ) :
    {ω | ∃ s, η < |X ω s|} ×ˢ {ω | ∀ s, |Y ω s| ≤ ε}
      ⊆ {p : Ω₁ × Ω₂ | ∃ s, η - ε < |X p.1 s - Y p.2 s|} := by
  rintro ⟨ω₁, ω₂⟩ ⟨⟨s, hs⟩, hYb⟩
  refine ⟨s, ?_⟩
  have h1 : |X ω₁ s| - |Y ω₂ s| ≤ |X ω₁ s - Y ω₂ s| := abs_sub_abs_le_abs_sub _ _
  have h2 := hYb s
  linarith

/-- **The symmetrization lemma in outer probability, over an arbitrary (uncountable) index
set** — Ossiander (1987) Lemma 3.1 *as stated*, `P*` throughout: for processes `X`, `Y` on
the two factors of a product probability space (the structural form of independence) with
`Y`'s sup-tail controlled in outer probability by a Chebyshev-type bound
`P*(sup_s |Y(s)| > ε) ≤ θ²/ε²`,
```
  P*(sup_s |X(s)| > η) ≤ ε²/(ε²-θ²) · P*(sup_s |X(s)-Y(s)| > η-ε)    (0 ≤ θ < ε).
```
No measurability of any event is assumed; the independence step is `outerProb_prod`
(arbitrary-rectangle multiplicativity) and the complement step is the set-level duality
`innerProb ≤ outerProb`. This removes the "measurable case only" scope restriction of
`symmetrization_chebyshev` above. -/
theorem symmetrization_chebyshev_outer {Ω₁ Ω₂ T : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (ν₁ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    (X : Ω₁ → T → ℝ) (Y : Ω₂ → T → ℝ) {η ε θ : ℝ} (hθ : 0 ≤ θ) (hθε : θ < ε)
    (hcheby : outerProb ν₁ {ω | ∃ s, ε < |Y ω s|} ≤ ENNReal.ofReal (θ ^ 2 / ε ^ 2)) :
    outerProb μ₁ {ω | ∃ s, η < |X ω s|}
      ≤ ENNReal.ofReal (ε ^ 2 / (ε ^ 2 - θ ^ 2)) *
        outerProb (μ₁.prod ν₁) {p | ∃ s, η - ε < |X p.1 s - Y p.2 s|} := by
  have hε : (0 : ℝ) < ε := hθ.trans_lt hθε
  have hden0 : (0 : ℝ) < ε ^ 2 - θ ^ 2 := by nlinarith
  -- The good `Y`-event is the complement of the tail event.
  have hcompl : {ω | ∀ s, |Y ω s| ≤ ε} = {ω | ∃ s, ε < |Y ω s|}ᶜ := by
    ext ω
    simp [not_lt]
  -- Chebyshev lower bound on the good event, via inner-≤-outer duality.
  have hYgood : (1 : ℝ≥0∞) - ENNReal.ofReal (θ ^ 2 / ε ^ 2)
      ≤ outerProb ν₁ {ω | ∀ s, |Y ω s| ≤ ε} := by
    calc (1 : ℝ≥0∞) - ENNReal.ofReal (θ ^ 2 / ε ^ 2)
        ≤ 1 - outerProb ν₁ {ω | ∃ s, ε < |Y ω s|} := tsub_le_tsub_left hcheby 1
      _ = innerProb ν₁ {ω | ∃ s, ε < |Y ω s|}ᶜ := (innerProb_compl ν₁ _).symm
      _ ≤ outerProb ν₁ {ω | ∃ s, ε < |Y ω s|}ᶜ := innerProb_le_outerProb ν₁ _
      _ = outerProb ν₁ {ω | ∀ s, |Y ω s| ≤ ε} := by rw [hcompl]
  -- The independence step: rectangle multiplicativity + the inclusion.
  have hstep1 : outerProb μ₁ {ω | ∃ s, η < |X ω s|} * (1 - ENNReal.ofReal (θ ^ 2 / ε ^ 2))
      ≤ outerProb (μ₁.prod ν₁) {p | ∃ s, η - ε < |X p.1 s - Y p.2 s|} := by
    calc outerProb μ₁ {ω | ∃ s, η < |X ω s|} * (1 - ENNReal.ofReal (θ ^ 2 / ε ^ 2))
        ≤ outerProb μ₁ {ω | ∃ s, η < |X ω s|} * outerProb ν₁ {ω | ∀ s, |Y ω s| ≤ ε} :=
          mul_le_mul_right hYgood _
      _ = outerProb (μ₁.prod ν₁)
            ({ω | ∃ s, η < |X ω s|} ×ˢ {ω | ∀ s, |Y ω s| ≤ ε}) :=
          (outerProb_prod μ₁ ν₁ _ _).symm
      _ ≤ _ := outerProb_mono _ (symm_inclusion_process X Y η ε)
  -- ENNReal endgame, identical to the measurable case above.
  have hratio_pos : (0 : ℝ) < 1 - θ ^ 2 / ε ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have hcoeff_eq : (1 : ℝ≥0∞) - ENNReal.ofReal (θ ^ 2 / ε ^ 2)
      = ENNReal.ofReal (1 - θ ^ 2 / ε ^ 2) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  rw [hcoeff_eq] at hstep1
  have hfinal : outerProb μ₁ {ω | ∃ s, η < |X ω s|}
      ≤ outerProb (μ₁.prod ν₁) {p | ∃ s, η - ε < |X p.1 s - Y p.2 s|}
        / ENNReal.ofReal (1 - θ ^ 2 / ε ^ 2) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
    exact hstep1
  rw [ENNReal.div_eq_inv_mul] at hfinal
  have hcoeff2 : (ENNReal.ofReal (1 - θ ^ 2 / ε ^ 2))⁻¹
      = ENNReal.ofReal (ε ^ 2 / (ε ^ 2 - θ ^ 2)) := by
    rw [← ENNReal.ofReal_inv_of_pos hratio_pos]
    congr 1
    field_simp
  rwa [hcoeff2] at hfinal

end SteinGate
