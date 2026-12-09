/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M4 foundation: outer probability (Hoffmann-Jørgensen 1985)

**Main result.** *Formalize J. Hoffmann-Jørgensen (1985), "The Law of Large Numbers for
Non-Measurable and Non-Separable Random Elements," Astérisque 131, 299–356, §2's outer/inner
probability vocabulary — `P*`, `P_*`, and the measurable-envelope-of-a-set existence fact — the
foundational language that Ossiander (1987)'s Donsker-CLT tightness proof (Theorem 3.3, M4's
open residual) is written in throughout.*

**Key finding.** Mathlib's `Measure` already coincides with the Carathéodory outer measure when
applied to an arbitrary (not necessarily measurable) set — `Measure.coe_toOuterMeasure` and
`exists_measurable_superset` (a measurable superset of the same measure — exactly Hoffmann-
Jørgensen's "measurable envelope of a set") are already present. So `outerProb`/`innerProb` here
are thin, honest wrappers around existing Mathlib machinery, not a new outer-measure theory built
from scratch — the duality/monotonicity facts below transfer directly from `μ`'s own properties.

**What this does and does not close.** This closes the *set*-level outer-probability vocabulary
(Hoffmann-Jørgensen §2, eqs. (2.x) for sets). The *function*-level measurable-envelope
construction (`f*` for an arbitrary `f`, Hoffmann-Jørgensen's (2.1)–(2.3)) — originally
flagged here as not addressed — is now **kernel-proved in `lean/SteinGate/MeasurableEnvelope.lean`**
(2026-07-06: `measurableEnvelope`, with `P*(f>a) = P(f*>a)` and the outer integral); of
Ossiander's tightness content, the symmetrization lemma (measurable case) lives in
`lean/SteinGate/Symmetrization.lean` and the Andersen–Dobric chaining step in
`lean/SteinGate/AndersenDobric.lean` (see `OPEN_OBLIGATIONS.md` for the residual). One clarifying fact is
included: outer-probability machinery is only ever *needed* for an **uncountable**-index
supremum of a function family — a countable-index supremum of measurable functions is already
measurable in Mathlib (`Measurable.iSup`), so its exceedance set already has ordinary (not
merely outer) probability, with no new theory required.

**Keystones.**
- `outerProb`/`innerProb` — Hoffmann-Jørgensen's `P*`/`P_*`, defined as `μ s` / `1 - μ sᶜ`.
- `outerProb_has_measurable_envelope` — the measurable-envelope-of-a-set existence fact
  (`Mathlib`'s `exists_measurable_superset`, restated in Hoffmann-Jørgensen's language).
- `innerProb_le_outerProb`, `outerProb_mono`, `outerProb_subadditive`, `innerProb_compl` — the
  basic duality/order properties, all inherited directly from `μ`'s own measure axioms.
- `outerProb_eq_of_measurable`/`innerProb_eq_of_measurable` — outer/inner probability collapse to
  the ordinary measure on measurable sets, as they must.

**Reference.** J. Hoffmann-Jørgensen (1985), *Astérisque* **131**, 299–356, §2 (corpus PDF
`AST_1985__131__299_0.pdf`, surfaced by the user; read this session).
-/
import Mathlib

namespace SteinGate

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **Hoffmann-Jørgensen's outer probability `P*`** — literally `μ` applied to an arbitrary
(not necessarily measurable) set. Mathlib's `Measure` already coincides with its own outer
measure on every set (`Measure.coe_toOuterMeasure`), so no new construction is needed; this is
purely a naming wrapper making the outer-probability reading explicit for M4's purposes. -/
noncomputable def outerProb (s : Set Ω) : ℝ≥0∞ := μ s

/-- **Hoffmann-Jørgensen's inner probability `P_*`**, `P_*(s) := 1 - P*(sᶜ)`. -/
noncomputable def innerProb (s : Set Ω) : ℝ≥0∞ := 1 - μ sᶜ

omit [IsProbabilityMeasure μ] in
/-- **The measurable envelope of a set** (Hoffmann-Jørgensen §2): every set `s` has a
measurable superset `t ⊇ s` with the *same* outer probability. This is exactly Mathlib's
pre-existing `exists_measurable_superset`, restated in the outer-probability vocabulary. -/
theorem outerProb_has_measurable_envelope (s : Set Ω) :
    ∃ t, s ⊆ t ∧ MeasurableSet t ∧ outerProb μ t = outerProb μ s :=
  exists_measurable_superset μ s

/-- `P_*(s) ≤ P*(s)` — a direct consequence of `μ`'s subadditivity (`μ univ ≤ μ s + μ sᶜ`),
requiring no measurability of `s`. -/
theorem innerProb_le_outerProb (s : Set Ω) : innerProb μ s ≤ outerProb μ s := by
  unfold innerProb outerProb
  have h1 : (1 : ℝ≥0∞) ≤ μ s + μ sᶜ := by
    calc (1 : ℝ≥0∞) = μ Set.univ := (measure_univ (μ := μ)).symm
      _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
  exact tsub_le_iff_right.mpr h1

omit [IsProbabilityMeasure μ] in
theorem outerProb_mono {s t : Set Ω} (h : s ⊆ t) : outerProb μ s ≤ outerProb μ t :=
  measure_mono h

omit [IsProbabilityMeasure μ] in
theorem outerProb_subadditive (s t : Set Ω) :
    outerProb μ (s ∪ t) ≤ outerProb μ s + outerProb μ t :=
  measure_union_le s t

theorem outerProb_compl_eq_one_sub_innerProb (s : Set Ω) :
    outerProb μ sᶜ = 1 - innerProb μ s := by
  unfold outerProb innerProb
  exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one (μ := μ) (s := sᶜ))).symm

omit [IsProbabilityMeasure μ] in
theorem innerProb_compl (s : Set Ω) : innerProb μ sᶜ = 1 - outerProb μ s := by
  unfold outerProb innerProb; rw [compl_compl]

omit [IsProbabilityMeasure μ] in
/-- Outer probability collapses to the ordinary measure on measurable sets, as it must. -/
theorem outerProb_eq_of_measurable {s : Set Ω} (_hs : MeasurableSet s) :
    outerProb μ s = μ s := rfl

/-- Inner probability collapses to the ordinary measure on measurable sets, as it must. -/
theorem innerProb_eq_of_measurable {s : Set Ω} (hs : MeasurableSet s) :
    innerProb μ s = μ s := by
  unfold innerProb
  rw [measure_compl hs (measure_ne_top μ s), measure_univ]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one (μ := μ) (s := s))

/-- **Outer-probability machinery is only ever needed for uncountable-index suprema.** For a
*countable* family of measurable functions, the exceedance set of the supremum is already
measurable in the ordinary sense — no outer probability required. This clarifies exactly where
the genuine non-measurability content of Ossiander's tightness argument must come from (an
uncountable index set `S`, e.g. a metric space of bracketing functions). -/
theorem measurableSet_lt_iSup_of_countable {ι : Type*} [Countable ι] (f : ι → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (a : ℝ) :
    MeasurableSet {ω | a < ⨆ i, f i ω} :=
  measurableSet_lt measurable_const (Measurable.iSup hf)

/-- **Outer probability multiplies on rectangles**: for *arbitrary* (not necessarily
measurable) sets `A`, `B`, `P*_{μ⊗ν}(A × B) = P*_μ(A) · P*_ν(B)`. This is the
product-measure fact that lets independence arguments (e.g. the symmetrization lemma) run in
outer probability over a product space with no measurability hypotheses whatsoever — Mathlib's
`Measure.prod_prod` already holds for arbitrary sets, restated here in the outer-probability
vocabulary. -/
theorem outerProb_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (ν₁ : Measure Ω₂) [SFinite ν₁] (A : Set Ω₁) (B : Set Ω₂) :
    outerProb (μ₁.prod ν₁) (A ×ˢ B) = outerProb μ₁ A * outerProb ν₁ B :=
  Measure.prod_prod A B

end SteinGate
