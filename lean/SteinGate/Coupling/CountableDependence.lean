/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Countable dependence on a product space

**Why this file exists.** Obligation #3's remaining uncountable-index case (`Plane = ℝ²`) needs
a reduction from the full product `Plane → ℝ` to countably many coordinates: a measurable
function of an uncountable product depends on countably many coordinates. Mathlib has the
set-level fact (`MeasurableSet.eq_preimage_restrict_countable`); this file packages it as a
membership criterion and lifts it to real-valued functions. Obligation #11's uncountable
suprema use the same reduction.

**What this closes.** `exists_countable_dependence_set` and
`exists_countable_dependence_real`. The second is the form Föllmer's oscillation
`oscAt i f = ⨆ |f x - f y|` over configurations agreeing off `i` needs: outside the countable
set `I`, changing a coordinate cannot change `f`.

**Roadmap.**
- ✔ `exists_countable_dependence_set`
- ✔ `exists_countable_dependence_real`
- ⏳ a countably-supported version for `oscAt` once the bridge imports this file
-/
import Mathlib

open MeasureTheory

namespace SteinGate

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **A measurable set in a product σ-algebra depends on countably many coordinates.** There is
a countable `I` such that membership in `s` is unchanged by changing coordinates outside `I`. -/
theorem exists_countable_dependence_set {s : Set (Π i, α i)} (hs : MeasurableSet s) :
    ∃ I : Set ι, I.Countable ∧ ∀ x y, (∀ i ∈ I, x i = y i) → (x ∈ s ↔ y ∈ s) := by
  obtain ⟨I, t, hI, rfl⟩ := hs.eq_preimage_restrict_countable
  refine ⟨I, hI, ?_⟩
  intro x y hxy
  have h : I.domRestrict x = I.domRestrict y := by
    funext i
    exact hxy i i.2
  rw [Set.mem_preimage, Set.mem_preimage, h]

/-- **A measurable real-valued function on a product σ-algebra depends on countably many
coordinates.** There is a countable `I` such that `f x = f y` whenever `x` and `y` agree on
`I`. -/
theorem exists_countable_dependence_real {f : (Π i, α i) → ℝ} (hf : Measurable f) :
    ∃ I : Set ι, I.Countable ∧ ∀ x y, (∀ i ∈ I, x i = y i) → f x = f y := by
  choose I hI hdep using fun q : ℚ =>
    exists_countable_dependence_set (s := f ⁻¹' Set.Iio (q : ℝ))
      (measurableSet_Iio.preimage hf)
  refine ⟨⋃ q : ℚ, I q, Set.countable_iUnion hI, ?_⟩
  intro x y hxy
  have hiff : ∀ q : ℚ, f x < (q : ℝ) ↔ f y < (q : ℝ) := by
    intro q
    exact hdep q x y (fun i hi => hxy i (Set.mem_iUnion.mpr ⟨q, hi⟩))
  apply le_antisymm
  · by_contra hcon
    push Not at hcon
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcon
    have hxq : f x < (q : ℝ) := (hiff q).mpr hq1
    linarith
  · by_contra hcon
    push Not at hcon
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcon
    have hyq : f y < (q : ℝ) := (hiff q).mp hq1
    linarith

end SteinGate
