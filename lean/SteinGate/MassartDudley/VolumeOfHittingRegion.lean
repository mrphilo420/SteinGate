/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SteinGate.MassartDudley.MassartIntegralIj
import SteinGate.MassartDudley.MassartProp135Assembly

/-!
# `VolumeOfHittingRegion` — CLOSED

This file closes the last genuinely open piece of Massart Route A's Proposition 1.35 (`j ≥ 1`
case): `VolumeOfHittingRegion` (`lean/SteinGate/MassartProp135Assembly.lean`), the volume of Dudley's
`hittingRegion` under the product measure `Measure.pi (fun _ => uniformOnUnitInterval)`.
`volumeOfHittingRegion : VolumeOfHittingRegion` (bottom of this file) is the closing theorem —
sorry-free, no ad hoc axioms.

`hittingRegion n j hjn ε` factors (see that file's docstring, 2026-07-14 entry) into a "front"
block (coordinates `< j`, matching `massartI n j ε` exactly) and a "pivot + tail" block. This
file formalizes the front block: `frontRegion n j δ`, a genuinely new set (a subset of
`Fin j → ℝ` rather than `Fin n → ℝ`, parametrized by a free threshold `δ` so it can be fed into
its own induction), together with the claim `volFrontRegion` that its volume under
`Measure.pi (fun _ : Fin j => uniformOnUnitInterval)` equals `massartI n j δ` — proved by peeling
coordinate `0` via `Mathlib`'s `measurePreserving_piFinSuccAbove`, exactly the technique the
module docstring in `MassartProp135Assembly.lean` planned but did not carry out.

**`volFrontRegion` is CLOSED sorry-free in this file** (2026-07-14): the coordinate-`0` peeling
set equality (`frontRegion_succ_eq_preimage`), the Fubini split for a set's measure in a product
of probability measures (`measureReal_prod_eq_integral_slice`, a reusable general lemma), the
translation-invariance "crux geometric step" (`shiftEquiv_image_sliceSet` /
`measureReal_sliceSet_eq_frontRegion`, converting to unrestricted Lebesgue measure via
`Measure.restrict_pi_pi` and back), and the final assembly matching `massartI`'s own recursive
`intervalIntegral` definition (`volFrontRegion`) are all proved in full, exactly following the 7-
step plan `MassartProp135Assembly.lean`'s docstring laid out.

**`hittingRegion`'s product factorization is ALSO CLOSED sorry-free** (2026-07-14, same day
follow-up): `splitEquiv` (built from `piFinSplitEquiv` — itself composing
`MeasurableEquiv.piCongrLeft`/`MeasurableEquiv.sumPiEquivProdPi` — with `piFinSuccAbove` peeling
the pivot off the front of the "rest") splits `Fin n → ℝ` into front/pivot/tail, and
`hittingRegion_eq_split` proves `hittingRegion n j hjn ε` equals the preimage under `splitEquiv`
of the literal PRODUCT `frontRegion n j ε ×ˢ pivotTailRegion (n-j-1) (ε+j/n)` — no extra
"cross-block" gluing condition needed, since `ε + (j-1)/n < ε + j/n` makes the link between the
front's own upper bound and the pivot's own lower bound automatic (`div_lt_div_self_sub_one`).

**The pivot + tail VOLUME is ALSO CLOSED sorry-free** (2026-07-14, third same-day pass):
`orderedRegion`/`volOrderedRegion` compute `pivotTailRegion`'s "ordered chain above the pivot"
piece by peeling its own pivot coordinate — no translation/shift step needed here, unlike
`volFrontRegion`'s induction, since the peeled pivot value becomes the recursion's next lower
bound directly, landing exactly on `orderedSimplexVol`'s own recursive definition
(`orderedSimplexVol (m+1) a = ∫_a^1 orderedSimplexVol m y dy`). `volPivotTailRegion` assembles
this with `orderedSimplexVol_closed` into Dudley's own second factor, and `volumeOfHittingRegion`
(bottom of this file) combines `hittingRegion_eq_split` + `measurePreserving_splitEquiv` +
`measureReal_prod_prod` + `volFrontRegion` + `volPivotTailRegion` into `VolumeOfHittingRegion`
itself — closing Massart Route A's Proposition 1.35 (`j ≥ 1` case) in full. -/

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-- The **front region**: `j`-tuples that are monotone and stay below the staircase threshold
`δ + k/n` at every coordinate `k < j`. This is the "genuinely new ingredient" the
`VolumeOfHittingRegion` docstring names: a free-standing region on `Fin j → ℝ` (rather than the
ambient `Fin n → ℝ`) so the induction on `j` can peel one coordinate at a time. -/
def frontRegion (n j : ℕ) (δ : ℝ) : Set (Fin j → ℝ) :=
  {w | Monotone w ∧ ∀ k : Fin j, w k ≤ δ + (k : ℝ) / n}

/-- `frontRegion` is measurable, by the same finite-intersection-of-coordinate-comparisons
technique `measurableSet_hittingRegion` already uses. -/
theorem measurableSet_frontRegion (n j : ℕ) (δ : ℝ) : MeasurableSet (frontRegion n j δ) := by
  change MeasurableSet
    ({w : Fin j → ℝ | Monotone w}
      ∩ {w : Fin j → ℝ | ∀ k : Fin j, w k ≤ δ + (k : ℝ) / n})
  refine MeasurableSet.inter ?_ ?_
  · have hset_eq : {w : Fin j → ℝ | Monotone w}
        = ⋂ i : Fin j, ⋂ i' : Fin j, ⋂ (_ : i ≤ i'), {w : Fin j → ℝ | w i ≤ w i'} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i i' hii' => h hii', fun h i i' hii' => h i i' hii'⟩
    rw [hset_eq]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun i' =>
      MeasurableSet.iInter (fun _ =>
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply i'))))
  · have hset_eq : {w : Fin j → ℝ | ∀ k : Fin j, w k ≤ δ + (k : ℝ) / n}
        = ⋂ k : Fin j, {w : Fin j → ℝ | w k ≤ δ + (k : ℝ) / n} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset_eq]
    exact MeasurableSet.iInter (fun k => measurableSet_le (measurable_pi_apply k) measurable_const)

/-- **Base case** `j = 0`: `frontRegion n 0 δ` is vacuously the whole (singleton) space, since
`Monotone` on `Fin 0 → ℝ` holds trivially and there are no coordinates to bound. -/
theorem frontRegion_zero (n : ℕ) (δ : ℝ) : frontRegion n 0 δ = Set.univ := by
  ext w
  simp only [frontRegion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨fun a b _ => (Fin.elim0 a), fun k => Fin.elim0 k⟩

/-- **The `j = 0` volume identity**: matches `massartI_zero`. -/
theorem volFrontRegion_zero (n : ℕ) (δ : ℝ) :
    (Measure.pi (fun _ : Fin 0 => uniformOnUnitInterval)).real (frontRegion n 0 δ)
      = massartI n 0 δ := by
  rw [frontRegion_zero, massartI_zero, probReal_univ]

/-! ## The peeled set and the coordinate-`0` splitting identity -/

/-- The peeled version of `frontRegion n (j+1) δ`, living on `ℝ × (Fin j → ℝ)` (the pivot
coordinate `x` and the remaining `j`-tuple `w'`) rather than `Fin (j+1) → ℝ`: `x` must be below
the threshold `δ`, every entry of `w'` must be at least `x` (the monotonicity link), and `w'`
itself must satisfy `frontRegion n j` at the SHIFTED threshold `δ + 1/n` (matching `massartI`'s
own recursive shift `ε ↦ ε - x + 1/n`, here with `x` already folded in as the additive `1/n`). -/
def frontRegionPeel (n j : ℕ) (δ : ℝ) : Set (ℝ × (Fin j → ℝ)) :=
  {p | p.1 ≤ δ ∧ (∀ k : Fin j, p.1 ≤ p.2 k) ∧ p.2 ∈ frontRegion n j (δ + 1 / (n : ℝ))}

theorem measurableSet_frontRegionPeel (n j : ℕ) (δ : ℝ) :
    MeasurableSet (frontRegionPeel n j δ) := by
  change MeasurableSet
    ({p : ℝ × (Fin j → ℝ) | p.1 ≤ δ}
      ∩ ({p : ℝ × (Fin j → ℝ) | ∀ k : Fin j, p.1 ≤ p.2 k}
        ∩ {p : ℝ × (Fin j → ℝ) | p.2 ∈ frontRegion n j (δ + 1 / (n : ℝ))}))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le measurable_fst measurable_const
  · have hset_eq : {p : ℝ × (Fin j → ℝ) | ∀ k : Fin j, p.1 ≤ p.2 k}
        = ⋂ k : Fin j, {p : ℝ × (Fin j → ℝ) | p.1 ≤ p.2 k} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset_eq]
    exact MeasurableSet.iInter (fun k =>
      measurableSet_le measurable_fst ((measurable_pi_apply k).comp measurable_snd))
  · exact (measurableSet_frontRegion n j (δ + 1 / (n : ℝ))).preimage measurable_snd

/-- The peeling equivalence applied to `v` unfolds to `(v 0, Fin.tail v)`. -/
theorem piFinSuccAbove_zero_apply (j : ℕ) (v : Fin (j + 1) → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0) v = (v 0, Fin.tail v) := by
  simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]

/-- **The coordinate-`0` splitting identity**: `frontRegion n (j+1) δ` is exactly the preimage of
`frontRegionPeel n j δ` under the coordinate-`0`-peeling measurable equivalence
`MeasurableEquiv.piFinSuccAbove`. This is step 1 of the `VolumeOfHittingRegion` docstring's plan,
proved via `monotone_cons_iff` (`MassartProp135Assembly.lean`) plus `Fin.cons_self_tail`. -/
theorem frontRegion_succ_eq_preimage (n j : ℕ) (δ : ℝ) :
    frontRegion n (j + 1) δ
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0)
          ⁻¹' (frontRegionPeel n j δ) := by
  ext v
  simp only [Set.mem_preimage, frontRegionPeel, frontRegion, Set.mem_ofPred_eq,
    piFinSuccAbove_zero_apply]
  have hcons : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
  have hbound_iff : (∀ k : Fin (j + 1), v k ≤ δ + (k : ℝ) / n)
      ↔ v 0 ≤ δ ∧ ∀ k : Fin j, Fin.tail v k ≤ δ + 1 / (n : ℝ) + (k : ℝ) / n := by
    constructor
    · intro h
      refine ⟨by simpa using h 0, fun k => ?_⟩
      have hk := h k.succ
      have hval : ((k.succ : Fin (j + 1)) : ℕ) = (k : ℕ) + 1 := Fin.val_succ k
      have heq : δ + ((k.succ : Fin (j + 1)) : ℝ) / n = δ + 1 / (n : ℝ) + (k : ℝ) / n := by
        rw [show ((k.succ : Fin (j + 1)) : ℝ) = ((k.succ : Fin (j+1)) : ℕ) from rfl, hval]
        push_cast; ring
      rw [heq] at hk
      simpa [Fin.tail] using hk
    · rintro ⟨h0, h'⟩ k
      induction k using Fin.cases with
      | zero => simpa using h0
      | succ k' =>
          have hk' := h' k'
          have hval : ((k'.succ : Fin (j + 1)) : ℕ) = (k' : ℕ) + 1 := Fin.val_succ k'
          have heq : δ + 1 / (n : ℝ) + (k' : ℝ) / n = δ + ((k'.succ : Fin (j + 1)) : ℝ) / n := by
            rw [show ((k'.succ : Fin (j+1)) : ℝ) = ((k'.succ : Fin (j+1)) : ℕ) from rfl, hval]
            push_cast; ring
          rw [heq] at hk'
          simpa [Fin.tail] using hk'
  have hmono_iff : Monotone v ↔ (∀ k : Fin j, v 0 ≤ Fin.tail v k) ∧ Monotone (Fin.tail v) := by
    conv_lhs => rw [← hcons]
    exact monotone_cons_iff (v 0) (Fin.tail v)
  rw [hbound_iff, hmono_iff]
  constructor
  · rintro ⟨⟨hlb, hmono'⟩, hv0, hb'⟩
    exact ⟨hv0, hlb, hmono', hb'⟩
  · rintro ⟨hv0, hlb, hmono', hb'⟩
    exact ⟨⟨hlb, hmono'⟩, hv0, hb'⟩

/-! ## The Fubini split: a reusable slice-measure identity for product probability measures -/

/-- **Fubini for `measureReal` of a set in a product of probability measures**: the measure of a
measurable `T ⊆ α × β` factors as the outer integral, over `x`, of the measure of `T`'s vertical
slice at `x`. Proved via `integral_indicator_one` (turning `measureReal` into a Bochner integral
of the indicator) and `MeasureTheory.integral_prod` (the same Fubini step
`covariance_prod_law_of_total` in `EfronSteinBoundedDifference.lean` already used). -/
theorem measureReal_prod_eq_integral_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ1 : Measure α) (μ2 : Measure β) [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2]
    (T : Set (α × β)) (hT : MeasurableSet T) :
    (μ1.prod μ2).real T = ∫ x, μ2.real (Prod.mk x ⁻¹' T) ∂μ1 := by
  have hTI : Integrable (T.indicator (1 : α × β → ℝ)) (μ1.prod μ2) :=
    (integrable_const (1 : ℝ)).indicator hT
  rw [← integral_indicator_one hT, integral_prod _ hTI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_indicator_one (hT.preimage measurable_prodMk_left)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases h : (x, y) ∈ T
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h), Pi.one_apply,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hc => h (Set.mem_preimage.mp hc))]

/-! ## The translation-invariance step (the docstring's "crux geometric step")

The `x`-slice of `frontRegionPeel n j δ` (for `x ≤ δ`) is `sliceSet n j δ x` below. Its measure
under `Measure.pi (fun _ => uniformOnUnitInterval)` equals that of `frontRegion n j` at the
SHIFTED threshold `δ + 1/n - x` — via the coordinatewise translation `w' ↦ w' - x`, which is
measure-preserving for the *unrestricted* Lebesgue measure (unlike `uniformOnUnitInterval` itself,
which is not globally shift-invariant). Converting between the restricted and unrestricted
measures uses `Measure.restrict_pi_pi`; the ambient hypothesis `δ + j/n ≤ 1` is exactly what
prevents the shifted region from ever being truncated by the `[0,1]` domain edge. -/

/-- The `x`-slice of `frontRegionPeel n j δ`. -/
def sliceSet (n j : ℕ) (δ x : ℝ) : Set (Fin j → ℝ) :=
  {w' | (∀ k : Fin j, x ≤ w' k) ∧ w' ∈ frontRegion n j (δ + 1 / (n : ℝ))}

theorem measurableSet_sliceSet (n j : ℕ) (δ x : ℝ) : MeasurableSet (sliceSet n j δ x) := by
  change MeasurableSet
    ({w' : Fin j → ℝ | ∀ k : Fin j, x ≤ w' k}
      ∩ {w' : Fin j → ℝ | w' ∈ frontRegion n j (δ + 1 / (n : ℝ))})
  refine MeasurableSet.inter ?_ (measurableSet_frontRegion n j (δ + 1 / (n : ℝ)))
  have hset_eq : {w' : Fin j → ℝ | ∀ k : Fin j, x ≤ w' k}
      = ⋂ k : Fin j, {w' : Fin j → ℝ | x ≤ w' k} := by
    ext w'; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset_eq]
  exact MeasurableSet.iInter (fun k => measurableSet_le measurable_const (measurable_pi_apply k))

/-- The `x`-slice of `frontRegionPeel n j δ` is `sliceSet n j δ x` when `x ≤ δ`, and empty
otherwise. -/
theorem frontRegionPeel_slice_eq (n j : ℕ) (δ x : ℝ) :
    Prod.mk x ⁻¹' (frontRegionPeel n j δ) = if x ≤ δ then sliceSet n j δ x else ∅ := by
  ext w'
  by_cases hx : x ≤ δ
  · simp [hx, frontRegionPeel, sliceSet]
  · simp [hx, frontRegionPeel]

/-- The unrestricted product box `[0,1]^j`, used to convert `Measure.pi (uniformOnUnitInterval^j)`
to the unrestricted Lebesgue product measure via `Measure.restrict_pi_pi`. -/
def uBox (j : ℕ) : Set (Fin j → ℝ) := Set.univ.pi (fun _ : Fin j => Set.Icc (0 : ℝ) 1)

/-- Converting `measureReal` under `Measure.pi (fun _ => uniformOnUnitInterval)` to the
unrestricted product Lebesgue measure, intersected with `uBox`. -/
theorem measureReal_pi_uniform_eq_restrict (j : ℕ) (S : Set (Fin j → ℝ)) (hS : MeasurableSet S) :
    (Measure.pi (fun _ : Fin j => uniformOnUnitInterval)).real S
      = (Measure.pi (fun _ : Fin j => (volume : Measure ℝ))).real (S ∩ uBox j) := by
  have huniform : (fun _ : Fin j => uniformOnUnitInterval)
      = fun _ : Fin j => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := rfl
  rw [huniform, ← MeasureTheory.Measure.restrict_pi_pi, measureReal_restrict_apply hS]
  rfl

/-- The whole-tuple coordinatewise translation `w ↦ w - x`, as a `MeasurableEquiv`. -/
noncomputable def shiftEquiv (j : ℕ) (x : ℝ) : (Fin j → ℝ) ≃ᵐ (Fin j → ℝ) :=
  MeasurableEquiv.piCongrRight (fun _ : Fin j => MeasurableEquiv.addRight (-x))

theorem shiftEquiv_apply (j : ℕ) (x : ℝ) (w : Fin j → ℝ) (k : Fin j) :
    shiftEquiv j x w k = w k - x := by
  change (Equiv.piCongrRight (fun _ : Fin j => (MeasurableEquiv.addRight (-x)).toEquiv)) w k
      = w k - x
  rw [Equiv.piCongrRight_apply, Pi.map_apply]
  change (MeasurableEquiv.addRight (-x)) (w k) = w k - x
  rw [MeasurableEquiv.coe_addRight]; ring

/-- `shiftEquiv j x` is measure-preserving for the unrestricted product Lebesgue measure — the
key fact `uniformOnUnitInterval` itself lacks (it is not globally shift-invariant). -/
theorem measurePreserving_shiftEquiv (j : ℕ) (x : ℝ) :
    MeasurePreserving (shiftEquiv j x)
      (Measure.pi (fun _ : Fin j => (volume : Measure ℝ))) (Measure.pi (fun _ => volume)) := by
  have h := measurePreserving_pi (fun _ : Fin j => (volume : Measure ℝ)) (fun _ => volume)
    (fun i : Fin j => measurePreserving_add_right volume (-x))
  convert h using 1
  funext w; funext k
  rw [shiftEquiv_apply]; ring

/-- **The crux geometric fact**: `shiftEquiv j x` maps `sliceSet n j δ x ∩ uBox j` bijectively
onto `frontRegion n j (δ + 1/n - x) ∩ uBox j`. The nontrivial part is that the SAME box `[0,1]^j`
appears on both sides — the ambient hypothesis `hδj : δ + j/n ≤ 1` is exactly what guarantees the
shifted region's own upper-bound constraint never gets truncated by the domain edge (the subtlety
flagged in `MassartProp135Assembly.lean`'s docstring). -/
theorem shiftEquiv_image_sliceSet (n j : ℕ) (hn : 0 < n) (δ x : ℝ) (hx0 : 0 ≤ x)
    (hδj : δ + (j : ℝ) / n ≤ 1) :
    (shiftEquiv j x) '' (sliceSet n j δ x ∩ uBox j)
      = frontRegion n j (δ + 1 / (n : ℝ) - x) ∩ uBox j := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  ext w''
  simp only [Set.mem_image, Set.mem_inter_iff, sliceSet, uBox, frontRegion, Set.mem_ofPred_eq,
    Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · rintro ⟨w', ⟨⟨hlb, hmono, hbd⟩, hbox⟩, heq⟩
    have hkey : ∀ k, w'' k = w' k - x := by
      intro k; rw [← heq]; exact (shiftEquiv_apply j x w' k).symm
    refine ⟨⟨?_, fun k => ?_⟩, fun k => ?_⟩
    · intro a b hab
      have := hmono hab
      have ha := hkey a; have hb := hkey b
      linarith
    · have := hbd k
      have hk := hkey k
      linarith
    · constructor
      · have := hlb k; have hk := hkey k; linarith
      · have := (hbox k).2; have hk := hkey k; linarith
  · rintro ⟨⟨hmono, hbd⟩, hbox⟩
    have hkltj : ∀ k : Fin j, (k : ℝ) + 1 ≤ (j : ℝ) := by
      intro k
      have : (k : ℕ) + 1 ≤ j := k.isLt
      exact_mod_cast this
    have hupper : ∀ k : Fin j, w'' k + x ≤ 1 := by
      intro k
      have h1 := hbd k
      have h2 := hkltj k
      have h3 : ((k : ℝ) + 1) / n ≤ (j : ℝ) / n := by gcongr
      have h4 : ((k : ℝ) + 1) / n = 1 / (n : ℝ) + (k : ℝ) / n := by ring
      linarith
    refine ⟨fun k => w'' k + x, ⟨⟨fun k => by dsimp only; linarith [(hbox k).1], ?_, ?_⟩, ?_⟩, ?_⟩
    · intro a b hab
      have := hmono hab
      linarith
    · intro k
      dsimp only
      have := hbd k
      linarith
    · intro k
      dsimp only
      exact ⟨by linarith [(hbox k).1], hupper k⟩
    · funext k
      rw [shiftEquiv_apply]; ring

/-- **The translation lemma**: the `x`-slice of `frontRegionPeel n j δ` has the same
`Measure.pi (fun _ => uniformOnUnitInterval)`-measure as `frontRegion n j` at the shifted
threshold `δ + 1/n - x` — step 5 of the `VolumeOfHittingRegion` docstring's plan. -/
theorem measureReal_sliceSet_eq_frontRegion (n j : ℕ) (hn : 0 < n) (δ x : ℝ) (hx0 : 0 ≤ x)
    (hδj : δ + (j : ℝ) / n ≤ 1) :
    (Measure.pi (fun _ : Fin j => uniformOnUnitInterval)).real (sliceSet n j δ x)
      = (Measure.pi (fun _ : Fin j => uniformOnUnitInterval)).real
          (frontRegion n j (δ + 1 / (n : ℝ) - x)) := by
  rw [measureReal_pi_uniform_eq_restrict j (sliceSet n j δ x) (measurableSet_sliceSet n j δ x),
    measureReal_pi_uniform_eq_restrict j (frontRegion n j (δ + 1 / (n : ℝ) - x))
      (measurableSet_frontRegion n j _),
    ← shiftEquiv_image_sliceSet n j hn δ x hx0 hδj]
  have hpm := measurePreserving_shiftEquiv j x
  have hAmeas : MeasurableSet (sliceSet n j δ x ∩ uBox j) :=
    (measurableSet_sliceSet n j δ x).inter (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))
  have hpre : (shiftEquiv j x) ⁻¹' ((shiftEquiv j x) '' (sliceSet n j δ x ∩ uBox j))
      = sliceSet n j δ x ∩ uBox j :=
    Set.preimage_image_eq _ (shiftEquiv j x).injective
  conv_lhs => rw [← hpre]
  rw [MeasurePreserving.measureReal_preimage hpm
    (MeasurableSet.nullMeasurableSet ((shiftEquiv j x).measurableSet_image.mpr hAmeas))]

/-! ## Assembling the induction -/

/-- `massartI n j`, shifted and reflected, is interval-integrable on `[0, δ]` — needed to convert
between the Bochner integral over `uniformOnUnitInterval` and `massartI`'s own recursive
`intervalIntegral` definition. Proved via `massartI_closed`'s explicit polynomial closed form
(valid since the shifted argument `δ + 1/n - x` stays `≥ 1/n > 0` throughout `[0, δ]`). -/
theorem massartI_intervalIntegrable_shift (n j : ℕ) (hn : 0 < n) (δ : ℝ) (hδ0 : 0 ≤ δ) :
    IntervalIntegrable (fun x => massartI n j (δ + 1 / (n : ℝ) - x)) MeasureTheory.volume 0 δ := by
  cases j with
  | zero =>
    simp only [massartI_zero]
    exact intervalIntegrable_const
  | succ k =>
    have heq : Set.EqOn (fun x => massartI n (k + 1) (δ + 1 / (n : ℝ) - x))
        (fun x => (δ + 1 / (n : ℝ) - x)
          * (((k : ℝ) + 1) / n + (δ + 1 / (n : ℝ) - x)) ^ k / (Nat.factorial (k + 1) : ℝ))
        (Set.uIoc (0 : ℝ) δ) := by
      intro x hx
      rw [Set.uIoc_of_le hδ0] at hx
      apply massartI_closed n hn k (δ + 1 / (n : ℝ) - x)
      have hxle : x ≤ δ := hx.2
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      linarith
    rw [intervalIntegrable_congr heq]
    apply Continuous.intervalIntegrable
    fun_prop

/-- **The outer-integral conversion**: a Bochner integral over `uniformOnUnitInterval` of a
function that vanishes past `δ` (`0 ≤ δ ≤ 1`) equals the `intervalIntegral` over `[0, δ]` of the
un-truncated function — matching `massartI_succ`'s own recursive definition exactly. -/
theorem integral_uniform_ite (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (F : ℝ → ℝ)
    (hF : IntervalIntegrable F MeasureTheory.volume 0 δ) :
    ∫ x, (if x ≤ δ then F x else 0) ∂uniformOnUnitInterval = ∫ x in (0 : ℝ)..δ, F x := by
  have huniform : uniformOnUnitInterval
      = (MeasureTheory.volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := rfl
  rw [huniform]
  change (∫ x in Set.Icc (0 : ℝ) 1, (if x ≤ δ then F x else 0) ∂MeasureTheory.volume) = _
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1)]
  have hIF : IntervalIntegrable (fun x => if x ≤ δ then F x else 0) MeasureTheory.volume 0 δ := by
    refine hF.congr ?_
    intro x hx
    rw [Set.uIoc_of_le hδ0] at hx
    simp [hx.2]
  have hI2 : IntervalIntegrable (fun x => if x ≤ δ then F x else 0) MeasureTheory.volume δ 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro x hx
    rw [Set.uIoc_of_le hδ1] at hx
    simp [not_le.mpr hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ) hIF hI2]
  have h1 : (∫ x in (0 : ℝ)..δ, (if x ≤ δ then F x else 0)) = ∫ x in (0 : ℝ)..δ, F x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hδ0] at hx
    simp [hx.2]
  have h2 : (∫ x in δ..(1 : ℝ), (if x ≤ δ then F x else 0)) = 0 := by
    rw [intervalIntegral.integral_of_le hδ1,
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      simp only [Set.mem_Ioc] at hx
      simp [not_le.mpr hx.1]
  rw [h1, h2, add_zero]

/-- **`volFrontRegion`**: the main induction. `frontRegion n j δ`'s `Measure.pi (fun _ =>
uniformOnUnitInterval)`-measure equals `massartI n j δ` exactly, for `0 ≤ δ` and `δ + j/n ≤ 1` —
the front-region volume identity `MassartProp135Assembly.lean`'s docstring names as the
genuinely new ingredient `VolumeOfHittingRegion` needs. -/
theorem volFrontRegion (n : ℕ) (hn : 0 < n) :
    ∀ (j : ℕ) (δ : ℝ), 0 ≤ δ → δ + (j : ℝ) / n ≤ 1 →
      (Measure.pi (fun _ : Fin j => uniformOnUnitInterval)).real (frontRegion n j δ)
        = massartI n j δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  intro j
  induction j with
  | zero => intro δ _ _; exact volFrontRegion_zero n δ
  | succ k ih =>
    intro δ hδ0 hbound
    have hbound' : δ + ((k : ℝ) + 1) / n ≤ 1 := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rwa [hcast] at hbound
    have hδk : δ + (k : ℝ) / n ≤ 1 := by
      have h1 : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n := by gcongr; linarith
      linarith
    rw [frontRegion_succ_eq_preimage,
      MeasurePreserving.measureReal_preimage
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => uniformOnUnitInterval) 0)
        (measurableSet_frontRegionPeel n k δ).nullMeasurableSet,
      measureReal_prod_eq_integral_slice uniformOnUnitInterval
        (Measure.pi (fun _ : Fin k => uniformOnUnitInterval)) (frontRegionPeel n k δ)
        (measurableSet_frontRegionPeel n k δ)]
    have hae : ∀ᵐ x ∂uniformOnUnitInterval,
        (Measure.pi (fun _ : Fin k => uniformOnUnitInterval)).real
            (Prod.mk x ⁻¹' (frontRegionPeel n k δ))
          = if x ≤ δ then massartI n k (δ + 1 / (n : ℝ) - x) else 0 := by
      have hmem : ∀ᵐ x ∂uniformOnUnitInterval, x ∈ Set.Icc (0 : ℝ) 1 :=
        MeasureTheory.ae_restrict_mem measurableSet_Icc
      filter_upwards [hmem] with x hx
      rw [frontRegionPeel_slice_eq]
      by_cases hxδ : x ≤ δ
      · simp only [hxδ, ite_true]
        rw [measureReal_sliceSet_eq_frontRegion n k hn δ x hx.1 hδk]
        refine ih (δ + 1 / (n : ℝ) - x) ?_ ?_
        · have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
          linarith
        · have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
          have hdiv : ((k : ℝ) + 1) / n = (k : ℝ) / n + 1 / (n : ℝ) := by ring
          linarith [hbound', hx.1, hdiv]
      · simp [hxδ]
    have hδ1 : δ ≤ 1 := by
      have hknonneg : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
      linarith
    rw [integral_congr_ae hae,
      integral_uniform_ite δ hδ0 hδ1 (fun x => massartI n k (δ + 1 / (n : ℝ) - x))
        (massartI_intervalIntegrable_shift n k hn δ hδ0),
      massartI_succ]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [show δ + 1 / (n : ℝ) - x = δ - x + 1 / (n : ℝ) from by ring]

/-! ## Towards the pivot + tail assembly (first primitive, not yet wired in)

`VolumeOfHittingRegion` itself needs `hittingRegion n j hjn ε`'s volume under the FULL
`Fin n`-indexed product measure, factoring into front (`Fin j`, now closed above) × pivot
(`Fin 1`, at index `j`) × tail (`Fin (n-j-1)`). The front/rest split below is the first
reusable piece: a genuine `MeasurableEquiv` splitting `Fin (a+b) → α` into `(Fin a → α) ×
(Fin b → α)`, built (unlike the ad hoc `finSumFinEquiv`/`arrowCongr` route, whose
`Measure.prod_eq` proof obligation needs checking on ARBITRARY measurable rectangles, not just
`Set.univ.pi` boxes) as a composition of two already-measure-preserving Mathlib primitives —
`MeasurableEquiv.piCongrLeft` (reindexing along `finSumFinEquiv`) and
`MeasurableEquiv.sumPiEquivProdPi` (splitting a sum-indexed `Measure.pi`) — so its own
measure-preservation is free by composition, no bespoke rectangle computation needed. -/

/-- Splits `Fin (a+b) → α` into `(Fin a → α) × (Fin b → α)` (front `a` coordinates, back `b`
coordinates), as a `MeasurableEquiv`. -/
noncomputable def piFinAddEquiv (a b : ℕ) (α : Type*) [MeasurableSpace α] :
    (Fin (a + b) → α) ≃ᵐ (Fin a → α) × (Fin b → α) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => α) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => α))

/-- `piFinAddEquiv` is measure-preserving for `Measure.pi (fun _ => μ)`, by composing
`measurePreserving_piCongrLeft` with `measurePreserving_sumPiEquivProdPi` — no new rectangle
computation. -/
theorem measurePreserving_piFinAddEquiv (a b : ℕ) (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (piFinAddEquiv a b ℝ)
      (Measure.pi (fun _ : Fin (a + b) => μ))
      ((Measure.pi (fun _ : Fin a => μ)).prod (Measure.pi (fun _ : Fin b => μ))) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (a + b) => μ) finSumFinEquiv).symm.trans
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => μ))

/-! ## The pivot + tail assembly

**Revised, simpler plan** (superseding the "three-way monotone split" scoping note above): rather
than a genuine three-way split with an explicit cross-block linking condition, observe that
`hittingRegion`'s front block (bounded above by `ε + k/n ≤ ε + (j-1)/n`) and its pivot/tail block
(bounded below by the pivot value, itself `> ε + j/n`) never actually need to be compared —
`ε + (j-1)/n < ε + j/n` makes the cross-inequality (front's last entry ≤ pivot) automatic given
each block's OWN separate constraints, exactly as this file's original docstring (2026-07-14,
`MassartProp135Assembly.lean`) already observed. So `hittingRegion` factors as a literal PRODUCT
`frontRegion n j ε ×ˢ pivotTailRegion (n-j) (ε+j/n)` (no extra glue condition to prove) — and the
"pivot/tail" region itself is even simpler than `frontRegion`: peeling its own first coordinate
(the pivot) needs no translation/shift argument at all, landing directly on `orderedSimplexVol`'s
own recursive definition. -/

theorem piFinAddEquiv_apply (a b : ℕ) (α : Type*) [MeasurableSpace α] (v : Fin (a + b) → α) :
    piFinAddEquiv a b α v
      = (fun i : Fin a => v (finSumFinEquiv (Sum.inl i)),
          fun k : Fin b => v (finSumFinEquiv (Sum.inr k))) := by
  change (Equiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => α))
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => α) finSumFinEquiv).symm v) = _
  rw [Equiv.sumPiEquivProdPi_apply]
  have hsymm : ∀ i' : Fin a ⊕ Fin b,
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => α) finSumFinEquiv).symm v i'
        = v (finSumFinEquiv i') := by
    intro i'
    change (Equiv.piCongrLeft (fun _ : Fin (a + b) => α) finSumFinEquiv).symm v i' = _
    exact Equiv.piCongrLeft_symm_apply (fun _ : Fin (a + b) => α) finSumFinEquiv v i'
  simp only [hsymm]

/-- The front component of `piFinAddEquiv` reads off the original tuple at the `Fin.castAdd`
embedding. -/
theorem piFinAddEquiv_apply_left (a b : ℕ) (α : Type*) [MeasurableSpace α]
    (v : Fin (a + b) → α) (i : Fin a) :
    (piFinAddEquiv a b α v).1 i = v (Fin.castAdd b i) := by
  rw [piFinAddEquiv_apply]
  simp [finSumFinEquiv_apply_left]

/-- The back component of `piFinAddEquiv` reads off the original tuple at the `Fin.natAdd`
embedding. -/
theorem piFinAddEquiv_apply_right (a b : ℕ) (α : Type*) [MeasurableSpace α]
    (v : Fin (a + b) → α) (k : Fin b) :
    (piFinAddEquiv a b α v).2 k = v (Fin.natAdd a k) := by
  rw [piFinAddEquiv_apply]
  simp [finSumFinEquiv_apply_right]

/-- **`piFinAddEquiv`, generalized to an arbitrary proof `n = a + b`** rather than requiring the
index type to be *literally* `Fin (a+b)` — the form actually needed to split `hittingRegion`'s
ambient `Fin n`. -/
noncomputable def piFinSplitEquiv (n a b : ℕ) (h : n = a + b) (α : Type*) [MeasurableSpace α] :
    (Fin n → α) ≃ᵐ (Fin a → α) × (Fin b → α) :=
  h ▸ piFinAddEquiv a b α

theorem measurePreserving_piFinSplitEquiv (n a b : ℕ) (h : n = a + b) (μ : Measure ℝ)
    [SigmaFinite μ] :
    MeasurePreserving (piFinSplitEquiv n a b h ℝ) (Measure.pi (fun _ : Fin n => μ))
      ((Measure.pi (fun _ : Fin a => μ)).prod (Measure.pi (fun _ : Fin b => μ))) := by
  subst h
  exact measurePreserving_piFinAddEquiv a b μ

theorem piFinSplitEquiv_apply_left (n a b : ℕ) (h : n = a + b) (α : Type*) [MeasurableSpace α]
    (v : Fin n → α) (i : Fin a) :
    (piFinSplitEquiv n a b h α v).1 i = v (Fin.cast h.symm (Fin.castAdd b i)) := by
  subst h; exact piFinAddEquiv_apply_left a b α v i

theorem piFinSplitEquiv_apply_right (n a b : ℕ) (h : n = a + b) (α : Type*) [MeasurableSpace α]
    (v : Fin n → α) (k : Fin b) :
    (piFinSplitEquiv n a b h α v).2 k = v (Fin.cast h.symm (Fin.natAdd a k)) := by
  subst h; exact piFinAddEquiv_apply_right a b α v k

/-! ## The three-way front / pivot / tail split

`splitEquiv` splits `Fin n → ℝ` into front (`Fin j → ℝ`, coordinates `< j`), pivot (`ℝ`,
coordinate `j`), and tail (`Fin (n-j-1) → ℝ`, coordinates `> j`) — by first using
`piFinSplitEquiv` to split off the front `j` coordinates (choosing the "rest" size as the
literal `(n-j-1)+1` shape `piFinSuccAbove` expects, avoiding a second cast), then
`MeasurableEquiv.piFinSuccAbove` to peel the pivot off the front of that rest. -/

/-- Splits `Fin n → ℝ` into front (`Fin j → ℝ`), pivot (`ℝ`), and tail (`Fin (n-j-1) → ℝ`). -/
noncomputable def splitEquiv (n j : ℕ) (hjn : j < n) :
    (Fin n → ℝ) ≃ᵐ (Fin j → ℝ) × ℝ × (Fin (n - j - 1) → ℝ) :=
  (piFinSplitEquiv n j ((n - j - 1) + 1) (by omega) ℝ).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - j - 1) + 1) => ℝ) 0))

/-- `splitEquiv` is measure-preserving, mapping `Measure.pi (uniformOnUnitInterval^n)` to the
product of the front, pivot, and tail measures. -/
theorem measurePreserving_splitEquiv (n j : ℕ) (hjn : j < n) (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (splitEquiv n j hjn) (Measure.pi (fun _ : Fin n => μ))
      ((Measure.pi (fun _ : Fin j => μ)).prod
        (μ.prod (Measure.pi (fun _ : Fin (n - j - 1) => μ)))) :=
  (measurePreserving_piFinSplitEquiv n j ((n - j - 1) + 1) (by omega) μ).trans
    (MeasurePreserving.prod (MeasurePreserving.id (Measure.pi (fun _ : Fin j => μ)))
      (measurePreserving_piFinSuccAbove (fun _ : Fin ((n - j - 1) + 1) => μ) 0))

/-- The front component reads off `v` at the same numeric index. -/
theorem splitEquiv_apply_front (n j : ℕ) (hjn : j < n) (v : Fin n → ℝ) (i : Fin j) :
    (splitEquiv n j hjn v).1 i = v ⟨i, by omega⟩ := by
  change (piFinSplitEquiv n j ((n - j - 1) + 1) (by omega) ℝ v).1 i = _
  rw [piFinSplitEquiv_apply_left]
  congr 1

/-- The pivot component reads off `v` at index `j`. -/
theorem splitEquiv_apply_pivot (n j : ℕ) (hjn : j < n) (v : Fin n → ℝ) :
    (splitEquiv n j hjn v).2.1 = v ⟨j, hjn⟩ := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - j - 1) + 1) => ℝ) 0
    (piFinSplitEquiv n j ((n - j - 1) + 1) (by omega) ℝ v).2).1 = _
  rw [MeasurableEquiv.piFinSuccAbove_apply]
  change (piFinSplitEquiv n j ((n - j - 1) + 1) (by omega) ℝ v).2 0 = _
  rw [piFinSplitEquiv_apply_right]
  congr 1

/-- The tail component reads off `v` at index `j+1+m`. -/
theorem splitEquiv_apply_tail (n j : ℕ) (hjn : j < n) (v : Fin n → ℝ) (m : Fin (n - j - 1)) :
    (splitEquiv n j hjn v).2.2 m = v ⟨j + 1 + m, by omega⟩ := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - j - 1) + 1) => ℝ) 0
    (piFinSplitEquiv n j ((n - j - 1) + 1) (by omega) ℝ v).2).2 m = _
  rw [MeasurableEquiv.piFinSuccAbove_apply]
  change (piFinSplitEquiv n j ((n - j - 1) + 1) (by omega) ℝ v).2 (Fin.succAbove 0 m) = _
  rw [piFinSplitEquiv_apply_right]
  rw [Fin.zero_succAbove]
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
  omega

/-- The `cons pivot tail` combined "rest" tuple, evaluated at any `k`, matches `v` at the
corresponding original index `j + k`. -/
theorem splitEquiv_apply_rest (n j : ℕ) (hjn : j < n) (v : Fin n → ℝ) (k : Fin (n - j - 1 + 1)) :
    (Fin.cons (splitEquiv n j hjn v).2.1 (splitEquiv n j hjn v).2.2 : Fin (n - j - 1 + 1) → ℝ) k
      = v ⟨j + k, by omega⟩ := by
  induction k using Fin.cases with
  | zero =>
      change (splitEquiv n j hjn v).2.1 = v ⟨j + 0, by omega⟩
      rw [splitEquiv_apply_pivot]
      congr 1
  | succ m =>
      change (splitEquiv n j hjn v).2.2 m = v ⟨j + (m.succ : Fin (n - j - 1 + 1)), by omega⟩
      rw [splitEquiv_apply_tail]
      congr 1
      apply Fin.ext
      change j + 1 + (m : ℕ) = j + ((m.succ : Fin (n - j - 1 + 1)) : ℕ)
      simp only [Fin.val_succ]
      omega

/-! ## `hittingRegion` factors as `frontRegion ×ˢ pivotTailRegion`

The key simplification (superseding the "three-way monotone split" scoping note this file
originally carried): `hittingRegion`'s front block is bounded ABOVE by `ε + k/n ≤ ε + (j-1)/n`
for `k < j`, while its pivot is bounded BELOW by (strictly) `> ε + j/n`. Since
`ε + (j-1)/n < ε + j/n`, the cross-inequality "front's last entry ≤ pivot" is automatically true
given each block's own separate constraints — no extra glue condition needs proving. So
`hittingRegion` factors as a literal product, `frontRegion n j ε ×ˢ pivotTailRegion (n-j-1)
(ε+j/n)`, once transported through `splitEquiv`. -/

/-- The pivot + tail region: the pivot exceeds `θ`, and `cons pivot tail` (the pivot prepended to
the tail) is monotone. -/
def pivotTailRegion (m : ℕ) (θ : ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  {p | ¬ (p.1 ≤ θ) ∧ Monotone (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)}

/-- For `a : Fin n` with `a.val ≥ j`, reindexing back via `j + (a-j)` recovers `a`. -/
theorem reindex_ge (n j : ℕ) (a : Fin n) (ha : j ≤ (a : ℕ)) :
    (⟨j + ((a : ℕ) - j), by omega⟩ : Fin n) = a := by
  apply Fin.ext
  change j + ((a : ℕ) - j) = a
  omega

theorem div_lt_div_self_sub_one (j n : ℕ) (hn : 0 < n) :
    ((j : ℝ) - 1) / n < (j : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply div_lt_div_of_pos_right (by linarith) hnR

/-- **`hittingRegion` factors as a product**, transported through `splitEquiv`. The forward
direction restricts `Monotone v` to the front block and to the `cons`-combined pivot/tail block;
the reverse direction reassembles `Monotone v` from those two pieces via the automatic
cross-inequality argument above (case-split on whether each of a pair of indices `a ≤ b` lies in
the front block or the pivot/tail block). -/
theorem hittingRegion_eq_split (n j : ℕ) (hjn : j < n) (ε : ℝ) :
    hittingRegion n j hjn ε
      = (splitEquiv n j hjn) ⁻¹'
          (frontRegion n j ε ×ˢ pivotTailRegion (n - j - 1) (ε + (j : ℝ) / n)) := by
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le j) hjn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  ext v
  simp only [Set.mem_preimage, Set.mem_prod, hittingRegion, frontRegion, pivotTailRegion,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hmono, hbound, hpivot⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro a b hab
      rw [splitEquiv_apply_front, splitEquiv_apply_front]
      exact hmono (show (⟨a, by omega⟩ : Fin n) ≤ ⟨b, by omega⟩ from hab)
    · intro k
      rw [splitEquiv_apply_front]
      exact hbound ⟨k, by omega⟩ k.isLt
    · rw [splitEquiv_apply_pivot]; exact hpivot
    · intro a b hab
      change (Fin.cons (splitEquiv n j hjn v).2.1 (splitEquiv n j hjn v).2.2
          : Fin (n - j - 1 + 1) → ℝ) a
        ≤ (Fin.cons (splitEquiv n j hjn v).2.1 (splitEquiv n j hjn v).2.2
          : Fin (n - j - 1 + 1) → ℝ) b
      rw [splitEquiv_apply_rest, splitEquiv_apply_rest]
      have hab' : (a : ℕ) ≤ (b : ℕ) := hab
      exact hmono (Fin.mk_le_mk.mpr (by omega))
  · rintro ⟨⟨hmonof, hboundf⟩, hpivot, hmonor⟩
    have hpivot' : ¬ v ⟨j, hjn⟩ ≤ ε + (j : ℝ) / n := by
      rw [← splitEquiv_apply_pivot n j hjn v]; exact hpivot
    refine ⟨?_, ?_, hpivot'⟩
    · intro a b hab
      rcases lt_or_ge (a : ℕ) j with ha | ha
      · rcases lt_or_ge (b : ℕ) j with hb | hb
        · have h1 := hmonof (show (⟨(a : ℕ), ha⟩ : Fin j) ≤ ⟨(b : ℕ), hb⟩ from hab)
          rwa [splitEquiv_apply_front, splitEquiv_apply_front] at h1
        · have h1 := hboundf ⟨(a : ℕ), ha⟩
          rw [splitEquiv_apply_front] at h1
          have hfa : v a ≤ ε + (j : ℝ) / n := by
            have h1' : v a ≤ ε + (a : ℝ) / n := h1
            have han : (a : ℝ) ≤ (j : ℝ) - 1 := by
              have hlt : (a : ℕ) + 1 ≤ j := ha
              have hcast := (Nat.cast_le (α := ℝ)).mpr hlt
              push_cast at hcast
              linarith
            have hmono2 : (a : ℝ) / n ≤ ((j : ℝ) - 1) / n :=
              div_le_div_of_nonneg_right han hnR.le
            have hstep := div_lt_div_self_sub_one j n hnpos
            linarith
          have hrb : ε + (j : ℝ) / n ≤ v b := by
            have h0 : (Fin.cons (splitEquiv n j hjn v).2.1 (splitEquiv n j hjn v).2.2
                : Fin (n - j - 1 + 1) → ℝ) 0 ≤
              (Fin.cons (splitEquiv n j hjn v).2.1 (splitEquiv n j hjn v).2.2
                : Fin (n - j - 1 + 1) → ℝ) ⟨(b : ℕ) - j, by omega⟩ := by
              apply hmonor
              change (0 : ℕ) ≤ (b : ℕ) - j
              omega
            simp only [Fin.cons_zero] at h0
            rw [splitEquiv_apply_rest] at h0
            have h0' : (splitEquiv n j hjn v).2.1
                ≤ v (⟨j + ((b : ℕ) - j), by omega⟩ : Fin n) := h0
            rw [splitEquiv_apply_pivot, reindex_ge n j b hb] at h0'
            have hgt : ε + (j : ℝ) / n < v ⟨j, hjn⟩ := not_le.mp hpivot'
            linarith
          linarith
      · have hb : j ≤ (b : ℕ) := by omega
        have h0 : (Fin.cons (splitEquiv n j hjn v).2.1 (splitEquiv n j hjn v).2.2
            : Fin (n - j - 1 + 1) → ℝ) ⟨(a : ℕ) - j, by omega⟩ ≤
          (Fin.cons (splitEquiv n j hjn v).2.1 (splitEquiv n j hjn v).2.2
            : Fin (n - j - 1 + 1) → ℝ) ⟨(b : ℕ) - j, by omega⟩ := by
          apply hmonor
          change (a : ℕ) - j ≤ (b : ℕ) - j
          have hab' : (a : ℕ) ≤ (b : ℕ) := hab
          omega
        rw [splitEquiv_apply_rest, splitEquiv_apply_rest, reindex_ge n j a ha,
          reindex_ge n j b hb] at h0
        exact h0
    · intro k hk
      have h1 := hboundf ⟨k, hk⟩
      rwa [splitEquiv_apply_front] at h1

/-! ## The pivot/tail volume: peeling `pivotTailRegion`'s own pivot down to `orderedSimplexVol`

`pivotTailRegion m θ`'s `Monotone (cons p.1 p.2)` conjunct is, by definition, exactly
`p.2 ∈ orderedRegion m p.1` below — an "ordered chain above `p.1`" region. Peeling the FIRST
coordinate of such a chain needs no translation/shift step (unlike `frontRegion`'s own
induction): the recursion lands directly on `orderedSimplexVol`'s own recursive definition
`orderedSimplexVol (m+1) a = ∫_a^1 orderedSimplexVol m y dy`. -/

/-- An "ordered chain `x ≤ tail_0 ≤ tail_1 ≤ ⋯ ≤ 1`" region — matches `orderedSimplexVol`'s own
shape exactly. -/
def orderedRegion (m : ℕ) (x : ℝ) : Set (Fin m → ℝ) :=
  {tail | Monotone (Fin.cons x tail : Fin (m + 1) → ℝ)}

theorem measurableSet_orderedRegion (m : ℕ) (x : ℝ) : MeasurableSet (orderedRegion m x) := by
  change MeasurableSet {tail : Fin m → ℝ | Monotone (Fin.cons x tail : Fin (m + 1) → ℝ)}
  have heq : {tail : Fin m → ℝ | Monotone (Fin.cons x tail : Fin (m + 1) → ℝ)}
      = ⋂ i : Fin (m + 1), ⋂ i' : Fin (m + 1), ⋂ (_ : i ≤ i'),
        {tail : Fin m → ℝ | (Fin.cons x tail : Fin (m + 1) → ℝ) i
          ≤ (Fin.cons x tail : Fin (m + 1) → ℝ) i'} := by
    ext tail
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i i' hii' => h hii', fun h i i' hii' => h i i' hii'⟩
  rw [heq]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun i' =>
    MeasurableSet.iInter (fun _ => ?_)))
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-- **Base case** `m = 0`: `orderedRegion 0 x` is vacuously the whole space. -/
theorem orderedRegion_zero (x : ℝ) : orderedRegion 0 x = Set.univ := by
  ext tail
  simp only [orderedRegion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro a b hab
  induction a using Fin.cases with
  | zero => induction b using Fin.cases with
    | zero => simp
    | succ b' => exact Fin.elim0 b'
  | succ a' => exact absurd a'.isLt (by omega)

theorem volOrderedRegion_zero (x : ℝ) :
    (Measure.pi (fun _ : Fin 0 => uniformOnUnitInterval)).real (orderedRegion 0 x)
      = orderedSimplexVol 0 x := by
  rw [orderedRegion_zero, probReal_univ]
  rfl

/-- The peeled version of `orderedRegion (m+1) x`, living on `ℝ × (Fin m → ℝ)`: the new pivot
`y` must exceed `x`, and the rest must itself be an ordered chain above `y`. -/
def orderedRegionPeel (m : ℕ) (x : ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  {p | x ≤ p.1 ∧ p.2 ∈ orderedRegion m p.1}

theorem measurableSet_orderedRegionPeel (m : ℕ) (x : ℝ) :
    MeasurableSet (orderedRegionPeel m x) := by
  change MeasurableSet
    ({p : ℝ × (Fin m → ℝ) | x ≤ p.1} ∩ {p : ℝ × (Fin m → ℝ) | p.2 ∈ orderedRegion m p.1})
  refine MeasurableSet.inter (measurableSet_le measurable_const measurable_fst) ?_
  change MeasurableSet {p : ℝ × (Fin m → ℝ) | Monotone (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)}
  have heq : {p : ℝ × (Fin m → ℝ) | Monotone (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)}
      = ⋂ i : Fin (m + 1), ⋂ i' : Fin (m + 1), ⋂ (_ : i ≤ i'),
        {p : ℝ × (Fin m → ℝ) | (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) i
          ≤ (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) i'} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i i' hii' => h hii', fun h i i' hii' => h i i' hii'⟩
  rw [heq]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun i' =>
    MeasurableSet.iInter (fun _ => ?_)))
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-- **The coordinate-`0` splitting identity for `orderedRegion`**: no translation needed, unlike
`frontRegion_succ_eq_preimage` — the new pivot value becomes the recursion's next lower bound
directly. -/
theorem orderedRegion_succ_eq_preimage (m : ℕ) (x : ℝ) :
    orderedRegion (m + 1) x
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
          ⁻¹' (orderedRegionPeel m x) := by
  ext tail
  simp only [Set.mem_preimage, orderedRegionPeel, orderedRegion, Set.mem_ofPred_eq,
    piFinSuccAbove_zero_apply]
  have hcons : Fin.cons (tail 0) (Fin.tail tail) = tail := Fin.cons_self_tail tail
  constructor
  · intro hmono
    rw [monotone_cons_iff] at hmono
    obtain ⟨hlb, hmono'⟩ := hmono
    have hlb0 : x ≤ tail 0 := by simpa using hlb 0
    refine ⟨hlb0, ?_⟩
    have : Monotone (Fin.cons (tail 0) (Fin.tail tail)) := hcons ▸ hmono'
    exact this
  · rintro ⟨hlb0, hmono'⟩
    rw [monotone_cons_iff] at hmono'
    obtain ⟨hlb', hmono''⟩ := hmono'
    have htail_iff : Monotone tail
        ↔ (∀ k : Fin m, tail 0 ≤ Fin.tail tail k) ∧ Monotone (Fin.tail tail) :=
      hcons ▸ monotone_cons_iff (tail 0) (Fin.tail tail)
    have hmonotail : Monotone tail := htail_iff.mpr ⟨hlb', hmono''⟩
    rw [monotone_cons_iff]
    refine ⟨?_, hmonotail⟩
    intro k
    induction k using Fin.cases with
    | zero => simpa using hlb0
    | succ k' =>
        have hk : tail 0 ≤ tail k'.succ := hlb' k'
        linarith [le_trans hlb0 hk]

/-- **The upper-tail outer-integral conversion**: analogous to `integral_uniform_ite` but for a
function that is nonzero above (rather than below) a threshold `θ`. -/
theorem integral_uniform_ite_ge (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (F : ℝ → ℝ)
    (hF : IntervalIntegrable F volume θ 1) :
    ∫ x, (if θ ≤ x then F x else 0) ∂uniformOnUnitInterval = ∫ x in θ..(1 : ℝ), F x := by
  have huniform : uniformOnUnitInterval
      = (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := rfl
  rw [huniform]
  change (∫ x in Set.Icc (0 : ℝ) 1, (if θ ≤ x then F x else 0) ∂volume) = _
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1)]
  have hne : ∀ᵐ x ∂volume, x ≠ θ := compl_mem_ae_iff.mpr (measure_singleton θ)
  have hI1 : IntervalIntegrable (fun x => if θ ≤ x then F x else 0) volume 0 θ := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    have huIoc : Set.uIoc (0 : ℝ) θ = Set.Ioc 0 θ := Set.uIoc_of_le hθ0
    rw [huIoc]
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with x hx0 hmem
    have hnle : ¬ (θ ≤ x) := fun h => hx0 (le_antisymm hmem.2 h)
    simp [hnle]
  have hI2 : IntervalIntegrable (fun x => if θ ≤ x then F x else 0) volume θ 1 := by
    refine hF.congr_ae ?_
    have huIoc : Set.uIoc θ (1 : ℝ) = Set.Ioc θ 1 := Set.uIoc_of_le hθ1
    rw [huIoc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hmem
    simp [hmem.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ) hI1 hI2]
  have h1 : (∫ x in (0 : ℝ)..θ, (if θ ≤ x then F x else 0)) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)),
      intervalIntegral.integral_zero]
    have hne' : ∀ᵐ x ∂volume, x ≠ θ := hne
    filter_upwards [hne'] with x hx hmem
    rw [Set.uIoc_of_le hθ0] at hmem
    have hxθ : x ≤ θ := hmem.2
    have hnle : ¬ (θ ≤ x) := fun h => hx (le_antisymm hxθ h)
    simp [hnle]
  have h2 : (∫ x in θ..(1 : ℝ), (if θ ≤ x then F x else 0)) = ∫ x in θ..(1 : ℝ), F x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hθ1] at hx
    simp [hx.1]
  rw [h1, h2, zero_add]

/-- **The strict-inequality variant** of `integral_uniform_ite_ge`, matching `pivotTailRegion`'s
own `¬ (p.1 ≤ θ)` condition exactly. Differs from the non-strict version only at the single
point `x = θ` (measure zero), so the integral value is unchanged. -/
theorem integral_uniform_ite_gt (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (F : ℝ → ℝ)
    (hF : IntervalIntegrable F volume θ 1) :
    ∫ x, (if θ < x then F x else 0) ∂uniformOnUnitInterval = ∫ x in θ..(1 : ℝ), F x := by
  rw [← integral_uniform_ite_ge θ hθ0 hθ1 F hF]
  apply MeasureTheory.integral_congr_ae
  have hne : ∀ᵐ x ∂uniformOnUnitInterval, x ≠ θ := by
    have h0 : uniformOnUnitInterval {θ} = 0 := by
      unfold uniformOnUnitInterval
      simp [measure_singleton]
    exact compl_mem_ae_iff.mpr h0
  filter_upwards [hne] with x hx
  by_cases h : θ < x
  · simp [h, h.le]
  · have h' : ¬ (θ ≤ x) := fun hc => h (lt_of_le_of_ne hc (Ne.symm hx))
    simp [h, h']

/-- **`volOrderedRegion`**: `orderedRegion m x`'s volume equals `orderedSimplexVol m x`, for
`0 ≤ x ≤ 1` — the pivot/tail analogue of `volFrontRegion`, but simpler (no translation step). -/
theorem volOrderedRegion (m : ℕ) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (Measure.pi (fun _ : Fin m => uniformOnUnitInterval)).real (orderedRegion m x)
        = orderedSimplexVol m x := by
  induction m with
  | zero => intro x _ _; exact volOrderedRegion_zero x
  | succ k ih =>
    intro x hx0 hx1
    rw [orderedRegion_succ_eq_preimage,
      MeasurePreserving.measureReal_preimage
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => uniformOnUnitInterval) 0)
        (measurableSet_orderedRegionPeel k x).nullMeasurableSet,
      measureReal_prod_eq_integral_slice uniformOnUnitInterval
        (Measure.pi (fun _ : Fin k => uniformOnUnitInterval)) (orderedRegionPeel k x)
        (measurableSet_orderedRegionPeel k x)]
    have hae : ∀ᵐ y ∂uniformOnUnitInterval,
        (Measure.pi (fun _ : Fin k => uniformOnUnitInterval)).real
            (Prod.mk y ⁻¹' (orderedRegionPeel k x))
          = if x ≤ y then orderedSimplexVol k y else 0 := by
      have hmem : ∀ᵐ y ∂uniformOnUnitInterval, y ∈ Set.Icc (0 : ℝ) 1 :=
        MeasureTheory.ae_restrict_mem measurableSet_Icc
      filter_upwards [hmem] with y hy
      by_cases hxy : x ≤ y
      · have hpre : Prod.mk y ⁻¹' (orderedRegionPeel k x) = orderedRegion k y := by
          ext tail
          simp only [Set.mem_preimage, orderedRegionPeel, orderedRegion, Set.mem_ofPred_eq, hxy,
            true_and]
        rw [hpre, ite_eq_left hxy, ih y (le_trans hx0 hxy) hy.2]
      · have hpre : Prod.mk y ⁻¹' (orderedRegionPeel k x) = ∅ := by
          ext tail
          simp only [Set.mem_preimage, orderedRegionPeel, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hxy', _⟩
          exact hxy hxy'
        rw [hpre, ite_eq_right hxy]
        simp
    rw [MeasureTheory.integral_congr_ae hae]
    have hInt : IntervalIntegrable (fun y => orderedSimplexVol k y) volume x 1 := by
      have heq : Set.EqOn (fun y => orderedSimplexVol k y)
          (fun y => (1 - y) ^ k / (Nat.factorial k : ℝ)) (Set.uIoc x 1) := by
        intro y hy
        rw [Set.uIoc_of_le hx1] at hy
        exact orderedSimplexVol_closed k y hy.2
      rw [intervalIntegrable_congr heq]
      apply Continuous.intervalIntegrable
      fun_prop
    rw [integral_uniform_ite_ge x hx0 hx1 (fun y => orderedSimplexVol k y) hInt,
      orderedSimplexVol_succ]

theorem measurableSet_pivotTailRegion (m : ℕ) (θ : ℝ) :
    MeasurableSet (pivotTailRegion m θ) := by
  change MeasurableSet
    ({p : ℝ × (Fin m → ℝ) | ¬ (p.1 ≤ θ)}
      ∩ {p : ℝ × (Fin m → ℝ) | Monotone (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)})
  refine MeasurableSet.inter (measurableSet_le measurable_fst measurable_const).compl ?_
  have heq : {p : ℝ × (Fin m → ℝ) | Monotone (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)}
      = ⋂ i : Fin (m + 1), ⋂ i' : Fin (m + 1), ⋂ (_ : i ≤ i'),
        {p : ℝ × (Fin m → ℝ) | (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) i
          ≤ (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) i'} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i i' hii' => h hii', fun h i i' hii' => h i i' hii'⟩
  rw [heq]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun i' =>
    MeasurableSet.iInter (fun _ => ?_)))
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-- **`volPivotTailRegion`**: `pivotTailRegion m θ`'s volume under
`uniformOnUnitInterval.prod (Measure.pi (uniformOnUnitInterval^m))` equals the SECOND factor of
Dudley's own Proposition 1.35 formula, exactly. -/
theorem volPivotTailRegion (m : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (uniformOnUnitInterval.prod (Measure.pi (fun _ : Fin m => uniformOnUnitInterval))).real
        (pivotTailRegion m θ)
      = (∫ x in θ..(1 : ℝ), (1 - x) ^ m) / (Nat.factorial m : ℝ) := by
  rw [measureReal_prod_eq_integral_slice uniformOnUnitInterval
    (Measure.pi (fun _ : Fin m => uniformOnUnitInterval)) (pivotTailRegion m θ)
    (measurableSet_pivotTailRegion m θ)]
  have hae : ∀ᵐ x ∂uniformOnUnitInterval,
      (Measure.pi (fun _ : Fin m => uniformOnUnitInterval)).real
          (Prod.mk x ⁻¹' (pivotTailRegion m θ))
        = if θ < x then orderedSimplexVol m x else 0 := by
    have hmem : ∀ᵐ x ∂uniformOnUnitInterval, x ∈ Set.Icc (0 : ℝ) 1 :=
      MeasureTheory.ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem] with x hx
    by_cases hθx : θ < x
    · have hpre : Prod.mk x ⁻¹' (pivotTailRegion m θ) = orderedRegion m x := by
        ext tail
        simp only [Set.mem_preimage, pivotTailRegion, orderedRegion, Set.mem_ofPred_eq,
          not_le.mpr hθx, not_false_eq_true, true_and]
      rw [hpre, ite_eq_left hθx, volOrderedRegion m x hx.1 hx.2]
    · have hpre : Prod.mk x ⁻¹' (pivotTailRegion m θ) = ∅ := by
        ext tail
        simp only [Set.mem_preimage, pivotTailRegion, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨hθx', _⟩
        exact hθx (not_le.mp hθx')
      rw [hpre, ite_eq_right hθx]
      simp
  rw [MeasureTheory.integral_congr_ae hae]
  have hInt : IntervalIntegrable (fun x => orderedSimplexVol m x) volume θ 1 := by
    have heq : Set.EqOn (fun x => orderedSimplexVol m x)
        (fun x => (1 - x) ^ m / (Nat.factorial m : ℝ)) (Set.uIoc θ 1) := by
      intro x hx
      rw [Set.uIoc_of_le hθ1] at hx
      exact orderedSimplexVol_closed m x hx.2
    rw [intervalIntegrable_congr heq]
    apply Continuous.intervalIntegrable
    fun_prop
  rw [integral_uniform_ite_gt θ hθ0 hθ1 (fun x => orderedSimplexVol m x) hInt]
  have hcongr : (∫ x in θ..(1 : ℝ), orderedSimplexVol m x)
      = ∫ x in θ..(1 : ℝ), (1 - x) ^ m / (Nat.factorial m : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hθ1] at hx
    exact orderedSimplexVol_closed m x hx.2
  rw [hcongr, intervalIntegral.integral_div]

/-! ## The final assembly -/

/-- **`VolumeOfHittingRegion`, CLOSED.** Combines `hittingRegion_eq_split` (the product
factorization), `measurePreserving_splitEquiv` + `Measure.prod_prod` (turning the preimage's
measure into a product of two real factors), `volFrontRegion` (the front factor, matching
`massartI n j ε` exactly), and `volPivotTailRegion` (the pivot/tail factor, matching Dudley's
own second factor exactly). This is Proposition 1.35's `j ≥ 1` case in full. -/
theorem volumeOfHittingRegion : VolumeOfHittingRegion := by
  intro n j hjn ε hj1 hε hlo hhi
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le j) hjn
  rw [hittingRegion_eq_split n j hjn ε,
    MeasurePreserving.measureReal_preimage
      (measurePreserving_splitEquiv n j hjn uniformOnUnitInterval)
      ((measurableSet_frontRegion n j ε).prod
        (measurableSet_pivotTailRegion (n - j - 1) (ε + (j : ℝ) / n))).nullMeasurableSet,
    measureReal_prod_prod, volFrontRegion n hn j ε hε.le hhi,
    volPivotTailRegion (n - j - 1) (ε + (j : ℝ) / n) hlo hhi]
  ring

/-- **`ProbToIjJj`, CLOSED.** The probability-to-integral reduction is now fully proved,
combining `probToIjJj_of_volumeOfHittingRegion` (which reduces `ProbToIjJj` to
`VolumeOfHittingRegion`) with `volumeOfHittingRegion` (the product-measure volume computation
just proved above). This completes the `j ≥ 1` case of Dudley's Proposition 1.35. -/
theorem probToIjJj : ProbToIjJj :=
  probToIjJj_of_volumeOfHittingRegion volumeOfHittingRegion

end SteinGate
