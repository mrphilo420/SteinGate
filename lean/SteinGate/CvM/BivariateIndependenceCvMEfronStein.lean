/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The concrete `2n`-coordinate product space for `hD`'s Efron–Stein route

`BivariateIndependenceCvMOrderGrid.lean` works with a fully general `Finset ι`/`X Y : ι → Ω → ℝ`
sample and proves the deterministic reduction of `hD` to a bounded-difference property of the
"top-`k`"/"top-`l`" order-statistic sets. `SltEfronStein.lean` (ported from
`external/lean-stat-learning-theory`) supplies the general Efron–Stein variance inequality for
`f : (Fin N → Ω) → ℝ`, `N` independent coordinates. Neither is, by itself, the concrete setting
`hD` needs — this file supplies that: a specific probability space with `2n` iid coordinates
(the `n` `X`-values and `n` `Y`-values under the null that both processes are independent and
atomless), on which `BivariateIndependenceCvMOrderGrid.lean`'s abstract `ι`/`Ω`/`X`/`Y` can be
instantiated concretely, matching the shape `efronStein` needs.

**The construction.** `EfronOmega n := Fin (n + n) → ℝ` (iid coordinates, real-valued — any
atomless law works; `OrderStatistics.lean`'s `uniformOnUnitInterval` is used concretely).
`efronX`/`efronY : Fin n → EfronOmega n → ℝ` project out the first/last `n` coordinates via
`Fin.castAdd`/`Fin.natAdd`. Independence of the full `2n`-coordinate family (`Measure.pi`'s own
coordinates are independent, `iIndepFun_pi`) descends to `efronX`, `efronY`, and their
*disjointness* (no `X`-coordinate is ever the same slot as a `Y`-coordinate, since `castAdd`'s
range is `< n` and `natAdd`'s range is `≥ n`) is what makes "resample one `X`-coordinate, hold
`Y` fixed" (the hypothesis `card_sdiff_topKSetX_le_one` needs) a genuine, meaningful operation
here — not just a bookkeeping abstraction.

**Scope.** This file builds the space and the independence/injectivity facts. It does *not* yet
connect `card_sdiff_topKSetX_le_one`'s pointwise bounded-difference fact to `efronStein`'s actual
hypothesis (`∫ (f x - condExpExceptCoord i f x)^2`, an integral, not a pointwise comparison) —
that remains separate, further work, along with the mean and the final Chebyshev step.
-/
import Mathlib
import SteinGate.OrderStatistics.OrderStatistics
import SteinGate.CvM.BivariateIndependenceCvMOrderGrid
import SteinGate.Chaining.SltEfronStein

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-- The ambient product space: `n + n` iid real coordinates, the first `n` giving the
`X`-sample, the last `n` giving the `Y`-sample. -/
abbrev EfronOmega (n : ℕ) : Type := Fin (n + n) → ℝ

/-- Every coordinate carries the same atomless law (`OrderStatistics.lean`'s uniform-on-`[0,1]`
law; any atomless law would do). -/
noncomputable def efronMeasures (n : ℕ) : Fin (n + n) → Measure ℝ :=
  fun _ => uniformOnUnitInterval

noncomputable def efronMeasure (n : ℕ) : Measure (EfronOmega n) := Measure.pi (efronMeasures n)

instance efronMeasures_isProbabilityMeasure (n : ℕ) (i : Fin (n + n)) :
    IsProbabilityMeasure (efronMeasures n i) :=
  isProbabilityMeasure_uniformOnUnitInterval

instance efronMeasure_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (efronMeasure n) := by
  unfold efronMeasure
  infer_instance

/-- The `X`-sample: the first `n` coordinates. -/
noncomputable def efronX (n : ℕ) : Fin n → EfronOmega n → ℝ :=
  fun a ω => ω (Fin.castAdd n a)

/-- The `Y`-sample: the last `n` coordinates. -/
noncomputable def efronY (n : ℕ) : Fin n → EfronOmega n → ℝ :=
  fun a ω => ω (Fin.natAdd n a)

/-- The raw coordinate projections of the product space are jointly independent — the basic
fact `Measure.pi`'s own structure gives, via Mathlib's `iIndepFun_pi`. -/
theorem efron_proj_iIndepFun (n : ℕ) :
    iIndepFun (fun (i : Fin (n + n)) (ω : EfronOmega n) => ω i) (efronMeasure n) :=
  iIndepFun_pi (μ := efronMeasures n) (fun _ => aemeasurable_id)

theorem efronX_iIndepFun (n : ℕ) : iIndepFun (efronX n) (efronMeasure n) :=
  (efron_proj_iIndepFun n).precomp (g := Fin.castAdd n) (Fin.castAdd_injective n n)

theorem efronY_iIndepFun (n : ℕ) : iIndepFun (efronY n) (efronMeasure n) :=
  (efron_proj_iIndepFun n).precomp (g := Fin.natAdd n) (Fin.natAdd_injective n n)

theorem efronX_measurable (n : ℕ) (a : Fin n) : Measurable (efronX n a) :=
  measurable_pi_apply _

theorem efronY_measurable (n : ℕ) (a : Fin n) : Measurable (efronY n a) :=
  measurable_pi_apply _

theorem efronX_law (n : ℕ) (a : Fin n) :
    (efronMeasure n).map (efronX n a) = uniformOnUnitInterval :=
  (measurePreserving_eval (μ := efronMeasures n) (Fin.castAdd n a)).map_eq

theorem efronY_law (n : ℕ) (a : Fin n) :
    (efronMeasure n).map (efronY n a) = uniformOnUnitInterval :=
  (measurePreserving_eval (μ := efronMeasures n) (Fin.natAdd n a)).map_eq

/-- **`X` is a.s. injective on `Fin n`** — via `OrderStatistics.lean`'s
`ae_injective_of_atomless`, given independence and the common atomless law. -/
theorem efronX_ae_injective (n : ℕ) :
    ∀ᵐ ω ∂(efronMeasure n), Function.Injective (fun a => efronX n a ω) :=
  ae_injective_of_atomless (efronX_iIndepFun n) (efronX_measurable n) (efronX_law n)

/-- **`Y` is a.s. injective on `Fin n`.** -/
theorem efronY_ae_injective (n : ℕ) :
    ∀ᵐ ω ∂(efronMeasure n), Function.Injective (fun a => efronY n a ω) :=
  ae_injective_of_atomless (efronY_iIndepFun n) (efronY_measurable n) (efronY_law n)

/-! ## `C(k,l)` as a genuine, globally-defined function on `EfronOmega n`

`topKSetX`/`topLSetY` (`BivariateIndependenceCvMOrderGrid.lean`) take an injectivity *proof
term* as an explicit argument, not an automatically-discharged `Prop` — so `C(k,l)` cannot be
directly written as `fun ω => (topKSetX ... ∩ topLSetY ...).card`; that expression doesn't even
parse without first supplying injectivity witnesses at `ω`, which don't exist for every `ω`.
`efronC` below closes this by classical case-splitting: on the good set (where both samples are
injective — full measure, by `efronX_ae_injective`/`efronY_ae_injective`), it *is* `C(k,l)`; off
it, an arbitrary junk value (`0`) that never affects any integral against `efronMeasure n`. -/

private theorem card_univ_fin (n : ℕ) : (Finset.univ : Finset (Fin n)).card = n := by
  rw [Finset.card_univ, Fintype.card_fin]

/-- **`C(k,l)`, defined everywhere on `EfronOmega n`.** Equals the genuine rank-restricted
rectangle count on the (full-measure) set where both samples are injective; `0` elsewhere. -/
noncomputable def efronC (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hkn : k ≤ n) (hln : l ≤ n)
    (ω : EfronOmega n) : ℕ :=
  if h : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)) ∧
      Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n)) then
    (topKSetX (X := efronX n) (ω := ω) h.1 k hk1 (by rw [card_univ_fin]; exact hkn) ∩
      topLSetY (Y := efronY n) (ω := ω) h.2 l hl1 (by rw [card_univ_fin]; exact hln)).card
  else 0

/-! ## Measurability of `efronC`

For the Efron–Stein hypothesis (`MemLp f 2 μˢ`) to make sense, `f = fun ω => (efronC … ω : ℝ)`
must be measurable. The standard route: on the (full-measure) set where both samples are
injective, `efronC` is a sum over `Fin n` of `1`'s at the indices whose `X`-rank `≤ k` and
`Y`-rank `≤ l` (`card_topKSetX_inter_topLSetY_eq` from `BivariateIndependenceCvMOrderGrid`);
each rank test is a finite count of coordinate comparisons, hence measurable, and the
injectivity set is a finite intersection of measurable `≠`-events. -/

/-- The rank count `∑ b, 𝟙{X b ≤ X a}` as a measurable function of `ω`. -/
theorem measurable_rankCountX (n : ℕ) (a : Fin n) :
    Measurable (fun ω : EfronOmega n =>
      ∑ b : Fin n, (if efronX n b ω ≤ efronX n a ω then (1 : ℝ) else 0)) := by
  apply Finset.measurable_sum
  intro b _
  exact Measurable.ite (measurableSet_le (efronX_measurable n b) (efronX_measurable n a))
    measurable_const measurable_const

/-- The rank count `∑ b, 𝟙{Y b ≤ Y a}` as a measurable function of `ω`. -/
theorem measurable_rankCountY (n : ℕ) (a : Fin n) :
    Measurable (fun ω : EfronOmega n =>
      ∑ b : Fin n, (if efronY n b ω ≤ efronY n a ω then (1 : ℝ) else 0)) := by
  apply Finset.measurable_sum
  intro b _
  exact Measurable.ite (measurableSet_le (efronY_measurable n b) (efronY_measurable n a))
    measurable_const measurable_const

/-- The `Nat`-cardinality of the sub-level filter agrees with the real indicator sum. -/
theorem rankCountX_eq (n : ℕ) (a : Fin n) (ω : EfronOmega n) :
    ((Finset.univ.filter (fun b : Fin n => efronX n b ω ≤ efronX n a ω)).card : ℝ)
      = ∑ b : Fin n, (if efronX n b ω ≤ efronX n a ω then (1 : ℝ) else 0) := by
  exact (Finset.sum_boole (fun b : Fin n => efronX n b ω ≤ efronX n a ω) Finset.univ).symm

/-- The `Y`-mirror of `rankCountX_eq`. -/
theorem rankCountY_eq (n : ℕ) (a : Fin n) (ω : EfronOmega n) :
    ((Finset.univ.filter (fun b : Fin n => efronY n b ω ≤ efronY n a ω)).card : ℝ)
      = ∑ b : Fin n, (if efronY n b ω ≤ efronY n a ω then (1 : ℝ) else 0) := by
  exact (Finset.sum_boole (fun b : Fin n => efronY n b ω ≤ efronY n a ω) Finset.univ).symm

/-- The `Nat` comparison `#{b : X b ≤ X a} ≤ k` is equivalent to its real-rank form. -/
theorem rankCountX_le_iff (n : ℕ) (a : Fin n) (k : ℕ) (ω : EfronOmega n) :
    (Finset.univ.filter (fun b : Fin n => efronX n b ω ≤ efronX n a ω)).card ≤ k ↔
      (∑ b : Fin n, (if efronX n b ω ≤ efronX n a ω then (1 : ℝ) else 0)) ≤ (k : ℝ) := by
  constructor
  · intro h
    rw [← rankCountX_eq n a ω]
    exact_mod_cast h
  · intro h
    rw [← rankCountX_eq n a ω] at h
    exact_mod_cast h

/-- The `Y`-mirror of `rankCountX_le_iff`. -/
theorem rankCountY_le_iff (n : ℕ) (a : Fin n) (l : ℕ) (ω : EfronOmega n) :
    (Finset.univ.filter (fun b : Fin n => efronY n b ω ≤ efronY n a ω)).card ≤ l ↔
      (∑ b : Fin n, (if efronY n b ω ≤ efronY n a ω then (1 : ℝ) else 0)) ≤ (l : ℝ) := by
  constructor
  · intro h
    rw [← rankCountY_eq n a ω]
    exact_mod_cast h
  · intro h
    rw [← rankCountY_eq n a ω] at h
    exact_mod_cast h

/-- The set `{ω | #{b : X b ≤ X a} ≤ k}` is measurable. -/
theorem measurableSet_rankCountX_le (n : ℕ) (a : Fin n) (k : ℕ) :
    MeasurableSet {ω : EfronOmega n |
      (Finset.univ.filter (fun b : Fin n => efronX n b ω ≤ efronX n a ω)).card ≤ k} := by
  have heq : {ω : EfronOmega n |
        (Finset.univ.filter (fun b : Fin n => efronX n b ω ≤ efronX n a ω)).card ≤ k}
      = {ω : EfronOmega n |
        (∑ b : Fin n, (if efronX n b ω ≤ efronX n a ω then (1 : ℝ) else 0)) ≤ (k : ℝ)} := by
    ext ω
    exact rankCountX_le_iff n a k ω
  rw [heq]
  exact measurableSet_le (measurable_rankCountX n a)
    (measurable_const : Measurable (fun _ : EfronOmega n => (k : ℝ)))

/-- The set `{ω | #{b : Y b ≤ Y a} ≤ l}` is measurable. -/
theorem measurableSet_rankCountY_le (n : ℕ) (a : Fin n) (l : ℕ) :
    MeasurableSet {ω : EfronOmega n |
      (Finset.univ.filter (fun b : Fin n => efronY n b ω ≤ efronY n a ω)).card ≤ l} := by
  have heq : {ω : EfronOmega n |
        (Finset.univ.filter (fun b : Fin n => efronY n b ω ≤ efronY n a ω)).card ≤ l}
      = {ω : EfronOmega n |
        (∑ b : Fin n, (if efronY n b ω ≤ efronY n a ω then (1 : ℝ) else 0)) ≤ (l : ℝ)} := by
    ext ω
    exact rankCountY_le_iff n a l ω
  rw [heq]
  exact measurableSet_le (measurable_rankCountY n a)
    (measurable_const : Measurable (fun _ : EfronOmega n => (l : ℝ)))

/-- **The measurable rank-form of `efronC`.** Agrees with `efronC` on the full-measure set where
both samples are injective (`efronC_eq_efronCRank_of_injOn`); used only to read off
measurability. -/
noncomputable def efronCRank (n k l : ℕ) (ω : EfronOmega n) : ℝ :=
  ∑ a : Fin n, (if (Finset.univ.filter (fun b : Fin n => efronX n b ω ≤ efronX n a ω)).card ≤ k
      ∧ (Finset.univ.filter (fun b : Fin n => efronY n b ω ≤ efronY n a ω)).card ≤ l
    then (1 : ℝ) else 0)

/-- `efronCRank` is measurable: a finite sum of indicators of measurable rank events. -/
theorem measurable_efronCRank (n k l : ℕ) : Measurable (efronCRank n k l) := by
  unfold efronCRank
  apply Finset.measurable_sum
  intro a _
  apply Measurable.ite
  · exact (measurableSet_rankCountX_le n a k).inter (measurableSet_rankCountY_le n a l)
  · exact measurable_const
  · exact measurable_const

/-- For a finite-indexed family of measurable functions, the set on which the tuple is
injective is measurable: it is the finite intersection of `{f a ≠ f b}` events. -/
theorem measurableSet_injOn_univ {n : ℕ} (f : Fin n → EfronOmega n → ℝ)
    (hf : ∀ a, Measurable (f a)) :
    MeasurableSet {ω : EfronOmega n |
      Set.InjOn (fun a => f a ω) (Finset.univ : Finset (Fin n))} := by
  have heq : {ω : EfronOmega n | Set.InjOn (fun a => f a ω) (Finset.univ : Finset (Fin n))}
      = Set.iInter (fun p : Fin n × Fin n => {ω : EfronOmega n | p.1 = p.2 ∨ f p.1 ω ≠ f p.2 ω}) := by
    ext ω
    constructor
    · intro h
      rw [Set.mem_iInter]
      intro p
      by_cases hp : p.1 = p.2
      · exact Or.inl hp
      · exact Or.inr fun heqab => hp (h (Finset.mem_univ p.1) (Finset.mem_univ p.2) heqab)
    · intro h a ha b hb heqab
      rw [Set.mem_iInter] at h
      exact (h (a, b)).elim (fun heq => heq) (fun hne => False.elim (hne heqab))
  rw [heq]
  apply MeasurableSet.iInter; intro p
  by_cases hp : p.1 = p.2
  · simp [hp]
  · have heq' : {ω : EfronOmega n | p.1 = p.2 ∨ f p.1 ω ≠ f p.2 ω}
        = {ω : EfronOmega n | f p.1 ω ≠ f p.2 ω} := by
      ext ω
      simp [hp]
    rw [heq']
    exact (measurableSet_eq_fun (hf p.1) (hf p.2)).compl

/-- The set on which the `X`-sample is injective is measurable. -/
theorem measurableSet_efronX_injective (n : ℕ) :
    MeasurableSet {ω : EfronOmega n |
      Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n))} :=
  measurableSet_injOn_univ (fun a => efronX n a) (efronX_measurable n)

/-- The set on which the `Y`-sample is injective is measurable. -/
theorem measurableSet_efronY_injective (n : ℕ) :
    MeasurableSet {ω : EfronOmega n |
      Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))} :=
  measurableSet_injOn_univ (fun a => efronY n a) (efronY_measurable n)

/-- The "good" set: both samples injective. Full measure by `efronX_ae_injective` /
`efronY_ae_injective`; measurable by the two preceding facts. -/
def efronGoodSet (n : ℕ) : Set (EfronOmega n) :=
  {ω | Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)) ∧
       Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))}

theorem measurableSet_efronGoodSet (n : ℕ) : MeasurableSet (efronGoodSet n) :=
  (measurableSet_efronX_injective n).inter (measurableSet_efronY_injective n)

/-- On the good set, `efronC` equals its measurable rank-form. -/
theorem efronC_eq_efronCRank_of_injOn (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) (ω : EfronOmega n)
    (hXinj : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))) :
    (efronC n k l hk1 hl1 hkn hln ω : ℝ) = efronCRank n k l ω := by
  unfold efronC
  rw [dite_eq_left ⟨hXinj, hYinj⟩]
  have hkn' : k ≤ (Finset.univ : Finset (Fin n)).card := by rw [card_univ_fin]; exact hkn
  have hln' : l ≤ (Finset.univ : Finset (Fin n)).card := by rw [card_univ_fin]; exact hln
  unfold efronCRank
  exact card_topKSetX_inter_topLSetY_eq (X := efronX n) (Y := efronY n) (s := Finset.univ)
    (ω := ω) hXinj hYinj k l hk1 hl1 hkn' hln'

/-- **`efronC` is measurable** — the prerequisite for forming the Efron–Stein hypothesis. The
proof expresses `efronC` as `(efronGoodSet n).piecewise (efronCRank n k l) 0` — the rank-form on
the (full-measure) good set, `0` elsewhere — and reads measurability off the piecewise of the
measurable rank-form and the measurable good set. -/
theorem efronC_measurable (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hkn : k ≤ n) (hln : l ≤ n) :
    Measurable (fun ω : EfronOmega n => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) := by
  classical
  have heq : (fun ω : EfronOmega n => (efronC n k l hk1 hl1 hkn hln ω : ℝ))
      = (efronGoodSet n).indicator (efronCRank n k l) := by
    funext ω
    rw [Set.indicator_apply]
    by_cases h : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)) ∧
        Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))
    · rw [efronC_eq_efronCRank_of_injOn n k l hk1 hl1 hkn hln ω h.1 h.2]
      have hmem : ω ∈ efronGoodSet n := by simpa only [efronGoodSet, Set.mem_ofPred_eq] using h
      rw [ite_eq_left hmem]
    · unfold efronC
      rw [dite_eq_right h]
      have hnotmem : ω ∉ efronGoodSet n := by simpa only [efronGoodSet, Set.mem_ofPred_eq] using h
      rw [ite_eq_right hnotmem]
      norm_num
  rw [heq]
  exact Measurable.indicator (measurable_efronCRank n k l) (measurableSet_efronGoodSet n)

/-- No `X`-index (`castAdd`'s range, values `< n`) ever coincides with a `Y`-index (`natAdd`'s
range, values `≥ n`) — this is what makes "resample one `X`-coordinate" a genuinely
`Y`-preserving operation. -/
theorem castAdd_ne_natAdd (n : ℕ) (a b : Fin n) : Fin.castAdd n a ≠ Fin.natAdd n b := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

/-! ## The bounded-difference property for `efronC`, on the "both injective" set

Intersecting two "close" (`sdiff`-bounded-by-`1`-in-each-direction) Finsets with a third,
*fixed* Finset keeps them close — this is the abstract fact that lets `card_sdiff_topKSetX_le_one`
(a statement about the `X`-side top-set alone) control `efronC` (top-`k`-in-`X` *intersected
with* the untouched top-`l`-in-`Y` set). -/

theorem abs_card_inter_le_of_sdiff_le_one {ι : Type*} [DecidableEq ι] {T T' L : Finset ι}
    (h1 : (T \ T').card ≤ 1) (h2 : (T' \ T).card ≤ 1) :
    (T ∩ L).card ≤ (T' ∩ L).card + 1 ∧ (T' ∩ L).card ≤ (T ∩ L).card + 1 := by
  have hkey : ∀ A B : Finset ι, (A \ B).card ≤ 1 → (A ∩ L).card ≤ (B ∩ L).card + 1 := by
    intro A B hAB
    have hsub : (A ∩ L) \ (B ∩ L) ⊆ A \ B := by
      intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_inter] at ha ⊢
      exact ⟨ha.1.1, fun h => ha.2 ⟨h, ha.1.2⟩⟩
    have hcard1 : ((A ∩ L) \ (B ∩ L)).card ≤ 1 := (Finset.card_le_card hsub).trans hAB
    have hid : (A ∩ L).card = ((A ∩ L) ∩ (B ∩ L)).card + ((A ∩ L) \ (B ∩ L)).card :=
      (Finset.card_inter_add_card_sdiff (A ∩ L) (B ∩ L)).symm
    have hinter_le : ((A ∩ L) ∩ (B ∩ L)).card ≤ (B ∩ L).card :=
      Finset.card_le_card (Finset.inter_subset_right)
    omega
  exact ⟨hkey T T' h1, hkey T' T h2⟩

/-! ## The "bad `y`" set is finite (hence, under an atomless law, measure zero)

Toward extending the pointwise bounded-difference bound (proved only on the "good-good" set)
to Efron–Stein's actual integral hypothesis: resampling `X` at `a₀` keeps `X` injective for
*every* `y` except the (at most `n-1`) values already taken by the other coordinates — a finite,
hence (under the atomless per-coordinate law) measure-zero, exceptional set. -/

/-- **If `y` avoids the other `X`-values, the resampled `X`-tuple stays injective.** The
converse also holds (resampling to an *existing* value collides with that coordinate), but only
this direction is needed. -/
theorem efronX_injOn_update_of_notMem_image (n : ℕ) (ω : EfronOmega n) (a₀ : Fin n) (y : ℝ)
    (hXinj : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
    (hy : y ∉ (Finset.univ.erase a₀).image (fun a => efronX n a ω)) :
    Set.InjOn (fun a => efronX n a (Function.update ω (Fin.castAdd n a₀) y))
      (Finset.univ : Finset (Fin n)) := by
  intro a _ b _ heq
  unfold efronX at heq; dsimp only at heq
  by_cases hae : a = a₀ <;> by_cases hbe : b = a₀
  · rw [hae, hbe]
  · exfalso
    apply hy
    refine Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbe, Finset.mem_univ b⟩, ?_⟩
    rw [hae, Function.update_self,
      Function.update_of_ne (fun h => hbe (Fin.castAdd_injective n n h))] at heq
    exact heq.symm
  · exfalso
    apply hy
    refine Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hae, Finset.mem_univ a⟩, ?_⟩
    rw [hbe, Function.update_self,
      Function.update_of_ne (fun h => hae (Fin.castAdd_injective n n h))] at heq
    exact heq
  · rw [Function.update_of_ne (fun h => hae (Fin.castAdd_injective n n h)),
      Function.update_of_ne (fun h => hbe (Fin.castAdd_injective n n h))] at heq
    exact hXinj (Finset.mem_univ a) (Finset.mem_univ b) heq

/-- **The `Y`-mirror.** -/
theorem efronY_injOn_update_of_notMem_image (n : ℕ) (ω : EfronOmega n) (b₀ : Fin n) (y : ℝ)
    (hYinj : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n)))
    (hy : y ∉ (Finset.univ.erase b₀).image (fun a => efronY n a ω)) :
    Set.InjOn (fun a => efronY n a (Function.update ω (Fin.natAdd n b₀) y))
      (Finset.univ : Finset (Fin n)) := by
  intro a _ b _ heq
  unfold efronY at heq; dsimp only at heq
  by_cases hae : a = b₀ <;> by_cases hbe : b = b₀
  · rw [hae, hbe]
  · exfalso
    apply hy
    refine Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbe, Finset.mem_univ b⟩, ?_⟩
    rw [hae, Function.update_self,
      Function.update_of_ne (fun h => hbe (Fin.natAdd_injective n n h))] at heq
    exact heq.symm
  · exfalso
    apply hy
    refine Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hae, Finset.mem_univ a⟩, ?_⟩
    rw [hbe, Function.update_self,
      Function.update_of_ne (fun h => hae (Fin.natAdd_injective n n h))] at heq
    exact heq
  · rw [Function.update_of_ne (fun h => hae (Fin.natAdd_injective n n h)),
      Function.update_of_ne (fun h => hbe (Fin.natAdd_injective n n h))] at heq
    exact hYinj (Finset.mem_univ a) (Finset.mem_univ b) heq

/-- **The bad-`y` set, for `X`-resampling, has measure zero.** -/
theorem measure_bad_y_castAdd_eq_zero (n : ℕ) (ω : EfronOmega n) (a₀ : Fin n)
    (hXinj : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n))) :
    uniformOnUnitInterval
      {y : ℝ | ¬ Set.InjOn (fun a => efronX n a (Function.update ω (Fin.castAdd n a₀) y))
        (Finset.univ : Finset (Fin n))} = 0 := by
  apply measure_mono_null (t := ↑((Finset.univ.erase a₀).image (fun a => efronX n a ω)))
  · intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    by_contra hynot
    exact hy (efronX_injOn_update_of_notMem_image n ω a₀ y hXinj (by simpa using hynot))
  · exact (Finset.finite_toSet _).measure_zero uniformOnUnitInterval

/-- **The `Y`-mirror.** -/
theorem measure_bad_y_natAdd_eq_zero (n : ℕ) (ω : EfronOmega n) (b₀ : Fin n)
    (hYinj : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))) :
    uniformOnUnitInterval
      {y : ℝ | ¬ Set.InjOn (fun a => efronY n a (Function.update ω (Fin.natAdd n b₀) y))
        (Finset.univ : Finset (Fin n))} = 0 := by
  apply measure_mono_null (t := ↑((Finset.univ.erase b₀).image (fun a => efronY n a ω)))
  · intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    by_contra hynot
    exact hy (efronY_injOn_update_of_notMem_image n ω b₀ y hYinj (by simpa using hynot))
  · exact (Finset.finite_toSet _).measure_zero uniformOnUnitInterval

/-- **Proof-irrelevance for `orderEmbOfFin`**: if the underlying Finsets are literally equal,
the order embedding doesn't care which cardinality proof accompanies each side. Needed because
`rw` alone chokes on the dependent motive (`orderEmbOfFin`'s type depends on its own Finset
argument) — `subst` sidesteps this entirely. -/
theorem orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s t : Finset α} (heq : s = t)
    {k : ℕ} (hs : s.card = k) (ht : t.card = k) (i : Fin k) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  subst heq
  rfl

/-- Congruence of sub-level filters at order-statistic thresholds: if `f` is pointwise
unchanged between the outcomes `ω'` and `ω` (the resampled-vs-original pair, with `f` the
*untouched* coordinate), then its image Finset, hence its order statistics, hence every
sub-level filter at a top-`k` threshold are unchanged too — one call replaces the
`hveq`/`*_OrderStat_eq`/`hLeq` chain shared by both `efronC_update_*_of_injective`
mirrors. -/
theorem filter_orderStatOf_congr {ι Ω : Type*} {f : ι → Ω → ℝ} {s : Finset ι}
    {ω ω' : Ω} (hpoint : ∀ a, f a ω' = f a ω)
    (hf' : Set.InjOn (fun a => f a ω') s) (hf : Set.InjOn (fun a => f a ω) s)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ s.card) :
    s.filter (fun a => f a ω' ≤ orderStatOf hf' ⟨k - 1, by omega⟩) =
      s.filter (fun a => f a ω ≤ orderStatOf hf ⟨k - 1, by omega⟩) := by
  have hveq : s.image (fun a => f a ω') = s.image (fun a => f a ω) :=
    Finset.image_congr (fun a _ => hpoint a)
  unfold orderStatOf
  ext a
  simp only [Finset.mem_filter]
  rw [hpoint a, orderEmbOfFin_congr hveq (Finset.card_image_of_injOn hf')
    (Finset.card_image_of_injOn hf) ⟨k - 1, by omega⟩]

/-- Resampling an `X`-coordinate leaves every `Y`-coordinate exactly unchanged (the whole point
of the disjoint `castAdd`/`natAdd` embedding), hence leaves `topLSetY` exactly, not just
approximately, the same. -/
theorem efronY_update_castAdd (n : ℕ) (ω : EfronOmega n) (a₀ : Fin n) (y : ℝ) (a : Fin n) :
    efronY n a (Function.update ω (Fin.castAdd n a₀) y) = efronY n a ω := by
  unfold efronY
  rw [Function.update_of_ne (castAdd_ne_natAdd n a₀ a).symm]

/-- **The bounded-difference property for `efronC`, resampling one `X`-coordinate** — on the set
where both `ω` and the resampled outcome are injective in both `X` and `Y` (the "good-good"
case; the general a.e. statement needs excluding the measure-zero set where injectivity fails,
not attempted here). -/
theorem efronC_update_castAdd_of_injective (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) (ω : EfronOmega n) (a₀ : Fin n) (y : ℝ)
    (hXinj : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n)))
    (hXinj' : Set.InjOn (fun a => efronX n a (Function.update ω (Fin.castAdd n a₀) y))
      (Finset.univ : Finset (Fin n)))
    (hYinj' : Set.InjOn (fun a => efronY n a (Function.update ω (Fin.castAdd n a₀) y))
      (Finset.univ : Finset (Fin n))) :
    efronC n k l hk1 hl1 hkn hln (Function.update ω (Fin.castAdd n a₀) y) ≤
        efronC n k l hk1 hl1 hkn hln ω + 1 ∧
      efronC n k l hk1 hl1 hkn hln ω ≤
        efronC n k l hk1 hl1 hkn hln (Function.update ω (Fin.castAdd n a₀) y) + 1 := by
  unfold efronC
  rw [dite_eq_left ⟨hXinj', hYinj'⟩, dite_eq_left ⟨hXinj, hYinj⟩]
  set ω' := Function.update ω (Fin.castAdd n a₀) y with hω'_def
  have hku : k ≤ (Finset.univ : Finset (Fin n)).card := by rw [card_univ_fin]; exact hkn
  have hlu : l ≤ (Finset.univ : Finset (Fin n)).card := by rw [card_univ_fin]; exact hln
  have hagree : ∀ a ∈ (Finset.univ : Finset (Fin n)), a ≠ a₀ →
      efronX n a ω = efronX n a ω' := by
    intro a _ hane
    unfold efronX
    rw [hω'_def, Function.update_of_ne (fun h => hane (Fin.castAdd_injective n n h))]
  have hagree' : ∀ a ∈ (Finset.univ : Finset (Fin n)), a ≠ a₀ →
      efronX n a ω' = efronX n a ω := fun a ha hane => (hagree a ha hane).symm
  have hsdiff1 : ((topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hku) \
      (topKSetX (X := efronX n) (ω := ω') hXinj' k hk1 hku)).card ≤ 1 :=
    card_sdiff_topKSetX_le_one (a₀ := a₀) (Finset.mem_univ a₀) hagree hXinj hXinj' k hk1 hku
  have hsdiff2 : ((topKSetX (X := efronX n) (ω := ω') hXinj' k hk1 hku) \
      (topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hku)).card ≤ 1 :=
    card_sdiff_topKSetX_le_one (a₀ := a₀) (Finset.mem_univ a₀) hagree' hXinj' hXinj k hk1 hku
  have hLeq : topLSetY (Y := efronY n) (ω := ω') hYinj' l hl1 hlu =
      topLSetY (Y := efronY n) (ω := ω) hYinj l hl1 hlu := by
    unfold topLSetY
    exact filter_orderStatOf_congr (fun a => efronY_update_castAdd n ω a₀ y a)
      hYinj' hYinj hl1 hlu
  rw [hLeq]
  exact abs_card_inter_le_of_sdiff_le_one hsdiff2 hsdiff1

/-- Resampling a `Y`-coordinate leaves every `X`-coordinate exactly unchanged — the mirror of
`efronY_update_castAdd`. -/
theorem efronX_update_natAdd (n : ℕ) (ω : EfronOmega n) (b₀ : Fin n) (y : ℝ) (a : Fin n) :
    efronX n a (Function.update ω (Fin.natAdd n b₀) y) = efronX n a ω := by
  unfold efronX
  rw [Function.update_of_ne (castAdd_ne_natAdd n a b₀)]

/-- **The bounded-difference property for `efronC`, resampling one `Y`-coordinate** — the exact
mirror of `efronC_update_castAdd_of_injective`. -/
theorem efronC_update_natAdd_of_injective (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) (ω : EfronOmega n) (b₀ : Fin n) (y : ℝ)
    (hXinj : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n)))
    (hXinj' : Set.InjOn (fun a => efronX n a (Function.update ω (Fin.natAdd n b₀) y))
      (Finset.univ : Finset (Fin n)))
    (hYinj' : Set.InjOn (fun a => efronY n a (Function.update ω (Fin.natAdd n b₀) y))
      (Finset.univ : Finset (Fin n))) :
    efronC n k l hk1 hl1 hkn hln (Function.update ω (Fin.natAdd n b₀) y) ≤
        efronC n k l hk1 hl1 hkn hln ω + 1 ∧
      efronC n k l hk1 hl1 hkn hln ω ≤
        efronC n k l hk1 hl1 hkn hln (Function.update ω (Fin.natAdd n b₀) y) + 1 := by
  unfold efronC
  rw [dite_eq_left ⟨hXinj', hYinj'⟩, dite_eq_left ⟨hXinj, hYinj⟩]
  set ω' := Function.update ω (Fin.natAdd n b₀) y with hω'_def
  have hku : k ≤ (Finset.univ : Finset (Fin n)).card := by rw [card_univ_fin]; exact hkn
  have hlu : l ≤ (Finset.univ : Finset (Fin n)).card := by rw [card_univ_fin]; exact hln
  have hagree : ∀ a ∈ (Finset.univ : Finset (Fin n)), a ≠ b₀ →
      efronY n a ω = efronY n a ω' := by
    intro a _ hane
    unfold efronY
    rw [hω'_def, Function.update_of_ne (fun h => hane (Fin.natAdd_injective n n h))]
  have hagree' : ∀ a ∈ (Finset.univ : Finset (Fin n)), a ≠ b₀ →
      efronY n a ω' = efronY n a ω := fun a ha hane => (hagree a ha hane).symm
  have hsdiff1 : ((topLSetY (Y := efronY n) (ω := ω) hYinj l hl1 hlu) \
      (topLSetY (Y := efronY n) (ω := ω') hYinj' l hl1 hlu)).card ≤ 1 :=
    card_sdiff_topLSetY_le_one (a₀ := b₀) (Finset.mem_univ b₀) hagree hYinj hYinj' l hl1 hlu
  have hsdiff2 : ((topLSetY (Y := efronY n) (ω := ω') hYinj' l hl1 hlu) \
      (topLSetY (Y := efronY n) (ω := ω) hYinj l hl1 hlu)).card ≤ 1 :=
    card_sdiff_topLSetY_le_one (a₀ := b₀) (Finset.mem_univ b₀) hagree' hYinj' hYinj l hl1 hlu
  have hLeq : topKSetX (X := efronX n) (ω := ω') hXinj' k hk1 hku =
      topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hku := by
    unfold topKSetX
    exact filter_orderStatOf_congr (fun a => efronX_update_natAdd n ω b₀ y a)
      hXinj' hXinj hk1 hku
  rw [hLeq, Finset.inter_comm (topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hku)
    (topLSetY (Y := efronY n) (ω := ω') hYinj' l hl1 hlu),
    Finset.inter_comm (topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hku)
      (topLSetY (Y := efronY n) (ω := ω) hYinj l hl1 hlu)]
  exact abs_card_inter_le_of_sdiff_le_one hsdiff2 hsdiff1

/-! ## From pointwise bounded differences to Efron–Stein's integral hypothesis (item 3)

The pointwise bounded-difference facts `efronC_update_{castAdd,natAdd}_of_injective` — valid only
on the set where both the original and the resampled outcome are injective — are the ingredient for
the *integral* bound `∫ x, (f x - condExpExceptCoord i f x)² ∂μˢ ≤ 1` that `efronStein` consumes
(`SltEfronStein.lean`'s conditional-expectation operator on this `2n`-coordinate product space).
The two coordinate-specific lemmas are first combined, via a case split on `i`'s range
(`i.val < n` = an `X`-coordinate under `Fin.castAdd`, else a `Y`-coordinate under `Fin.natAdd`),
into a single bound for an arbitrary resampled coordinate `i : Fin (n + n)`. -/

/-- **Bounded difference of `efronC` under resampling of an arbitrary coordinate.** Resampling
coordinate `i` (an `X`-coordinate when `i.val < n`, a `Y`-coordinate otherwise) to a value that
keeps both the original and the resampled outcome injective changes `efronC` by at most `1`. -/
theorem efronC_update_abs_le (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hkn : k ≤ n) (hln : l ≤ n)
    (i : Fin (n + n)) (ω : EfronOmega n) (y : ℝ)
    (hXinj : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n)))
    (hXinj' : Set.InjOn (fun a => efronX n a (Function.update ω i y))
      (Finset.univ : Finset (Fin n)))
    (hYinj' : Set.InjOn (fun a => efronY n a (Function.update ω i y))
      (Finset.univ : Finset (Fin n))) :
    |(efronC n k l hk1 hl1 hkn hln ω : ℝ)
      - (efronC n k l hk1 hl1 hkn hln (Function.update ω i y))| ≤ 1 := by
  by_cases hlt : i.val < n
  · have hi : i = Fin.castAdd n ⟨i.val, hlt⟩ :=
      Fin.ext (by rw [Fin.val_castAdd, Fin.val_mk])
    rw [hi] at hXinj' hYinj'
    rw [hi]
    have h := efronC_update_castAdd_of_injective n k l hk1 hl1 hkn hln ω ⟨i.val, hlt⟩ y
      hXinj hYinj hXinj' hYinj'
    have h1 : (efronC n k l hk1 hl1 hkn hln
        (Function.update ω (Fin.castAdd n ⟨i.val, hlt⟩) y) : ℝ)
        ≤ (efronC n k l hk1 hl1 hkn hln ω : ℝ) + 1 := by
      exact_mod_cast h.1
    have h2 : (efronC n k l hk1 hl1 hkn hln ω : ℝ)
        ≤ (efronC n k l hk1 hl1 hkn hln
          (Function.update ω (Fin.castAdd n ⟨i.val, hlt⟩) y) : ℝ) + 1 := by
      exact_mod_cast h.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hge : n ≤ i.val := by omega
    have hb : i.val - n < n := by omega
    have hi : i = Fin.natAdd n ⟨i.val - n, hb⟩ := by
      apply Fin.ext
      simp
      exact (Nat.sub_add_cancel hge).symm
    rw [hi] at hXinj' hYinj'
    rw [hi]
    have h := efronC_update_natAdd_of_injective n k l hk1 hl1 hkn hln ω ⟨i.val - n, hb⟩ y
      hXinj hYinj hXinj' hYinj'
    have h1 : (efronC n k l hk1 hl1 hkn hln
        (Function.update ω (Fin.natAdd n ⟨i.val - n, hb⟩) y) : ℝ)
        ≤ (efronC n k l hk1 hl1 hkn hln ω : ℝ) + 1 := by
      exact_mod_cast h.1
    have h2 : (efronC n k l hk1 hl1 hkn hln ω : ℝ)
        ≤ (efronC n k l hk1 hl1 hkn hln
          (Function.update ω (Fin.natAdd n ⟨i.val - n, hb⟩) y) : ℝ) + 1 := by
      exact_mod_cast h.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **`efronC` is bounded by the sample size `n` everywhere.** On the (full-measure) set where
both samples are injective it is the size of `topKSetX ∩ topLSetY ⊆ univ`; off it, it is `0`. -/
theorem efronC_le_n (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hkn : k ≤ n) (hln : l ≤ n)
    (ω : EfronOmega n) : efronC n k l hk1 hl1 hkn hln ω ≤ n := by
  unfold efronC
  by_cases h : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)) ∧
      Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))
  · rw [dite_eq_left h]
    have hsub : (topKSetX (X := efronX n) (ω := ω) h.1 k hk1 (by rw [card_univ_fin]; exact hkn) ∩
        topLSetY (Y := efronY n) (ω := ω) h.2 l hl1 (by rw [card_univ_fin]; exact hln))
        ⊆ (Finset.univ : Finset (Fin n)) := by
      refine Finset.inter_subset_left.trans ?_
      unfold topKSetX
      exact Finset.filter_subset _ _
    have hcardle := Finset.card_le_card hsub
    exact hcardle.trans (le_of_eq (card_univ_fin n))
  · rw [dite_eq_right h]
    omega

/-- The resampled slice `y ↦ f(update x i y)` is measurable, as a composition of the measurable
`efronC` (A1) with the measurable single-coordinate update `(x, y) ↦ update x i y`. -/
theorem measurable_efronC_update_slice (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) (i : Fin (n + n)) (x : EfronOmega n) :
    Measurable fun y => (efronC n k l hk1 hl1 hkn hln (Function.update x i y) : ℝ) :=
  (efronC_measurable n k l hk1 hl1 hkn hln).comp <|
    (measurable_update' (a := i)).comp
      ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)

/-- The resampled slice `y ↦ f(update x i y)` is integrable: measurable and bounded by `n`
(by `efronC_le_n`) over a probability law. -/
theorem integrable_efronC_update_slice (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) (i : Fin (n + n)) (x : EfronOmega n) :
    Integrable (fun y => (efronC n k l hk1 hl1 hkn hln (Function.update x i y) : ℝ))
      (efronMeasures n i) := by
  refine Integrable.mono' (integrable_const (n : ℝ))
    (measurable_efronC_update_slice n k l hk1 hl1 hkn hln i x).aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_of_nonneg (by exact_mod_cast Nat.zero_le _)]
  exact_mod_cast efronC_le_n n k l hk1 hl1 hkn hln (Function.update x i a)

/-- **Deviation decomposition.** `f x - E^{(i)}f(x) = ∫ y, (f x - f(update x i y)) ∂μᵢ` — the
conditional-expectation gap equals the integral of the pointwise change under resampling
(a constant integrand integrates to itself over a probability law). -/
theorem condExpExceptCoord_sub_eq_integral_update (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) (i : Fin (n + n)) (x : EfronOmega n) :
    (efronC n k l hk1 hl1 hkn hln x : ℝ) -
        condExpExceptCoord (μs := efronMeasures n) i
          (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) x
      = ∫ y, ((efronC n k l hk1 hl1 hkn hln x : ℝ)
          - (efronC n k l hk1 hl1 hkn hln (Function.update x i y) : ℝ))
        ∂(efronMeasures n i) := by
  unfold condExpExceptCoord
  have hint1 : Integrable (fun _ : ℝ => (efronC n k l hk1 hl1 hkn hln x : ℝ))
      (efronMeasures n i) := integrable_const _
  have hint2 : Integrable
      (fun y => (efronC n k l hk1 hl1 hkn hln (Function.update x i y) : ℝ))
      (efronMeasures n i) := integrable_efronC_update_slice n k l hk1 hl1 hkn hln i x
  rw [integral_sub hint1 hint2]
  have hconst : ∫ _ : ℝ, (efronC n k l hk1 hl1 hkn hln x : ℝ) ∂(efronMeasures n i)
      = (efronC n k l hk1 hl1 hkn hln x : ℝ) := by
    rw [integral_const]
    simp [Measure.real, IsProbabilityMeasure.measure_univ]
  rw [hconst]

/-- For a good `x` (both samples injective), the resampled outcome `update x i y` is good for
almost every `y`: the injectivity that could break is excluded by the measure-zero "bad `y`"
set (`measure_bad_y_*`), while the sample the resample does *not* touch keeps its injectivity
pointwise (`efronY_update_castAdd` / `efronX_update_natAdd`). -/
theorem good_update_ae (n : ℕ) (i : Fin (n + n)) (x : EfronOmega n)
    (hXinj : Set.InjOn (fun a => efronX n a x) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a x) (Finset.univ : Finset (Fin n))) :
    ∀ᵐ y ∂(efronMeasures n i),
      Set.InjOn (fun a => efronX n a (Function.update x i y)) (Finset.univ : Finset (Fin n)) ∧
      Set.InjOn (fun a => efronY n a (Function.update x i y)) (Finset.univ : Finset (Fin n)) := by
  by_cases hlt : i.val < n
  · -- `X`-coordinate (`castAdd`): `X`-injectivity a.e., `Y`-injectivity preserved pointwise.
    have hi : i = Fin.castAdd n ⟨i.val, hlt⟩ := Fin.ext (by rw [Fin.val_castAdd, Fin.val_mk])
    rw [hi]
    have hX : ∀ᵐ y ∂(efronMeasures n (Fin.castAdd n ⟨i.val, hlt⟩)), Set.InjOn
        (fun a => efronX n a (Function.update x (Fin.castAdd n ⟨i.val, hlt⟩) y))
        (Finset.univ : Finset (Fin n)) := by
      have hmeas := measure_bad_y_castAdd_eq_zero n x ⟨i.val, hlt⟩ hXinj
      have hnot : ∀ᵐ y ∂uniformOnUnitInterval, y ∉ {y | ¬ Set.InjOn
          (fun a => efronX n a (Function.update x (Fin.castAdd n ⟨i.val, hlt⟩) y))
            (Finset.univ : Finset (Fin n))} := measure_eq_zero_iff_ae_notMem.mp hmeas
      filter_upwards [hnot] with y hy
      by_contra hcon
      exact hy (Set.mem_ofPred.mpr hcon)
    have hY : ∀ y, Set.InjOn
        (fun a => efronY n a (Function.update x (Fin.castAdd n ⟨i.val, hlt⟩) y))
        (Finset.univ : Finset (Fin n)) := by
      intro y a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      apply hYinj ha₁ ha₂
      show efronY n a₁ x = efronY n a₂ x
      exact Eq.trans (Eq.symm (efronY_update_castAdd n x ⟨i.val, hlt⟩ y a₁))
        (Eq.trans heq (efronY_update_castAdd n x ⟨i.val, hlt⟩ y a₂))
    filter_upwards [hX] with y hy
    exact ⟨hy, hY y⟩
  · -- `Y`-coordinate (`natAdd`): mirror — `Y`-injectivity a.e., `X`-injectivity preserved.
    have hge : n ≤ i.val := by omega
    have hb : i.val - n < n := by omega
    have hi : i = Fin.natAdd n ⟨i.val - n, hb⟩ := by
      apply Fin.ext
      simp
      exact (Nat.sub_add_cancel hge).symm
    rw [hi]
    have hY : ∀ᵐ y ∂(efronMeasures n (Fin.natAdd n ⟨i.val - n, hb⟩)), Set.InjOn
        (fun a => efronY n a (Function.update x (Fin.natAdd n ⟨i.val - n, hb⟩) y))
        (Finset.univ : Finset (Fin n)) := by
      have hmeas := measure_bad_y_natAdd_eq_zero n x ⟨i.val - n, hb⟩ hYinj
      have hnot : ∀ᵐ y ∂uniformOnUnitInterval, y ∉ {y | ¬ Set.InjOn
          (fun a => efronY n a (Function.update x (Fin.natAdd n ⟨i.val - n, hb⟩) y))
            (Finset.univ : Finset (Fin n))} := measure_eq_zero_iff_ae_notMem.mp hmeas
      filter_upwards [hnot] with y hy
      by_contra hcon
      exact hy (Set.mem_ofPred.mpr hcon)
    have hX : ∀ y, Set.InjOn
        (fun a => efronX n a (Function.update x (Fin.natAdd n ⟨i.val - n, hb⟩) y))
        (Finset.univ : Finset (Fin n)) := by
      intro y a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      apply hXinj ha₁ ha₂
      show efronX n a₁ x = efronX n a₂ x
      exact Eq.trans (Eq.symm (efronX_update_natAdd n x ⟨i.val - n, hb⟩ y a₁))
        (Eq.trans heq (efronX_update_natAdd n x ⟨i.val - n, hb⟩ y a₂))
    filter_upwards [hY] with y hy
    exact ⟨hX y, hy⟩

/-- **Slice bound.** For a good `x`, the mean pointwise change over a resampling of coordinate
`i` is at most `1`: almost every resample stays good (so `efronC_update_abs_le` applies), and
the integrand is bounded (a probability law). -/
theorem integral_abs_efronC_update_le_one (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) (i : Fin (n + n)) (x : EfronOmega n)
    (hXinj : Set.InjOn (fun a => efronX n a x) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a x) (Finset.univ : Finset (Fin n))) :
    ∫ y, |(efronC n k l hk1 hl1 hkn hln x : ℝ)
        - (efronC n k l hk1 hl1 hkn hln (Function.update x i y) : ℝ)| ∂(efronMeasures n i) ≤ 1 := by
  have hgood := good_update_ae n i x hXinj hYinj
  have hpoint : ∀ᵐ y ∂(efronMeasures n i),
      |(efronC n k l hk1 hl1 hkn hln x : ℝ)
        - (efronC n k l hk1 hl1 hkn hln (Function.update x i y) : ℝ)| ≤ 1 := by
    filter_upwards [hgood] with y hy
    exact efronC_update_abs_le n k l hk1 hl1 hkn hln i x y hXinj hYinj hy.1 hy.2
  have hsub : Integrable (fun y => (efronC n k l hk1 hl1 hkn hln x : ℝ)
      - (efronC n k l hk1 hl1 hkn hln (Function.update x i y) : ℝ)) (efronMeasures n i) :=
    (integrable_const _).sub (integrable_efronC_update_slice n k l hk1 hl1 hkn hln i x)
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂(efronMeasures n i) = (1 : ℝ) := by
    rw [integral_const]
    simp [Measure.real, IsProbabilityMeasure.measure_univ]
  exact (integral_mono_ae (Integrable.abs hsub) (integrable_const (1 : ℝ)) hpoint).trans
    (le_of_eq h1)

/-- **Deviation bound.** For a good `x`, the conditional-expectation gap satisfies
`|f x - E^{(i)}f(x)| ≤ 1`: the gap is the absolute value of the mean pointwise change
(`condExpExceptCoord_sub_eq_integral_update`), which is at most the mean absolute change
(`abs_integral_le_integral_abs`), which is at most `1` (`integral_abs_efronC_update_le_one`). -/
theorem abs_condExpExceptCoord_sub_le (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) (i : Fin (n + n)) (x : EfronOmega n)
    (hXinj : Set.InjOn (fun a => efronX n a x) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a x) (Finset.univ : Finset (Fin n))) :
    |(efronC n k l hk1 hl1 hkn hln x : ℝ)
        - condExpExceptCoord (μs := efronMeasures n) i
            (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) x| ≤ 1 := by
  rw [condExpExceptCoord_sub_eq_integral_update n k l hk1 hl1 hkn hln i x]
  exact le_trans abs_integral_le_integral_abs
    (integral_abs_efronC_update_le_one n k l hk1 hl1 hkn hln i x hXinj hYinj)

/-- **Item 3 closed: the per-coordinate Efron–Stein integral is at most `1`.** On the
full-measure set where both samples are injective (`efronX_ae_injective` /
`efronY_ae_injective`) the deviation is `≤ 1` (`abs_condExpExceptCoord_sub_le`), so its square
is `≤ 1`; monotonicity of the integral (nonneg integrand, integrable constant `1` over a
probability law) gives `∫ x, (f x - E^{(i)}f(x))² ∂μˢ ≤ 1`. -/
theorem integral_condExpExceptCoord_sub_sq_le (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) (i : Fin (n + n)) :
    ∫ x, ((efronC n k l hk1 hl1 hkn hln x : ℝ)
        - condExpExceptCoord (μs := efronMeasures n) i
            (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) x) ^ 2
      ∂(efronMeasure n) ≤ 1 := by
  have h0 : (0 : EfronOmega n → ℝ) ≤ᵐ[efronMeasure n] (fun x => ((efronC n k l hk1 hl1 hkn hln x : ℝ)
        - condExpExceptCoord (μs := efronMeasures n) i
            (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) x) ^ 2) := by
    filter_upwards with x
    exact sq_nonneg _
  have h1 : ∫ _, (1 : ℝ) ∂(efronMeasure n) = (1 : ℝ) := by
    rw [integral_const]
    simp [Measure.real, IsProbabilityMeasure.measure_univ]
  have hbound : ∀ᵐ x ∂(efronMeasure n), ((efronC n k l hk1 hl1 hkn hln x : ℝ)
        - condExpExceptCoord (μs := efronMeasures n) i
            (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) x) ^ 2 ≤ 1 := by
    filter_upwards [efronX_ae_injective n, efronY_ae_injective n] with x hx hy
    have hdev := abs_condExpExceptCoord_sub_le n k l hk1 hl1 hkn hln i x hx.injOn hy.injOn
    obtain ⟨hlen, hle⟩ := abs_le.1 hdev
    nlinarith [hlen, hle, sq_nonneg ((efronC n k l hk1 hl1 hkn hln x : ℝ)
      - condExpExceptCoord (μs := efronMeasures n) i
          (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) x)]
  exact (integral_mono_of_nonneg h0 (integrable_const (1 : ℝ)) hbound).trans (le_of_eq h1)

/-- **The P12 Efron–Stein variance bound for a fixed grid corner.** For every `1 ≤ k, l ≤ n`,
the variance of the rank-restricted rectangle count `C(k,l)` under the product law is at most
`2n`: `efronStein` applied to the `2n` independent coordinates, with each coordinate's
Efron–Stein integral bounded by `1` (`integral_condExpExceptCoord_sub_sq_le`). -/
theorem variance_efronC_le (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkn : k ≤ n) (hln : l ≤ n) :
    variance (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) (efronMeasure n) ≤ 2 * n := by
  rw [efronMeasure]
  have hmem : MemLp (fun ω : EfronOmega n => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) 2
      (Measure.pi (efronMeasures n)) := by
    refine MemLp.of_bound (efronC_measurable n k l hk1 hl1 hkn hln).aestronglyMeasurable
      (n : ℝ) ?_
    filter_upwards with ω
    have h0 : (0 : ℝ) ≤ (efronC n k l hk1 hl1 hkn hln ω : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact_mod_cast efronC_le_n n k l hk1 hl1 hkn hln ω
  calc variance (fun ω : EfronOmega n => (efronC n k l hk1 hl1 hkn hln ω : ℝ))
        (Measure.pi (efronMeasures n))
      ≤ ∑ i : Fin (n + n), ∫ x, ((efronC n k l hk1 hl1 hkn hln x : ℝ)
          - condExpExceptCoord (μs := efronMeasures n) i
              (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ)) x) ^ 2
          ∂(Measure.pi (efronMeasures n)) :=
        efronStein (μs := efronMeasures n) _ hmem
    _ ≤ ∑ _i : Fin (n + n), (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        simpa [efronMeasure] using
          integral_condExpExceptCoord_sub_sq_le n k l hk1 hl1 hkn hln i
    _ = 2 * n := by
        simp [Finset.sum_const, Fintype.card_fin]
        push_cast
        ring


end SteinGate
