/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Restricting the Poisson point process to a sub-region `A`

`PoissonPointProcess.lean` (Part W) built a genuine measure `poissonProcessMeasure μ d` on
`PointConfig d` and closed the count marginal (`map_sigmaFst_poissonProcessMeasure`), but
flagged "restricting the process to a sub-region `A ⊆ D` ... needs a measurable 'restrict a
configuration to `A`' map `PointConfig d → PointConfig d` ... whose measurability and
pushforward law would need to be established from scratch" as the next genuine gap.

**The restriction map.** `restrictConfig A ⟨n, x⟩` keeps only the coordinates `x i` landing
in `A`, relabeled into a fresh contiguous tuple *in their original relative order* — the
count is `(univ.filter (· ∈ A ∘ x)).card` and the `j`-th retained point is picked out via
`Finset.orderEmbOfFin` (the order-embedding `Fin k ↪o Fin n` onto a `k`-element `Finset (Fin
n)`, `Fin n`'s own linear order supplying "original relative order").

**Measurability.** The genuinely new difficulty: `restrictConfig A ∘ Sigma.mk n` is not a
single measurable formula — which coordinates survive, and hence *which* `orderEmbOfFin` is
used, depends on `x` itself. The resolution is that `Fin n → Bool` (the pattern of "is
`x i ∈ A`?" indicators) has only `2^n` values, and `restrictConfig A ∘ Sigma.mk n` restricted
to `{x | pattern(x) = b}` is *for each fixed pattern `b`* a manifestly measurable, x-only
composition of finitely many coordinate projections (the filtered `Finset` and its
`orderEmbOfFin` become literal constants once `b` is fixed). `measurable_of_finite_pieces`
below is the general form of this "finitely many measurable pieces, constant recipe on
each" argument; `measurable_restrictConfig` instantiates it at `ι = Fin n → Bool`, via the
general `measurable_sigma_iff` fiberwise-measurability criterion.

**What this file does NOT do.** The pushforward law itself — that restricting
`poissonProcessMeasure μ d` to `A` (via `Measure.map (restrictConfig A)`) recovers
`poissonProcessMeasure (μ · cvmP d A) d` exactly, reconnecting `PoissonThinning.lean`'s
scalar thinning identities to this genuine configuration-level construction — is not
attempted here: it would need the count identity below combined with a genuine argument
that the *retained values*, not just their count, are again iid `Uniform` on `A` (a further,
nontrivial fact about order statistics of a thinned iid sample). Left for a follow-up.
-/
import Mathlib
import SteinGate.CvM.PoissonPointProcess

namespace SteinGate

open MeasureTheory
open scoped Classical

/-! ## Two general measurability lemmas -/

/-- **A function out of a sigma type is measurable iff it is measurable on every fiber**
(precomposed with `Sigma.mk`). The universal property of `Sigma.instMeasurableSpace` (the
finest space making every `Sigma.mk a` measurable) — generalizes `measurable_sigmaFst`'s
argument (the special case `f = Sigma.fst`) to an arbitrary target. -/
theorem measurable_sigma_iff {α : Type*} {β : α → Type*} [m : ∀ a, MeasurableSpace (β a)]
    {γ : Type*} [MeasurableSpace γ] {f : Sigma β → γ} :
    Measurable f ↔ ∀ a, Measurable (f ∘ Sigma.mk a) := by
  constructor
  · intro hf a
    exact hf.comp (measurable_sigmaMk a)
  · intro h s hs
    rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
    intro a
    show MeasurableSet[m a] ((Sigma.mk a : β a → Sigma β) ⁻¹' (f ⁻¹' s))
    have heq : (Sigma.mk a : β a → Sigma β) ⁻¹' (f ⁻¹' s) = (f ∘ Sigma.mk a) ⁻¹' s := rfl
    rw [heq]
    exact h a hs

/-- **If `f` agrees, on each of finitely many measurable pieces covering the whole space,
with a fixed globally-measurable recipe, `f` is measurable.** No `MeasurableSpace` structure
on the index type `ι` is needed — `piece : ι → Set α` only needs each individual piece to be
measurable, not `ι` itself to carry any measurable structure. -/
theorem measurable_of_finite_pieces {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ι] {f : α → β} (g : ι → α → β) (piece : ι → Set α)
    (hpiece_meas : ∀ i, MeasurableSet (piece i)) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i x, x ∈ piece i → f x = g i x) (hcover : ∀ x, ∃ i, x ∈ piece i) :
    Measurable f := by
  intro t ht
  have heq : f ⁻¹' t = ⋃ i, piece i ∩ g i ⁻¹' t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcover x
      exact ⟨i, hi, by rwa [← hfg i x hi]⟩
    · rintro ⟨i, hi, hgi⟩
      rwa [hfg i x hi]
  rw [heq]
  exact MeasurableSet.iUnion (fun i => (hpiece_meas i).inter (hg i ht))

/-! ## The restriction map -/

/-- **The "which coordinates of `x` land in `A`" pattern**, for `x : Fin n → (Fin d → ℝ)`. -/
private noncomputable def pointPattern {d n : ℕ} (A : Set (Fin d → ℝ)) (x : Fin n → (Fin d → ℝ)) :
    Fin n → Bool := fun i => decide (x i ∈ A)

/-- **The subset of surviving indices**, for a fixed pattern `b : Fin n → Bool`. -/
private def patternIndices {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b i = true)

/-- **The restriction map itself.** Keeps only the coordinates landing in `A`, relabeled
into a contiguous tuple in their original relative order (`Finset.orderEmbOfFin`, using
`Fin n`'s own linear order). Defined via direct projection (`c.1`/`c.2`) rather than pattern
matching, so that it unfolds cleanly under `simp`/`congr` rather than leaving a residual
`match` term. -/
noncomputable def restrictConfig {d : ℕ} (A : Set (Fin d → ℝ)) : PointConfig d → PointConfig d :=
  fun c => ⟨(patternIndices (pointPattern A c.2)).card,
    fun j => c.2 ((patternIndices (pointPattern A c.2)).orderEmbOfFin rfl j)⟩

/-- **The count of the restricted configuration is exactly the number of coordinates
landing in `A`** — immediate from the definition, but recorded since it is the fact
`PoissonThinning.lean`'s scalar identities are ultimately statements about. -/
theorem sigmaFst_restrictConfig {d n : ℕ} (A : Set (Fin d → ℝ)) (x : Fin n → (Fin d → ℝ)) :
    (Sigma.fst (restrictConfig A ⟨n, x⟩) : ℕ) = (Finset.univ.filter (fun i => x i ∈ A)).card := by
  show (patternIndices (pointPattern A x)).card = (Finset.univ.filter (fun i => x i ∈ A)).card
  unfold patternIndices pointPattern
  congr 1

/-! ## Measurability -/

/-- **`restrictConfig A` is measurable**, for measurable `A`. Instantiates
`measurable_of_finite_pieces` at the finite index type `ι = Fin n → Bool` (the space of
patterns), for each fixed `n` via `measurable_sigma_iff`'s fiberwise-measurability
criterion. -/
theorem measurable_restrictConfig {d : ℕ} {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    Measurable (restrictConfig A : PointConfig d → PointConfig d) := by
  apply measurable_sigma_iff.mpr
  intro n
  apply measurable_of_finite_pieces
    (g := fun b (x : Fin n → (Fin d → ℝ)) =>
      (⟨(patternIndices b).card,
        fun j => x ((patternIndices b).orderEmbOfFin rfl j)⟩ : PointConfig d))
    (piece := fun b => {x : Fin n → (Fin d → ℝ) | pointPattern A x = b})
  · intro b
    have heq : {x : Fin n → (Fin d → ℝ) | pointPattern A x = b} =
        ⋂ i : Fin n, {x : Fin n → (Fin d → ℝ) | (decide (x i ∈ A) : Bool) = b i} := by
      ext x
      simp only [Set.mem_ofPred_eq, pointPattern, funext_iff, Set.mem_iInter]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    cases hbi : b i with
    | true =>
      have hset : {x : Fin n → (Fin d → ℝ) | (decide (x i ∈ A) : Bool) = true} =
          (fun x : Fin n → (Fin d → ℝ) => x i) ⁻¹' A := by
        ext x; simp
      rw [hset]
      exact measurable_pi_apply i hA
    | false =>
      have hset : {x : Fin n → (Fin d → ℝ) | (decide (x i ∈ A) : Bool) = false} =
          ((fun x : Fin n → (Fin d → ℝ) => x i) ⁻¹' A)ᶜ := by
        ext x; simp [decide_eq_false_iff_not]
      rw [hset]
      exact (measurable_pi_apply i hA).compl
  · intro b
    exact (measurable_sigmaMk (patternIndices b).card).comp
      (Measurable.of_eval (fun j => measurable_pi_apply _))
  · intro b x hb
    simp only [Set.mem_ofPred_eq] at hb
    show (⟨(patternIndices (pointPattern A x)).card,
        fun j => x ((patternIndices (pointPattern A x)).orderEmbOfFin rfl j)⟩ : PointConfig d)
      = ⟨(patternIndices b).card, fun j => x ((patternIndices b).orderEmbOfFin rfl j)⟩
    rw [hb]
  · intro x
    exact ⟨pointPattern A x, rfl⟩

end SteinGate
