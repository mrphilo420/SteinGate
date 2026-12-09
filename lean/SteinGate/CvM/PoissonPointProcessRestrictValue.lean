/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The value half: retained points, reindexed, are again iid `Uniform(A)`

`PoissonPointProcessRestrictCount.lean` (Part Y) closed the *count* half of the full
configuration-level pushforward law for `restrictConfig A` — reconnecting `PoissonThinning.lean`
(Part V)'s scalar Poisson-thinning identity to a genuine measure equality on `ℕ` — and flagged
the *value* half as further work: that the retained points themselves (not just how many there
are) are again an iid `Uniform(A)` sample. This file closes exactly that piece.

**The main theorem**, `map_reindex_restrict_pi_pattern`: fix `n`, a surviving-index set
`S : Finset (Fin n)` with `S.card = k`, and measurable `A`. Consider the "pattern-`S`" event
`{x | ∀ i, x i ∈ A ↔ i ∈ S}` under `n` iid `cvmP d` draws, and the reindexing map `reindexOn S
hScard : (Fin n → X) → (Fin k → X)` sending `x` to its `S`-coordinates read off in order
(`Finset.orderEmbOfFin`, exactly `restrictConfig`'s own per-pattern recipe, Part X). Then
pushing the *restriction* of `Measure.pi (fun _ ↦ cvmP d)` to that event forward along
`reindexOn` gives `(cvmP d Aᶜ)^(n-k) • Measure.pi (fun _ : Fin k ↦ (cvmP d).restrict A)` — a
literal equality of measures on `Fin k → (Fin d → ℝ)`: the retained values, reindexed, are
exactly `k` iid copies of `(cvmP d).restrict A` (the *unnormalized* Uniform-on-`A` sub-measure),
with the whole "the other `n-k` coordinates missed `A`" event correctly bundled into the leading
scalar. Normalizing by the pattern's own total mass (`measure_filter_card_eq`, Part Y) recovers
the genuine conditional statement "given exactly `S` survives, the retained values are iid
`Uniform(A)`."

**How it is proved.** One general, index-free fact, not specific to `cvmP d`:

`map_restrict_pi_eq_smul`: marginalizing a finite product measure `Measure.pi ν` down to a
sub-family of coordinates `S` (via `Finset.restrict`) gives `(∏_{i∉S} ν i univ) •
Measure.pi (fun i : S ↦ ν i)` — dropping coordinates literally integrates out their total mass,
exactly `Measure.map_fst_prod`'s two-factor statement generalized to an arbitrary finite split.
Proved by splitting `ι`'s index type as `S ⊔ Sᶜ` (`MeasurableEquiv.piFinsetUnion`, composed with
`MeasurableEquiv.piCongrLeft` to identify `↥(S ∪ Sᶜ)` with `ι`) into a genuine product measure,
then taking the `Prod.fst` marginal (`Measure.map_fst_prod`).

Applying it to `ν := fun i ↦ if i ∈ S then (cvmP d).restrict A else (cvmP d).restrict Aᶜ` (via
`Measure.restrict_pi_pi`, identifying the restricted product measure on the pattern event as
this `ν`) gives the marginal onto `↥S`; a further reindexing of `↥S` down to `Fin k`, along the
*inverse* of `Finset.orderIsoOfFin` (an honest `MeasurableEquiv`, so measure-preserving both
ways), turns that abstract `S`-indexed statement into the concrete `Fin k`-indexed one
`restrictConfig` actually produces.

**What this file does NOT do.** Reassembling this per-pattern statement across all `n` and all
`S` (weighted by the Poisson pmf and the binomial count as `measure_filter_card_eq` and
`map_sigmaFst_restrictConfig_poissonProcessMeasure` already do at the count level) into the full
configuration-level law `Measure.map (restrictConfig A) (poissonProcessMeasure μ d) =
poissonProcessMeasureOn (μ · cvmP d A) (cvmP d conditioned on A)` still needs (i)
`poissonProcessMeasureOn`'s definition for an arbitrary base measure (currently hardcoded to
`cvmP d`) and (ii) the sum-over-`n,S` assembly itself. Left for a follow-up, as flagged in Part
Y's own doc-comment.
-/
import Mathlib
import SteinGate.CvM.PoissonPointProcessRestrictCount

namespace SteinGate

open MeasureTheory
open scoped Classical NNReal ENNReal

/-! ## A general fact: marginalizing a finite product measure onto a sub-family -/

/-- **Dropping coordinates from a finite product measure integrates out their total mass.**
For `ν : ∀ i, Measure (X i)` over a `Fintype` index `ι` and `S : Finset ι`, projecting
`Measure.pi ν` onto the `S`-coordinates (`Finset.restrict`) gives `(∏_{i ∉ S} ν i univ) •
Measure.pi (fun i : S ↦ ν i)` — the general, `cvmP`-free fact underlying the "value half" of
restricting a product measure to a sub-pattern. Proved by splitting the index type as `S ⊔ Sᶜ`
(`MeasurableEquiv.piFinsetUnion`, after identifying `↥(S ∪ Sᶜ)` with `ι` via
`MeasurableEquiv.piCongrLeft`) into a genuine product measure, then reading off the `Prod.fst`
marginal (`Measure.map_fst_prod`). -/
theorem map_restrict_pi_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)]
    (S : Finset ι) :
    Measure.map (S.restrict (π := X)) (Measure.pi ν)
      = (∏ i ∈ (Sᶜ : Finset ι), ν i Set.univ) • Measure.pi (fun i : S => ν i) := by
  classical
  set Sc : Finset ι := Sᶜ with hSc_def
  have hdisj : Disjoint S Sc := disjoint_compl_right
  have hunion : S ∪ Sc = (Finset.univ : Finset ι) := Finset.union_compl S
  -- The canonical equivalence `↥(S ∪ Sc) ≃ ι` (every index lies in `S ∪ Sc = univ`).
  let e₁ : (↥(S ∪ Sc)) ≃ ι :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, by rw [hunion]; exact Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpc : MeasurePreserving (MeasurableEquiv.piCongrLeft X e₁)
      (Measure.pi (fun i : ↥(S ∪ Sc) => ν (e₁ i))) (Measure.pi ν) :=
    measurePreserving_piCongrLeft ν e₁
  have hpf : MeasurePreserving (MeasurableEquiv.piFinsetUnion X hdisj)
      ((Measure.pi fun i : S => ν i).prod (Measure.pi fun i : Sc => ν i))
      (Measure.pi fun i : ↥(S ∪ Sc) => ν i) :=
    measurePreserving_piFinsetUnion hdisj ν
  have hcomp : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft X e₁).symm.trans (MeasurableEquiv.piFinsetUnion X hdisj).symm)
      (Measure.pi ν) ((Measure.pi fun i : S => ν i).prod (Measure.pi fun i : Sc => ν i)) := by
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft X e₁).symm
        (Measure.pi ν) (Measure.pi (fun i : ↥(S ∪ Sc) => ν (e₁ i))) := hpc.symm
    have heq : (fun i : ↥(S ∪ Sc) => ν (e₁ i)) = (fun i : ↥(S ∪ Sc) => ν i) := by
      funext i; rfl
    have h2 : MeasurePreserving (MeasurableEquiv.piFinsetUnion X hdisj).symm
        (Measure.pi (fun i : ↥(S ∪ Sc) => ν (e₁ i)))
        ((Measure.pi fun i : S => ν i).prod (Measure.pi fun i : Sc => ν i)) := by
      rw [heq]
      exact hpf.symm
    exact h2.comp h1
  have hSrestrict : S.restrict (π := X) =
      Prod.fst ∘ ((MeasurableEquiv.piCongrLeft X e₁).symm.trans
        (MeasurableEquiv.piFinsetUnion X hdisj).symm) := by
    funext x
    rfl
  rw [hSrestrict, ← Measure.map_map measurable_fst hcomp.measurable, hcomp.map_eq,
    Measure.map_fst_prod]
  congr 1
  rw [Measure.pi_univ]
  exact Finset.prod_coe_sort Sc (fun i => (ν i) Set.univ)

/-! ## The value-half theorem for `cvmP` -/

/-- **The retained-coordinate reindexing map**: given a surviving-index set `S : Finset (Fin n)`
of size `k`, read off `x`'s `S`-coordinates in their original relative order
(`Finset.orderEmbOfFin`) — the exact per-pattern recipe `restrictConfig` (Part X) uses. -/
noncomputable def reindexOn {d n k : ℕ} (S : Finset (Fin n)) (hScard : S.card = k) :
    (Fin n → (Fin d → ℝ)) → (Fin k → (Fin d → ℝ)) :=
  fun x j => x (S.orderEmbOfFin hScard j)

/-- **The value half**: pushing the pattern-`S` restriction of `n` iid `cvmP d` draws forward
along `reindexOn` gives `(cvmP d Aᶜ)^(n-k) • Measure.pi (fun _ : Fin k ↦ (cvmP d).restrict A)` —
the retained values, reindexed to a fresh `Fin k`-tuple, are exactly `k` iid copies of the
unnormalized Uniform-on-`A` sub-measure, with the missed-`A` coordinates' total mass correctly
bundled into the leading scalar. Proved via `map_restrict_pi_eq_smul` applied to
`ν := fun i ↦ if i ∈ S then (cvmP d).restrict A else (cvmP d).restrict Aᶜ` (identifying the
restricted product measure via `Measure.restrict_pi_pi`), followed by a further
`MeasurableEquiv.piCongrLeft` reindexing of the surviving `↥S`-indexed family down to `Fin k`
along `(S.orderIsoOfFin hScard).toEquiv`. -/
theorem map_reindex_restrict_pi_pattern {d n k : ℕ} (S : Finset (Fin n)) (hScard : S.card = k)
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    Measure.map (reindexOn S hScard)
        ((Measure.pi (fun _ : Fin n => cvmP d)).restrict
          {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S})
      = ((cvmP d) Aᶜ) ^ (n - k) • Measure.pi (fun _ : Fin k => (cvmP d).restrict A) := by
  classical
  set ν : Fin n → Measure (Fin d → ℝ) :=
    fun i => if i ∈ S then (cvmP d).restrict A else (cvmP d).restrict Aᶜ with hν_def
  have hset_eq : {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S}
      = Set.univ.pi (fun i => if i ∈ S then A else Aᶜ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hiS : i ∈ S <;> simp [hiS, (h i)]
    · intro h i
      have hi := h i
      by_cases hiS : i ∈ S <;> simp [hiS] at hi ⊢ <;> tauto
  have hrestrict_eq : (Measure.pi (fun _ : Fin n => cvmP d)).restrict
      {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S} = Measure.pi ν := by
    rw [hset_eq, Measure.restrict_pi_pi]
    congr 1
    funext i
    simp only [hν_def]
    by_cases hiS : i ∈ S <;> simp [hiS]
  rw [hrestrict_eq]
  haveI hνsig : ∀ i, SigmaFinite (ν i) := by
    intro i
    simp only [hν_def]
    by_cases hiS : i ∈ S <;> simp only [hiS, ite_true, ite_false] <;> infer_instance
  have hmarg := map_restrict_pi_eq_smul ν S
  have hSc_const : ∀ i ∈ (Sᶜ : Finset (Fin n)), ν i Set.univ = (cvmP d) Aᶜ := by
    intro i hi
    simp only [hν_def, Finset.mem_compl] at hi ⊢
    simp [hi]
  have hS_const : (fun i : S => ν i) = (fun _ : S => (cvmP d).restrict A) := by
    funext i
    simp only [hν_def]
    have : (i : Fin n) ∈ S := i.2
    simp [this]
  have hcard : (Sᶜ : Finset (Fin n)).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  rw [Finset.prod_congr rfl hSc_const, Finset.prod_const, hS_const, hcard] at hmarg
  -- Reindex the `↥S`-indexed marginal down to `Fin k` via `S.orderIsoOfFin hScard`.
  let e₂ : Fin k ≃ (S : Finset (Fin n)) := (S.orderIsoOfFin hScard).toEquiv
  have hpc2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : (S : Finset (Fin n)) => (Fin d → ℝ)) e₂)
      (Measure.pi (fun _ : Fin k => (cvmP d).restrict A))
      (Measure.pi (fun _ : (S : Finset (Fin n)) => (cvmP d).restrict A)) :=
    measurePreserving_piCongrLeft (fun _ : (S : Finset (Fin n)) => (cvmP d).restrict A) e₂
  have hreindex_eq : reindexOn S hScard =
      (MeasurableEquiv.piCongrLeft (fun _ : (S : Finset (Fin n)) => (Fin d → ℝ)) e₂).symm ∘
        S.restrict := by
    funext x j
    simp only [reindexOn, Function.comp_apply, MeasurableEquiv.piCongrLeft, e₂]
    congr 1
  rw [hreindex_eq, ← Measure.map_map hpc2.symm.measurable (Finset.measurable_restrict S),
    hmarg, Measure.map_smul _ hpc2.symm.measurable.aemeasurable, hpc2.symm.map_eq]

end SteinGate
