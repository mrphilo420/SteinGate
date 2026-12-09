/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# M2c iid closure: the product-measure `ExpDecayMixing` instance

**Main result.** *Kernel-prove the iid (product-measure) instance of the `ExpDecayMixing`
interface (Künsch 1982 Thm 3.2's hypothesis) on a finite active grid `S ⊂ Plane`, closing the
kernel-provable core of M2c (obligation #3 of `OPEN_OBLIGATIONS.md`) along the same pattern as
#7 (Lee–Yang iid), #1 (H-CLT), and #5 (H1): the iid / product instance is discharged
unconditionally, with the dependent / interacting (genuinely-Gibbs) case left as the named
residual.*

The `ExpDecayMixing` interface (Künsch 1982, Theorem 3.2) packages the per-pair bound

    α(σ(X_A), σ(X_B)) ≤ C_μ · exp(−c · dBlock(A, B))

as a structure the caller discharges via Dobrushin uniqueness. For an **iid** field — the
product measure `μ0^{⊗ IIDIndex S}` on a finite active grid — every pair of *disjoint* site
σ-algebras is *independent*, so the α-coefficient is **exactly zero**; the exponential bound is
then vacuous (`0 ≤ C_μ · exp(−c · dBlock)` for any nonneg `dBlock`). This is the iid base case
of Künsch's theorem: it costs nothing (independence is structural on a product space), and it
certifies that the `ExpDecayMixing` interface is *satisfiable* by the canonical iid model, so
the downstream blocking / covariance-envelope machinery (`KunschDecay.lean`,
`BorelCantelli.lean`) composes without an unproven hypothesis in this case.

## The finite-active-grid design

`Mathlib`'s coordinate-independence lemma `iIndepFun_pi` requires `[Fintype ι]`. The location
space `Plane = ℝ²` is uncountable, so the iid product cannot be indexed over all of `Plane`.
The closure therefore runs over a **finite active grid** `S : Finset Plane`, reindexed as

    IIDIndex S = {a : Plane // a ∈ S}   (a `Fintype` via `Finset.fintypeCoeSort`)

with product space `Ω = IIDIndex S → ℝ` and product measure `μ = Measure.pi (fun _ => μ0)`.
The coordinate field `iidX S a` reads the `a`-coordinate of `ω` *on the grid* (`a ∈ S`) and is
the constant `0` *off the grid* (`a ∉ S`); the constant case has trivial comap
(`MeasurableSpace.comap_const = ⊥`), so off-grid sites drop out of every site σ-algebra
supremum. The genuinely-spatial content lives on the active footprint `A ∩ S` of each site set.

## The independence bridge (kernel-proved)

The chain that turns product-measure independence into the α = 0 bound on disjoint site
σ-algebras is:

  `iIndepFun_pi` (Mathlib) — coordinates are independent under `Measure.pi`
  → `iIndepFun_iff_iIndep.mp` — reformulate as `iIndep` of `comap (eval i)`
  → `indep_iSup_of_disjoint` — disjoint subfamilies give `Indep` of the suprema
  → `fieldSigma_eq_iid` — rewrite `fieldSigma (iidX S) A` to the finite-index
    supremum `⨆ i (hi : i.val ∈ A), comap (eval i) _`
  → `alphaMixCoef_eq_zero_of_indep` — `Indep mA mB μ` makes every indicator
    covariance vanish, hence `α = 0`.

The `fieldSigma_eq_iid` cleanup is the crux: `fieldSigma (iidX S) A = ⨆ (a : Plane) (ha : a ∈ A),
comap (iidX S a) borel` has `Plane`-indexed suprema (uncountable), so `indep_iSup_of_disjoint`
cannot act on it directly; rewriting each on-grid summand to `comap (eval ⟨a, ha⟩) _` and each
off-grid summand to `⊥` (which contributes nothing to the supremum) reindexes to the finite
`IIDIndex S`, on which `indep_iSup_of_disjoint` applies to disjoint *active* footprints.

## The exponential-decay bound (`le_expDecay`)

With `decay_const = C_μ = 1`, `decay_rate = c = 1`, and `dBlock = iidDBlock S` the infimum
inter-site distance across the active footprints, the `le_expDecay` field is proved by cases on
whether the active footprints `A ∩ S`, `B ∩ S` are disjoint:

* **disjoint** — `α = 0` by the independence bridge above; `0 ≤ 1 · exp(−1 · dBlock)` since
  `Real.exp_pos` gives `0 < exp(−dBlock)` for any `dBlock`, and `0 ≤ 0` is trivial — the bound
  is vacuous, exactly as expected for the iid case.
* **not disjoint** — the footprints share an active site, so `iidDBlock S A B = 0` (the
  `if`-guard fails on the `Disjoint` conjunct, so the definition falls to the `else` branch),
  giving RHS `= 1 · exp 0 = 1`; and `α ≤ 1/4 ≤ 1` by the sharp `alphaMixCoef_le_quarter` bound
  (Lemma 3 of `Mixing.lean`), since `fieldSigma (iidX S) B ≤ MeasurableSpace.pi` (every
  coordinate is measurable against the product σ-algebra).

## Honest scope boundary

The genuinely-deep piece kept as the named residual is **Dobrushin uniqueness** for a
*dependent* (genuinely-Gibbs) field: the existence of constants `C_μ, c > 0` with
`α(σ(X_A), σ(X_B)) ≤ C_μ · exp(−c · dist(A, B))` for an interacting Gibbs measure is the real
content of Künsch 1982 Thm 3.2, and it lives in the user's application, not in this artifact
(per `AXIOM_JUSTIFICATION.md` § 11). This file discharges only the iid base case — the
*kernel-provable* core, exactly as the project does for every other deep external result
(Rio 1993 covariance inequality, Anderson's lemma / the bracket-residual, the Lee–Yang arc
condition). The iid instance is *not* the dependent case and makes no claim about it; it
certifies that the interface is satisfiable and that the iid limit composes end-to-end without
an unproven hypothesis.

**Reference.** H. R. Künsch (1982), "Decay of correlations under Dobrushin's uniqueness
condition and its applications," *Comm. Math. Phys.* **84**, 207–222, Theorem 3.2.
-/
import Mathlib
import SteinGate.Lattice.Integrability
import SteinGate.Lattice.Mixing
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.KunschDecay

namespace SteinGate

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ## Setup: finite active grid, product space, coordinate field

The iid field lives on the product space `IIDIndex S → ℝ` over a finite active grid
`S : Finset Plane`. The `Fintype` on `IIDIndex S` is what unlocks `iIndepFun_pi`; the
coordinate field reads the `a`-component on the grid and is constant `0` off it. -/

/-- The finite active-site index type of the iid field: a finite grid `S ⊂ Plane` reindexed as
a `Fintype`. `Mathlib`'s coordinate-independence lemma `iIndepFun_pi` requires `Fintype ι`, so
the iid closure runs over a finite grid of active sites; sites off the grid carry a degenerate
(constant) field value. -/
abbrev IIDIndex (S : Finset Plane) : Type := {a : Plane // a ∈ S}

/-- The iid coordinate field on the product space `IIDIndex S → ℝ`: at an active site `a ∈ S`
it reads the `a`-coordinate of `ω`; off the grid it is the constant `0`. The `if ha : a ∈ S` is
a *dependent* if (the `then` branch uses `ha` to build the subtype `⟨a, ha⟩`), so it elaborates
as a `dite`; since `Decidable (a ∈ S)` runs through `Real.decidableEq` (noncomputable), the
definition is `noncomputable`. -/
noncomputable def iidX (S : Finset Plane) (a : Plane) (ω : IIDIndex S → ℝ) : ℝ :=
  if ha : a ∈ S then ω ⟨a, ha⟩ else 0

/-- **Measurability of each coordinate field.** `iidX S a` is measurable for every `a : Plane`
against the product σ-algebra `MeasurableSpace.pi`: on the grid it is the coordinate projection
(`measurable_pi_apply`), off the grid it is the constant `0` (`measurable_const`). The
function-equality is established by `funext` (since `rw` cannot cross the `fun ω` binder),
rewriting the dependent if with `dite_eq_left`/`dite_eq_right`. -/
theorem iidX_measurable (S : Finset Plane) (a : Plane) :
    @Measurable (IIDIndex S → ℝ) ℝ MeasurableSpace.pi inferInstance (iidX S a) := by
  by_cases ha : a ∈ S
  · have heq : iidX S a = (fun ω => ω ⟨a, ha⟩) := by funext ω; unfold iidX; rw [dite_eq_left ha]
    rw [heq]
    exact @measurable_pi_apply (IIDIndex S) (fun _ => ℝ) (fun _ => inferInstance) ⟨a, ha⟩
  · have heq : iidX S a = (fun _ => (0 : ℝ)) := by funext ω; unfold iidX; rw [dite_eq_right ha]
    rw [heq]
    exact measurable_const

/-- **The site σ-algebra `fieldSigma (iidX S) A` is a sub-σ-algebra of the product.** Reuse of
`fieldSigma_le` (M2b): each `iidX S a` is `MeasurableSpace.pi`-measurable, so the generated
site σ-algebra is contained in the product σ-algebra. This is the `mB ≤ m0` hypothesis that
`alphaMixCoef_le_quarter` needs in the non-disjoint branch. -/
theorem fieldSigma_iid_le (S : Finset Plane) (A : Set Plane) :
    fieldSigma (iidX S) A ≤ MeasurableSpace.pi :=
  @fieldSigma_le (IIDIndex S → ℝ) Plane MeasurableSpace.pi (iidX S)
    (fun a => iidX_measurable S a) A

section classicalDecidable

attribute [local instance] Classical.propDecidable

/-! ## The block-separation distance `iidDBlock`

For the iid instance the α-coefficient is exactly `0` on disjoint footprints, so the spatial
shape of `dBlock` is *vacuous* for correctness. We nonetheless take `dBlock` to be the genuine
infimum inter-site distance across the active footprints `A ∩ S`, `B ∩ S` (Künsch 1982's
`infDist` geometry), so the instance composes with any downstream consumer that expects a
spatial block-separation. The `if h :`-guard on
`(A∩S).Nonempty ∧ (B∩S).Nonempty ∧ Disjoint` keeps the `sInf` over a nonempty cross-pair set;
otherwise `dBlock = 0`. The guard's `Nonempty`/`Disjoint` conjuncts are genuinely undecidable,
hence the enclosing `Classical.propDecidable` section. -/

/-- **Block-separation distance for the iid instance** (Künsch 1982's `infDist` geometry): the
infimum `dist a b` over cross-pairs `a ∈ A ∩ S`, `b ∈ B ∩ S`, when both active footprints are
nonempty and disjoint; `0` otherwise. Nonnegative, since every `dist a b ≥ 0`. -/
noncomputable def iidDBlock (S : Finset Plane) (A B : Set Plane) : ℝ :=
  if _h : (A ∩ S).Nonempty ∧ (B ∩ S).Nonempty ∧ Disjoint (A ∩ S) (B ∩ S) then
    sInf {r : ℝ | ∃ a ∈ A ∩ S, ∃ b ∈ B ∩ S, r = dist a b}
  else 0

/-- **`iidDBlock` is nonnegative.** In the `then` branch the infimum of nonneg `dist a b` values
is nonneg (every element of the set is `≥ 0` by `dist_nonneg`, so `0` is a lower bound, and
`le_csInf_iff` lifts it to the infimum); in the `else` branch it is literally `0`. -/
theorem iidDBlock_nonneg (S : Finset Plane) (A B : Set Plane) : 0 ≤ iidDBlock S A B := by
  unfold iidDBlock
  split_ifs with h
  · obtain ⟨hAS, hBS, _⟩ := h
    have hbdd :
        BddBelow {r : ℝ | ∃ a ∈ A ∩ S, ∃ b ∈ B ∩ S, r = dist a b} :=
      ⟨0, fun r hr => by obtain ⟨a, ha, b, hb, rfl⟩ := hr; exact dist_nonneg⟩
    have hne :
        ({r : ℝ | ∃ a ∈ A ∩ S, ∃ b ∈ B ∩ S, r = dist a b}).Nonempty := by
      obtain ⟨a, ha⟩ := hAS
      obtain ⟨b, hb⟩ := hBS
      exact ⟨dist a b, a, ha, b, hb, rfl⟩
    exact (le_csInf_iff hbdd hne).mpr
      (fun r hr => by obtain ⟨a, ha, b, hb, rfl⟩ := hr; exact dist_nonneg)
  · exact le_refl _

/-! ## The independence bridge: disjoint active footprints ⟹ independent site σ-algebras

The product-measure independence of the coordinate field, turned into the `Indep` of the site
σ-algebras generated on disjoint active footprints. The `fieldSigma_eq_iid` cleanup reindexes
the (uncountable, `Plane`-indexed) site σ-algebra supremum to the finite `IIDIndex S` index,
on which `indep_iSup_of_disjoint` acts. -/

/-- **Reindexing the site σ-algebra to the finite active grid.** `fieldSigma (iidX S) A` equals
the finite-index supremum `⨆ (i : IIDIndex S) (hi : i.val ∈ A), comap (eval i) borel`: each
on-grid summand `comap (iidX S a) _` (with `a ∈ S`) is `comap (eval ⟨a, ha⟩) _`, and each
off-grid summand is `comap (const 0) _ = ⊥`, contributing nothing to the supremum. This
reindexing is what lets `indep_iSup_of_disjoint` act on the (otherwise `Plane`-indexed,
uncountable) site σ-algebra. -/
theorem fieldSigma_eq_iid (S : Finset Plane) (A : Set Plane) :
    fieldSigma (iidX S) A =
      ⨆ (i : IIDIndex S) (_ : i.val ∈ A),
        MeasurableSpace.comap (fun ω => ω i) inferInstance := by
  apply le_antisymm
  · unfold fieldSigma
    apply iSup₂_le
    intro a ha
    by_cases hs : a ∈ S
    · have Heq : iidX S a = (fun ω => ω ⟨a, hs⟩) := by funext ω; unfold iidX; rw [dite_eq_left hs]
      rw [Heq]
      exact le_iSup₂
        (f := fun (i : IIDIndex S) (_ : i.val ∈ A) =>
          MeasurableSpace.comap (fun (ω : IIDIndex S → ℝ) => ω i) inferInstance)
        (i := ⟨a, hs⟩) (j := ha)
    · have Heq : iidX S a = (fun _ => (0 : ℝ)) := by funext ω; unfold iidX; rw [dite_eq_right hs]
      rw [Heq, MeasurableSpace.comap_const]
      exact bot_le
  · unfold fieldSigma
    apply iSup₂_le
    intro i hi
    have Heq : iidX S i.val = (fun ω => ω i) := by
      funext ω
      unfold iidX
      rw [dite_eq_left i.prop]
    have Hcomap :
        MeasurableSpace.comap (fun ω => ω i) inferInstance =
          MeasurableSpace.comap (iidX S i.val) inferInstance := by rw [← Heq]
    rw [Hcomap]
    exact le_iSup₂
      (f := fun (a : Plane) (_ : a ∈ A) =>
        MeasurableSpace.comap (iidX S a) inferInstance)
      (i := i.val) (j := hi)

/-- **Disjoint active footprints ⟹ disjoint active index sets.** If `A ∩ S` and `B ∩ S` are
disjoint, then `{i : IIDIndex S | i.val ∈ A}` and `{i : IIDIndex S | i.val ∈ B}` are disjoint:
an index in both would have its value in `A ∩ S` and in `B ∩ S` simultaneously, contradicting
the hypothesis. -/
theorem disjoint_active_of_disjoint (S : Finset Plane) {A B : Set Plane}
    (hD : Disjoint (A ∩ S) (B ∩ S)) :
    Disjoint {i : IIDIndex S | i.val ∈ A} {i : IIDIndex S | i.val ∈ B} := by
  rw [Set.disjoint_iff_inter_eq_empty] at hD ⊢
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro i ⟨hA, hB⟩
  have hmem : i.val ∈ (A ∩ S) ∩ (B ∩ S) := ⟨⟨hA, i.prop⟩, ⟨hB, i.prop⟩⟩
  rw [hD] at hmem
  exact (Set.mem_empty_iff_false _).mp hmem

/-- **`Indep mA mB μ` makes the α-coefficient vanish.** Independence means every indicator
covariance `μ(A ∩ B) − μ(A)·μ(B)` is zero (`Indep_iff` → `μ(A ∩ B) = μ A * μ B`, and
`ENNReal.toReal_mul` carries the product to the real level), so the supremum defining
`alphaMixCoef` is `≤ 0`; combined with `alphaMixCoef_nonneg` this gives `α = 0`. The
`csSup_le` nonempty witness is inlined (the private `alphaMix_set_nonempty` of `Mixing.lean`
is not cross-file accessible), with `@`-pinned `MeasurableSet.empty` instances. -/
theorem alphaMixCoef_eq_zero_of_indep {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mA mB : MeasurableSpace Ω} (hIndep : Indep mA mB μ) :
    @alphaMixCoef Ω m0 μ mA mB = 0 := by
  have hiff := (Indep_iff mA mB μ).1 hIndep
  apply le_antisymm
  · apply csSup_le
    · exact ⟨|@indicatorCov Ω m0 μ ∅ ∅|, ∅, ∅, @MeasurableSet.empty Ω mA,
        @MeasurableSet.empty Ω mB, rfl⟩
    rintro r ⟨A, B, hA, hB, rfl⟩
    have heq := hiff A B hA hB
    have hcov : @indicatorCov Ω m0 μ A B = 0 := by
      unfold indicatorCov
      change (μ (A ∩ B)).toReal - (μ A).toReal * (μ B).toReal = 0
      rw [heq, ENNReal.toReal_mul]
      ring
    rw [hcov, abs_zero]
  · exact @alphaMixCoef_nonneg Ω m0 μ _ mA mB

/-- **Disjoint active footprints ⟹ independent site σ-algebras (the iid bridge).** On the
product measure `Measure.pi (fun _ => μ0)`, the coordinate field's σ-algebras on disjoint
active footprints `A ∩ S`, `B ∩ S` are independent: `iIndepFun_pi` gives coordinate
independence, `iIndepFun_iff_iIndep` reformulates it as `iIndep` of the `comap (eval i)`,
`indep_iSup_of_disjoint` promotes it to `Indep` of the suprema, and `fieldSigma_eq_iid`
supplies the finite-index reindexing that the last step needs. -/
theorem indep_fieldSigma_of_disjoint (S : Finset Plane) (μ0 : Measure ℝ)
    [IsProbabilityMeasure μ0] (A B : Set Plane) (hD : Disjoint (A ∩ S) (B ∩ S)) :
    Indep (fieldSigma (iidX S) A) (fieldSigma (iidX S) B)
      (Measure.pi (fun _ : IIDIndex S => μ0)) := by
  rw [fieldSigma_eq_iid S A, fieldSigma_eq_iid S B]
  have h_le (i : IIDIndex S) :
      MeasurableSpace.comap (fun ω => ω i) inferInstance ≤ MeasurableSpace.pi :=
    measurable_iff_comap_le.mp
      (@measurable_pi_apply (IIDIndex S) (fun _ => ℝ) (fun _ => inferInstance) i)
  have h_indep :
      iIndep (fun i : IIDIndex S => MeasurableSpace.comap (fun ω => ω i) inferInstance)
        (Measure.pi (fun _ => μ0)) := by
    have hpi :
        iIndepFun (fun (i : IIDIndex S) (ω : IIDIndex S → ℝ) => id (ω i))
          (Measure.pi (fun _ => μ0)) :=
      iIndepFun_pi (fun _ => aemeasurable_id)
    exact (iIndepFun_iff_iIndep (fun (_ : IIDIndex S) => inferInstance)
        (fun (i : IIDIndex S) (ω : IIDIndex S → ℝ) => id (ω i))
        (Measure.pi (fun _ => μ0))).mp hpi
  have hST : Disjoint {i : IIDIndex S | i.val ∈ A} {i : IIDIndex S | i.val ∈ B} :=
    disjoint_active_of_disjoint S hD
  exact indep_iSup_of_disjoint h_le h_indep hST

/-! ## The `ExpDecayMixing` instance (M2c iid closure)

Assembly of the pieces into the `ExpDecayMixing` structure with `C_μ = decay_const = 1`,
`c = decay_rate = 1`, and `dBlock = iidDBlock S`. The `le_expDecay` field is the substantive
Künsch 1982 conclusion, proved by cases on disjointness of the active footprints. -/

/-- **The `le_expDecay` bound for the iid instance.** With `C_μ = c = 1` and
`dBlock = iidDBlock S`: if the active footprints `A ∩ S`, `B ∩ S` are disjoint, the independence
bridge gives `α = 0 ≤ 1 · exp(−1 · dBlock)` (the bound is vacuous — `Real.exp_pos` makes the
RHS strictly positive); otherwise the footprints share an active site, `dBlock = 0`, the RHS is
`1`, and `α ≤ 1/4 ≤ 1` by the sharp `alphaMixCoef_le_quarter` bound. -/
theorem iid_le_expDecay (S : Finset Plane) (μ0 : Measure ℝ) [IsProbabilityMeasure μ0]
    (A B : Set Plane) :
    @alphaMixCoef (IIDIndex S → ℝ) MeasurableSpace.pi (Measure.pi (fun _ => μ0))
      (fieldSigma (iidX S) A) (fieldSigma (iidX S) B) ≤
    1 * Real.exp (-(1 : ℝ) * iidDBlock S A B) := by
  by_cases hD : Disjoint (A ∩ S) (B ∩ S)
  · -- disjoint active footprints → α = 0; 0 ≤ 1 · exp(−dBlock) (vacuous, exp > 0)
    have hα :
        @alphaMixCoef (IIDIndex S → ℝ) MeasurableSpace.pi (Measure.pi (fun _ => μ0))
          (fieldSigma (iidX S) A) (fieldSigma (iidX S) B) = 0 :=
      alphaMixCoef_eq_zero_of_indep (indep_fieldSigma_of_disjoint S μ0 A B hD)
    rw [hα, one_mul]
    exact (Real.exp_pos _).le
  · -- shared active site → dBlock = 0, RHS = 1 · exp 0 = 1; α ≤ 1/4 ≤ 1
    have hdB : iidDBlock S A B = 0 := by
      unfold iidDBlock
      split_ifs with h
      · obtain ⟨_, _, hDj⟩ := h
        exact (hD hDj).elim
      · rfl
    have hα :
        @alphaMixCoef (IIDIndex S → ℝ) MeasurableSpace.pi (Measure.pi (fun _ => μ0))
          (fieldSigma (iidX S) A) (fieldSigma (iidX S) B) ≤ 1 / 4 :=
      @alphaMixCoef_le_quarter (IIDIndex S → ℝ) MeasurableSpace.pi (Measure.pi (fun _ => μ0))
        (by infer_instance) (fieldSigma (iidX S) A) (fieldSigma (iidX S) B)
        (fieldSigma_iid_le S B)
    rw [hdB, mul_zero, Real.exp_zero, one_mul]
    linarith [hα]

/-- **The iid `ExpDecayMixing` instance (M2c closure, kernel-provable core).** The product
measure `μ0^{⊗ IIDIndex S}` on a finite active grid `S ⊂ Plane`, with `decay_const = 1`,
`decay_rate = 1`, and `dBlock = iidDBlock S` (infimum inter-site distance across active
footprints), satisfies the Künsch 1982 exponential-decay interface *unconditionally*: disjoint
active footprints have independent site σ-algebras (α = 0), so the bound holds vacuously. This
discharges the iid base case of M2c (obligation #3); the dependent / genuinely-Gibbs case
remains the named Dobrushin-uniqueness residual. -/
noncomputable def expDecayMixingIid (S : Finset Plane) (μ0 : Measure ℝ)
    [IsProbabilityMeasure μ0] :
    ExpDecayMixing (IIDIndex S → ℝ) MeasurableSpace.pi (Measure.pi (fun _ => μ0)) (iidX S)
    where
  decay_const := 1
  decay_rate := 1
  decay_nonneg := zero_le_one
  decay_pos := one_pos
  dBlock := iidDBlock S
  dBlock_nonneg := fun A B => iidDBlock_nonneg S A B
  le_expDecay := fun A B => iid_le_expDecay S μ0 A B

end classicalDecidable

end SteinGate
