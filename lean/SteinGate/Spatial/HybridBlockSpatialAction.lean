/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The hybrid block-spatial wreath-product group and its action on block fields

Plan-id: SB-SAC-HYBRID-2 (hybrid block-spatial randomization plan, Phase II)

**Purpose.** Define the finite wreath-product group `H = G_M^q ⋊ S_q`
(spatial toroidal shifts on each day-block, composed with day-block
permutations) as a project-local structure `HybridElt M q`, with an explicit
`Group` instance built from named multiplication/inverse lemmas (not a pinned
mathlib semidirect-product API — the explicit structure keeps every
orientation choice visible and matches the existing `blockAction_comp` proof
style in `BlockPermutationInvariance.lean`). Then define the action
`hybridAction` on block fields
`BlockField M q ell γ := Fin q → Fin ell → SpatialShift M → γ` and prove the
three foundational lemmas `hybridAction_one`, `hybridAction_comp`,
`hybridAction_measurable`.

**Phase 0.5 math re-derivation (wreath-product group law).** With
`a(π, w)_j := w_{π⁻¹(j)}` the natural left action of `S_q` on `G_M^q` by
coordinate permutation, one checks `a(πτ, w) = a(π, a(τ, w))` (a genuine left
action), so the semidirect product formula
`(v,π)(w,τ) = (v + a(π,w), πτ)` is associative. The multiplication
`(h*k).shift j = h.shift j + k.shift (h.perm.symm j)` is exactly
`v_j + a(π,w)_j` since `a(π,w)_j = w_{π⁻¹(j)} = w (π.symm j)`. The inverse
`(v,π)⁻¹ = (-a(π⁻¹,v), π⁻¹)` unwinds (since `a(π⁻¹,v)_j = v_{πj}`) to
`h⁻¹.shift j = -h.shift (h.perm j)`, `h⁻¹.perm = h.perm⁻¹` — matching the
plan's structure. All four group axioms (`mul_assoc`, `one_mul`, `mul_one`,
`inv_mul_cancel`) were hand-verified before writing any tactic; the only
nontrivial rewrite is the permutation identity
`(a*b).symm j = b.symm (a.symm j)` (i.e. `(a*b)⁻¹ = b⁻¹ * a⁻¹` applied
pointwise), obtained the same way `blockAction_comp` does it:
`Equiv.Perm.mul_def` + `Equiv.symm_trans_apply`.

**Action composition order.** `hybridAction_comp` states
`hybridAction (hybridAction Y h) k = hybridAction Y (k * h)` — the same
right-action orientation as `blockAction (blockAction Y π) τ = blockAction Y (τ * π)`.
This was verified against `blockAction_comp`'s actual proof before writing
this file's version, per the plan's own warning that the order is
load-bearing for every downstream recentering identity.

## Roadmap
* `SpatialShift`, `DayBlock`, `BlockField` — index and data types (`ZMod M`, not `Fin M`)
* `HybridElt M q` — the wreath-product element structure, `ext` lemma
* `HybridElt.mul`, `.one`, `.inv` + named lemmas `hybridElt_mul_assoc`, `hybridElt_one_mul`, `hybridElt_mul_one`, `hybridElt_inv_mul_cancel`
* `instGroupHybridElt` — the `Group (HybridElt M q)` instance
* `hybridAction` — the action on block fields
* `hybridAction_one`, `hybridAction_comp`, `hybridAction_measurable`
* `clockSlice`, `clockSlice_hybridAction` — Phase VII diurnal-preservation lemma (co-located here per the plan's own suggestion)
-/
import Mathlib

open MeasureTheory

namespace SteinGate

/-! ### Index and data types -/

/-- A single spatial location on the `M × M` discrete torus. -/
abbrev SpatialShift (M : ℕ) := ZMod M × ZMod M

/-- One day-block: `ell` clock slots, each a spatial field. -/
abbrev DayBlock (M ell : ℕ) (γ : Type*) := Fin ell → SpatialShift M → γ

/-- The full block field: `q` day-blocks. -/
abbrev BlockField (M q ell : ℕ) (γ : Type*) := Fin q → DayBlock M ell γ

variable {M q ell : ℕ} {γ : Type*}

/-! ### The hybrid wreath-product group element -/

/-- An element of the hybrid group `H = G_M^q ⋊ S_q`: a spatial shift for each
day-block, together with a permutation of the day-blocks. -/
structure HybridElt (M q : ℕ) where
  /-- The per-block spatial shift vector `v`. -/
  shift : Fin q → SpatialShift M
  /-- The day-block permutation `π`. -/
  perm : Equiv.Perm (Fin q)
  deriving DecidableEq

instance instNeZeroSpatialM [Fact (0 < M)] : NeZero M := NeZero.of_pos (Fact.out (p := 0 < M))

instance instFintypeHybridElt [Fact (0 < M)] : Fintype (HybridElt M q) :=
  Fintype.ofEquiv ((Fin q → SpatialShift M) × Equiv.Perm (Fin q))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun h => (h.shift, h.perm)
      left_inv := fun _ => rfl
      right_inv := fun h => by cases h; rfl }

@[ext] theorem HybridElt.ext {h k : HybridElt M q}
    (hs : h.shift = k.shift) (hp : h.perm = k.perm) : h = k := by
  cases h; cases k; simp_all

/-- Wreath-product multiplication: `(v,π)(w,τ) = (v + π·w, πτ)`, where
`(π·w)_j = w_{π⁻¹(j)}`. -/
def HybridElt.mul (h k : HybridElt M q) : HybridElt M q where
  shift := fun j => h.shift j + k.shift (h.perm.symm j)
  perm := h.perm * k.perm

/-- The identity element `(0, 1)`. -/
def HybridElt.one : HybridElt M q where
  shift := 0
  perm := 1

/-- The inverse `(v,π)⁻¹ = (-π⁻¹·v, π⁻¹)`. -/
def HybridElt.inv (h : HybridElt M q) : HybridElt M q where
  shift := fun j => - h.shift (h.perm j)
  perm := h.perm⁻¹

instance : Mul (HybridElt M q) := ⟨HybridElt.mul⟩
instance : One (HybridElt M q) := ⟨HybridElt.one⟩
instance : Inv (HybridElt M q) := ⟨HybridElt.inv⟩

@[simp] lemma HybridElt.mul_shift (h k : HybridElt M q) (j : Fin q) :
    (h * k).shift j = h.shift j + k.shift (h.perm.symm j) := rfl

@[simp] lemma HybridElt.mul_perm (h k : HybridElt M q) :
    (h * k).perm = h.perm * k.perm := rfl

@[simp] lemma HybridElt.one_shift (j : Fin q) : (1 : HybridElt M q).shift j = 0 := rfl

@[simp] lemma HybridElt.one_perm : (1 : HybridElt M q).perm = 1 := rfl

@[simp] lemma HybridElt.inv_shift (h : HybridElt M q) (j : Fin q) :
    h⁻¹.shift j = - h.shift (h.perm j) := rfl

@[simp] lemma HybridElt.inv_perm (h : HybridElt M q) : h⁻¹.perm = h.perm⁻¹ := rfl

/-- Permutation-symbol identity underlying every group-law computation:
`(a*b).symm j = b.symm (a.symm j)`, i.e. `(a*b)⁻¹ = b⁻¹ * a⁻¹` applied
pointwise. Same pattern as `blockAction_comp`. -/
private lemma perm_mul_symm_apply (a b : Equiv.Perm (Fin q)) (j : Fin q) :
    (a * b).symm j = b.symm (a.symm j) := by
  rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]

theorem hybridElt_mul_assoc (h k l : HybridElt M q) : h * k * l = h * (k * l) := by
  refine HybridElt.ext ?_ ?_
  · funext j
    show h.shift j + k.shift (h.perm.symm j) + l.shift ((h.perm * k.perm).symm j) =
      h.shift j + (k.shift (h.perm.symm j) + l.shift (k.perm.symm (h.perm.symm j)))
    rw [perm_mul_symm_apply h.perm k.perm j, add_assoc]
  · show h.perm * k.perm * l.perm = h.perm * (k.perm * l.perm)
    rw [mul_assoc]

theorem hybridElt_one_mul (h : HybridElt M q) : (1 : HybridElt M q) * h = h := by
  refine HybridElt.ext ?_ ?_
  · funext j
    show (0 : SpatialShift M) + h.shift ((1 : Equiv.Perm (Fin q)).symm j) = h.shift j
    rw [show (1 : Equiv.Perm (Fin q)).symm = 1 from rfl]
    show (0 : SpatialShift M) + h.shift j = h.shift j
    rw [zero_add]
  · show (1 : Equiv.Perm (Fin q)) * h.perm = h.perm
    rw [one_mul]

theorem hybridElt_mul_one (h : HybridElt M q) : h * (1 : HybridElt M q) = h := by
  refine HybridElt.ext ?_ ?_
  · funext j
    show h.shift j + (0 : SpatialShift M) = h.shift j
    rw [add_zero]
  · show h.perm * (1 : Equiv.Perm (Fin q)) = h.perm
    rw [mul_one]

theorem hybridElt_inv_mul_cancel (h : HybridElt M q) : h⁻¹ * h = 1 := by
  refine HybridElt.ext ?_ ?_
  · funext j
    show h⁻¹.shift j + h.shift (h⁻¹.perm.symm j) = (0 : SpatialShift M)
    rw [HybridElt.inv_shift]
    have hperm_symm : h⁻¹.perm.symm = h.perm := rfl
    rw [hperm_symm]
    abel
  · show h⁻¹.perm * h.perm = 1
    rw [HybridElt.inv_perm]
    exact inv_mul_cancel h.perm

instance instGroupHybridElt : Group (HybridElt M q) where
  mul := HybridElt.mul
  one := HybridElt.one
  inv := HybridElt.inv
  mul_assoc := hybridElt_mul_assoc
  one_mul := hybridElt_one_mul
  mul_one := hybridElt_mul_one
  inv_mul_cancel := hybridElt_inv_mul_cancel

/-! ### The hybrid action on block fields -/

/-- The hybrid block-spatial action: `(hY)^{(j)}_r(x) = Y^{(π⁻¹j)}_r(x - v_j)`. -/
noncomputable def hybridAction (Y : BlockField M q ell γ) (h : HybridElt M q) :
    BlockField M q ell γ :=
  fun j r x => Y (h.perm.symm j) r (x - h.shift j)

theorem hybridAction_one (Y : BlockField M q ell γ) : hybridAction Y (1 : HybridElt M q) = Y := by
  funext j r x
  show Y ((1 : HybridElt M q).perm.symm j) r (x - (1 : HybridElt M q).shift j) = Y j r x
  rw [HybridElt.one_perm, HybridElt.one_shift]
  show Y ((1 : Equiv.Perm (Fin q)).symm j) r (x - 0) = Y j r x
  rw [show (1 : Equiv.Perm (Fin q)).symm = 1 from rfl, sub_zero]
  rfl

/-- The load-bearing composition identity: `hybridAction (hybridAction Y h) k =
hybridAction Y (k * h)`, the same right-action orientation as
`blockAction (blockAction Y π) τ = blockAction Y (τ * π)`. -/
theorem hybridAction_comp (Y : BlockField M q ell γ) (h k : HybridElt M q) :
    hybridAction (hybridAction Y h) k = hybridAction Y (k * h) := by
  funext j r x
  show Y (h.perm.symm (k.perm.symm j)) r ((x - k.shift j) - h.shift (k.perm.symm j)) =
    Y ((k * h).perm.symm j) r (x - (k * h).shift j)
  have hperm : (k * h).perm.symm j = h.perm.symm (k.perm.symm j) := by
    rw [HybridElt.mul_perm]
    exact perm_mul_symm_apply k.perm h.perm j
  have hshift : (k * h).shift j = k.shift j + h.shift (k.perm.symm j) :=
    HybridElt.mul_shift k h j
  rw [hperm, hshift, sub_sub]

theorem hybridAction_measurable [MeasurableSpace γ] (h : HybridElt M q) :
    Measurable (fun Y : BlockField M q ell γ => hybridAction Y h) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro x
  show Measurable (fun Y : BlockField M q ell γ => Y (h.perm.symm j) r (x - h.shift j))
  exact (measurable_pi_apply (x - h.shift j)).comp
    ((measurable_pi_apply r).comp (measurable_pi_apply (h.perm.symm j)))

/-! ### Phase VII: diurnal (clock-slot) preservation -/

/-- Restrict a block field to a fixed clock slot `r`, viewed as a function of
`(day-block, spatial location)`. -/
def clockSlice (r : Fin ell) (Y : BlockField M q ell γ) : Fin q → SpatialShift M → γ :=
  fun j x => Y j r x

/-- **Diurnal preservation.** The hybrid action never changes the clock slot
`r`: it only permutes day-blocks and spatially shifts within a slot. -/
theorem clockSlice_hybridAction (r : Fin ell) (Y : BlockField M q ell γ) (h : HybridElt M q) :
    clockSlice r (hybridAction Y h) = fun j x => clockSlice r Y (h.perm.symm j) (x - h.shift j) := by
  funext j x
  rfl

end SteinGate
