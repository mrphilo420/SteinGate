/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7, 2D extension: the transfer-matrix trace identity for a genuine 2D torus

**Goal.** *Extend `LeeYang1DCycle.lean`'s cyclic transfer-matrix trace identity from the 1D ring
to a genuine 2D `(m+1)×(n+1)` periodic-boundary (torus) Ising lattice, reusing the general
`pathSum`/`closedWalkSum_eq_trace` machinery (already stated for an arbitrary finite state space,
not just `Bool`) with the per-column state space `Fin (m+1) → Bool`.*

## What generalizes cleanly, and what does not (checked numerically before writing any Lean)

The **trace identity itself** — `isingPartitionFun` of the 2D torus equals `Tr(T^(n+1))` for a
genuine transfer matrix `T` acting on the `2^(m+1)`-dimensional space of column configurations —
generalizes with no new mathematical content: it is exactly the same "closed walk = trace"
combinatorial fact `LeeYang1DCycle.lean` already proves in full generality (for *any* finite state
space `β`, not just `Bool`), so this file supplies only the bookkeeping to instantiate `β := Fin
(m+1) → Bool` and translate the 2D crossing-sum (`isingCoeff` over both horizontal and vertical
edges) into the wraparound step-product form `sum_wraparound_eq_closedWalkSum` already consumes.
Verified symbolically (Python/sympy) for a `2×3` torus (`m=1,n=2`) before writing any Lean: direct
crossing-sum enumeration over all `2^6` subsets matches `Tr(T^3)` for the `4×4` transfer matrix
exactly.

**The sharp arc-condition threshold does NOT generalize the same way.** `LeeYang1DCycle.lean`'s
`a ≥ 1/√2` threshold came from a clean algebraic trick (Vieta's formulas + the modulus triangle
inequality) that is special to a `2×2` transfer matrix having *exactly two* eigenvalues — the root
condition `Tr(M^N)=0` forces `μ₊^N=−μ₋^N`, hence `|μ₊|=|μ₋|`, with no such forcing available once
there are more than two eigenvalues (a `2^(m+1)`-dimensional transfer matrix for `m ≥ 1`).

**Correction (supersedes an earlier note in this file).** This file previously recorded the
`m = 1` threshold as `a ≈ 0.824`, from a coarse bisection scan over `n ≤ 13`. That value is
superseded: a higher-resolution recomputation gives the asymptotic threshold
`a_c* = 0.8637850566870240299…`, and it is not a free-floating numerical constant: it is the
unique root in `(0,1)` of `x^8 + 2x^7 − 2x^6 + 26x^5 − 48x^4 + 30x^3 − 2x^2 − 2x − 1` at
`x = a^2`. See `LeeYang2DTorusArcCondition.lean` (the `ζ = i` reduction, the real cubic `R_a`,
and `disc R_a = 0`) and paper #18 for the derivation. The finite-`n` thresholds increase
numerically towards this limit (a conjecture, stated as such in paper #18);
`a_c(1) = (√2−1)^{1/4}` agrees with the kernel-proved `torus_2x2_arc_condition`.
**The arc-condition threshold for the general `(m+1)×(n+1)` torus is still open**; this file
closes only the trace identity, and the sibling file closes the `m = 1` reduction.

## What this file proves

1. **`torusT`** — the row-transfer matrix on `Fin (m+1) → Bool` (column configurations),
   combining the *within-column* (vertical, wraparound over `Fin (m+1)`) occupation-and-coupling
   weight with the *between-column* (horizontal) coupling weight.
2. **`torusEdges`** — the 2D torus edge list on `V := Fin (m+1) × Fin (n+1)`, built as horizontal
   edges (wraparound over the second coordinate) concatenated with vertical edges (wraparound over
   the first).
3. **`isingCoeff_succEdges`** — a *reusable* general helper (not specific to 2D): for any finite
   `V` and successor function `succ : V → V`, the crossing-sum over the edge list `{(p, succ p,
   a) : p}` equals `∏ p, if crosses p (succ p) S then a else 1`. Instantiated twice (horizontal,
   vertical) — this is the direct generalization of `LeeYang1DCycle.lean`'s `isingCoeff_cycleEdges`
   from `Fin (n+1)`'s own `+1` to an arbitrary successor map.
4. **`isingPartitionFun_torusEdges_eq_trace`** — the payoff: `isingPartitionFun (torusEdges m n a)
   ζ = Matrix.trace (torusT m ζ a ^ (n+1))`, for every `m, n`.
5. **`torusEdges_weight_eq` / `torusEdges_roots_norm`** — every edge of the torus carries weight
   `a`, and hence for `0 ≤ a ≤ 1` every zero of the torus partition polynomial lies on the unit
   circle. This is the Lee--Yang circle theorem (`LeeYangIsing.isingPolynomial_roots_norm`)
   instantiated at `torusEdges`; it is the input the arc-condition argument needs, and it does not
   follow from the trace identity.

**Reference.** `lean/SteinGate/LeeYang1DCycle.lean` (this project, same session); standard transfer-
matrix theory for the 2D Ising model (any statistical mechanics text, e.g. Baxter, *Exactly Solved
Models in Statistical Mechanics*, Ch. 7) — the *construction* is classical, but its combinatorial
correctness against this project's own crossing-set `isingCoeff` formalism, and the trace identity
itself, are proved here from scratch, not assumed.
-/
import Mathlib
import SteinGate.LeeYang.LeeYang1DCycle

namespace SteinGate

open scoped BigOperators Matrix

/-! ## A reusable crossing-sum-to-successor-product bridge (not 2D-specific) -/

section SuccEdges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`isingCoeff` for a "successor-map" edge list**: for any successor function `succ : V → V`,
the edge list pairing every vertex with its image under `succ` has crossing-sum equal to the
product, over all vertices, of the crossing indicator between a vertex and its successor. This
generalizes `LeeYang1DCycle.lean`'s `isingCoeff_cycleEdges` (there specialized to `succ := (·+1)`
on `Fin (n+1)`) to an arbitrary finite `V` and successor map — the direct reusable content needed
for both the horizontal and vertical edge families of a 2D torus. -/
theorem isingCoeff_succEdges (a : ℝ) (succ : V → V) (S : Finset V) :
    isingCoeff (Finset.univ.toList.map (fun p => (p, succ p, a))) S
      = ∏ p : V, (if crosses p (succ p) S then a else 1) := by
  unfold isingCoeff
  rw [List.map_map]
  rw [show ((fun p : V × V × ℝ => if crosses p.1 p.2.1 S then p.2.2 else (1:ℝ))
        ∘ fun p : V => (p, succ p, a))
      = (fun p : V => if crosses p (succ p) S then a else 1) from rfl]
  exact Finset.prod_map_toList Finset.univ (fun p : V => if crosses p (succ p) S then a else 1)

end SuccEdges

/-! ## The 2D torus edge list and its transfer matrix -/

/-- **The 2D torus edge list**: horizontal edges (wraparound over the second coordinate) followed
by vertical edges (wraparound over the first), on `V := Fin (m+1) × Fin (n+1)`. -/
noncomputable def torusEdges (m n : ℕ) (a : ℝ) :
    List ((Fin (m + 1) × Fin (n + 1)) × (Fin (m + 1) × Fin (n + 1)) × ℝ) :=
  (Finset.univ.toList.map (fun p : Fin (m + 1) × Fin (n + 1) => (p, (p.1, p.2 + 1), a)))
    ++ (Finset.univ.toList.map (fun p : Fin (m + 1) × Fin (n + 1) => (p, (p.1 + 1, p.2), a)))

/-! ## Edge weights and the Lee--Yang circle theorem at the torus -/

/-- Every edge in `torusEdges m n a` has weight `a`. -/
lemma torusEdges_weight_eq (m n : ℕ) (a : ℝ) (p : ((Fin (m+1) × Fin (n+1)) ×
    (Fin (m+1) × Fin (n+1)) × ℝ)) (hp : p ∈ torusEdges m n a) : p.2.2 = a := by
  unfold torusEdges at hp
  rcases List.mem_append.mp hp with (hp' | hp')
  · rcases List.mem_map.mp hp' with ⟨_, _, rfl⟩; rfl
  · rcases List.mem_map.mp hp' with ⟨_, _, rfl⟩; rfl

/-- **Lee--Yang circle theorem at the torus.** For `0 ≤ a ≤ 1` every zero of the partition
polynomial of the `(m+1)×(n+1)` torus lies on the unit circle. This is
`LeeYangIsing.isingPolynomial_roots_norm` (the Asano-contraction circle theorem for a
ferromagnetic edge list of weight at most one) instantiated at `torusEdges`; it is the first of
the two classical inputs that the arc-condition argument consumes. -/
theorem torusEdges_roots_norm (m n : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {ζ : ℂ}
    (hζ : ζ ∈ (isingPolynomial (torusEdges m n a)).roots) : ‖ζ‖ = 1 := by
  have hL : ∀ p ∈ torusEdges m n a, |p.2.2| ≤ 1 := by
    intro p hp
    rw [torusEdges_weight_eq m n a p hp, abs_of_nonneg ha0]
    exact ha1
  exact isingPolynomial_roots_norm (torusEdges m n a) hL hζ

/-- **The row transfer matrix**: acts on column configurations `Fin (m+1) → Bool`, combining the
within-column (vertical, wraparound) occupation-and-coupling weight with the between-column
(horizontal) coupling weight. -/
noncomputable def torusT (m : ℕ) (ζ : ℂ) (a : ℝ) :
    Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ :=
  fun b c => (∏ i : Fin (m + 1), (if b i then ζ else 1) * (if b i = b (i + 1) then (1:ℂ) else a))
    * ∏ i : Fin (m + 1), (if b i = c i then (1:ℂ) else a)

section TorusBridge

variable (m n : ℕ) (a : ℝ) (ζ : ℂ)

/-- **`isingCoeff` splits across the concatenated horizontal/vertical edge lists.** -/
theorem isingCoeff_torusEdges_eq (S : Finset (Fin (m + 1) × Fin (n + 1))) :
    isingCoeff (torusEdges m n a) S
      = (∏ p : Fin (m + 1) × Fin (n + 1), (if crosses p (p.1, p.2 + 1) S then a else 1))
        * ∏ p : Fin (m + 1) × Fin (n + 1), (if crosses p (p.1 + 1, p.2) S then a else 1) := by
  unfold isingCoeff torusEdges
  rw [List.map_append, List.prod_append]
  congr 1
  · exact isingCoeff_succEdges a (fun p => (p.1, p.2 + 1)) S
  · exact isingCoeff_succEdges a (fun p => (p.1 + 1, p.2)) S

/-- **The column-currying equivalence**: a `2`-dimensional occupation indicator on `Fin (m+1) ×
Fin (n+1)` corresponds to a `Fin (n+1)`-indexed sequence of columns, each a `Fin (m+1) → Bool`
configuration. -/
noncomputable def torusCurryEquiv :
    (Fin (m + 1) × Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Fin (m + 1) → Bool) :=
  (Equiv.arrowCongr (Equiv.prodComm (Fin (m + 1)) (Fin (n + 1))) (Equiv.refl Bool)).trans
    (Equiv.curry (Fin (n + 1)) (Fin (m + 1)) Bool)

@[simp] theorem torusCurryEquiv_apply (f : Fin (m + 1) × Fin (n + 1) → Bool)
    (j : Fin (n + 1)) (i : Fin (m + 1)) : torusCurryEquiv m n f j i = f (i, j) := rfl

/-- **The full reindexing**: `Finset (Fin (m+1) × Fin (n+1))` (occupation sets) corresponds to
`Fin (n+1) → (Fin (m+1) → Bool)` (column sequences), via `finsetBoolEquiv` then
`torusCurryEquiv`. -/
noncomputable def torusIndexEquiv :
    Finset (Fin (m + 1) × Fin (n + 1)) ≃ (Fin (n + 1) → Fin (m + 1) → Bool) :=
  (finsetBoolEquiv (Fin (m + 1) × Fin (n + 1))).trans (torusCurryEquiv m n)

theorem torusIndexEquiv_apply_mem_iff (S : Finset (Fin (m + 1) × Fin (n + 1)))
    (j : Fin (n + 1)) (i : Fin (m + 1)) :
    torusIndexEquiv m n S j i = true ↔ (i, j) ∈ S := by
  unfold torusIndexEquiv
  simp

/-- **Crossing translates to Boolean disagreement** under `torusIndexEquiv`. -/
theorem crosses_iff_ne (S : Finset (Fin (m + 1) × Fin (n + 1)))
    (j j' : Fin (n + 1)) (i i' : Fin (m + 1)) :
    crosses (i, j) (i', j') S ↔ torusIndexEquiv m n S j i ≠ torusIndexEquiv m n S j' i' := by
  unfold crosses
  rw [← torusIndexEquiv_apply_mem_iff m n S j i, ← torusIndexEquiv_apply_mem_iff m n S j' i']
  cases torusIndexEquiv m n S j i <;> cases torusIndexEquiv m n S j' i' <;> simp

/-- **The horizontal crossing product, in column-sequence form** (real-valued, matching
`isingCoeff`'s own type). -/
theorem horiz_prod_eq (S : Finset (Fin (m + 1) × Fin (n + 1))) :
    (∏ p : Fin (m + 1) × Fin (n + 1), (if crosses p (p.1, p.2 + 1) S then a else 1))
      = ∏ j : Fin (n + 1), ∏ i : Fin (m + 1),
          (if torusIndexEquiv m n S j i = torusIndexEquiv m n S (j + 1) i then (1:ℝ) else a) := by
  rw [Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hc : crosses (i, j) (i, j + 1) S
  · rw [ite_eq_left hc, ite_eq_right]
    rw [crosses_iff_ne] at hc
    exact hc
  · rw [ite_eq_right hc, ite_eq_left]
    rw [crosses_iff_ne] at hc
    simpa using hc

/-- **The vertical crossing product, in column-sequence form.** -/
theorem vert_prod_eq (S : Finset (Fin (m + 1) × Fin (n + 1))) :
    (∏ p : Fin (m + 1) × Fin (n + 1), (if crosses p (p.1 + 1, p.2) S then a else 1))
      = ∏ j : Fin (n + 1), ∏ i : Fin (m + 1),
          (if torusIndexEquiv m n S j i = torusIndexEquiv m n S j (i + 1) then (1:ℝ) else a) := by
  rw [Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hc : crosses (i, j) (i + 1, j) S
  · rw [ite_eq_left hc, ite_eq_right]
    rw [crosses_iff_ne] at hc
    exact hc
  · rw [ite_eq_right hc, ite_eq_left]
    rw [crosses_iff_ne] at hc
    simpa using hc

/-- **The occupation weight, in column-sequence form.** -/
theorem occup_prod_eq (S : Finset (Fin (m + 1) × Fin (n + 1))) :
    (ζ : ℂ) ^ S.card = ∏ j : Fin (n + 1), ∏ i : Fin (m + 1),
      (if torusIndexEquiv m n S j i then ζ else (1:ℂ)) := by
  rw [← Fintype.prod_prod_type_right (f := fun p : Fin (m + 1) × Fin (n + 1) =>
    if torusIndexEquiv m n S p.2 p.1 then ζ else (1:ℂ))]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun p : Fin (m + 1) × Fin (n + 1) => torusIndexEquiv m n S p.2 p.1 = true)]
  have h1 : ∏ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) =>
      torusIndexEquiv m n S p.2 p.1 = true), (if torusIndexEquiv m n S p.2 p.1 then ζ else (1:ℂ))
      = ∏ _p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) =>
      torusIndexEquiv m n S p.2 p.1 = true), ζ :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]; simp
  have h2 : ∏ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) =>
      ¬ torusIndexEquiv m n S p.2 p.1 = true), (if torusIndexEquiv m n S p.2 p.1 then ζ else (1:ℂ))
      = ∏ _p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) =>
      ¬ torusIndexEquiv m n S p.2 p.1 = true), (1:ℂ) :=
    Finset.prod_congr rfl fun p hp => by
      have := (Finset.mem_filter.mp hp).2
      simp only [Bool.not_eq_true] at this
      rw [this]; simp
  rw [h1, h2, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
  have hSeq : Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) =>
      torusIndexEquiv m n S p.2 p.1 = true) = S := by
    ext p
    rw [Finset.mem_filter]
    have := torusIndexEquiv_apply_mem_iff m n S p.2 p.1
    constructor
    · rintro ⟨-, h⟩; exact (Prod.mk.eta (p := p)) ▸ this.mp h
    · intro hp; exact ⟨Finset.mem_univ p, this.mpr ((Prod.mk.eta (p := p)) ▸ hp)⟩
  rw [hSeq]

/-- **The indicator-function reindexing for the 2D torus**: `isingPartitionFun` equals the sum,
over column sequences `σ : Fin (n+1) → (Fin (m+1) → Bool)`, of the wraparound step-product built
from `torusT`. -/
theorem isingPartitionFun_torusEdges_eq_sum_indicator :
    isingPartitionFun (torusEdges m n a) ζ
      = ∑ σ : Fin (n + 1) → Fin (m + 1) → Bool,
          ∏ j : Fin (n + 1), torusT m ζ a (σ j) (σ (j + 1)) := by
  unfold isingPartitionFun
  rw [← Equiv.sum_comp (torusIndexEquiv m n)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [isingCoeff_torusEdges_eq, horiz_prod_eq, vert_prod_eq]
  push_cast
  rw [occup_prod_eq]
  simp only [apply_ite (Complex.ofReal), Complex.ofReal_one]
  set σ := torusIndexEquiv m n S with hσ
  set H : Fin (n + 1) → Fin (m + 1) → ℂ :=
    fun j i => if σ j i = σ (j + 1) i then (1:ℂ) else a with hH
  set V : Fin (n + 1) → Fin (m + 1) → ℂ :=
    fun j i => if σ j i = σ j (i + 1) then (1:ℂ) else a with hV
  set Occ : Fin (n + 1) → Fin (m + 1) → ℂ :=
    fun j i => if σ j i then ζ else 1 with hOcc
  change (∏ j, ∏ i, H j i) * (∏ j, ∏ i, V j i) * ∏ j, ∏ i, Occ j i
      = ∏ j, torusT m ζ a (σ j) (σ (j + 1))
  have step1 : (∏ j, ∏ i, Occ j i) * (∏ j, ∏ i, V j i)
      = ∏ j, (∏ i, Occ j i) * (∏ i, V j i) := (Finset.prod_mul_distrib).symm
  have step2 : ∀ j, (∏ i, Occ j i) * (∏ i, V j i) = ∏ i, Occ j i * V j i := fun j =>
    (Finset.prod_mul_distrib).symm
  calc (∏ j, ∏ i, H j i) * (∏ j, ∏ i, V j i) * ∏ j, ∏ i, Occ j i
      = (∏ j, ∏ i, Occ j i) * (∏ j, ∏ i, V j i) * ∏ j, ∏ i, H j i := by ring
    _ = (∏ j, (∏ i, Occ j i) * (∏ i, V j i)) * ∏ j, ∏ i, H j i := by rw [step1]
    _ = (∏ j, ∏ i, Occ j i * V j i) * ∏ j, ∏ i, H j i :=
        by rw [Finset.prod_congr rfl (fun j _ => step2 j)]
    _ = ∏ j, (∏ i, Occ j i * V j i) * (∏ i, H j i) := (Finset.prod_mul_distrib).symm
    _ = ∏ j, torusT m ζ a (σ j) (σ (j + 1)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        unfold torusT
        congr 1

/-- **The payoff**: the 2D torus Ising partition function equals the trace of the row transfer
matrix's `(n+1)`-th power — the genuine generalization of `LeeYang1DCycle.lean`'s cyclic identity
to a bona fide 2D lattice, for every `m, n`. -/
theorem isingPartitionFun_torusEdges_eq_trace :
    isingPartitionFun (torusEdges m n a) ζ = Matrix.trace (torusT m ζ a ^ (n + 1)) := by
  rw [isingPartitionFun_torusEdges_eq_sum_indicator, sum_wraparound_eq_closedWalkSum,
    closedWalkSum_eq_trace]

end TorusBridge

end SteinGate
