/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl nested bracket partitions: the counting bound

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `GineNicklNestedPartition.lean`, `BRACKET_RESIDUAL_ANDERSON.md`).
`GineNicklNestedPartition.lean` formalized the *nestedness* and *cell-inheritance* structural
facts of the intersection construction `A_{k,s} := ⋂_{l=j}^{k} T_{l,s_l}` Giné–Nickl's proof uses
to manufacture genuinely nested per-level bracket partitions. The remaining structural fact their
proof text asserts about this construction is the **counting bound**:
```
Ñ_k ≤ N_j · N_{j+1} ⋯ N_k
```
(the number of *distinct, nonempty* level-`k` nested cells is at most the product of the per-level
bracket counts) — needed to control the entropy-sum estimates `(a)` the source derives from it
(`Σ 2^{-k} log Ñ_k ≤ 4 ∫ log N_[](...) dτ`).

This file formalizes the underlying *combinatorial* fact the counting bound reduces to: since a
level-`k` nested cell `A_{k,t}` is determined entirely by the finite index tuple
`t = (t_j, ..., t_k)` (one index per level from `j` to `k`), the map `t ↦ A_{k,t}` factors through
a finite domain of size `N_j ⋯ N_k` — so its range (the set of *distinct* nested cells, `Ñ_k`
counting only the nonempty/distinct ones) has cardinality at most that product, by the elementary
fact that the image of a finite set has cardinality no greater than the set itself
(`Nat.card_image_le`). No probability/measure content is needed for this — exactly the
decompose-verify pattern of the sibling files in this thread. -/
import Mathlib

namespace SteinGate

open Set

/-- **The Giné–Nickl nested-cell construction, indexed by a finite tuple.** Given, for each level
`l`, a per-level index type `ι l` (`ι l` has cardinality `N l`, the level-`l` bracket count) and a
cover `T l : ι l → Set α`, and a finite tuple `t` assigning one index per level from `j` to `k`
(via `Fin (k + 1 - j)`, reindexed by `j + l`), the nested cell at level `k` is the intersection of
the chosen cells across all levels `j, ..., k`. This is the tuple-indexed counterpart of
`nestedCell` (`GineNicklNestedPartition.lean`), which indexes by an unrestricted `s : ℕ → ι`
instead — the two agree wherever both are defined, but this finite-tuple form is what makes the
counting bound below immediate. -/
def nestedCellFin {α : Type*} {ι : ℕ → Type*} (T : (l : ℕ) → ι l → Set α) (j k : ℕ)
    (t : (l : Fin (k + 1 - j)) → ι (j + l)) : Set α :=
  ⋂ l : Fin (k + 1 - j), T (j + l) (t l)

/-- **The counting bound** `Ñ_k ≤ N_j ⋯ N_k`: the set of distinct nested cells obtained by
varying the index tuple `t` has cardinality at most the product of the per-level bracket counts
`Fintype.card (ι (j + l))` over `l : Fin (k + 1 - j)` (i.e. over the levels `j, ..., k`). Proved by
factoring `t ↦ nestedCellFin T j k t` as the image of the full (finite) tuple domain, and bounding
the cardinality of an image by the cardinality of the domain (`Nat.card_image_le`), then computing
the domain's cardinality via `Nat.card_pi`. -/
theorem nestedCellFin_range_card_le {α : Type*} {ι : ℕ → Type*} [∀ l, Fintype (ι l)]
    (T : (l : ℕ) → ι l → Set α) (j k : ℕ) :
    Nat.card (Set.range (nestedCellFin T j k))
      ≤ ∏ l : Fin (k + 1 - j), Fintype.card (ι (j + l)) := by
  have himg : Set.range (nestedCellFin T j k) = (nestedCellFin T j k) '' Set.univ := by
    rw [Set.image_univ]
  rw [himg]
  calc Nat.card ((nestedCellFin T j k) '' (Set.univ : Set ((l : Fin (k + 1 - j)) → ι (j + l))))
      ≤ Nat.card (Set.univ : Set ((l : Fin (k + 1 - j)) → ι (j + l))) :=
        Nat.card_image_le Set.finite_univ
    _ = Nat.card ((l : Fin (k + 1 - j)) → ι (j + l)) := Set.ncard_univ _
    _ = ∏ l : Fin (k + 1 - j), Nat.card (ι (j + l)) := Nat.card_pi
    _ = ∏ l : Fin (k + 1 - j), Fintype.card (ι (j + l)) := by
        simp only [Nat.card_eq_fintype_card]

end SteinGate
