/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl nested bracket partitions: the intersection construction

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). Theorem 3.5.13's proof needs a
sequence of partitions `{T_{k,i}}` — one per dyadic level `k` — that are genuinely *nested*
(each level-`k` cell determines the level-`l` cell containing it, for every `l ≤ k`), so that the
level-`k` projection `π_k f`/oscillation `ℓ_k f` machinery composes coherently across levels. A
bracketing-entropy cover only ever supplies *one* partition per level with no nestedness relation
between levels; Giné–Nickl's own construction (the source text, immediately following the
statement of Theorem 3.5.13) manufactures nestedness for free by *intersecting* the covers across
all levels up to `k`:
```
A_{k,s} := ⋂_{l=j}^{k} T_{l, s_l},   s = (s_j, ..., s_k)
```
This file isolates and kernel-proves the two structural facts this intersection construction
needs, generically (no bracketing/probability content, matching how `GineNicklStoppingTime.lean`
isolated the pure-algebra skeleton of eq. 3.206 before any measure theory entered): nestedness
itself (a level-`k` cell is a subset of the corresponding level-`l` cell for `l ≤ k`), and cell
inheritance (a level-`k` intersection cell is a subset of its own defining `T k s_k`, so any
subset-monotone property of `T k s_k` — e.g. an oscillation/diameter bound — transfers to the
intersection cell automatically, without re-deriving it).

**Investigation note (2026-07-15).** Before drafting this, considered porting the tile/tree
mass-energy greedy selection algorithm of Pramanik–Terwilleger's "A weak L² estimate for a
maximal dyadic sum operator on Rⁿ" (structurally the closest external analogue found via a
corpus check) as the scaffold for this construction. On inspection it solves a different problem
— extracting a sparse dominant sub-collection of trees from an *arbitrary* finite tile set to
control a maximal-function sum — not building nested partitions from a *given* sequence of
per-level covers. The construction actually needed is the direct intersection one Giné–Nickl's
own proof text already specifies; that is what this file formalizes instead. -/
import Mathlib

namespace SteinGate

open Set

/-- **The Giné–Nickl nested-cell construction**: given a sequence of per-level covers
`T : ℕ → ι → Set α` (`T l i` is the `i`-th cell of the level-`l` partition) and an index
assignment `s : ℕ → ι` (picking one cell per level), the level-`k` nested cell is the
intersection of the chosen cells over every level from `j` to `k`. -/
def nestedCell {α ι : Type*} (T : ℕ → ι → Set α) (j : ℕ) (s : ℕ → ι) (k : ℕ) : Set α :=
  ⋂ l ∈ Finset.Icc j k, T l (s l)

/-- **Nestedness**: for `j ≤ k' ≤ k`, the level-`k` nested cell is a subset of the level-`k'`
nested cell — intersecting over more levels (`Icc j k ⊇ Icc j k'`) can only shrink the set. This
is exactly the "nestedness" property Giné–Nickl's own construction asserts (their eq. between
(3.204) and the partition property (c)): the sequence `{nestedCell T j s k}_{k≥j}` is a
`⊆`-antitone chain, so a point tracks a unique decreasing chain of cells as `k` increases. -/
theorem nestedCell_subset_of_le {α ι : Type*} (T : ℕ → ι → Set α) (j : ℕ) (s : ℕ → ι)
    {k k' : ℕ} (_hjk' : j ≤ k') (hk'k : k' ≤ k) :
    nestedCell T j s k ⊆ nestedCell T j s k' := by
  apply Set.biInter_subset_biInter_left
  exact fun l hl =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, (Finset.mem_Icc.mp hl).2.trans hk'k⟩

/-- **Cell inheritance**: the level-`k` nested cell is a subset of its own defining cover cell
`T k (s k)`. Consequently, any `⊆`-monotone property of `T k (s k)` — most importantly, an
oscillation/diameter bound of the shape Giné–Nickl's condition (b)
(`E*[sup_{f,g ∈ A_{k,i}} |f-g|²] ≤ 2^{-2k}`) — transfers to `nestedCell T j s k` automatically,
without needing to re-derive it for the (generally much smaller) intersection cell. -/
theorem nestedCell_subset_cell {α ι : Type*} (T : ℕ → ι → Set α) (j : ℕ) (s : ℕ → ι)
    {k : ℕ} (hjk : j ≤ k) :
    nestedCell T j s k ⊆ T k (s k) := by
  exact Set.biInter_subset_of_mem (Finset.mem_Icc.mpr ⟨hjk, le_refl k⟩)

end SteinGate
