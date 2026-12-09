/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Rouché-free quantitative arc condition on the 2D torus

This file instantiates the kernel-proved Rouché-free arc condition
`SteinGate.arc_condition_of_partition_sum_bound` at the edge list of the
`(m+1) × (n+1)` ferromagnetic torus (`SteinGate.torusEdges`).

The general theorem says: if the partition function at unit fugacity satisfies
`2^|V| - Q(1) < (√2)^|V|`, then every zero of the partition polynomial has
non-positive real part. The only torus-specific inputs are that every edge has
weight `a` (`torusEdges_weight_eq`) and that the vertex count is
`(m+1)(n+1)`. No Rouché theorem, no argument principle, and no continuity of
zeros are used.

## Main result

* `torus_arc_condition_of_partition_sum_bound` — the Rouché-free torus arc
  condition for `0 ≤ a ≤ 1`.

## Positioning

This is the torus counterpart of the general Rouché-free theorem in
`LeeYangArcCondition.lean`. It is a **sufficient high-temperature condition**:
for `a` close enough to `1` the bound holds and the arc condition follows
elementarily. The paper's sharp threshold `a_c*` is not reached by this route;
the theorem is the Rouché-free complement to the counting argument, not a
replacement for it.
-/
import Mathlib
import SteinGate.LeeYang.LeeYangArcCondition
import SteinGate.LeeYang.LeeYangArcConditionGeneralized
import SteinGate.LeeYang.LeeYang2DTorus

namespace SteinGate

open scoped BigOperators

/-- **Rouché-free quantitative arc condition on the 2D torus.** *For
`0 ≤ a ≤ 1`, if the torus partition function at unit fugacity satisfies*
`Q(1) > 2^((m+1)(n+1)) - (√2)^((m+1)(n+1))`,
*then every zero of the torus partition polynomial has `Re ζ ≤ 0`.*

This is `arc_condition_of_partition_sum_bound` instantiated at `torusEdges`.
The proof uses only the general theorem, `torusEdges_weight_eq`, and the
cardinality of `Fin (m+1) × Fin (n+1)`. -/
theorem torus_arc_condition_of_partition_sum_bound
    (m n : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hbound : (2 : ℝ) ^ ((m + 1) * (n + 1)) - isingZ (torusEdges m n a)
      < (Real.sqrt 2) ^ ((m + 1) * (n + 1))) :
    ∀ ζ ∈ (isingPolynomial (torusEdges m n a)).roots, ζ.re ≤ 0 := by
  haveI : Nonempty (Fin (m + 1) × Fin (n + 1)) :=
    ⟨(⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos n⟩)⟩
  have hL0 : ∀ p ∈ torusEdges m n a, 0 ≤ p.2.2 := by
    intro p hp
    rw [torusEdges_weight_eq m n a p hp]
    exact ha0
  have hL1 : ∀ p ∈ torusEdges m n a, p.2.2 ≤ 1 := by
    intro p hp
    rw [torusEdges_weight_eq m n a p hp]
    exact ha1
  have hcard : Fintype.card (Fin (m + 1) × Fin (n + 1)) = (m + 1) * (n + 1) := by
    simp [Fintype.card_prod]
  exact arc_condition_of_partition_sum_bound (torusEdges m n a) hL0 hL1
    (by simpa [hcard] using hbound)


/-- **Parametrized Rouché-free arc condition on the 2D torus.** *For
`0 ≤ a ≤ 1` and any threshold `t ≥ -1`, if the torus partition function at
unit fugacity satisfies*
`Q(1) > 2^N - (√(2+2t))^N`, `N = (m+1)(n+1)`,
*then every zero of the torus partition polynomial has `Re ζ ≤ t`.*

This is `arc_condition_of_partition_sum_bound_param` instantiated at
`torusEdges`; the case `t = 0` is
`torus_arc_condition_of_partition_sum_bound`. -/
theorem torus_arc_condition_of_partition_sum_bound_param
    (m n : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (t : ℝ) (ht : -1 ≤ t)
    (hbound : (2 : ℝ) ^ ((m + 1) * (n + 1)) - isingZ (torusEdges m n a)
      < (Real.sqrt (2 + 2 * t)) ^ ((m + 1) * (n + 1))) :
    ∀ ζ ∈ (isingPolynomial (torusEdges m n a)).roots, ζ.re ≤ t := by
  haveI : Nonempty (Fin (m + 1) × Fin (n + 1)) :=
    ⟨(⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos n⟩)⟩
  have hL0 : ∀ p ∈ torusEdges m n a, 0 ≤ p.2.2 := by
    intro p hp
    rw [torusEdges_weight_eq m n a p hp]
    exact ha0
  have hL1 : ∀ p ∈ torusEdges m n a, p.2.2 ≤ 1 := by
    intro p hp
    rw [torusEdges_weight_eq m n a p hp]
    exact ha1
  have hcard : Fintype.card (Fin (m + 1) × Fin (n + 1)) = (m + 1) * (n + 1) := by
    simp [Fintype.card_prod]
  exact arc_condition_of_partition_sum_bound_param (torusEdges m n a) hL0 hL1 t ht
    (by simpa [hcard] using hbound)

/-! ## The perturbative torus theorem -/

/-- The total coupling deviation of the torus edge list:
`Σ_{p ∈ torusEdges} (1 - a_p) = 2 (m+1)(n+1) (1-a)`. -/
lemma torusEdges_sum_one_sub (m n : ℕ) (a : ℝ) :
    ((torusEdges m n a).map (fun p => 1 - p.2.2)).sum
      = (2 * ((m + 1) * (n + 1)) : ℝ) * (1 - a) := by
  unfold torusEdges
  rw [List.map_append, List.sum_append]
  simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
    Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-- For `m, n > 0`, the torus has no self-loops. -/
lemma torusEdges_ne (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (a : ℝ) :
    ∀ p ∈ torusEdges m n a, p.1 ≠ p.2.1 := by
  have hfin : ∀ {k : ℕ}, 0 < k → ∀ x : Fin (k + 1), x + 1 ≠ x := by
    intro k hk x h
    have hv : (x.val + 1) % (k + 1) = x.val := by
      have := congrArg Fin.val h
      simpa [Fin.val_add] using this
    have hx := x.isLt
    by_cases hlt : x.val + 1 < k + 1
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have heq : x.val + 1 = k + 1 := by omega
      rw [heq, Nat.mod_self] at hv
      omega
  intro p hp
  unfold torusEdges at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    intro h
    have h2 : q.2 = q.2 + 1 := by
      have := congrArg (fun z : Fin (m + 1) × Fin (n + 1) => z.2) h
      simpa using this
    exact hfin hn q.2 h2.symm
  · rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    intro h
    have h1 : q.1 = q.1 + 1 := by
      have := congrArg (fun z : Fin (m + 1) × Fin (n + 1) => z.1) h
      simpa using this
    exact hfin hm q.1 h1.symm

/-- **Perturbative Rouché-free arc condition on the 2D torus.** *For
`0 ≤ a ≤ 1` and `m, n > 0`, if the total coupling deviation satisfies*
`2 (m+1)(n+1) (1-a) · 2^((m+1)(n+1)-1) < (√2)^((m+1)(n+1))`,
*then every zero of the torus partition polynomial has `Re ζ ≤ 0`.*

This is `arc_condition_perturbative` instantiated at `torusEdges`; the edge
sum is evaluated explicitly by `torusEdges_sum_one_sub`, and `torusEdges_ne`
supplies the no-self-loop hypothesis. It is a high-temperature sufficient
condition near `a = 1`, not the sharp `a_c*`. -/
theorem torus_arc_condition_perturbative
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hsmall : (2 * ((m + 1) * (n + 1)) : ℝ) * (1 - a)
        * (2 : ℝ) ^ ((m + 1) * (n + 1) - 1)
      < (Real.sqrt 2) ^ ((m + 1) * (n + 1))) :
    ∀ ζ ∈ (isingPolynomial (torusEdges m n a)).roots, ζ.re ≤ 0 := by
  haveI : Nonempty (Fin (m + 1) × Fin (n + 1)) :=
    ⟨(⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos n⟩)⟩
  have hL0 : ∀ p ∈ torusEdges m n a, 0 ≤ p.2.2 := by
    intro p hp
    rw [torusEdges_weight_eq m n a p hp]
    exact ha0
  have hL1 : ∀ p ∈ torusEdges m n a, p.2.2 ≤ 1 := by
    intro p hp
    rw [torusEdges_weight_eq m n a p hp]
    exact ha1
  have hcard : Fintype.card (Fin (m + 1) × Fin (n + 1)) = (m + 1) * (n + 1) := by
    simp [Fintype.card_prod]
  have hne := torusEdges_ne m n hm hn a
  have hsmall' : ((torusEdges m n a).map (fun p => 1 - p.2.2)).sum
      * (2 : ℝ) ^ (Fintype.card (Fin (m + 1) × Fin (n + 1)) - 1)
      < (Real.sqrt 2) ^ Fintype.card (Fin (m + 1) × Fin (n + 1)) := by
    rw [torusEdges_sum_one_sub m n a, hcard]
    exact hsmall
  exact arc_condition_perturbative (torusEdges m n a) hL0 hL1 hne hsmall'

end SteinGate
