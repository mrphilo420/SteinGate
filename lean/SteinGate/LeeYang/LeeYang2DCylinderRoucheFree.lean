/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Rouché-free arc conditions on the 2×(n+1) free-end cylinder

The paper's P5 cylinder is the `2 × L` successor-edge strip with the horizontal
wrap dropped. In the edge-list language its vertical bond costs `a^2` (it is
traversed twice) and each horizontal bond costs `a`; the ends are free.

This file defines that edge list (`cylinderEdges`) and instantiates the two
kernel-proved Rouché-free arc conditions at it:

* `cylinder_arc_condition_of_partition_sum_bound` — the abstract `Q(1)` bound.
* `cylinder_arc_condition_perturbative` — the explicit coupling-deviation
  condition in terms of `a`.

Both are high-temperature sufficient conditions. They do not give the paper's
sharp `a_c^cyl(L)`; that still needs the counting/transfer-matrix argument. The
point is the Rouché-free complement for P5: free ends keep the graph
ferromagnetic (the circle theorem applies), and the quantitative bound then
excludes the right half-plane without any complex-analytic zero counting.
-/
import Mathlib
import SteinGate.LeeYang.LeeYangArcCondition
import SteinGate.LeeYang.LeeYangArcConditionGeneralized

namespace SteinGate

open scoped BigOperators

/-- **The `2 × (n+1)` free-end cylinder edge list.** Vertices are
`Fin 2 × Fin (n+1)`; there is one vertical edge of weight `a^2` per column and
one horizontal edge of weight `a` per row and per adjacent column pair. -/
noncomputable def cylinderEdges (n : ℕ) (a : ℝ) :
    List ((Fin 2 × Fin (n + 1)) × (Fin 2 × Fin (n + 1)) × ℝ) :=
  (Finset.univ.toList.map (fun c : Fin (n + 1) =>
      (((0 : Fin 2), c), ((1 : Fin 2), c), a ^ 2)))
    ++ (Finset.univ.toList.map (fun p : Fin 2 × Fin n =>
      ((p.1, p.2.castSucc), (p.1, p.2.succ), a)))

/-- Every cylinder edge has weight `a^2` (vertical) or `a` (horizontal). -/
lemma cylinderEdges_weight_mem (n : ℕ) (a : ℝ)
    {p : (Fin 2 × Fin (n + 1)) × (Fin 2 × Fin (n + 1)) × ℝ}
    (hp : p ∈ cylinderEdges n a) : p.2.2 = a ^ 2 ∨ p.2.2 = a := by
  unfold cylinderEdges at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
    exact Or.inl rfl
  · rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    exact Or.inr rfl

/-- Cylinder edge weights are non-negative for `0 ≤ a`. -/
lemma cylinderEdges_weight_nonneg (n : ℕ) (a : ℝ) (ha0 : 0 ≤ a) :
    ∀ p ∈ cylinderEdges n a, 0 ≤ p.2.2 := by
  intro p hp
  rcases cylinderEdges_weight_mem n a hp with h | h <;> rw [h]
  · exact sq_nonneg a
  · exact ha0

/-- Cylinder edge weights are at most one for `0 ≤ a ≤ 1`. -/
lemma cylinderEdges_weight_le_one (n : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ p ∈ cylinderEdges n a, p.2.2 ≤ 1 := by
  intro p hp
  rcases cylinderEdges_weight_mem n a hp with h | h <;> rw [h]
  · have hsq : a ^ 2 ≤ a := by
      nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
    linarith
  · exact ha1

/-- The free-end cylinder has no self-loops. -/
lemma cylinderEdges_ne (n : ℕ) (a : ℝ) :
    ∀ p ∈ cylinderEdges n a, p.1 ≠ p.2.1 := by
  intro p hp
  unfold cylinderEdges at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
    intro h
    have h0 : (0 : Fin 2) = 1 := by
      have := congrArg (fun z : Fin 2 × Fin (n + 1) => z.1) h
      simpa using this
    exact Fin.zero_ne_one h0
  · rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    intro h
    have hv : q.2.val = q.2.val + 1 := by
      have := congrArg (fun z : Fin 2 × Fin (n + 1) => z.2) h
      have := congrArg Fin.val this
      simpa using this
    omega

/-- The total coupling deviation of the cylinder:
`Σ (1 - a_p) = (n+1)(1-a^2) + 2n(1-a)`. -/
lemma cylinderEdges_sum_one_sub (n : ℕ) (a : ℝ) :
    ((cylinderEdges n a).map (fun p => 1 - p.2.2)).sum
      = ((n + 1 : ℝ) * (1 - a ^ 2) + (2 * n : ℝ) * (1 - a)) := by
  unfold cylinderEdges
  rw [List.map_append, List.sum_append]
  simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
    Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Rouché-free partition-sum arc condition on the free-end cylinder.** *For
`0 ≤ a ≤ 1`, if `2^(2(n+1)) - Q(1) < (√2)^(2(n+1))`, then every zero of the
cylinder partition polynomial has `Re ζ ≤ 0`.*

This is `arc_condition_of_partition_sum_bound` instantiated at
`cylinderEdges`. Free ends are still a finite ferromagnetic graph, so the
circle theorem and the quantitative bound both apply. -/
theorem cylinder_arc_condition_of_partition_sum_bound
    (n : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hbound : (2 : ℝ) ^ (2 * (n + 1)) - isingZ (cylinderEdges n a)
      < (Real.sqrt 2) ^ (2 * (n + 1))) :
    ∀ ζ ∈ (isingPolynomial (cylinderEdges n a)).roots, ζ.re ≤ 0 := by
  haveI : Nonempty (Fin 2 × Fin (n + 1)) :=
    ⟨((0 : Fin 2), ⟨0, Nat.succ_pos n⟩)⟩
  have hL0 := cylinderEdges_weight_nonneg n a ha0
  have hL1 := cylinderEdges_weight_le_one n a ha0 ha1
  have hcard : Fintype.card (Fin 2 × Fin (n + 1)) = 2 * (n + 1) := by
    simp [Fintype.card_prod]
  exact arc_condition_of_partition_sum_bound (cylinderEdges n a) hL0 hL1
    (by simpa [hcard] using hbound)

/-- **Perturbative Rouché-free arc condition on the free-end cylinder.** *For
`0 ≤ a ≤ 1`, if*
`((n+1)(1-a^2) + 2n(1-a)) · 2^(2(n+1)-1) < (√2)^(2(n+1))`,
*then every zero of the cylinder partition polynomial has `Re ζ ≤ 0`.*

This is `arc_condition_perturbative` instantiated at `cylinderEdges`; the edge
sum is evaluated by `cylinderEdges_sum_one_sub` and the no-self-loop hypothesis
by `cylinderEdges_ne`. It is a concrete sufficient condition on `a` near `1`,
not the sharp `a_c^cyl(n+1)`. -/
theorem cylinder_arc_condition_perturbative
    (n : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hsmall : ((n + 1 : ℝ) * (1 - a ^ 2) + (2 * n : ℝ) * (1 - a))
      * (2 : ℝ) ^ (2 * (n + 1) - 1)
      < (Real.sqrt 2) ^ (2 * (n + 1))) :
    ∀ ζ ∈ (isingPolynomial (cylinderEdges n a)).roots, ζ.re ≤ 0 := by
  haveI : Nonempty (Fin 2 × Fin (n + 1)) :=
    ⟨((0 : Fin 2), ⟨0, Nat.succ_pos n⟩)⟩
  have hL0 := cylinderEdges_weight_nonneg n a ha0
  have hL1 := cylinderEdges_weight_le_one n a ha0 ha1
  have hne := cylinderEdges_ne n a
  have hcard : Fintype.card (Fin 2 × Fin (n + 1)) = 2 * (n + 1) := by
    simp [Fintype.card_prod]
  have hsmall' : ((cylinderEdges n a).map (fun p => 1 - p.2.2)).sum
      * (2 : ℝ) ^ (Fintype.card (Fin 2 × Fin (n + 1)) - 1)
      < (Real.sqrt 2) ^ Fintype.card (Fin 2 × Fin (n + 1)) := by
    rw [cylinderEdges_sum_one_sub n a, hcard]
    exact hsmall
  exact arc_condition_perturbative (cylinderEdges n a) hL0 hL1 hne hsmall'

end SteinGate
