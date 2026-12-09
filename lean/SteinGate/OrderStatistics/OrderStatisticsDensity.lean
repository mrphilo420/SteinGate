/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Order-statistics joint law via measure-preserving permutations

**Main result.** For an iid family `X : Fin n → Ω → ℝ` with common law `ν`, a.s. injective tuple,
and any measurable `R ⊆ {monotone tuples}`, the order-statistics vector lands in `R` with
probability exactly `n!` times `R`'s mass under the product law `ν⊗ⁿ`:
```
  Pr((orderStat(X·ω))_i ∈ R) = n! · (ν⊗ⁿ)(R).
```
This is `orderStat_measureReal_eq` below — the classical "order statistics have joint density
`n!` on the simplex" fact, but reached *without any calculus, Jacobians, or order-statistics
density theory*.

**Why this file exists.** Dudley's *Uniform Central Limit Theorems* (2nd ed.), Proposition 1.35
(Smirnov's exact hitting-time formula, feeding Massart's Proposition 1 → Theorem 1 chain, the
sharp DKW constant) needs exactly this fact to compute `Pr(τₙ=ε+j/n)` via the multi-integral
`Iⱼ`. Mathlib has no order-statistics or Dirichlet-spacings density API at all. `OrderStatistics.
lean` already sidestepped a *different* instance of this gap (exchangeability of the sorting
permutation, `sort_perm_uniform_eq_inv_factorial`) via measure-preserving-permutation arguments;
this file generalizes that same idea from a single point (`{sort=σ}`) to an arbitrary measurable
region `R` of the sorted simplex, which is what Proposition 1.35's actual probability computation
needs.

**Proof strategy** (independently verified via `/math-olympiad`, fresh-context, pure reasoning,
before formalizing — confirmed no gap, every step airtight including the a.e./tie-breaking
subtlety):
1. `{sort(X·ω)=τ}` partitions `Ω` **exactly** (`Tuple.sort` is total) into `n!` measurable pieces
   (already available: `measurableSet_sort_eq`, plus the exact-disjointness/exact-covering
   argument already used in `sort_perm_uniform_eq_inv_factorial`).
2. On `{sort(X·ω)=τ}`, the order-statistics vector equals `X∘τ` *by definition* of `orderStat`.
3. **Key step** (the one genuinely new piece, not just reuse): if `(X∘τ)(ω) ∈ R` and `R` is
   contained in the monotone region, then (using a.s. injectivity) `X∘τ` is monotone, and by
   `Tuple.unique_monotone` (the same uniqueness-of-the-sorted-output fact `sort_comp_perm`
   already uses) `X∘τ` and `orderStat(X·ω)` are the *same function*; injectivity of `X·ω` then
   forces `τ = sort(X·ω)` exactly. So `{ω | orderStat(X·ω)∈R}` is (a.e.) an *exact* disjoint
   union, over `τ`, of the sets `{ω | (X∘τ)(ω)∈R}`.
4. Each `{ω | (X∘τ)(ω)∈R}` has the *same* probability as `{ω | X·ω ∈ R}` — reindexing by any
   fixed permutation preserves the joint law (`map_eq_map_perm`, already proved).
5. Summing the `n!` equal terms gives the `n!·(ν⊗ⁿ)(R)` factor.

No integration, no Jacobian, no Dirichlet-spacings machinery — only permutation-invariance of a
product measure (already banked) plus the same tie-breaking/uniqueness argument `sort_comp_perm`
already uses.
-/

import SteinGate.OrderStatistics.OrderStatistics

namespace SteinGate

open MeasureTheory ProbabilityTheory Tuple Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n : ℕ}

/-- **Measurability of the order-statistics map.** `ω ↦ orderStat (X·ω)` is measurable, proved
by gluing over the exact finite measurable partition `{sort(X·ω)=τ}`, `τ : Equiv.Perm (Fin n)` —
on each piece the map coincides with the measurable map `X∘τ`. -/
theorem measurable_orderStat_of_iIndepFun {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) :
    Measurable (fun ω => (fun i => orderStat (fun j => X j ω) i)) := by
  have hXmeas_tuple : Measurable (fun ω i => X i ω) := Measurable.of_eval hX_meas
  rw [measurable_pi_iff]
  intro i
  have hrepr : (fun ω => orderStat (fun j => X j ω) i)
      = fun ω => ∑ τ : Equiv.Perm (Fin n),
          (Set.indicator {ω | Tuple.sort (fun j => X j ω) = τ} (fun ω => X (τ i) ω)) ω := by
    funext ω
    rw [Finset.sum_eq_single (Tuple.sort (fun j => X j ω))]
    · simp [orderStat]
    · intro τ _ hτ
      rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq]
      rw [ite_eq_right (fun h => hτ h.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hrepr]
  apply Finset.measurable_sum
  intro τ _
  exact Measurable.indicator (hX_meas (τ i)) (hXmeas_tuple (measurableSet_sort_eq τ))

/-- **The order-statistics joint law, via measure-preserving permutations.** For an iid family
`X` with common law `ν` and a.s.-injective tuple, and any measurable `R` contained in the
monotone region, `Pr(orderStat(X·ω) ∈ R) = n! · Pr(X·ω ∈ R)`. -/
theorem orderStat_measureReal_eq {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) {ν : Measure ℝ} (hX_law : ∀ i, μ.map (X i) = ν)
    [IsProbabilityMeasure μ]
    (hinj : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω))
    (R : Set (Fin n → ℝ)) (hR_meas : MeasurableSet R)
    (hR_mono : R ⊆ {v : Fin n → ℝ | Monotone v}) :
    μ.real {ω | (fun i => orderStat (fun j => X j ω) i) ∈ R}
      = (Nat.factorial n : ℝ) * (μ.map (fun ω i => X i ω)).real R := by
  have hXmeas_tuple : Measurable (fun ω i => X i ω) := Measurable.of_eval hX_meas
  set A : Set Ω := {ω | (fun i => orderStat (fun j => X j ω) i) ∈ R} with hA_def
  set B : Equiv.Perm (Fin n) → Set Ω :=
      fun τ => {ω | Tuple.sort (fun j => X j ω) = τ} with hB_def
  set AB : Equiv.Perm (Fin n) → Set Ω := fun τ => A ∩ B τ with hAB_def
  have hAmeas : MeasurableSet A :=
    measurable_orderStat_of_iIndepFun hX_meas hR_meas
  have hBmeas : ∀ τ : Equiv.Perm (Fin n), MeasurableSet (B τ) := by
    intro τ; exact hXmeas_tuple (measurableSet_sort_eq τ)
  have hA_mem : ∀ ω, ω ∈ A ↔ (fun i => orderStat (fun j => X j ω) i) ∈ R := by
    intro ω; rw [hA_def]; rfl
  have hB_mem : ∀ ω τ, ω ∈ B τ ↔ Tuple.sort (fun j => X j ω) = τ := by
    intro ω τ; rw [hB_def]; rfl
  have hAB_mem : ∀ ω τ, ω ∈ AB τ ↔ ω ∈ A ∧ ω ∈ B τ := by
    intro ω τ; rw [hAB_def]; exact Set.mem_inter_iff ω A (B τ)
  -- The key a.e. equality: on {sort=τ}, membership in R for orderStat matches membership for X∘τ.
  have hstep : ∀ τ : Equiv.Perm (Fin n),
      AB τ =ᵐ[μ] {ω | (fun i => X (τ i) ω) ∈ R} := by
    intro τ
    filter_upwards [hinj] with ω hω
    change ω ∈ AB τ ↔ ω ∈ {ω : Ω | (fun i => X (τ i) ω) ∈ R}
    rw [Set.mem_ofPred_eq]
    constructor
    · intro hmemAB
      obtain ⟨hmemA, hmemB⟩ := (hAB_mem ω τ).mp hmemAB
      have hmem := (hA_mem ω).mp hmemA
      have hsort := (hB_mem ω τ).mp hmemB
      have heq : (fun i => orderStat (fun j => X j ω) i) = (fun i => X (τ i) ω) := by
        funext i; change (fun j => X j ω) (Tuple.sort (fun j => X j ω) i) = X (τ i) ω
        rw [hsort]
      rwa [heq] at hmem
    · intro hmem
      have hmono_Xτ : Monotone (fun i => X (τ i) ω) := hR_mono hmem
      have hmono_sort : Monotone (fun i => orderStat (fun j => X j ω) i) :=
        Tuple.monotone_sort (fun j => X j ω)
      have heq_fun : (fun j : Fin n => X j ω) ∘ τ
          = (fun j : Fin n => X j ω) ∘ (Tuple.sort (fun j => X j ω)) :=
        Tuple.unique_monotone (f := fun j => X j ω) (σ := τ)
          (τ := Tuple.sort (fun j => X j ω)) hmono_Xτ hmono_sort
      have heq_pt : ∀ i, X (τ i) ω = orderStat (fun j => X j ω) i := fun i => congrFun heq_fun i
      have hsorteq : Tuple.sort (fun j => X j ω) = τ := by
        apply Equiv.ext
        intro i
        apply hω
        change X (Tuple.sort (fun j => X j ω) i) ω = X (τ i) ω
        exact (heq_pt i).symm
      apply (hAB_mem ω τ).mpr
      refine ⟨(hA_mem ω).mpr ?_, (hB_mem ω τ).mpr hsorteq⟩
      have hswap : (fun i => orderStat (fun j => X j ω) i) = (fun i => X (τ i) ω) :=
        funext (fun i => (heq_pt i).symm)
      rw [hswap]; exact hmem
  -- Sum over the exact finite partition {sort = τ}.
  have hpartsum : μ.real A = ∑ τ : Equiv.Perm (Fin n), μ.real (AB τ) := by
    have hcover : ⋃ τ : Equiv.Perm (Fin n), B τ = (Set.univ : Set Ω) := by
      rw [hB_def]
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨Tuple.sort (fun j => X j ω), rfl⟩
    have hdecomp : A = ⋃ τ : Equiv.Perm (Fin n), AB τ := by
      rw [hAB_def, ← Set.inter_iUnion, hcover, Set.inter_univ]
    have hdisj : Pairwise (Function.onFun Disjoint (fun τ : Equiv.Perm (Fin n) => AB τ)) := by
      intro τ1 τ2 hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro ω hω1 hω2
      have h1 := (hB_mem ω τ1).mp ((hAB_mem ω τ1).mp hω1).2
      have h2 := (hB_mem ω τ2).mp ((hAB_mem ω τ2).mp hω2).2
      exact hne (h1.symm.trans h2)
    have hmeasAll : ∀ τ : Equiv.Perm (Fin n), MeasurableSet (AB τ) := by
      intro τ; rw [hAB_def]; exact hAmeas.inter (hBmeas τ)
    nth_rewrite 1 [hdecomp]
    exact measureReal_iUnion_fintype hdisj hmeasAll (fun τ => measure_ne_top μ _)
  rw [hpartsum]
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      μ.real (AB τ) = (μ.map (fun ω i => X i ω)).real R := by
    intro τ
    rw [measureReal_congr (hstep τ)]
    have hXτmeas_tuple : Measurable (fun ω i => X (τ i) ω) :=
      Measurable.of_eval (fun i => hX_meas (τ i))
    have hpre : {ω | (fun i => X (τ i) ω) ∈ R} = (fun ω i => X (τ i) ω) ⁻¹' R := rfl
    rw [hpre, Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hXτmeas_tuple.aemeasurable hR_meas,
      ← map_eq_map_perm hX_indep hX_meas hX_law τ]
  rw [Finset.sum_congr rfl (fun τ _ => hterm τ)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

end SteinGate
