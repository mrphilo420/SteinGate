/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Exchangeability of the sorting permutation for iid families

**Main result.** For an iid family `X : Fin n → Ω → ℝ` whose tuple is a.s. injective (the
generic case for any atomless/continuous common law — the case of interest for order
statistics), the random sorting permutation `Tuple.sort (fun i => X i ω)` is uniformly
distributed on `Equiv.Perm (Fin n)`:
```
  P(sort(X·ω) = σ) = 1 / n!   for every σ : Equiv.Perm (Fin n).
```
This is `sort_perm_uniform_eq_inv_factorial` below.

**Why this file exists.** Dudley's *Uniform Central Limit Theorems* (2nd ed.), Proposition 1.35
(Smirnov's exact hitting-time formula, needed for Massart's Proposition 1 → Theorem 1 chain, the
sharp DKW constant) is normally proved via order-statistics joint-density theory — completely
absent from Mathlib (`Mathlib.Probability` has no order-statistics or Dirichlet-spacings API).
This file supplies the specific fact actually needed — exchangeability of the sort permutation —
via a genuinely elementary, calculus-free route that sidesteps density theory entirely:

1. A new combinatorial identity, `sort_comp_perm`: for injective `f : Fin n → ℝ` and
   `τ : Equiv.Perm (Fin n)`, `Tuple.sort (f ∘ τ) = τ⁻¹ * Tuple.sort f`. Proved via
   `Tuple.unique_monotone` (Mathlib's characterization of `sort` as the unique permutation making
   `f ∘ sort f` monotone) — verified numerically first (Python, all 24 permutations of a 4-tuple)
   before formalizing.
2. `iIndepFun_perm` / `map_eq_map_perm`: reindexing an iid family by any fixed permutation of the
   index set preserves both independence and the joint law (via
   `iIndepFun_iff_map_fun_eq_pi_map`).
3. `measurableSet_sort_eq`: `{v | Tuple.sort v = σ}` is measurable, via `eq_sort_iff`'s
   characterization as a finite Boolean combination of coordinate comparisons.
4. Combining (1)-(3): the event `{sort(X·ω) = σ}` has the *same probability* for every `σ`
   (`sort_perm_uniform`), hence (summing over the `n!`-element partition of `Ω` it induces,
   using a.s. injectivity) probability exactly `1/n!`
   (`sort_perm_uniform_eq_inv_factorial`).

This is the standard fact "order statistics of an iid continuous sample correspond to a uniformly
random relabeling," normally obtained by integrating a joint density — obtained here purely from
independence, iid-invariance-under-reindexing, and measurability, with no continuous-probability
machinery at all.

5. `ae_injective_of_atomless`: for an iid family whose common law `ν` is atomless
   (`NullSingletonClass ν` — Mathlib's current name for the classical "no atoms" class), the
   tuple `fun i => X i ω` is a.s. injective, discharging the `hinj` hypothesis above. The proof
   is again elementary: independence gives `μ.map (fun ω => (X i ω, X j ω)) = ν.prod ν` for
   `i ≠ j` (`IndepFun.map_prod_eq_prod_map_map`), and the diagonal `{(x,x)}` has `ν.prod ν`-measure
   zero by slicing (`Measure.prod_apply`) since each slice `{y | x = y} = {x}` is `ν`-null. A
   finite union bound over the `n²`-many ordered pairs then gives a.s. injectivity of the whole
   tuple. `volume.restrict (Set.Icc (0:ℝ) 1)` (Lebesgue measure conditioned to `[0,1]`, the
   uniform law) is a concrete instance satisfying both `IsProbabilityMeasure` and
   `NullSingletonClass`, confirmed at the end of this file.

6. `levelCrossingTime_eq_iff`: **Proposition 1.35's hitting-time event decomposition**
   (Dudley's "Claim"), proved in full (both directions). Defines the empirical CDF
   `empiricalCdf`, the rank function `rankAt` (number of order statistics `≤ t`), the hitting
   time `levelCrossingTime` (`τₙ`: least `t ∈ [0,1]` with `t - Uₙ(t) = ε`, else `2`), and the
   hitting events `hittingEvent` (`A'_k := orderStat f k ≤ ε + k/n`, 0-indexed — corresponds to
   Dudley's `A_{k+1}`). Proves: `f` passes hitting-event checks `A'_0,…,A'_{m-1}` and fails
   `A'_m` **iff** `τₙ = ε + m/n` exactly. This unifies Dudley's two cases (`m=0`: `{τₙ=ε}=A'_0ᶜ`;
   `m=1,…,J`: the general pattern) into one statement, since `∀ k < 0, A' k` is vacuous.
   - Forward direction (`levelCrossingTime_eq_of_hittingEvent`): a genuine rank-counting squeeze
     (not order-statistics density). The candidate point `ε+m/n` is shown to solve the
     level-crossing equation via an exact rank computation, and to be the *least* solution via a
     contradiction argument (any smaller solution `t` would force `rankAt f t < m`, hence by the
     hypotheses `t < orderStat f (rankAt f t) ≤ ε + rankAt f t / n = t`, absurd).
   - Converse direction (`hittingEvent_of_levelCrossingTime`): needs no finiteness/attained-
     infimum argument at all. Finds the *least* failing index `m₀` (via `Finset.min'`, given a
     non-degenerate hypothesis that some index fails — guaranteed in Massart's actual usage by
     `D_n^- > λ`), applies the forward direction to get `τₙ = ε + m₀/n`, then uses injectivity of
     `r ↦ ε + r/n` (from the hypothesis `τₙ = ε + m/n`) to conclude `m₀ = m`.

This is the standard fact "order statistics of an iid continuous sample correspond to a uniformly
random relabeling," normally obtained by integrating a joint density — obtained here purely from
independence, iid-invariance-under-reindexing, and measurability, with no continuous-probability
machinery at all.

**Honest scope.** A.s.-injectivity is now available for *any* atomless common law (not just
hypothesized), covering the case of interest (uniform, or any other continuous, iid samples).
The hitting-time event decomposition is now proved in **both** directions, giving the full
event equality Dudley's Claim asserts (`{τₙ=ε+m/n} = (⋂ k<m, A'_k) ∩ A'_mᶜ`), modulo two mild
side hypotheses (`hbound`: the grid stays within `[0,1]`; `hex`: some index fails — both true
under Massart's actual `D_n^- > λ` hypothesis). The final probability computation itself
(Massart/Dudley's `(j-1)-fold` integral `Iⱼ`, needing the joint density of consecutive order
statistics) remains genuinely open — that piece really does need continuous-probability
machinery beyond this file's elementary/combinatorial scope.
-/

import Mathlib

namespace SteinGate

open MeasureTheory ProbabilityTheory Tuple Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n : ℕ}

/-- Precomposing an injective tuple by a permutation `τ` transforms its sorting permutation by
left-multiplication by `τ⁻¹`: `Tuple.sort (f ∘ τ) = τ⁻¹ * Tuple.sort f`. -/
theorem sort_comp_perm {f : Fin n → ℝ} (hf : Function.Injective f) (τ : Equiv.Perm (Fin n)) :
    Tuple.sort (f ∘ τ) = τ⁻¹ * Tuple.sort f := by
  have hg_inj : Function.Injective (f ∘ τ) := hf.comp τ.injective
  have h1 : Monotone ((f ∘ τ) ∘ (Tuple.sort (f ∘ τ))) := Tuple.monotone_sort (f ∘ τ)
  have h2 : Monotone ((f ∘ τ) ∘ (τ⁻¹ * Tuple.sort f)) := by
    have heq : (f ∘ τ) ∘ ((τ⁻¹ : Equiv.Perm (Fin n)) * Tuple.sort f) = f ∘ Tuple.sort f := by
      funext i
      simp only [Function.comp_apply, Equiv.Perm.mul_apply]
      rw [show (τ⁻¹ : Equiv.Perm (Fin n)) = τ.symm from rfl, τ.apply_symm_apply]
    rw [heq]
    exact Tuple.monotone_sort f
  have hkey := Tuple.unique_monotone h1 h2
  have hinj_apply : ∀ a b : Fin n, (f ∘ τ) a = (f ∘ τ) b → a = b := fun a b h => hg_inj h
  have : ((f ∘ τ) ∘ Tuple.sort (f ∘ τ) : Fin n → ℝ) = (f ∘ τ) ∘ (τ⁻¹ * Tuple.sort f) := hkey
  have hfun_eq : ∀ i, (f ∘ τ) (Tuple.sort (f ∘ τ) i) = (f ∘ τ) ((τ⁻¹ * Tuple.sort f) i) :=
    fun i => congrFun this i
  exact Equiv.ext (fun i => hinj_apply _ _ (hfun_eq i))

/-- Reindexing an independent family by a permutation of the (finite) index set preserves
independence. -/
theorem iIndepFun_perm {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (τ : Equiv.Perm (Fin n)) : iIndepFun (fun i => X (τ i)) μ := by
  rw [iIndepFun_iff] at hX_indep ⊢
  intro s f' hf'
  set s' : Finset (Fin n) := s.image τ with hs'def
  set f'' : Fin n → Set Ω := fun j => f' (τ.symm j) with hf''def
  have hf''meas : ∀ j, j ∈ s' →
      MeasurableSet[MeasurableSpace.comap (X j) inferInstance] (f'' j) := by
    intro j hj
    rw [hs'def, Finset.mem_image] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    simp only [hf''def, Equiv.symm_apply_apply]
    exact hf' i hi
  have hkey := hX_indep s' hf''meas
  have hinter_eq : ⋂ j ∈ s', f'' j = ⋂ i ∈ s, f' i := by
    apply le_antisymm
    · intro x hx
      simp only [Set.mem_iInter] at hx ⊢
      intro i hi
      have := hx (τ i) (by rw [hs'def, Finset.mem_image]; exact ⟨i, hi, rfl⟩)
      simpa [hf''def] using this
    · intro x hx
      simp only [Set.mem_iInter] at hx ⊢
      intro j hj
      rw [hs'def, Finset.mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      simp only [hf''def, Equiv.symm_apply_apply]
      exact hx i hi
  have hprod_eq : ∏ j ∈ s', μ (f'' j) = ∏ i ∈ s, μ (f' i) := by
    rw [hs'def, Finset.prod_image (fun a _ b _ h => τ.injective h)]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [hf''def, Equiv.symm_apply_apply]
  rw [hinter_eq, hprod_eq] at hkey
  exact hkey

/-- For an iid family (independent, common law `ν`), the joint law of `X` equals the joint law
of any permutation-reindexed version `X ∘ τ`. -/
theorem map_eq_map_perm {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) {ν : Measure ℝ} (hX_law : ∀ i, μ.map (X i) = ν)
    [IsProbabilityMeasure μ] (τ : Equiv.Perm (Fin n)) :
    μ.map (fun ω i => X i ω) = μ.map (fun ω i => X (τ i) ω) := by
  have h1 : μ.map (fun ω i => X i ω) = Measure.pi (fun _ : Fin n => ν) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX_meas i).aemeasurable) |>.mp hX_indep]
    congr 1; funext i; exact hX_law i
  have hXτ_indep : iIndepFun (fun i => X (τ i)) μ := iIndepFun_perm hX_indep τ
  have hXτ_meas : ∀ i, Measurable (fun ω => X (τ i) ω) := fun i => hX_meas (τ i)
  have h2 : μ.map (fun ω i => X (τ i) ω) = Measure.pi (fun _ : Fin n => ν) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hXτ_meas i).aemeasurable) |>.mp hXτ_indep]
    congr 1; funext i; exact hX_law (τ i)
  rw [h1, h2]

/-- `{v | Tuple.sort v = σ}` is measurable, via `eq_sort_iff`'s characterization of `sort v = σ`
as a finite Boolean combination of coordinate comparisons `v (σ i) ≤/= v (σ j)`. -/
theorem measurableSet_sort_eq (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {v : Fin n → ℝ | Tuple.sort v = σ} := by
  have hmono : MeasurableSet {v : Fin n → ℝ | Monotone (v ∘ σ)} := by
    have hset_eq : {v : Fin n → ℝ | Monotone (v ∘ σ)}
        = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {v : Fin n → ℝ | v (σ i) ≤ v (σ j)} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [hset_eq]
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    apply MeasurableSet.iInter; intro _
    exact measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
  have hset_eq : {v : Fin n → ℝ | Tuple.sort v = σ}
      = {v : Fin n → ℝ | Monotone (v ∘ σ)}
        ∩ ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
            {v : Fin n → ℝ | v (σ i) = v (σ j) → σ i < σ j} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, eq_sort_iff, _root_.IsStable]
    constructor <;> rintro ⟨hm, hs⟩ <;> refine ⟨hm, fun i j hij heq => ?_⟩
    · exact lt_of_le_of_ne (hs hij.le heq) (fun h => hij.ne (σ.injective h))
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (hs i j hlt heq).le
  rw [hset_eq]
  apply MeasurableSet.inter hmono
  apply MeasurableSet.iInter; intro i
  apply MeasurableSet.iInter; intro j
  apply MeasurableSet.iInter; intro _
  by_cases h : σ i < σ j
  · apply MeasurableSet.of_compl
    convert MeasurableSet.empty
    ext v
    simp [h]
  · have hset_eq2 : {v : Fin n → ℝ | v (σ i) = v (σ j) → σ i < σ j}
        = {v : Fin n → ℝ | v (σ i) ≠ v (σ j)} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hv heq => h (hv heq), fun hv heq => absurd heq hv⟩
    rw [hset_eq2]
    exact (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl

/-- **Exchangeability of the sorting permutation.** For an iid family `X` whose tuple is a.s.
injective (no ties — the generic case for continuous laws), the event `{sort(X·ω) = σ}` has the
same measure for every `σ`. -/
theorem sort_perm_uniform {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) {ν : Measure ℝ} (hX_law : ∀ i, μ.map (X i) = ν)
    [IsProbabilityMeasure μ]
    (hinj : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω))
    (σ τ : Equiv.Perm (Fin n)) :
    μ.real {ω | Tuple.sort (fun i => X i ω) = σ}
      = μ.real {ω | Tuple.sort (fun i => X i ω) = τ * σ} := by
  have hXmeas_tuple : Measurable (fun ω i => X i ω) := Measurable.of_eval hX_meas
  have hXτmeas_tuple : Measurable (fun ω i => X (τ i) ω) :=
    Measurable.of_eval (fun i => hX_meas (τ i))
  have hset1 : {ω | Tuple.sort (fun i => X i ω) = τ * σ} =ᵐ[μ]
      {ω | Tuple.sort (fun i => X (τ i) ω) = σ} := by
    filter_upwards [hinj] with ω hω
    have hrw : (fun i => X (τ i) ω) = (fun i => X i ω) ∘ τ := rfl
    change Tuple.sort (fun i => X i ω) = τ * σ ↔ Tuple.sort (fun i => X (τ i) ω) = σ
    rw [hrw, sort_comp_perm hω τ]
    constructor
    · intro h
      rw [h]; group
    · intro h
      rw [← h]; group
  have heq1 : μ.real {ω | Tuple.sort (fun i => X i ω) = τ * σ}
      = μ.real {ω | Tuple.sort (fun i => X (τ i) ω) = σ} :=
    measureReal_congr hset1
  rw [heq1]
  have hAσ_meas : MeasurableSet {v : Fin n → ℝ | Tuple.sort v = σ} := measurableSet_sort_eq σ
  have hpre1 : {ω | Tuple.sort (fun i => X (τ i) ω) = σ}
      = (fun ω i => X (τ i) ω) ⁻¹' {v | Tuple.sort v = σ} := rfl
  have hpre2 : {ω | Tuple.sort (fun i => X i ω) = σ}
      = (fun ω i => X i ω) ⁻¹' {v | Tuple.sort v = σ} := rfl
  rw [hpre1, hpre2, Measure.real, Measure.real,
    ← Measure.map_apply_of_aemeasurable hXτmeas_tuple.aemeasurable hAσ_meas,
    ← Measure.map_apply_of_aemeasurable hXmeas_tuple.aemeasurable hAσ_meas,
    ← map_eq_map_perm hX_indep hX_meas hX_law τ]

/-- **The sorting permutation is uniformly distributed on `Equiv.Perm (Fin n)`.** For an iid
family `X` with a.s.-distinct coordinates, `μ.real {sort(X·ω) = σ} = 1/n!` for every `σ`. -/
theorem sort_perm_uniform_eq_inv_factorial {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) {ν : Measure ℝ} (hX_law : ∀ i, μ.map (X i) = ν)
    [IsProbabilityMeasure μ]
    (hinj : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω)) (σ : Equiv.Perm (Fin n)) :
    μ.real {ω | Tuple.sort (fun i => X i ω) = σ} = 1 / (Nat.factorial n : ℝ) := by
  have hconst : ∀ τ : Equiv.Perm (Fin n),
      μ.real {ω | Tuple.sort (fun i => X i ω) = τ}
        = μ.real {ω | Tuple.sort (fun i => X i ω) = 1} := by
    intro τ
    have := sort_perm_uniform hX_indep hX_meas hX_law hinj (σ := 1) (τ := τ)
    simpa using this.symm
  have hcover : (⋃ τ : Equiv.Perm (Fin n), {ω | Tuple.sort (fun i => X i ω) = τ})
      =ᵐ[μ] Set.univ := by
    filter_upwards [hinj] with ω hω
    change ω ∈ (⋃ τ : Equiv.Perm (Fin n), {ω | Tuple.sort (fun i => X i ω) = τ})
        ↔ ω ∈ (Set.univ : Set Ω)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Tuple.sort (fun i => X i ω), rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint (fun τ : Equiv.Perm (Fin n) =>
      {ω | Tuple.sort (fun i => X i ω) = τ})) := by
    intro τ1 τ2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact hne (h1.symm.trans h2)
  have hmeasAll : ∀ τ : Equiv.Perm (Fin n),
      MeasurableSet {ω | Tuple.sort (fun i => X i ω) = τ} := by
    intro τ
    have hXmeas_tuple : Measurable (fun ω i => X i ω) := Measurable.of_eval hX_meas
    exact hXmeas_tuple (measurableSet_sort_eq τ)
  have hsum : ∑ τ : Equiv.Perm (Fin n), μ.real {ω | Tuple.sort (fun i => X i ω) = τ}
      = μ.real (Set.univ : Set Ω) := by
    have hUnion : μ.real (⋃ τ : Equiv.Perm (Fin n), {ω | Tuple.sort (fun i => X i ω) = τ})
        = μ.real (Set.univ : Set Ω) := measureReal_congr hcover
    rw [← hUnion]
    exact (measureReal_iUnion_fintype hdisj hmeasAll).symm
  rw [probReal_univ] at hsum
  have hconst_all : ∀ τ : Equiv.Perm (Fin n),
      μ.real {ω | Tuple.sort (fun i => X i ω) = τ}
        = μ.real {ω | Tuple.sort (fun i => X i ω) = σ} := by
    intro τ; rw [hconst τ, hconst σ]
  rw [Finset.sum_congr rfl (fun τ _ => hconst_all τ)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  field_simp at hsum ⊢
  linarith [hsum]

/-- **A.s.-injectivity for atomless laws.** For an iid family `X : Fin n → Ω → ℝ` whose common
law `ν` has no atoms (`NullSingletonClass ν`, satisfied by any continuous/uniform law — see
`nullSingletonClass_uniformOnUnitInterval` below for the concrete `[0,1]`-uniform case), the
tuple `fun i => X i ω` is a.s. injective. This discharges the `hinj` hypothesis of
`sort_perm_uniform`/`sort_perm_uniform_eq_inv_factorial` for any such law. -/
theorem ae_injective_of_atomless {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) {ν : Measure ℝ} (hX_law : ∀ i, μ.map (X i) = ν)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) := by
  have hpair : ∀ i j : Fin n, i ≠ j → μ {ω | X i ω = X j ω} = 0 := by
    intro i j hij
    have hindep : IndepFun (X i) (X j) μ := hX_indep.indepFun hij
    have hmap : μ.map (fun ω => (X i ω, X j ω)) = ν.prod ν := by
      rw [hindep.map_prod_eq_prod_map_map (hX_meas i).aemeasurable (hX_meas j).aemeasurable,
        hX_law i, hX_law j]
    have hdiagmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hdiag0 : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply hdiagmeas]
      have hslice : ∀ x, ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
        intro x
        have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
          ext y; simp [eq_comm]
        rw [hset]; exact measure_singleton x
      simp only [hslice, lintegral_zero]
    have hXij_meas : Measurable (fun ω => (X i ω, X j ω)) := (hX_meas i).prodMk (hX_meas j)
    have hpre : {ω | X i ω = X j ω}
        = (fun ω => (X i ω, X j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
    rw [hpre, ← Measure.map_apply hXij_meas hdiagmeas, hmap, hdiag0]
  have hall : ∀ᵐ ω ∂μ, ∀ i j : Fin n, i ≠ j → X i ω ≠ X j ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · filter_upwards with ω h; exact absurd hij h
    · have hz : μ {ω | ¬ (X i ω ≠ X j ω)} = 0 := by
        have heq : {ω | ¬ (X i ω ≠ X j ω)} = {ω | X i ω = X j ω} := by
          ext ω; simp
        rw [heq]; exact hpair i j hij
      have := ae_iff.mpr hz
      filter_upwards [this] with ω hω _
      exact hω
  filter_upwards [hall] with ω hω i j hij
  by_contra hne
  exact hω i j hne hij

/-- **The uniform law on `[0,1]`** — Lebesgue measure conditioned to the unit interval — is a
concrete, atomless probability measure, grounding `ae_injective_of_atomless` for the
continuous-sample case of interest. -/
noncomputable def uniformOnUnitInterval : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_uniformOnUnitInterval :
    IsProbabilityMeasure uniformOnUnitInterval := by
  constructor
  unfold uniformOnUnitInterval
  rw [Measure.restrict_apply_univ]
  simp [Real.volume_Icc]

instance nullSingletonClass_uniformOnUnitInterval :
    NullSingletonClass uniformOnUnitInterval := by
  unfold uniformOnUnitInterval
  infer_instance

/-! ## Proposition 1.35's hitting-time event decomposition

The material below works pointwise for a fixed sample tuple `f : Fin n → ℝ` (representing
`X_1(ω),…,X_n(ω)` for a fixed `ω`); measurability/integration against `μ` is not needed for the
combinatorial content of Dudley's Claim itself. -/

/-- The `i`-th order statistic of `f` (0-indexed: `orderStat f 0` is Dudley's `X_(1)`,
`orderStat f i` is Dudley's `X_(i+1)`). -/
noncomputable def orderStat (f : Fin n → ℝ) (i : Fin n) : ℝ := f (Tuple.sort f i)

/-- The empirical CDF: the proportion of sample points `≤ t`. -/
noncomputable def empiricalCdf (f : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i => f i ≤ t)).card : ℝ) / (n : ℝ)

theorem orderStat_strictMono {f : Fin n → ℝ} (hf : Function.Injective f) :
    StrictMono (orderStat f) := by
  have hmono : Monotone (orderStat f) := Tuple.monotone_sort f
  have hinj : Function.Injective (orderStat f) := by
    intro i j hij
    have heq : f (Tuple.sort f i) = f (Tuple.sort f j) := hij
    exact (Tuple.sort f).injective (hf heq)
  exact hmono.strictMono_of_injective hinj

theorem card_filter_le_orderStat {f : Fin n → ℝ} (t : ℝ) :
    (Finset.univ.filter (fun i => f i ≤ t)).card
      = (Finset.univ.filter (fun i => orderStat f i ≤ t)).card := by
  apply Finset.card_bij (fun i _ => (Tuple.sort f).symm i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have heq : orderStat f ((Tuple.sort f).symm i) = f i := by simp [orderStat]
    rw [heq]; exact hi
  · intro i _ j _ hij
    exact (Tuple.sort f).symm.injective hij
  · intro i hi
    refine ⟨Tuple.sort f i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [orderStat] using hi
    · simp

/-- **The branch/rank characterization.** For any `t`, letting `c` be the number of order
statistics `≤ t`, we have `orderStat f k ≤ t ↔ (k:ℕ) < c` for every `k`. This is the general
fact underlying all the branch formulas: the set of sample points `≤ t` is exactly the `c`
smallest ones. -/
theorem orderStat_le_iff_lt_card {f : Fin n → ℝ} (hf : Function.Injective f) (t : ℝ) :
    ∀ k : Fin n, orderStat f k ≤ t
      ↔ (k : ℕ) < (Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)).card := by
  set S : Set (Fin n) := {k | orderStat f k ≤ t} with hSdef
  have hlower : IsLowerSet S := fun a b hab hb =>
    le_trans ((orderStat_strictMono hf).monotone hab) hb
  have hSFin : S = ↑(Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)) := by
    ext k; simp [hSdef]
  rcases hlower.eq_univ_or_Iio with hcase | ⟨a, hcase⟩
  · intro k
    have hcard : (Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)) = Finset.univ := by
      apply Finset.coe_injective
      rw [← hSFin, hcase]; simp
    rw [hcard, Finset.card_univ, Fintype.card_fin]
    have hkS : k ∈ S := hcase ▸ Set.mem_univ k
    exact ⟨fun _ => k.isLt, fun _ => hkS⟩
  · intro k
    have hFinset : (Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)) = Finset.Iio a := by
      apply Finset.coe_injective
      rw [← hSFin, hcase]; simp
    rw [hFinset, Fin.card_Iio]
    have hmem : k ∈ S ↔ k ∈ Set.Iio a := by rw [hcase]
    simp only [hSdef, Set.mem_ofPred_eq, Set.mem_Iio] at hmem
    exact hmem

/-- **Closed form for the empirical CDF at any point.** `empiricalCdf f t = c/n` where `c` is
the number of order statistics `≤ t`. -/
theorem empiricalCdf_eq_card (f : Fin n → ℝ) (t : ℝ) :
    empiricalCdf f t
      = ((Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)).card : ℝ) / (n : ℝ) := by
  unfold empiricalCdf
  rw [card_filter_le_orderStat]

/-- **The rank of `t`.** The number of order statistics `≤ t`, which determines
`empiricalCdf f t = rankAt f t / n`. -/
noncomputable def rankAt (f : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)).card

theorem orderStat_le_iff_lt_rank {f : Fin n → ℝ} (hf : Function.Injective f) (t : ℝ)
    (k : Fin n) : orderStat f k ≤ t ↔ (k : ℕ) < rankAt f t :=
  orderStat_le_iff_lt_card hf t k

open Classical in
/-- The "hitting time" `τₙ` of Massart/Dudley: the least `t ∈ [0,1]` with `t - Uₙ(t) = ε`, or
`2` if no such `t` exists. -/
noncomputable def levelCrossingTime (f : Fin n → ℝ) (ε : ℝ) : ℝ :=
  if _h : ∃ t ∈ Set.Icc (0 : ℝ) 1, t - empiricalCdf f t = ε
  then sInf {t ∈ Set.Icc (0 : ℝ) 1 | t - empiricalCdf f t = ε}
  else 2

/-- `hittingEvent f ε k` is Dudley's `A_{k+1}` (0-indexed here, so `hittingEvent f ε 0` is
Dudley's `A_1`). -/
def hittingEvent (f : Fin n → ℝ) (ε : ℝ) (k : Fin n) : Prop :=
  orderStat f k ≤ ε + (k : ℝ) / (n : ℝ)

/-- **Massart's Claim (Proposition 1.35's hitting-time event decomposition), forward
direction.** If the sample tuple `f` passes hitting-event checks `A'_0,…,A'_{m-1}` and fails
`A'_m`, then the hitting time `τₙ` equals exactly `ε + m/n`. This is the substantive combinatorial
content of Dudley's Claim (§1.5): the rank-counting squeeze shows `ε + m/n` both solves the
level-crossing equation `t - Uₙ(t) = ε` (via the exact rank computation) and is the *least* such
solution (via a contradiction argument ruling out any smaller solution). Unifies Dudley's two
cases (`m=0`: `{τₙ=ε} = A'_0ᶜ`; `m=1,…,J`: the general pattern) into one statement, since
`∀ k < 0, A' k` is vacuous. -/
theorem levelCrossingTime_eq_of_hittingEvent {f : Fin n → ℝ} (hf : Function.Injective f)
    (hn : 0 < n) (ε : ℝ) (hε0 : 0 < ε) (m : ℕ) (hm : m < n)
    (hmn : ε + (m : ℝ) / (n : ℝ) ≤ 1)
    (hB : ∀ k : Fin n, (k : ℕ) < m → hittingEvent f ε k)
    (hAc : ¬ hittingEvent f ε ⟨m, hm⟩) :
    levelCrossingTime f ε = ε + (m : ℝ) / (n : ℝ) := by
  set t0 : ℝ := ε + (m : ℝ) / (n : ℝ) with ht0def
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmn0 : (0:ℝ) ≤ (m:ℝ)/(n:ℝ) := div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)
  have ht0mem : t0 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hmn⟩
  have hrank_t0 : rankAt f t0 = m := by
    have hset : Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t0)
        = Finset.univ.filter (fun k : Fin n => (k : ℕ) < m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk
        by_contra hcon
        push Not at hcon
        have hAcm : orderStat f ⟨m, hm⟩ ≤ orderStat f k :=
          (orderStat_strictMono hf).monotone (by simp only [Fin.le_def]; omega)
        exact hAc (le_trans hAcm hk)
      · intro hk
        have hthis := hB k hk
        unfold hittingEvent at hthis
        calc orderStat f k ≤ ε + (k : ℝ) / (n : ℝ) := hthis
          _ ≤ t0 := by
            rw [ht0def]
            have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.le
            gcongr
    unfold rankAt
    rw [hset]
    rw [show (Finset.univ.filter (fun k : Fin n => (k : ℕ) < m))
        = Finset.Iio (⟨m, hm⟩ : Fin n) from by ext k; simp [Fin.lt_def]]
    rw [Fin.card_Iio]
  have hcdf_t0 : empiricalCdf f t0 = (m : ℝ) / (n : ℝ) := by
    rw [empiricalCdf_eq_card, ← hrank_t0]; rfl
  have hsolves : t0 - empiricalCdf f t0 = ε := by rw [hcdf_t0, ht0def]; ring
  have hnonempty : ∃ t ∈ Set.Icc (0 : ℝ) 1, t - empiricalCdf f t = ε := ⟨t0, ht0mem, hsolves⟩
  have hlb : ∀ t ∈ Set.Icc (0:ℝ) 1, t - empiricalCdf f t = ε → t0 ≤ t := by
    intro t ht heq
    by_contra hcon
    push Not at hcon
    have hcdf_t : empiricalCdf f t = ((rankAt f t : ℕ) : ℝ) / (n : ℝ) := by
      rw [empiricalCdf_eq_card]; rfl
    have hreq : ((rankAt f t : ℕ) : ℝ) / (n : ℝ) = t - ε := by
      rw [← hcdf_t]; linarith [heq]
    have hrlt : (rankAt f t : ℝ) < (m : ℝ) := by
      have heqn : ((rankAt f t : ℕ):ℝ) = (n:ℝ) * (t - ε) := by
        field_simp at hreq; linarith [hreq]
      rw [heqn]
      have hlt1 : t - ε < (m:ℝ)/(n:ℝ) := by rw [ht0def] at hcon; linarith
      have h2 : (n:ℝ) * (t-ε) < (n:ℝ) * ((m:ℝ)/(n:ℝ)) := by
        apply mul_lt_mul_of_pos_left hlt1
        exact_mod_cast hn
      rwa [mul_div_cancel₀ _ hn0] at h2
    have hrltm : rankAt f t < m := by exact_mod_cast hrlt
    have hrltn : rankAt f t < n := lt_trans hrltm hm
    have hgt : t < orderStat f ⟨rankAt f t, hrltn⟩ := by
      by_contra hcon2
      push Not at hcon2
      have hle2 := (orderStat_le_iff_lt_rank hf t ⟨rankAt f t, hrltn⟩).mp hcon2
      simp at hle2
    have hle : orderStat f ⟨rankAt f t, hrltn⟩ ≤ ε + ((rankAt f t : ℕ) : ℝ) / (n : ℝ) := by
      have hthis := hB ⟨rankAt f t, hrltn⟩ hrltm
      unfold hittingEvent at hthis
      exact hthis
    rw [hreq] at hle
    exact absurd (lt_of_lt_of_le hgt hle) (by linarith)
  have hisleast : IsLeast {t ∈ Set.Icc (0 : ℝ) 1 | t - empiricalCdf f t = ε} t0 :=
    ⟨⟨ht0mem, hsolves⟩, fun t ht => hlb t ht.1 ht.2⟩
  unfold levelCrossingTime
  rw [dite_eq_left hnonempty]
  exact hisleast.csInf_eq

/-- **Massart's Claim, converse direction.** If `τₙ = ε + m/n` (and some index in range fails
its hitting-event check — the generic/non-degenerate case, guaranteed in Massart's actual usage
by `D_n^- > λ`), then `f` passes hitting-event checks `A'_0,…,A'_{m-1}` and fails `A'_m`. Combined
with the forward direction, this gives the full iff Dudley's Claim asserts. The proof needs no
finiteness/attained-infimum argument: it finds the *least* failing index `m₀` (via
`Finset.min'`), applies the forward direction to show `τₙ = ε + m₀/n`, then uses injectivity of
`r ↦ ε + r/n` (given `hypothesis heq : τₙ = ε + m/n`) to conclude `m₀ = m`. -/
theorem hittingEvent_of_levelCrossingTime {f : Fin n → ℝ} (hf : Function.Injective f)
    (hn : 0 < n) (ε : ℝ) (hε0 : 0 < ε) (m : ℕ) (hm : m < n)
    (hbound : ε + ((n : ℝ) - 1) / (n : ℝ) ≤ 1)
    (hex : ∃ k : Fin n, ¬ hittingEvent f ε k)
    (heq : levelCrossingTime f ε = ε + (m : ℝ) / (n : ℝ)) :
    (∀ k : Fin n, (k : ℕ) < m → hittingEvent f ε k) ∧ ¬ hittingEvent f ε ⟨m, hm⟩ := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter (fun k => ¬ hittingEvent f ε k) with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, by simp [hSdef, hk]⟩
  set m0 : Fin n := S.min' hSne with hm0def
  have hm0mem : m0 ∈ S := S.min'_mem hSne
  have hm0fail : ¬ hittingEvent f ε m0 := by
    have hmem := hm0mem
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hm0min : ∀ k : Fin n, (k : ℕ) < (m0 : ℕ) → hittingEvent f ε k := by
    intro k hk
    by_contra hcon
    have hkS : k ∈ S := by simp [hSdef, hcon]
    have hle := S.min'_le k hkS
    rw [← hm0def] at hle
    have hle' : (m0 : ℕ) ≤ (k : ℕ) := hle
    omega
  have hbound_m0 : ε + ((m0 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    have hle : ((m0 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have hlt := m0.isLt
      have hle' : (m0 : ℕ) ≤ n - 1 := by omega
      calc ((m0 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle'
        _ = (n : ℝ) - 1 := by
          have h1n : (1:ℕ) ≤ n := hn
          push_cast [Nat.cast_sub h1n]
          ring
    have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
    have hdiv : ((m0 : ℕ):ℝ) / (n:ℝ) ≤ ((n:ℝ)-1)/(n:ℝ) := by
      apply div_le_div_of_nonneg_right hle hn0
    linarith [hbound, hdiv]
  have hforward := levelCrossingTime_eq_of_hittingEvent hf hn ε hε0 (m0 : ℕ) m0.isLt
    hbound_m0 hm0min (by simpa using hm0fail)
  rw [heq] at hforward
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmeq : m = (m0 : ℕ) := by
    have hdiveq : (m : ℝ) / (n : ℝ) = ((m0 : ℕ) : ℝ) / (n : ℝ) := by linarith [hforward]
    have hmeqR : (m : ℝ) = ((m0 : ℕ) : ℝ) := by
      field_simp at hdiveq
      linarith [hdiveq]
    exact_mod_cast hmeqR
  subst hmeq
  exact ⟨hm0min, by simpa using hm0fail⟩

/-- **Massart's Claim (Proposition 1.35's hitting-time event decomposition), full iff.**
Combines both directions: `τₙ = ε+m/n` exactly characterizes the hitting-event pattern
`A'_0,…,A'_{m-1}` pass, `A'_m` fails — Dudley's Claim in full. -/
theorem levelCrossingTime_eq_iff {f : Fin n → ℝ} (hf : Function.Injective f)
    (hn : 0 < n) (ε : ℝ) (hε0 : 0 < ε) (m : ℕ) (hm : m < n)
    (hmn : ε + (m : ℝ) / (n : ℝ) ≤ 1)
    (hbound : ε + ((n : ℝ) - 1) / (n : ℝ) ≤ 1)
    (hex : ∃ k : Fin n, ¬ hittingEvent f ε k) :
    levelCrossingTime f ε = ε + (m : ℝ) / (n : ℝ)
      ↔ (∀ k : Fin n, (k : ℕ) < m → hittingEvent f ε k) ∧ ¬ hittingEvent f ε ⟨m, hm⟩ :=
  ⟨hittingEvent_of_levelCrossingTime hf hn ε hε0 m hm hbound hex,
    fun ⟨hB, hAc⟩ => levelCrossingTime_eq_of_hittingEvent hf hn ε hε0 m hm hmn hB hAc⟩

end SteinGate
