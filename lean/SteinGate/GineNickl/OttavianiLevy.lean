/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The one-sided finite Lévy/Ottaviani maximal inequality

**Main result.** For `X : ℕ → Ω → ℝ` mutually independent, each individually symmetric
(`μ.map (X i) = μ.map (fun ω => -(X i ω))`), partial sums `S j ω := ∑_{i<j} X i ω`, and any
`t : ℝ`, `n : ℕ`:
```
  P(∃ k ≤ n, S k ≥ t) ≤ 2 · P(S n ≥ t).
```
This is the classical Lévy maximal inequality (the one-sided form of Ottaviani's inequality)
for a finite sum of independent symmetric terms — `levy_maximal_inequality` below.

**Why this file exists.** `lean/SteinGate/BRACKET_RESIDUAL_ANDERSON.md`'s diagnosis of M4's
`BracketResidualHypothesis` found that Anderson's lemma alone cannot discharge it: the honest
route needs (i) a Lévy/Ottaviani-type maximal inequality plus (ii) a recursive dyadic
bracket-splitting argument (Ossiander's Lemma 2.1), and Mathlib has neither. This file supplies
(i) as freestanding, reusable machinery — the note's own recommended next step. Mathlib has no
Anderson's lemma, no Rademacher-symmetrization comparison, and no Lévy/Ottaviani maximal
inequality anywhere (checked in that session); this is a from-scratch construction.

**Proof route (the classical first-passage/reflection argument, formalized directly — no
stopping-time library needed since the index range is finite).**
1. `sum_symm_of_iIndepFun_symm` — a finite sum of independent symmetric real random variables is
   itself symmetric: identify the joint law of `(X i)_{i∈T}` with that of `(-X i)_{i∈T}` via
   `iIndepFun_iff_map_fun_eq_pi_map` (both factor as the same `Measure.pi` of marginals, since
   each marginal is symmetric), then push forward by the (measurable) sum map.
2. `prob_nonneg_ge_half` — a symmetric real random variable satisfies `P(Y ≥ 0) ≥ 1/2`: `{Y≥0}`
   and `{Y≤0}` cover `Ω`, symmetry forces their measures equal, so each is `≥ 1/2`.
3. `psi`/`measurable_psi`/`psi_eq_partial_sum` — a finite-dimensional "partial sum up to index
   `j`, computed from the tuple restricted to `range k`" functional, used to re-express the
   first-hitting-time event as an explicit preimage of a finite tuple map.
4. `indepSet_of_preimage` — reusable helper: if `S, T` are disjoint finite index sets and
   `(X i)` mutually independent, any set determined by `(X i)_{i∈S}` is independent of any
   measurable function of `(X i)_{i∈T}` (via `iIndepFun.indepFun_finset` + `IndepFun.comp`).
5. `indep_firstHit_futureIncrement` — the key independence fact: the "first hit at index `k`"
   event (`Set.disjointed B k`, Mathlib's off-the-shelf first-difference construction, avoiding
   any bespoke `Nat.find`/decidability bookkeeping) is independent of the "future increment"
   `S n − S k`, since the former depends only on `X 0,…,X_{k-1}` (built as an explicit preimage
   via step 3) and the latter only on `X_k,…,X_{n-1}`.
6. `levy_maximal_inequality` — assembles everything: disjointify the union of hitting events via
   `Set.disjointed` (Mathlib's `biUnion_range_succ_disjointed` + `partialSups_eq_biUnion_range`
   give the union identity for free); for each `k`, symmetry + independence give
   `P(A_k) ≤ 2·P(A_k ∩ {S_n≥t})` (steps 2+5); since the `A_k` are pairwise disjoint, summing and
   using `A_k ∩ {S_n≥t} ⊆ B_n` for all `k` gives the final bound.

**Reference.** P. Lévy's maximal inequality for symmetric sums (see e.g. Massart's own citation
route, or any standard probability text); the two-sided/general form is classically due to
Ottaviani. This file proves the one-sided form directly needed for the bracket-residual chain.
-/
import Mathlib

namespace SteinGate

open MeasureTheory ProbabilityTheory Set Finset

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ## Step 2: symmetric real random variables are at least as likely nonnegative as negative -/

/-- **A symmetric real random variable is at least as likely to be nonnegative as negative**:
`μ{Y ≥ 0} ≥ 1/2`. The elementary partition argument: `{Y≥0}` and `{Y≤0}` cover `Ω` and intersect
exactly in `{Y=0}`, while symmetry (`map Y μ = map (-Y) μ`) forces `μ{Y≥0} = μ{Y≤0}`. -/
theorem prob_nonneg_ge_half {Y : Ω → ℝ} (hYm : Measurable Y)
    (hsym : μ.map Y = μ.map (fun ω => -(Y ω))) :
    (1:ℝ)/2 ≤ μ.real {ω | 0 ≤ Y ω} := by
  have heq : μ.real {ω | 0 ≤ Y ω} = μ.real {ω | Y ω ≤ 0} := by
    have h1 : {ω | 0 ≤ Y ω} = Y ⁻¹' (Set.Ici 0) := rfl
    have h2 : {ω | Y ω ≤ 0} = (fun ω => -(Y ω)) ⁻¹' (Set.Ici 0) := by ext ω; simp
    have e1 : μ.real (Y ⁻¹' (Set.Ici 0)) = (μ.map Y).real (Set.Ici 0) := by
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hYm.aemeasurable measurableSet_Ici]
    have hYm' : Measurable (fun ω => -(Y ω)) := hYm.neg
    have e2 : μ.real ((fun ω => -(Y ω)) ⁻¹' (Set.Ici 0))
        = (μ.map (fun ω => -(Y ω))).real (Set.Ici 0) := by
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hYm'.aemeasurable measurableSet_Ici]
    rw [h1, h2, e1, e2, hsym]
  have hcover : {ω | 0 ≤ Y ω} ∪ {ω | Y ω ≤ 0} = Set.univ := by ext ω; simp [le_total]
  have hcard : μ.real ({ω | 0 ≤ Y ω} ∪ {ω | Y ω ≤ 0}) ≤
      μ.real {ω | 0 ≤ Y ω} + μ.real {ω | Y ω ≤ 0} := measureReal_union_le _ _
  rw [hcover, probReal_univ] at hcard
  rw [heq] at hcard ⊢
  linarith

/-! ## Step 1: a finite sum of independent symmetric random variables is symmetric -/

omit [IsProbabilityMeasure μ] in
/-- **A finite sum of independent symmetric real random variables is itself symmetric.** -/
theorem sum_symm_of_iIndepFun_symm {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_sym : ∀ i, μ.map (X i) = μ.map (fun ω => -(X i ω)))
    (T : Finset ℕ) :
    μ.map (fun ω => ∑ i ∈ T, X i ω) = μ.map (fun ω => -(∑ i ∈ T, X i ω)) := by
  classical
  have hrestrict : iIndepFun (T.restrict X) μ := hX_indep.restrict T
  have hrestrict_meas : ∀ i : T, Measurable (T.restrict X i) := fun i => hX_meas i.1
  have hjoint1 : μ.map (fun ω (i : T) => T.restrict X i ω)
      = Measure.pi (fun i : T => μ.map (T.restrict X i)) :=
    iIndepFun.map_fun_eq_pi_map (fun i => (hrestrict_meas i).aemeasurable) hrestrict
  have hneg_indep : iIndepFun (fun i : T => (fun y : ℝ => -y) ∘ T.restrict X i) μ :=
    hrestrict.comp (fun _ => (fun y : ℝ => -y)) (fun _ => measurable_neg)
  have hneg_meas : ∀ i : T, Measurable ((fun y : ℝ => -y) ∘ T.restrict X i) :=
    fun i => measurable_neg.comp (hrestrict_meas i)
  have hjoint2 : μ.map (fun ω (i : T) => ((fun y : ℝ => -y) ∘ T.restrict X i) ω)
      = Measure.pi (fun i : T => μ.map ((fun y : ℝ => -y) ∘ T.restrict X i)) :=
    iIndepFun.map_fun_eq_pi_map (fun i => (hneg_meas i).aemeasurable) hneg_indep
  have hpi_eq : (fun i : T => μ.map (T.restrict X i))
      = (fun i : T => μ.map ((fun y : ℝ => -y) ∘ T.restrict X i)) := by
    funext i
    have : (fun y : ℝ => -y) ∘ T.restrict X i = fun ω => -(T.restrict X i ω) := rfl
    rw [this]; exact hX_sym i.1
  have hjoint_eq : μ.map (fun ω (i : T) => T.restrict X i ω)
      = μ.map (fun ω (i : T) => -(T.restrict X i ω)) := by
    rw [hjoint1, hpi_eq, ← hjoint2]; rfl
  have hsum_meas : Measurable (fun v : T → ℝ => ∑ i, v i) := by fun_prop
  have hmap_sum := congrArg (Measure.map (fun v : T → ℝ => ∑ i, v i)) hjoint_eq
  rw [Measure.map_map hsum_meas (by fun_prop), Measure.map_map hsum_meas (by fun_prop)] at hmap_sum
  have hlhs : (fun v : T → ℝ => ∑ i, v i) ∘ (fun ω (i : T) => T.restrict X i ω)
      = fun ω => ∑ i ∈ T, X i ω := by
    funext ω
    simp only [Function.comp, Finset.restrict]
    exact Finset.sum_attach T (fun i => X i ω)
  have hrhs : (fun v : T → ℝ => ∑ i, v i) ∘ (fun ω (i : T) => -(T.restrict X i ω))
      = fun ω => -(∑ i ∈ T, X i ω) := by
    funext ω
    simp only [Function.comp, Finset.restrict, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_attach T (fun i => X i ω)
  rwa [hlhs, hrhs] at hmap_sum

/-! ## Step 3: the finite-tuple partial-sum functional -/

/-- The "partial sum up to index `j`, computed from the tuple restricted to `range k`"
functional (agrees with the true partial sum `S j` whenever `j ≤ k`). -/
def psi (k j : ℕ) (v : ↥(Finset.range k) → ℝ) : ℝ :=
  ∑ i : ↥(Finset.range k), (if (i:ℕ) < j then v i else 0)

theorem measurable_psi (k j : ℕ) : Measurable (psi k j) := by
  unfold psi; apply Finset.measurable_sum; intro i _; split_ifs <;> fun_prop

omit [MeasurableSpace Ω] in
theorem psi_eq_partial_sum {X : ℕ → Ω → ℝ} (k j : ℕ) (hjk : j ≤ k) (ω : Ω) :
    psi k j (fun i : ↥(Finset.range k) => X i ω) = ∑ i ∈ Finset.range j, X i ω := by
  simp only [psi]
  rw [Finset.univ_eq_attach,
    Finset.sum_attach (Finset.range k) (fun i => if i < j then X i ω else 0),
    ← Finset.sum_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-! ## Step 4: reusable independence-of-preimages helper -/

/-- **Reusable independence-of-preimages helper**: if `S, T` are disjoint finite index sets and
`(X i)` is a mutually independent family, then any set determined purely by `(X i)_{i∈S}` is
independent of any set determined purely by a measurable function of `(X i)_{i∈T}`. -/
theorem indepSet_of_preimage {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) {S T : Finset ℕ} (hST : Disjoint S T)
    {W : Set (S → ℝ)} (hW : MeasurableSet W) {h : (T → ℝ) → ℝ} (hh : Measurable h)
    {s : Set ℝ} (hs : MeasurableSet s) :
    IndepSet ((fun ω (i : S) => X i ω) ⁻¹' W) ((h ∘ (fun ω (i : T) => X i ω)) ⁻¹' s) μ := by
  have hbase : IndepFun (fun ω (i : S) => X i ω) (fun ω (i : T) => X i ω) μ :=
    hX_indep.indepFun_finset S T hST hX_meas
  have hcomp : IndepFun (id ∘ (fun ω (i : S) => X i ω)) (h ∘ (fun ω (i : T) => X i ω)) μ :=
    hbase.comp measurable_id hh
  have hSmeas : Measurable (fun ω (i : S) => X i ω) := by fun_prop
  have hTmeas : Measurable (h ∘ (fun ω (i : T) => X i ω)) := hh.comp (by fun_prop)
  rw [Function.id_comp] at hcomp
  exact (indepFun_iff_indepSet_preimage hSmeas hTmeas).mp hcomp W s hW hs

/-! ## Step 5: the first-hit/future-increment independence fact -/

/-- For `k ≤ n`, the "first hit at index `k`" event (`Set.disjointed B k`, where
`B j = {t ≤ S j}`) is independent of the "future increment" `S n − S k`. This is the key
independence fact the Lévy/Ottaviani maximal-inequality argument needs: the former only depends
on `X 0, …, X_{k-1}`, while the latter only depends on `X_k, …, X_{n-1}`. -/
theorem indep_firstHit_futureIncrement
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (t : ℝ) (n k : ℕ) (_hk : k ≤ n) :
    IndepSet (disjointed (fun j => {ω | t ≤ ∑ i ∈ Finset.range j, X i ω}) k)
      {ω | 0 ≤ ∑ i ∈ Finset.range n \ Finset.range k, X i ω} μ := by
  set B : ℕ → Set Ω := fun j => {ω | t ≤ ∑ i ∈ Finset.range j, X i ω} with hBdef
  set S : Finset ℕ := Finset.range k with hSdef
  set T : Finset ℕ := Finset.range n \ Finset.range k with hTdef
  have hST : Disjoint S T := by rw [hSdef, hTdef]; exact Finset.disjoint_sdiff
  set F : Ω → (S → ℝ) := fun ω i => X i ω with hFdef
  set W : Set (S → ℝ) :=
    {v | t ≤ psi k k v} ∩ ⋂ j ∈ Finset.range k, {v | t ≤ psi k j v}ᶜ with hWdef
  have hWmeas : MeasurableSet W := by
    rw [hWdef]
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const (measurable_psi k k)
    · apply Finset.measurableSet_biInter
      intro j _
      exact (measurableSet_le measurable_const (measurable_psi k j)).compl
  have hAeq : disjointed B k = F ⁻¹' W := by
    rw [disjointed_eq_inter_compl]
    ext ω
    simp only [hWdef, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_iInter, Finset.mem_range, hFdef, hBdef]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rwa [psi_eq_partial_sum k k le_rfl]
      · intro j hj hcontra
        exact (h2 j hj) (by rwa [psi_eq_partial_sum k j hj.le] at hcontra)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rwa [psi_eq_partial_sum k k le_rfl] at h1
      · intro j hj hcontra
        exact (h2 j hj) (by rwa [psi_eq_partial_sum k j hj.le])
  have hkey := indepSet_of_preimage (S := S) (T := T) hX_indep hX_meas hST hWmeas
    (h := fun v : T → ℝ => ∑ i, v i) (by fun_prop) (s := Set.Ici 0) measurableSet_Ici
  rw [hAeq]
  convert hkey using 2
  ext ω
  change 0 ≤ ∑ x ∈ Finset.range n \ Finset.range k, X x ω ↔ 0 ≤ ∑ i ∈ T.attach, X (↑i) ω
  rw [hTdef, Finset.sum_attach (Finset.range n \ Finset.range k) (fun i => X i ω)]

/-! ## Step 6: the main theorem -/

/-- **The one-sided finite Lévy/Ottaviani maximal inequality.** For `X : ℕ → Ω → ℝ` mutually
independent, each individually symmetric, and partial sums `S j ω := ∑_{i<j} X i ω`:
`P(∃ k ≤ n, S k ≥ t) ≤ 2 · P(S n ≥ t)`. -/
theorem levy_maximal_inequality {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_sym : ∀ i, μ.map (X i) = μ.map (fun ω => -(X i ω)))
    (t : ℝ) (n : ℕ) :
    μ.real {ω | ∃ k ∈ Finset.range (n+1), t ≤ ∑ i ∈ Finset.range k, X i ω}
      ≤ 2 * μ.real {ω | t ≤ ∑ i ∈ Finset.range n, X i ω} := by
  classical
  set B : ℕ → Set Ω := fun j => {ω | t ≤ ∑ i ∈ Finset.range j, X i ω} with hBdef
  have hunion_eq : {ω | ∃ k ∈ Finset.range (n+1), t ≤ ∑ i ∈ Finset.range k, X i ω}
      = ⋃ k ∈ Finset.range (n+1), B k := by
    ext ω; simp [hBdef]
  have hdisj_eq : (⋃ k ∈ Finset.range (n+1), disjointed B k) = ⋃ k ∈ Finset.range (n+1), B k :=
    (biUnion_range_succ_disjointed B n).trans (partialSups_eq_biUnion_range B n)
  have hBmeas : ∀ j, MeasurableSet (B j) := fun j =>
    measurableSet_le measurable_const (by fun_prop)
  have hAmeas : ∀ k, MeasurableSet (disjointed B k) := fun k => by
    rw [disjointed_eq_inter_compl]
    exact (hBmeas k).inter (MeasurableSet.biInter (Set.to_countable _)
      fun j _ => (hBmeas j).compl)
  have hAdisj : (Finset.range (n+1) : Set ℕ).PairwiseDisjoint (disjointed B) :=
    fun _ _ _ _ hij => disjoint_disjointed B hij
  -- per-k bound: symmetry + independence give μ(A_k) ≤ 2·μ(A_k ∩ B_n)
  have hperk : ∀ k ∈ Finset.range (n+1),
      μ.real (disjointed B k) ≤ 2 * μ.real (disjointed B k ∩ B n) := by
    intro k hk
    have hkn : k ≤ n := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set Y : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n \ Finset.range k, X i ω with hYdef
    have hYmeas : Measurable Y := by fun_prop
    have hYsym : μ.map Y = μ.map (fun ω => -(Y ω)) :=
      sum_symm_of_iIndepFun_symm hX_indep hX_meas hX_sym (Finset.range n \ Finset.range k)
    have hhalf : (1:ℝ)/2 ≤ μ.real {ω | 0 ≤ Y ω} := prob_nonneg_ge_half hYmeas hYsym
    have hindep : IndepSet (disjointed B k) {ω | 0 ≤ Y ω} μ :=
      indep_firstHit_futureIncrement hX_indep hX_meas t n k hkn
    have hsub : disjointed B k ∩ {ω | 0 ≤ Y ω} ⊆ B n := by
      intro ω hω
      obtain ⟨hωA, hωY⟩ := hω
      have h1 : t ≤ ∑ i ∈ Finset.range k, X i ω := disjointed_subset B k hωA
      have h2 : (0:ℝ) ≤ Y ω := hωY
      have hsub_range : Finset.range k ⊆ Finset.range n :=
        Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (by omega))
      have h3 : ∑ i ∈ Finset.range k, X i ω + ∑ i ∈ Finset.range n \ Finset.range k, X i ω
          = ∑ i ∈ Finset.range n, X i ω := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        exact Finset.union_sdiff_of_subset hsub_range
      simp only [hBdef, Set.mem_ofPred_eq]
      rw [hYdef] at h2
      linarith [h3, h2, h1]
    have hmul : μ.real (disjointed B k ∩ {ω | 0 ≤ Y ω})
        = μ.real (disjointed B k) * μ.real {ω | 0 ≤ Y ω} := by
      have := hindep.measure_inter_eq_mul
      rw [Measure.real, Measure.real, Measure.real, this, ENNReal.toReal_mul]
    have hfin1 : μ.real (disjointed B k) ≤ 2 * μ.real (disjointed B k ∩ {ω | 0 ≤ Y ω}) := by
      rw [hmul]
      have hnn : (0:ℝ) ≤ μ.real (disjointed B k) := measureReal_nonneg
      nlinarith [hhalf, hnn]
    have hmono : μ.real (disjointed B k ∩ {ω | 0 ≤ Y ω}) ≤ μ.real (disjointed B k ∩ B n) := by
      apply measureReal_mono _ (measure_ne_top μ _)
      intro ω hω
      exact ⟨hω.1, hsub hω⟩
    linarith [hfin1, hmono]
  -- assemble via disjointness
  have hsum1 : μ.real (⋃ k ∈ Finset.range (n+1), disjointed B k)
      ≤ ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k) := by
    apply measureReal_biUnion_finset_le
  have hsum2 : ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k)
      ≤ ∑ k ∈ Finset.range (n+1), 2 * μ.real (disjointed B k ∩ B n) :=
    Finset.sum_le_sum hperk
  have hAn_disj : (Finset.range (n+1) : Set ℕ).PairwiseDisjoint (fun k => disjointed B k ∩ B n) :=
    fun i hi j hj hij => (hAdisj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hsum3 : ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k ∩ B n)
      = μ.real (⋃ k ∈ Finset.range (n+1), (disjointed B k ∩ B n)) := by
    rw [measureReal_biUnion_finset hAn_disj (fun k _ => (hAmeas k).inter (hBmeas n))]
  have hsub2 : (⋃ k ∈ Finset.range (n+1), (disjointed B k ∩ B n)) ⊆ B n := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨k, _, hωk⟩ := hω
    exact hωk.2
  have hfinal : μ.real (⋃ k ∈ Finset.range (n+1), (disjointed B k ∩ B n)) ≤ μ.real (B n) :=
    measureReal_mono hsub2
  calc μ.real {ω | ∃ k ∈ Finset.range (n+1), t ≤ ∑ i ∈ Finset.range k, X i ω}
      = μ.real (⋃ k ∈ Finset.range (n+1), B k) := by rw [hunion_eq]
    _ = μ.real (⋃ k ∈ Finset.range (n+1), disjointed B k) := by rw [hdisj_eq]
    _ ≤ ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k) := hsum1
    _ ≤ ∑ k ∈ Finset.range (n+1), 2 * μ.real (disjointed B k ∩ B n) := hsum2
    _ = 2 * ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k ∩ B n) := by rw [Finset.mul_sum]
    _ = 2 * μ.real (⋃ k ∈ Finset.range (n+1), (disjointed B k ∩ B n)) := by rw [hsum3]
    _ ≤ 2 * μ.real (B n) := by linarith [hfinal]

/-! ## Strict and two-sided forms

`BracketResidualHypothesis` needs a *strict* inequality (`η < |·|`); the theorems above use
`≤`. This block gives the strict one-sided form (near-identical proof, `<` throughout) and
the two-sided form (via applying the strict one-sided form to both `X` and `-X`, using
`{t<|x|} = {t<x} ∪ {t<-x}` — disjoint for `t≥0`). Constant stays `2`, not `4`: the union
bound `P(A)+P(B) ≤ 2P(C)+2P(D)` collapses to `2P(C∪D) = 2P(t<|S_n|)` exactly, since
`{t<S_n}` and `{t<-S_n}` are themselves disjoint for `t≥0`.
-/

/-- Strict-inequality first-hit/future-increment independence (mirrors
`indep_firstHit_futureIncrement`, with `<` instead of `≤`). -/
theorem indep_firstHit_futureIncrement_strict
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (t : ℝ) (n k : ℕ) (_hk : k ≤ n) :
    IndepSet (disjointed (fun j => {ω | t < ∑ i ∈ Finset.range j, X i ω}) k)
      {ω | 0 ≤ ∑ i ∈ Finset.range n \ Finset.range k, X i ω} μ := by
  set B : ℕ → Set Ω := fun j => {ω | t < ∑ i ∈ Finset.range j, X i ω} with hBdef
  set S : Finset ℕ := Finset.range k with hSdef
  set T : Finset ℕ := Finset.range n \ Finset.range k with hTdef
  have hST : Disjoint S T := by rw [hSdef, hTdef]; exact Finset.disjoint_sdiff
  set F : Ω → (S → ℝ) := fun ω i => X i ω with hFdef
  set W : Set (S → ℝ) :=
    {v | t < psi k k v} ∩ ⋂ j ∈ Finset.range k, {v | t < psi k j v}ᶜ with hWdef
  have hWmeas : MeasurableSet W := by
    rw [hWdef]
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_const (measurable_psi k k)
    · apply Finset.measurableSet_biInter
      intro j _
      exact (measurableSet_lt measurable_const (measurable_psi k j)).compl
  have hAeq : disjointed B k = F ⁻¹' W := by
    rw [disjointed_eq_inter_compl]
    ext ω
    simp only [hWdef, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_iInter, Finset.mem_range, hFdef, hBdef]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rwa [psi_eq_partial_sum k k le_rfl]
      · intro j hj hcontra
        exact (h2 j hj) (by rwa [psi_eq_partial_sum k j hj.le] at hcontra)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rwa [psi_eq_partial_sum k k le_rfl] at h1
      · intro j hj hcontra
        exact (h2 j hj) (by rwa [psi_eq_partial_sum k j hj.le])
  have hkey := indepSet_of_preimage (S := S) (T := T) hX_indep hX_meas hST hWmeas
    (h := fun v : T → ℝ => ∑ i, v i) (by fun_prop) (s := Set.Ici 0) measurableSet_Ici
  rw [hAeq]
  convert hkey using 2
  ext ω
  change 0 ≤ ∑ x ∈ Finset.range n \ Finset.range k, X x ω ↔ 0 ≤ ∑ i ∈ T.attach, X (↑i) ω
  rw [hTdef, Finset.sum_attach (Finset.range n \ Finset.range k) (fun i => X i ω)]

/-- **One-sided finite Lévy/Ottaviani maximal inequality, strict form.** -/
theorem levy_maximal_inequality_strict {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_sym : ∀ i, μ.map (X i) = μ.map (fun ω => -(X i ω)))
    (t : ℝ) (n : ℕ) :
    μ.real {ω | ∃ k ∈ Finset.range (n+1), t < ∑ i ∈ Finset.range k, X i ω}
      ≤ 2 * μ.real {ω | t < ∑ i ∈ Finset.range n, X i ω} := by
  classical
  set B : ℕ → Set Ω := fun j => {ω | t < ∑ i ∈ Finset.range j, X i ω} with hBdef
  have hunion_eq : {ω | ∃ k ∈ Finset.range (n+1), t < ∑ i ∈ Finset.range k, X i ω}
      = ⋃ k ∈ Finset.range (n+1), B k := by
    ext ω; simp [hBdef]
  have hdisj_eq : (⋃ k ∈ Finset.range (n+1), disjointed B k) = ⋃ k ∈ Finset.range (n+1), B k :=
    (biUnion_range_succ_disjointed B n).trans (partialSups_eq_biUnion_range B n)
  have hBmeas : ∀ j, MeasurableSet (B j) := fun j =>
    measurableSet_lt measurable_const (by fun_prop)
  have hAmeas : ∀ k, MeasurableSet (disjointed B k) := fun k => by
    rw [disjointed_eq_inter_compl]
    exact (hBmeas k).inter (MeasurableSet.biInter (Set.to_countable _)
      fun j _ => (hBmeas j).compl)
  have hAdisj : (Finset.range (n+1) : Set ℕ).PairwiseDisjoint (disjointed B) :=
    fun _ _ _ _ hij => disjoint_disjointed B hij
  have hperk : ∀ k ∈ Finset.range (n+1),
      μ.real (disjointed B k) ≤ 2 * μ.real (disjointed B k ∩ B n) := by
    intro k hk
    have hkn : k ≤ n := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set Y : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n \ Finset.range k, X i ω with hYdef
    have hYmeas : Measurable Y := by fun_prop
    have hYsym : μ.map Y = μ.map (fun ω => -(Y ω)) :=
      sum_symm_of_iIndepFun_symm hX_indep hX_meas hX_sym (Finset.range n \ Finset.range k)
    have hhalf : (1:ℝ)/2 ≤ μ.real {ω | 0 ≤ Y ω} := prob_nonneg_ge_half hYmeas hYsym
    have hindep : IndepSet (disjointed B k) {ω | 0 ≤ Y ω} μ :=
      indep_firstHit_futureIncrement_strict hX_indep hX_meas t n k hkn
    have hsub : disjointed B k ∩ {ω | 0 ≤ Y ω} ⊆ B n := by
      intro ω hω
      obtain ⟨hωA, hωY⟩ := hω
      have h1 : t < ∑ i ∈ Finset.range k, X i ω := disjointed_subset B k hωA
      have h2 : (0:ℝ) ≤ Y ω := hωY
      have hsub_range : Finset.range k ⊆ Finset.range n :=
        Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (by omega))
      have h3 : ∑ i ∈ Finset.range k, X i ω + ∑ i ∈ Finset.range n \ Finset.range k, X i ω
          = ∑ i ∈ Finset.range n, X i ω := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        exact Finset.union_sdiff_of_subset hsub_range
      simp only [hBdef, Set.mem_ofPred_eq]
      rw [hYdef] at h2
      linarith [h3, h2, h1]
    have hmul : μ.real (disjointed B k ∩ {ω | 0 ≤ Y ω})
        = μ.real (disjointed B k) * μ.real {ω | 0 ≤ Y ω} := by
      have := hindep.measure_inter_eq_mul
      rw [Measure.real, Measure.real, Measure.real, this, ENNReal.toReal_mul]
    have hfin1 : μ.real (disjointed B k) ≤ 2 * μ.real (disjointed B k ∩ {ω | 0 ≤ Y ω}) := by
      rw [hmul]
      have hnn : (0:ℝ) ≤ μ.real (disjointed B k) := measureReal_nonneg
      nlinarith [hhalf, hnn]
    have hmono : μ.real (disjointed B k ∩ {ω | 0 ≤ Y ω}) ≤ μ.real (disjointed B k ∩ B n) := by
      apply measureReal_mono _ (measure_ne_top μ _)
      intro ω hω
      exact ⟨hω.1, hsub hω⟩
    linarith [hfin1, hmono]
  have hsum1 : μ.real (⋃ k ∈ Finset.range (n+1), disjointed B k)
      ≤ ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k) := by
    apply measureReal_biUnion_finset_le
  have hsum2 : ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k)
      ≤ ∑ k ∈ Finset.range (n+1), 2 * μ.real (disjointed B k ∩ B n) :=
    Finset.sum_le_sum hperk
  have hAn_disj : (Finset.range (n+1) : Set ℕ).PairwiseDisjoint (fun k => disjointed B k ∩ B n) :=
    fun i hi j hj hij => (hAdisj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hsum3 : ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k ∩ B n)
      = μ.real (⋃ k ∈ Finset.range (n+1), (disjointed B k ∩ B n)) := by
    rw [measureReal_biUnion_finset hAn_disj (fun k _ => (hAmeas k).inter (hBmeas n))]
  have hsub2 : (⋃ k ∈ Finset.range (n+1), (disjointed B k ∩ B n)) ⊆ B n := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨k, _, hωk⟩ := hω
    exact hωk.2
  have hfinal : μ.real (⋃ k ∈ Finset.range (n+1), (disjointed B k ∩ B n)) ≤ μ.real (B n) :=
    measureReal_mono hsub2
  calc μ.real {ω | ∃ k ∈ Finset.range (n+1), t < ∑ i ∈ Finset.range k, X i ω}
      = μ.real (⋃ k ∈ Finset.range (n+1), B k) := by rw [hunion_eq]
    _ = μ.real (⋃ k ∈ Finset.range (n+1), disjointed B k) := by rw [hdisj_eq]
    _ ≤ ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k) := hsum1
    _ ≤ ∑ k ∈ Finset.range (n+1), 2 * μ.real (disjointed B k ∩ B n) := hsum2
    _ = 2 * ∑ k ∈ Finset.range (n+1), μ.real (disjointed B k ∩ B n) := by rw [Finset.mul_sum]
    _ = 2 * μ.real (⋃ k ∈ Finset.range (n+1), (disjointed B k ∩ B n)) := by rw [hsum3]
    _ ≤ 2 * μ.real (B n) := by linarith [hfinal]

omit [IsProbabilityMeasure μ] in
theorem iIndepFun_neg {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ) :
    iIndepFun (fun i => -(X i)) μ :=
  hX_indep.comp (fun _ => (fun y : ℝ => -y)) (fun _ => measurable_neg)

omit [IsProbabilityMeasure μ] in
theorem massart_neg_sym {X : ℕ → Ω → ℝ} (hX_sym : ∀ i, μ.map (X i) = μ.map (fun ω => -(X i ω))) :
    ∀ i, μ.map (fun ω => -(X i ω)) = μ.map (fun ω => -(-(X i ω))) := by
  intro i
  simp only [neg_neg]
  exact (hX_sym i).symm

/-- **Two-sided finite Lévy/Ottaviani maximal inequality.** -/
theorem levy_maximal_inequality_two_sided {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_sym : ∀ i, μ.map (X i) = μ.map (fun ω => -(X i ω)))
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    μ.real {ω | ∃ k ∈ Finset.range (n+1), t < |∑ i ∈ Finset.range k, X i ω|}
      ≤ 2 * μ.real {ω | t < |∑ i ∈ Finset.range n, X i ω|} := by
  set S : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range j, X i ω with hSdef
  have hpos := levy_maximal_inequality_strict hX_indep hX_meas hX_sym t n
  have hXneg_indep := iIndepFun_neg hX_indep
  have hXneg_meas : ∀ i, Measurable (fun ω => -(X i ω)) := fun i => (hX_meas i).neg
  have hXneg_sym : ∀ i, μ.map (fun ω => -(X i ω)) = μ.map (fun ω => -(-(X i ω))) :=
    massart_neg_sym hX_sym
  have hneg := levy_maximal_inequality_strict (X := fun i => -(X i)) hXneg_indep hXneg_meas
    hXneg_sym t n
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hneg
  have hsub_union : {ω | ∃ k ∈ Finset.range (n+1), t < |S k ω|}
      ⊆ {ω | ∃ k ∈ Finset.range (n+1), t < S k ω}
        ∪ {ω | ∃ k ∈ Finset.range (n+1), t < -(S k ω)} := by
    intro ω hω
    obtain ⟨k, hk, hkt⟩ := hω
    rcases lt_abs.mp hkt with h | h
    · exact Or.inl ⟨k, hk, h⟩
    · exact Or.inr ⟨k, hk, h⟩
  have hdisj_rhs : {ω | t < S n ω} ∩ {ω | t < -(S n ω)} = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; linarith
  have hunion_rhs : {ω | t < |S n ω|} = {ω | t < S n ω} ∪ {ω | t < -(S n ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact lt_abs
  have hmeasA : MeasurableSet {ω | ∃ k ∈ Finset.range (n+1), t < S k ω} := by
    have heq : {ω | ∃ k ∈ Finset.range (n+1), t < S k ω}
        = ⋃ k ∈ Finset.range (n+1), {ω | t < S k ω} := by ext ω; simp
    rw [heq]
    apply Finset.measurableSet_biUnion
    intro k _; exact measurableSet_lt measurable_const (by fun_prop)
  have hmeasB : MeasurableSet {ω | ∃ k ∈ Finset.range (n+1), t < -(S k ω)} := by
    have heq : {ω | ∃ k ∈ Finset.range (n+1), t < -(S k ω)}
        = ⋃ k ∈ Finset.range (n+1), {ω | t < -(S k ω)} := by ext ω; simp
    rw [heq]
    apply Finset.measurableSet_biUnion
    intro k _; exact measurableSet_lt measurable_const (by fun_prop)
  have hmeasAn : MeasurableSet {ω | t < S n ω} := measurableSet_lt measurable_const (by fun_prop)
  have hmeasBn : MeasurableSet {ω | t < -(S n ω)} := measurableSet_lt measurable_const (by fun_prop)
  calc μ.real {ω | ∃ k ∈ Finset.range (n+1), t < |S k ω|}
      ≤ μ.real ({ω | ∃ k ∈ Finset.range (n+1), t < S k ω}
        ∪ {ω | ∃ k ∈ Finset.range (n+1), t < -(S k ω)}) :=
        measureReal_mono hsub_union
    _ ≤ μ.real {ω | ∃ k ∈ Finset.range (n+1), t < S k ω}
        + μ.real {ω | ∃ k ∈ Finset.range (n+1), t < -(S k ω)} := measureReal_union_le _ _
    _ ≤ 2 * μ.real {ω | t < S n ω} + 2 * μ.real {ω | t < -(S n ω)} := by linarith [hpos, hneg]
    _ = 2 * (μ.real {ω | t < S n ω} + μ.real {ω | t < -(S n ω)}) := by ring
    _ = 2 * μ.real ({ω | t < S n ω} ∪ {ω | t < -(S n ω)}) := by
        congr 1
        rw [← measureReal_union (Set.disjoint_iff_inter_eq_empty.mpr hdisj_rhs) hmeasBn]
    _ = 2 * μ.real {ω | t < |S n ω|} := by rw [hunion_rhs]

end

end SteinGate
