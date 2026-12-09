/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Absolutely Continuous Functions on Intervals (Pražák 2024, Section 0)

This file formalizes absolute continuity $AC(I)$ and local absolute continuity $AC_{loc}(I)$
for vector-valued functions $x : \mathbb R \to \mathbb R^n$, establishing the Fundamental
Theorem of Calculus (FTC) bridges for Carathéodory differential equations.

## Roadmap
* ACOnInterval — ✔
* ACLocOnInterval — ✔
* ac_implies_continuous — ✔
* ac_ftc_integral_formula — ✔
* L1_indefinite_integral_ac — ✔
-/
import Mathlib

open Set MeasureTheory Filter intervalIntegral Function
open scoped Topology ENNReal

namespace SteinGate

open Real

/-- A function `x : ℝ → ℝ^n` (modeled as `Fin n → ℝ`) is Absolutely Continuous on interval `I`
    if for every `ε > 0` there is `δ > 0` such that for any finite collection of disjoint intervals `(a_i, b_i) ⊂ I`,
    `∑ |a_i - b_i| < δ` implies `∑ ‖x a_i - x b_i‖ ≤ ε`. -/
def ACOnInterval {n : ℕ} (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (k : ℕ) (a b : Fin k → ℝ),
    (∀ i, a i ∈ I ∧ b i ∈ I ∧ a i < b i) →
    (Pairwise (fun i j => b i ≤ a j ∨ b j ≤ a i)) →
    (∑ i, (b i - a i)) < δ →
    (∑ i, ‖x (b i) - x (a i)‖) ≤ ε

/-- A function `x : ℝ → ℝ^n` is Locally Absolutely Continuous on interval `I`
    if it is Absolutely Continuous on every compact sub-interval `J ⊆ I`. -/
def ACLocOnInterval {n : ℕ} (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) : Prop :=
  ∀ J, IsCompact J → J ⊆ I → ACOnInterval x J

/-- Bridge lemma: If `f : ℝ → (Fin n → ℝ)` is `AbsolutelyContinuousOnInterval` (mathlib)
    on `uIcc a b`, then it is `ACOnInterval` (our epsilon-delta AC) on `uIcc a b`. -/
lemma absolutelyContinuousOnInterval_implies_ACOnInterval {n : ℕ}
    (f : ℝ → (Fin n → ℝ)) (a b : ℝ) (hAC : AbsolutelyContinuousOnInterval f a b) :
    ACOnInterval f (Set.uIcc a b) := by
  rw [absolutelyContinuousOnInterval_iff] at hAC
  intro ε hε
  rcases hAC ε hε with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, ?_⟩
  intro k a' b' ha' ha'_disj ha'_len
  let I : ℕ → ℝ × ℝ := fun i =>
    if hi : i < k then (a' ⟨i, hi⟩, b' ⟨i, hi⟩) else (0, 0)
  let E : ℕ × (ℕ → ℝ × ℝ) := (k, I)
  have hE_disj : E ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
    rw [AbsolutelyContinuousOnInterval.disjWithin]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hi_lt : i < k := hi
      have hmem := ha' ⟨i, hi_lt⟩
      rcases hmem with ⟨ha_mem, hb_mem, ha_lt⟩
      have hI1 : (I i).1 = a' ⟨i, hi_lt⟩ := by simp [I, hi_lt]
      have hI2 : (I i).2 = b' ⟨i, hi_lt⟩ := by simp [I, hi_lt]
      rw [hI1, hI2]
      exact ⟨ha_mem, hb_mem⟩
    · intro i hi j hj hne
      have hi_lt : i < k := Finset.mem_range.1 (by simpa using hi)
      have hj_lt : j < k := Finset.mem_range.1 (by simpa using hj)
      have hmem_i := ha' ⟨i, hi_lt⟩
      have hmem_j := ha' ⟨j, hj_lt⟩
      rcases hmem_i with ⟨_, _, hilt⟩
      rcases hmem_j with ⟨_, _, hjlt⟩
      have hne_fin : (⟨i, hi_lt⟩ : Fin k) ≠ (⟨j, hj_lt⟩ : Fin k) := by
        intro heq; apply hne; exact congr_arg Fin.val heq
      have hpair := ha'_disj hne_fin
      rcases hpair with (hle | hle)
      · have h_uIoc_i : uIoc (a' ⟨i, hi_lt⟩) (b' ⟨i, hi_lt⟩) = Ioc (a' ⟨i, hi_lt⟩) (b' ⟨i, hi_lt⟩) := by
          rw [uIoc, min_eq_left hilt.le, max_eq_right hilt.le]
        have h_uIoc_j : uIoc (a' ⟨j, hj_lt⟩) (b' ⟨j, hj_lt⟩) = Ioc (a' ⟨j, hj_lt⟩) (b' ⟨j, hj_lt⟩) := by
          rw [uIoc, min_eq_left hjlt.le, max_eq_right hjlt.le]
        have h_target : Disjoint (uIoc (a' ⟨i, hi_lt⟩) (b' ⟨i, hi_lt⟩)) (uIoc (a' ⟨j, hj_lt⟩) (b' ⟨j, hj_lt⟩)) := by
          rw [h_uIoc_i, h_uIoc_j]
          exact Ioc_disjoint_Ioc_of_le hle
        unfold Function.onFun
        simpa [E, I, hi_lt, hj_lt, h_uIoc_i, h_uIoc_j] using h_target
      · have h_uIoc_i : uIoc (a' ⟨i, hi_lt⟩) (b' ⟨i, hi_lt⟩) = Ioc (a' ⟨i, hi_lt⟩) (b' ⟨i, hi_lt⟩) := by
          rw [uIoc, min_eq_left hilt.le, max_eq_right hilt.le]
        have h_uIoc_j : uIoc (a' ⟨j, hj_lt⟩) (b' ⟨j, hj_lt⟩) = Ioc (a' ⟨j, hj_lt⟩) (b' ⟨j, hj_lt⟩) := by
          rw [uIoc, min_eq_left hjlt.le, max_eq_right hjlt.le]
        have h_target : Disjoint (uIoc (a' ⟨i, hi_lt⟩) (b' ⟨i, hi_lt⟩)) (uIoc (a' ⟨j, hj_lt⟩) (b' ⟨j, hj_lt⟩)) := by
          rw [h_uIoc_i, h_uIoc_j]
          exact (Ioc_disjoint_Ioc_of_le hle).symm
        unfold Function.onFun
        simpa [E, I, hi_lt, hj_lt, h_uIoc_i, h_uIoc_j] using h_target
  have hlen : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ := by
    let f : ℕ → ℝ := fun i => if hi : i < k then (b' ⟨i, hi⟩ - a' ⟨i, hi⟩) else 0
    have hf_fin : ∀ (x : Fin k), f x = b' x - a' x := by
      intro x; simp [f, x.2]
    calc
      ∑ i ∈ Finset.range k, dist ((I i).1) ((I i).2) = ∑ i ∈ Finset.range k, f i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < k := Finset.mem_range.1 hi
        have ha_lt : a' ⟨i, hi_lt⟩ < b' ⟨i, hi_lt⟩ := (ha' ⟨i, hi_lt⟩).2.2
        calc
          dist ((I i).1) ((I i).2) = dist (a' ⟨i, hi_lt⟩) (b' ⟨i, hi_lt⟩) := by simp [I, hi_lt]
          _ = |a' ⟨i, hi_lt⟩ - b' ⟨i, hi_lt⟩| := by rw [Real.dist_eq]
          _ = |b' ⟨i, hi_lt⟩ - a' ⟨i, hi_lt⟩| := by
            rw [show a' ⟨i, hi_lt⟩ - b' ⟨i, hi_lt⟩ = -(b' ⟨i, hi_lt⟩ - a' ⟨i, hi_lt⟩) by ring, abs_neg]
          _ = b' ⟨i, hi_lt⟩ - a' ⟨i, hi_lt⟩ := abs_of_pos (sub_pos.mpr ha_lt)
          _ = f i := by simp [f, hi_lt]
      _ = ∑ x : Fin k, f x := by rw [Fin.sum_univ_eq_sum_range]
      _ = ∑ x : Fin k, (b' x - a' x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hf_fin x]
      _ < δ := ha'_len
  have hvar : (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) ≤ ε :=
    (h E hE_disj hlen).le
  let g' : ℕ → ℝ := fun i => if hi : i < k then dist (f (a' ⟨i, hi⟩)) (f (b' ⟨i, hi⟩)) else 0
  have hg'_fin : ∀ (x : Fin k), g' x = dist (f (a' x)) (f (b' x)) := by
    intro x; simp [g', x.2]
  have hg'_range : ∀ i ∈ Finset.range k, g' i = dist (f (E.2 i).1) (f (E.2 i).2) := by
    intro i hi
    have hi_lt : i < k := Finset.mem_range.1 hi
    simp [g', E, I, hi_lt]
  calc
    (∑ i : Fin k, ‖f (b' i) - f (a' i)‖) = (∑ i : Fin k, dist (f (a' i)) (f (b' i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dist_eq_norm, norm_sub_rev]
    _ = (∑ x : Fin k, g' x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hg'_fin x]
    _ = (∑ i ∈ Finset.range k, g' i) := by rw [Fin.sum_univ_eq_sum_range]
    _ = (∑ i ∈ Finset.range k, dist (f (E.2 i).1) (f (E.2 i).2)) :=
      Finset.sum_congr rfl hg'_range
    _ = (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) := by simp [E]
    _ ≤ ε := hvar

/-- An absolutely continuous function is continuous on `I`. -/
theorem ac_implies_continuous {n : ℕ} (x : ℝ → (Fin n → ℝ)) (I : Set ℝ)
    (hAC : ACOnInterval x I) : ContinuousOn x I := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hAC' := hAC (ε / 2) (by nlinarith)
  rcases hAC' with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, ?_⟩
  intro u hu du_lt
  have hdist : |u - t| < δ := by
    rw [Real.dist_eq] at du_lt; exact du_lt
  by_cases hut : u = t
  · simpa [hut] using hε
  · by_cases hle : u ≤ t
    · have h_lt : u < t := by
        by_contra! hge; exact hut (le_antisymm hle hge)
      let a : Fin 1 → ℝ := fun _ => u
      let b : Fin 1 → ℝ := fun _ => t
      have hpair : Pairwise (fun (i j : Fin 1) => b i ≤ a j ∨ b j ≤ a i) := by
        intro i j hne; exfalso; exact hne (Subsingleton.elim i j)
      have h_len : ∑ i : Fin 1, (b i - a i) < δ := by
        simp [a, b]
        have h_abs := abs_lt.mp hdist
        nlinarith
      have h_sum : (∑ i : Fin 1, ‖x (b i) - x (a i)‖) ≤ ε / 2 :=
        h 1 a b (by intro i; exact ⟨hu, ht, h_lt⟩) hpair h_len
      simp [a, b] at h_sum
      have : dist (x u) (x t) = ‖x u - x t‖ := dist_eq_norm _ _
      rw [this, norm_sub_rev]
      nlinarith
    · have h_lt : t < u := by nlinarith
      let a : Fin 1 → ℝ := fun _ => t
      let b : Fin 1 → ℝ := fun _ => u
      have hpair : Pairwise (fun (i j : Fin 1) => b i ≤ a j ∨ b j ≤ a i) := by
        intro i j hne; exfalso; exact hne (Subsingleton.elim i j)
      have h_len : ∑ i : Fin 1, (b i - a i) < δ := by
        simp [a, b]
        have h_abs := abs_lt.mp hdist
        nlinarith
      have h_sum : (∑ i : Fin 1, ‖x (b i) - x (a i)‖) ≤ ε / 2 :=
        h 1 a b (by intro i; exact ⟨ht, hu, h_lt⟩) hpair h_len
      simp [a, b] at h_sum
      rw [dist_eq_norm]
      nlinarith

/-- Reverse bridge lemma: our `ACOnInterval` (ε-δ, vector-valued) on an interval `I`,
    restricted to any pair of points `t1, t2 ∈ I` via `OrdConnected I`, gives mathlib's
    `AbsolutelyContinuousOnInterval` on `uIcc t1 t2`. This is the converse direction of
    `absolutelyContinuousOnInterval_implies_ACOnInterval`. -/
lemma ACOnInterval_implies_absolutelyContinuousOnInterval {n : ℕ}
    (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) (hI : OrdConnected I) (hAC : ACOnInterval x I)
    (t1 t2 : ℝ) (ht1 : t1 ∈ I) (ht2 : t2 ∈ I) :
    AbsolutelyContinuousOnInterval x t1 t2 := by
  classical
  have huIcc : Set.uIcc t1 t2 ⊆ I := hI.uIcc_subset ht1 ht2
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hAC (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨n', I'⟩ hE hlen
  simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_ofPred_eq] at hE
  obtain ⟨hmem, hdisj⟩ := hE
  set s := (Finset.range n').filter (fun i => (I' i).1 ≠ (I' i).2) with hs_def
  set e : Fin s.card ≃ {i // i ∈ s} := s.equivFin.symm with he_def
  set a : Fin s.card → ℝ := fun j => min (I' (e j : ℕ)).1 (I' (e j : ℕ)).2 with ha_def
  set b : Fin s.card → ℝ := fun j => max (I' (e j : ℕ)).1 (I' (e j : ℕ)).2 with hb_def
  have hj_mem : ∀ j : Fin s.card, (e j : ℕ) ∈ s := fun j => (e j).2
  have hj_range : ∀ j : Fin s.card, (e j : ℕ) < n' := fun j =>
    Finset.mem_range.1 (Finset.mem_filter.1 (hj_mem j)).1
  have hj_ne : ∀ j : Fin s.card, (I' (e j : ℕ)).1 ≠ (I' (e j : ℕ)).2 := fun j =>
    (Finset.mem_filter.1 (hj_mem j)).2
  have hab_mem : ∀ j : Fin s.card,
      (I' (e j : ℕ)).1 ∈ Set.uIcc t1 t2 ∧ (I' (e j : ℕ)).2 ∈ Set.uIcc t1 t2 :=
    fun j => hmem (e j : ℕ) (Finset.mem_range.2 (hj_range j))
  have hab_lt : ∀ j : Fin s.card, a j ∈ I ∧ b j ∈ I ∧ a j < b j := by
    intro j
    have hne := hj_ne j
    have hA := (hab_mem j).1
    have hB := (hab_mem j).2
    refine ⟨?_, ?_, ?_⟩
    · rcases le_total (I' (e j : ℕ)).1 (I' (e j : ℕ)).2 with hle | hle
      · exact huIcc (by simp only [ha_def, min_eq_left hle]; exact hA)
      · exact huIcc (by simp only [ha_def, min_eq_right hle]; exact hB)
    · rcases le_total (I' (e j : ℕ)).1 (I' (e j : ℕ)).2 with hle | hle
      · exact huIcc (by simp only [hb_def, max_eq_right hle]; exact hB)
      · exact huIcc (by simp only [hb_def, max_eq_left hle]; exact hA)
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · simp only [ha_def, hb_def, min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
      · simp only [ha_def, hb_def, min_eq_right hlt.le, max_eq_left hlt.le]; exact hlt
  have huIoc_eq : ∀ j : Fin s.card,
      Set.uIoc (I' (e j : ℕ)).1 (I' (e j : ℕ)).2 = Set.Ioc (a j) (b j) := by
    intro j; simp only [Set.uIoc, ha_def, hb_def]
  have hpair : Pairwise (fun i j : Fin s.card => b i ≤ a j ∨ b j ≤ a i) := by
    intro i j hij
    have hne : (e i : ℕ) ≠ (e j : ℕ) := by
      intro heq; exact hij (e.injective (Subtype.ext heq))
    have hdisj' := hdisj (Finset.mem_coe.2 (Finset.mem_range.2 (hj_range i)))
      (Finset.mem_coe.2 (Finset.mem_range.2 (hj_range j))) hne
    rw [Function.onFun, huIoc_eq i, huIoc_eq j] at hdisj'
    have hkey : min (b i) (b j) ≤ max (a i) (a j) := Set.Ioc_disjoint_Ioc.mp hdisj'
    rcases min_le_iff.mp hkey with hc | hc
    · rcases le_max_iff.mp hc with hc' | hc'
      · exact absurd hc' (not_le.mpr (hab_lt i).2.2)
      · exact Or.inl hc'
    · rcases le_max_iff.mp hc with hc' | hc'
      · exact Or.inr hc'
      · exact absurd hc' (not_le.mpr (hab_lt j).2.2)
  have hreindex : ∀ (g : ℕ → ℝ), (∀ i ∈ Finset.range n', i ∉ s → g i = 0) →
      ∑ j : Fin s.card, g (e j : ℕ) = ∑ i ∈ Finset.range n', g i := by
    intro g hg
    have hstep1 : ∑ i ∈ s, g i = ∑ i ∈ Finset.range n', g i :=
      Finset.sum_subset (Finset.filter_subset _ _) hg
    rw [← hstep1]
    exact Finset.sum_bij (fun j (_ : j ∈ (Finset.univ : Finset (Fin s.card))) => (e j : ℕ))
      (fun j _ => (e j).2)
      (fun j1 _ j2 _ heq => e.injective (Subtype.ext heq))
      (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
      (fun j _ => rfl)
  have hlen' : ∑ j : Fin s.card, (b j - a j) < δ := by
    have heq : ∀ j : Fin s.card, b j - a j = dist (I' (e j : ℕ)).1 (I' (e j : ℕ)).2 := by
      intro j
      rw [Real.dist_eq]
      rcases le_total (I' (e j : ℕ)).1 (I' (e j : ℕ)).2 with hle | hle
      · simp only [ha_def, hb_def, min_eq_left hle, max_eq_right hle]
        rw [abs_of_nonpos (by linarith)]; ring
      · simp only [ha_def, hb_def, min_eq_right hle, max_eq_left hle]
        rw [abs_of_nonneg (by linarith)]
    have hzero : ∀ i ∈ Finset.range n', i ∉ s → dist (I' i).1 (I' i).2 = 0 := by
      intro i hi his
      have : (I' i).1 = (I' i).2 := by
        by_contra hcon; exact his (Finset.mem_filter.2 ⟨hi, hcon⟩)
      simp [this]
    calc ∑ j : Fin s.card, (b j - a j)
        = ∑ j : Fin s.card, dist (I' (e j : ℕ)).1 (I' (e j : ℕ)).2 :=
          Finset.sum_congr rfl (fun j _ => heq j)
      _ = ∑ i ∈ Finset.range n', dist (I' i).1 (I' i).2 := hreindex _ hzero
      _ < δ := hlen
  have hsum := h s.card a b hab_lt hpair hlen'
  have hstep3 : ∀ j : Fin s.card,
      dist (x (I' (e j : ℕ)).1) (x (I' (e j : ℕ)).2) = ‖x (b j) - x (a j)‖ := by
    intro j
    rcases le_total (I' (e j : ℕ)).1 (I' (e j : ℕ)).2 with hle | hle
    · have hA : a j = (I' (e j : ℕ)).1 := by simp only [ha_def, min_eq_left hle]
      have hB : b j = (I' (e j : ℕ)).2 := by simp only [hb_def, max_eq_right hle]
      rw [hA, hB, dist_eq_norm, norm_sub_rev]
    · have hA : a j = (I' (e j : ℕ)).2 := by simp only [ha_def, min_eq_right hle]
      have hB : b j = (I' (e j : ℕ)).1 := by simp only [hb_def, max_eq_left hle]
      rw [hA, hB, dist_eq_norm, norm_sub_rev]
  have hzero2 : ∀ i ∈ Finset.range n', i ∉ s → dist (x (I' i).1) (x (I' i).2) = 0 := by
    intro i hi his
    have : (I' i).1 = (I' i).2 := by
      by_contra hcon; exact his (Finset.mem_filter.2 ⟨hi, hcon⟩)
    simp [this]
  have hsplit : ∑ i ∈ Finset.range n', dist (x (I' i).1) (x (I' i).2)
      = ∑ j : Fin s.card, ‖x (b j) - x (a j)‖ := by
    rw [← hreindex (fun i => dist (x (I' i).1) (x (I' i).2)) hzero2]
    exact Finset.sum_congr rfl (fun j _ => hstep3 j)
  rw [hsplit]
  calc ∑ j : Fin s.card, ‖x (b j) - x (a j)‖ ≤ ε / 2 := hsum
    _ < ε := by linarith

/-- The scalar `k`-th coordinate of a vector-valued `AbsolutelyContinuousOnInterval` function
    is itself `AbsolutelyContinuousOnInterval`: coordinate projection is `1`-Lipschitz for the
    sup metric on `Fin n → ℝ`, and absolute continuity descends along Lipschitz maps. -/
lemma absolutelyContinuousOnInterval_apply {n : ℕ} (x : ℝ → (Fin n → ℝ)) (t1 t2 : ℝ)
    (hx : AbsolutelyContinuousOnInterval x t1 t2) (k : Fin n) :
    AbsolutelyContinuousOnInterval (fun t => x t k) t1 t2 := by
  rw [absolutelyContinuousOnInterval_iff] at hx ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hx ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  calc ∑ i ∈ Finset.range E.1, dist (x (E.2 i).1 k) (x (E.2 i).2 k)
      ≤ ∑ i ∈ Finset.range E.1, dist (x (E.2 i).1) (x (E.2 i).2) :=
        Finset.sum_le_sum (fun i _ => dist_le_pi_dist _ _ k)
    _ < ε := h E hE hlen

/-- Fundamental Theorem of Calculus for AC functions (Pražák Prop 1):
    If `x ∈ AC(I)`, then `x` is differentiable a.e. with `x' ∈ L¹(I)` and
    `x(t2) - x(t1) = ∫_{t1}^{t2} x'(s) ds`. -/
theorem ac_ftc_integral_formula {n : ℕ} (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) (hI : OrdConnected I)
    (hAC : ACOnInterval x I) (t1 t2 : ℝ) (ht1 : t1 ∈ I) (ht2 : t2 ∈ I) :
    ∃ (x' : ℝ → (Fin n → ℝ)), AEStronglyMeasurable x' (volume.restrict I) ∧
      x t2 - x t1 = ∫ s in t1..t2, x' s := by
  set x' : ℝ → (Fin n → ℝ) := fun s k => deriv (fun t => x t k) s with hx'_def
  have hvec : AbsolutelyContinuousOnInterval x t1 t2 :=
    ACOnInterval_implies_absolutelyContinuousOnInterval x I hI hAC t1 t2 ht1 ht2
  have hcomp : ∀ k, AbsolutelyContinuousOnInterval (fun t => x t k) t1 t2 :=
    fun k => absolutelyContinuousOnInterval_apply x t1 t2 hvec k
  have hcomp_eq : ∀ k, ∫ s in t1..t2, deriv (fun t => x t k) s = x t2 k - x t1 k :=
    fun k => (hcomp k).integral_deriv_eq_sub
  have hintegrable : ∀ k, IntervalIntegrable (fun s => deriv (fun t => x t k) s) volume t1 t2 :=
    fun k => (hcomp k).intervalIntegrable_deriv
  refine ⟨x', ?_, ?_⟩
  · exact (measurable_pi_iff.mpr
      (fun k => measurable_deriv (fun t => x t k))).stronglyMeasurable.aestronglyMeasurable
  · have hxint : IntervalIntegrable x' volume t1 t2 := by
      constructor
      · exact integrable_pi_iff.mpr (fun k => (hintegrable k).1)
      · exact integrable_pi_iff.mpr (fun k => (hintegrable k).2)
    funext k
    have hcomm := (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ).mkContinuous 1
      (fun v => by
        have hd := dist_le_pi_dist v 0 k
        simpa [dist_eq_norm] using hd) |>.intervalIntegral_comp_comm hxint
    simp only [LinearMap.mkContinuous_apply, LinearMap.proj_apply] at hcomm
    rw [Pi.sub_apply, ← hcomp_eq k, ← hcomm]


/-- Pražák Proposition 2: The indefinite integral of any `h ∈ L¹(I)` is AC on `I`.
    Requires `I` to be an interval (OrdConnected) so that integrals between points stay within `I`. -/
theorem L1_indefinite_integral_ac {n : ℕ} (h : ℝ → (Fin n → ℝ)) (I : Set ℝ) (hI : OrdConnected I)
    (t0 : ℝ) (ht0 : t0 ∈ I) (h_int : IntegrableOn h I) :
    ACOnInterval (fun t => ∫ s in t0..t, h s) I := by
  intro ε hε
  have hlt : ∫⁻ x, ‖h x‖ₑ ∂(volume.restrict I) ≠ ∞ := h_int.hasFiniteIntegral.ne
  obtain ⟨δ0, hδ0, hδ0_lt⟩ := MeasureTheory.exists_pos_setLIntegral_lt_of_measure_lt
      (μ := volume.restrict I) hlt (ENNReal.ofReal_pos.mpr hε).ne'
  have hδtop : (min δ0 1) ≠ ⊤ := (lt_of_le_of_lt (min_le_right δ0 1) ENNReal.one_lt_top).ne
  refine ⟨(min δ0 1).toReal, ENNReal.toReal_pos (lt_min hδ0 one_pos).ne' hδtop, ?_⟩
  intro k a b hab hpair hlen
  have hIoc_sub : ∀ i : Fin k, Set.Ioc (a i) (b i) ⊆ I := by
    intro i
    obtain ⟨ha, hb, hlt'⟩ := hab i
    have hsub : Set.Ioc (a i) (b i) ⊆ Set.uIcc (a i) (b i) := by
      rw [Set.uIcc_of_le hlt'.le]; exact Set.Ioc_subset_Icc_self
    exact hsub.trans (hI.uIcc_subset ha hb)
  have hdisjoint : Pairwise (Disjoint on fun i : Fin k => Set.Ioc (a i) (b i)) := by
    intro i j hij
    apply Set.Ioc_disjoint_Ioc.mpr
    rcases hpair hij with hc | hc
    · exact (min_le_left _ _).trans (hc.trans (le_max_right _ _))
    · exact (min_le_right _ _).trans (hc.trans (le_max_left _ _))
  have hInt_i : ∀ i : Fin k, IntegrableOn (fun x => ‖h x‖) (Set.Ioc (a i) (b i)) volume :=
    fun i => IntegrableOn.mono_set h_int.norm (hIoc_sub i)
  have hstep_le : ∀ i : Fin k, ‖(∫ s in t0..b i, h s) - ∫ s in t0..a i, h s‖
      ≤ ∫ x in Set.Ioc (a i) (b i), ‖h x‖ ∂volume := by
    intro i
    obtain ⟨ha, hb, hlt'⟩ := hab i
    have hIab : IntervalIntegrable h volume t0 (a i) :=
      intervalIntegrable_iff.mpr (h_int.mono_set (Set.uIoc_subset_uIcc.trans (hI.uIcc_subset ht0 ha)))
    have hIbb : IntervalIntegrable h volume t0 (b i) :=
      intervalIntegrable_iff.mpr (h_int.mono_set (Set.uIoc_subset_uIcc.trans (hI.uIcc_subset ht0 hb)))
    have heq : (∫ s in t0..b i, h s) - ∫ s in t0..a i, h s = ∫ s in a i..b i, h s :=
      intervalIntegral.integral_interval_sub_left hIbb hIab
    calc ‖(∫ s in t0..b i, h s) - ∫ s in t0..a i, h s‖ = ‖∫ s in a i..b i, h s‖ := congrArg norm heq
      _ ≤ ∫ x in Set.Ioc (a i) (b i), ‖h x‖ ∂volume := by
          rw [← intervalIntegral.integral_of_le hlt'.le]
          exact intervalIntegral.norm_integral_le_integral_norm hlt'.le
  set E := ⋃ i : Fin k, Set.Ioc (a i) (b i) with hE_def
  have hE_sub : E ⊆ I := Set.iUnion_subset hIoc_sub
  have hE_sub_meas : MeasurableSet E := MeasurableSet.iUnion (fun i => measurableSet_Ioc)
  have hInt_E : IntegrableOn h E volume := IntegrableOn.mono_set h_int hE_sub
  have hnorm_int_E : IntegrableOn (fun x => ‖h x‖) E volume :=
    IntegrableOn.mono_set h_int.norm hE_sub
  have hcombine : ∑ i : Fin k, ∫ x in Set.Ioc (a i) (b i), ‖h x‖ ∂volume
      = ∫ x in E, ‖h x‖ ∂volume := by
    rw [hE_def, integral_iUnion (fun i => measurableSet_Ioc) hdisjoint hnorm_int_E,
        tsum_fintype]
  have hmeasureE : volume.restrict I E < min δ0 1 := by
    have hEmeas : (volume.restrict I) E = volume E := by
      rw [Measure.restrict_apply' hI.measurableSet, Set.inter_eq_self_of_subset_left hE_sub]
    rw [hEmeas, hE_def, measure_iUnion hdisjoint (fun i => measurableSet_Ioc), tsum_fintype]
    have hvol : ∀ i : Fin k, volume (Set.Ioc (a i) (b i)) = ENNReal.ofReal (b i - a i) := by
      intro i; exact Real.volume_Ioc
    simp only [hvol]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [(hab i).2.2])]
    calc ENNReal.ofReal (∑ i, (b i - a i))
        < ENNReal.ofReal ((min δ0 1).toReal) := ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (Finset.sum_nonneg (fun i _ => by linarith [(hab i).2.2])) |>.mpr hlen
      _ = min δ0 1 := ENNReal.ofReal_toReal hδtop
  have hlintegral_lt : ∫⁻ x in E, ‖h x‖ₑ ∂(volume.restrict I) < ENNReal.ofReal ε :=
    hδ0_lt E (hmeasureE.trans_le (min_le_left _ _))
  have hmeasure_eq : (volume.restrict I).restrict E = volume.restrict E :=
    Measure.restrict_restrict_of_subset hE_sub
  have hlintegral_lt' : ∫⁻ x in E, ‖h x‖ₑ ∂volume < ENNReal.ofReal ε := by
    have hstep : (∫⁻ x in E, ‖h x‖ₑ ∂(volume.restrict I)) = ∫⁻ x in E, ‖h x‖ₑ ∂volume := by
      show ∫⁻ x, ‖h x‖ₑ ∂((volume.restrict I).restrict E) = ∫⁻ x, ‖h x‖ₑ ∂(volume.restrict E)
      rw [hmeasure_eq]
    rwa [hstep] at hlintegral_lt
  have hfinal : ∫ x in E, ‖h x‖ ∂volume ≤ ε := by
    rw [integral_norm_eq_lintegral_enorm hInt_E.aestronglyMeasurable]
    have hlt2 : (∫⁻ x in E, ‖h x‖ₑ ∂volume).toReal < ε := by
      have := ENNReal.toReal_lt_toReal (b := ENNReal.ofReal ε) hlintegral_lt'.ne_top
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hε.le] at this
      exact this.mpr hlintegral_lt'
    exact hlt2.le
  show ∑ i : Fin k, ‖(∫ s in t0..b i, h s) - ∫ s in t0..a i, h s‖ ≤ ε
  calc ∑ i : Fin k, ‖(∫ s in t0..b i, h s) - ∫ s in t0..a i, h s‖
      ≤ ∑ i : Fin k, ∫ x in Set.Ioc (a i) (b i), ‖h x‖ ∂volume :=
        Finset.sum_le_sum (fun i _ => hstep_le i)
    _ = ∫ x in E, ‖h x‖ ∂volume := hcombine
    _ ≤ ε := hfinal

end SteinGate
