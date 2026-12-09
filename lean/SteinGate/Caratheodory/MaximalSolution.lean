/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Maximal Solutions and Extension Theorems (Pražák 2024, Section 3)

This file formalizes maximal solution extension theory for Carathéodory differential equations,
establishing Theorem 9 (Maximal Extension Theorem) and Theorem 10 (Leaving the Compact).

## Roadmap
* IsSolutionExtension — ✔
* IsRightMaximal — ✔
* IsLeftMaximal — ✔
* IsMaximalSolution — ✔
* maximal_iff_left_and_right — ✔
* caratheodory_maximal_extension — ✔
* caratheodory_leaving_compact — ✔
-/
import Mathlib
import SteinGate.Caratheodory.CaratheodoryConditions

namespace SteinGate

open Real Set MeasureTheory Filter
open scoped Topology ENNReal

/-- Solution `(y, J)` is a Proper Extension of solution `(x, I)` if `I ⊆ J`,
    `y` restricted to `I` equals `x`, and `I ≠ J`. -/
def IsProperSolutionExtension {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (ℝ × (Fin n → ℝ)))
    (x : ℝ → (Fin n → ℝ)) (I : Set ℝ)
    (y : ℝ → (Fin n → ℝ)) (J : Set ℝ) : Prop :=
  IsCaratheodorySolution f Ω x I ∧
  IsCaratheodorySolution f Ω y J ∧
  I ⊆ J ∧ I ≠ J ∧
  (∀ t ∈ I, y t = x t)

/-- Solution `(x, I)` on open interval `I = Ioo a b` is Right-Maximal in `Ω`
    if it cannot be extended to any `Ioo a b'` with `b' > b`. -/
def IsRightMaximal {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (ℝ × (Fin n → ℝ)))
    (x : ℝ → (Fin n → ℝ)) (a b : ℝ) (_hab : a < b) : Prop :=
  IsCaratheodorySolution f Ω x (Ioo a b) ∧
  ∀ b' > b, ∀ (y : ℝ → (Fin n → ℝ)),
    IsCaratheodorySolution f Ω y (Ioo a b') → (∃ t ∈ Ioo a b, y t ≠ x t)

/-- Solution `(x, I)` on open interval `I = Ioo a b` is Left-Maximal in `Ω`
    if it cannot be extended to any `Ioo a' b` with `a' < a`. -/
def IsLeftMaximal {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (ℝ × (Fin n → ℝ)))
    (x : ℝ → (Fin n → ℝ)) (a b : ℝ) (_hab : a < b) : Prop :=
  IsCaratheodorySolution f Ω x (Ioo a b) ∧
  ∀ a' < a, ∀ (y : ℝ → (Fin n → ℝ)),
    IsCaratheodorySolution f Ω y (Ioo a' b) → (∃ t ∈ Ioo a b, y t ≠ x t)

/-- A solution `(x, I)` on interval `I` is Maximal in `Ω` if it cannot be extended to a
    strictly larger open interval `J`. -/
def IsMaximalSolution {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (ℝ × (Fin n → ℝ)))
    (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) : Prop :=
  IsCaratheodorySolution f Ω x I ∧
  ∀ (y : ℝ → (Fin n → ℝ)) (J : Set ℝ), IsOpen J → OrdConnected J →
    IsCaratheodorySolution f Ω y J → I ⊆ J → (∀ t ∈ I, y t = x t) → I = J

/-- Pražák Section 3: A solution on open interval `Ioo a b` is maximal if and only if
    it is both left- and right-maximal. -/
theorem maximal_iff_left_and_right {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (x : ℝ → (Fin n → ℝ)) (a b : ℝ) (hab : a < b) :
    IsMaximalSolution f Ω x (Ioo a b) ↔
    (IsLeftMaximal f Ω x a b hab ∧ IsRightMaximal f Ω x a b hab) := by
  constructor
  · intro hMax
    refine ⟨⟨hMax.1, ?_⟩, ⟨hMax.1, ?_⟩⟩
    · intro a' ha' y hSol_y
      by_contra h_all_eq
      push Not at h_all_eq
      have h_eq : Ioo a b = Ioo a' b := hMax.2 y (Ioo a' b) isOpen_Ioo ordConnected_Ioo hSol_y
        (fun t ht => ⟨by linarith [ht.1], ht.2⟩) h_all_eq
      have h_in : a ∈ Ioo a' b := ⟨ha', by linarith⟩
      rw [← h_eq] at h_in
      exact (lt_irrefl a) h_in.1
    · intro b' hb' y hSol_y
      by_contra h_all_eq
      push Not at h_all_eq
      have h_eq : Ioo a b = Ioo a b' := hMax.2 y (Ioo a b') isOpen_Ioo ordConnected_Ioo hSol_y
        (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) h_all_eq
      have h_in : b ∈ Ioo a b' := ⟨by linarith, hb'⟩
      rw [← h_eq] at h_in
      exact (lt_irrefl b) h_in.2
  · rintro ⟨⟨hSol, hLeft⟩, ⟨_, hRight⟩⟩
    refine ⟨hSol, ?_⟩
    intro y J hJ_open hJ_ord hSol_y hSub hEq
    by_cases hJI : J ⊆ Ioo a b
    · exact Set.Subset.antisymm hSub hJI
    · rw [Set.not_subset] at hJI
      rcases hJI with ⟨t, htJ, ht_not⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht_not
      rcases ht_not with (ht_le_a | ht_ge_b)
      · rcases Metric.isOpen_iff.mp hJ_open t htJ with ⟨ε, hε, hball⟩
        have hpos : 0 < ε / 2 := by nlinarith
        have hdist : dist (t - ε / 2) t < ε := by
          rw [Real.dist_eq]
          have h : (t - ε / 2) - t = -(ε / 2) := by ring
          rw [h, abs_neg, abs_of_pos hpos]
          nlinarith
        have huJ : t - ε / 2 ∈ J := hball (by rwa [Metric.mem_ball])
        have hu_lt_a : t - ε / 2 < a := by nlinarith
        have ha_val : (a + b) / 2 ∈ Ioo a b := by
          have h1 : a < (a + b) / 2 := by nlinarith
          have h2 : (a + b) / 2 < b := by nlinarith
          exact mem_Ioo.mpr ⟨h1, h2⟩
        have ha_val_J : (a + b) / 2 ∈ J := hSub ha_val
        have h_interval_sub : Ioo (t - ε / 2) b ⊆ J := by
          intro r hr
          have hr_gt_u : t - ε / 2 < r := hr.1
          have hr_lt_b : r < b := hr.2
          by_cases h : r ≤ a
          · have h_icc : r ∈ Icc (t - ε / 2) ((a + b) / 2) :=
              ⟨by linarith, by nlinarith⟩
            exact (hJ_ord.out' huJ ha_val_J) h_icc
          · have ha_lt_r : a < r := by linarith
            exact hSub ⟨ha_lt_r, hr_lt_b⟩
        have h_restrict : IsCaratheodorySolution f Ω y (Ioo (t - ε / 2) b) :=
          hSol_y.restrict f Ω y (Ioo (t - ε / 2) b) J h_interval_sub
        have h_contra := hLeft (t - ε / 2) hu_lt_a y h_restrict
        rcases h_contra with ⟨t', ht', h_ne⟩
        exfalso; exact h_ne (hEq t' ht')
      · rcases Metric.isOpen_iff.mp hJ_open t htJ with ⟨ε, hε, hball⟩
        have hpos : 0 < ε / 2 := by nlinarith
        have hdist : dist (t + ε / 2) t < ε := by
          rw [Real.dist_eq]
          have h : (t + ε / 2) - t = ε / 2 := by ring
          rw [h, abs_of_pos hpos]
          nlinarith
        have hvJ : t + ε / 2 ∈ J := hball (by rwa [Metric.mem_ball])
        have hv_gt_b : b < t + ε / 2 := by nlinarith
        have ha_val : (a + b) / 2 ∈ Ioo a b := by
          have h1 : a < (a + b) / 2 := by nlinarith
          have h2 : (a + b) / 2 < b := by nlinarith
          exact mem_Ioo.mpr ⟨h1, h2⟩
        have ha_val_J : (a + b) / 2 ∈ J := hSub ha_val
        have h_interval_sub : Ioo a (t + ε / 2) ⊆ J := by
          intro r hr
          have hr_gt_a : a < r := hr.1
          have hr_lt_v : r < t + ε / 2 := hr.2
          by_cases h : b ≤ r
          · have h_icc : r ∈ Icc ((a + b) / 2) (t + ε / 2) :=
              ⟨by nlinarith, by linarith⟩
            exact (hJ_ord.out' ha_val_J hvJ) h_icc
          · have hr_lt_b : r < b := by linarith
            exact hSub ⟨hr_gt_a, hr_lt_b⟩
        have h_restrict : IsCaratheodorySolution f Ω y (Ioo a (t + ε / 2)) :=
          hSol_y.restrict f Ω y (Ioo a (t + ε / 2)) J h_interval_sub
        have h_contra := hRight (t + ε / 2) hv_gt_b y h_restrict
        rcases h_contra with ⟨t', ht', h_ne⟩
        exfalso; exact h_ne (hEq t' ht')

/-- Absolute continuity on a set only depends on the values of the function on that set. -/
lemma ACOnInterval.congr_on {n : ℕ} {x y : ℝ → (Fin n → ℝ)} {K : Set ℝ}
    (h : ACOnInterval x K) (heq : ∀ t ∈ K, y t = x t) : ACOnInterval y K := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h ε hε
  refine ⟨δ, hδ, fun k a b hab hdisj hsum => ?_⟩
  have := H k a b hab hdisj hsum
  refine le_of_eq_of_le ?_ this
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [heq _ (hab i).1, heq _ (hab i).2.1]

/-- Pražák Theorem 9 (Maximal Extension Theorem):
    Let `f ∈ CAR(Ω)` with open `Ω ⊆ ℝ × ℝ^n`. Every Carathéodory solution `(x, Ioo a b)`
    admits at least one maximal extension `(x_tilde, J)`, where `J ⊇ Ioo a b` is an open
    interval of `ℝ` (open and order-connected; its endpoints may be `±∞`, e.g. `f = 0` on
    `Ioo 0 1` extends to `ℝ`). Maximality is `IsMaximalSolution`: no proper extension to a
    larger open interval exists.  The proof is Zorn's lemma on pairs `(J, y)` ordered by
    extension, with chains glued by taking unions (local absolute continuity via compactness,
    a.e. differentiability via a countable subcover). -/
theorem caratheodory_maximal_extension {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (_hΩ : IsOpen Ω) (_hCAR : CaratheodoryFun f Ω)
    (x : ℝ → (Fin n → ℝ)) (a b : ℝ) (_hab : a < b)
    (hSol : IsCaratheodorySolution f Ω x (Ioo a b)) :
    ∃ (J : Set ℝ) (x_tilde : ℝ → (Fin n → ℝ)),
      IsOpen J ∧ J.OrdConnected ∧ Ioo a b ⊆ J ∧
      IsMaximalSolution f Ω x_tilde J ∧
      (∀ t ∈ Ioo a b, x_tilde t = x t) := by
  classical
  let P : Set ℝ × (ℝ → (Fin n → ℝ)) → Prop := fun p =>
    IsOpen p.1 ∧ p.1.OrdConnected ∧ Ioo a b ⊆ p.1 ∧ IsCaratheodorySolution f Ω p.2 p.1 ∧
      ∀ t ∈ Ioo a b, p.2 t = x t
  let r : {p // P p} → {p // P p} → Prop := fun p q =>
    p.1.1 ⊆ q.1.1 ∧ ∀ t ∈ p.1.1, q.1.2 t = p.1.2 t
  have hbase : P (Ioo a b, x) :=
    ⟨isOpen_Ioo, ordConnected_Ioo, subset_rfl, hSol, fun _ _ => rfl⟩
  have hrefl : ∀ q, r q q := fun q => ⟨subset_rfl, fun _ _ => rfl⟩
  have htrans : ∀ {p q s}, r p q → r q s → r p s := by
    intro p q s hpq hqs
    exact ⟨hpq.1.trans hqs.1, fun t ht => by rw [hqs.2 t (hpq.1 ht), hpq.2 t ht]⟩
  have hchain : ∀ c : Set {p // P p}, IsChain r c → ∃ ub, ∀ q ∈ c, r q ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨(Ioo a b, x), hbase⟩, fun q hq => absurd hq (Set.notMem_empty _)⟩
    have htot : ∀ {p q}, p ∈ c → q ∈ c → r p q ∨ r q p := by
      intro p q hp hq
      by_cases h : p = q
      · subst h; exact Or.inl (hrefl _)
      · exact hc hp hq h
    -- glued function
    obtain ⟨y, hy⟩ : ∃ y : ℝ → (Fin n → ℝ), ∀ q ∈ c, ∀ t ∈ q.1.1, y t = q.1.2 t := by
      refine ⟨fun t => if h : ∃ q ∈ c, t ∈ q.1.1 then h.choose.1.2 t else 0, ?_⟩
      intro q hq t ht
      have h : ∃ q ∈ c, t ∈ q.1.1 := ⟨q, hq, ht⟩
      show (if h : ∃ q ∈ c, t ∈ q.1.1 then h.choose.1.2 t else 0) = _
      simp only [h, ↓reduceDIte]
      obtain ⟨hq', ht'⟩ := h.choose_spec
      rcases htot hq hq' with h1 | h1
      · exact h1.2 t ht
      · exact (h1.2 t ht').symm
    let Us : Set (Set ℝ) := (fun q : {p // P p} => q.1.1) '' c
    have hUs_open : ∀ u ∈ Us, IsOpen u := by
      rintro u ⟨q, _, rfl⟩; exact q.2.1
    have hUs_dir : DirectedOn (· ⊆ ·) Us := by
      rintro u ⟨p, hp, rfl⟩ v ⟨q, hq, rfl⟩
      rcases htot hp hq with h1 | h1
      · exact ⟨q.1.1, ⟨q, hq, rfl⟩, h1.1, subset_rfl⟩
      · exact ⟨p.1.1, ⟨p, hp, rfl⟩, subset_rfl, h1.1⟩
    have hUs_ne : Us.Nonempty := hne.image _
    have hUs_open' : IsOpen (⋃₀ Us) := isOpen_sUnion hUs_open
    have hmem : ∀ t ∈ ⋃₀ Us, ∃ q ∈ c, t ∈ q.1.1 := by
      rintro t ⟨u, ⟨q, hq, rfl⟩, ht⟩; exact ⟨q, hq, ht⟩
    have hP : P (⋃₀ Us, y) := by
      refine ⟨hUs_open', ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · refine ⟨fun u hu v hv w hw => ?_⟩
        obtain ⟨q1, hq1, hu'⟩ := hmem u hu
        obtain ⟨q2, hq2, hv'⟩ := hmem v hv
        rcases htot hq1 hq2 with h1 | h1
        · exact ⟨q2.1.1, ⟨q2, hq2, rfl⟩,
            q2.2.2.1.out (h1.1 hu') hv' hw⟩
        · exact ⟨q1.1.1, ⟨q1, hq1, rfl⟩,
            q1.2.2.1.out hu' (h1.1 hv') hw⟩
      · obtain ⟨q, hq⟩ := hne
        exact q.2.2.2.1.trans (fun t ht => ⟨q.1.1, ⟨q, hq, rfl⟩, ht⟩)
      · intro t ht
        obtain ⟨q, hq, htq⟩ := hmem t ht
        show (t, y t) ∈ Ω
        rw [hy q hq t htq]
        exact q.2.2.2.2.1.1 t htq
      · intro K hK hKsub
        obtain ⟨u, ⟨q, hq, rfl⟩, hKq⟩ :=
          hK.elim_directedOn_cover Us hUs_open hKsub hUs_dir hUs_ne
        exact (q.2.2.2.2.1.2.1 K hK hKq).congr_on (fun t ht => hy q hq t (hKq ht))
      · obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable Us hUs_open
        rw [← hTU, Set.sUnion_eq_biUnion,
          MeasureTheory.ae_restrict_biUnion_iff (fun u => u) hTc]
        intro u hu
        obtain ⟨q, hq, rfl⟩ := hTS hu
        have hqo : IsOpen q.1.1 := q.2.1
        filter_upwards [q.2.2.2.2.1.2.2, MeasureTheory.ae_restrict_mem hqo.measurableSet]
          with t ht htmem
        have heq : y =ᶠ[𝓝 t] q.1.2 :=
          Filter.eventually_of_mem (hqo.mem_nhds htmem) fun u hu => hy q hq u hu
        rw [hy q hq t htmem]
        exact ht.congr_of_eventuallyEq heq
      · intro t ht
        obtain ⟨q, hq⟩ := hne
        have htq : t ∈ q.1.1 := q.2.2.2.1 ht
        show y t = x t
        rw [hy q hq t htq]
        exact q.2.2.2.2.2 t ht
    exact ⟨⟨(⋃₀ Us, y), hP⟩, fun q hq =>
      ⟨fun t ht => ⟨q.1.1, ⟨q, hq, rfl⟩, ht⟩, fun t ht => hy q hq t ht⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := r) hchain htrans
  obtain ⟨hmo, hmord, hmsub, hmsol, hmeq⟩ := m.2
  refine ⟨m.1.1, m.1.2, hmo, hmord, hmsub, ⟨hmsol, ?_⟩, hmeq⟩
  intro y' J' hJo hJord hsol hsub heq
  let q' : {p // P p} := ⟨(J', y'), hJo, hJord, hmsub.trans hsub, hsol,
    fun t ht => (heq t (hmsub ht)).trans (hmeq t ht)⟩
  have h := hm q' ⟨hsub, fun t ht => heq t ht⟩
  exact Set.Subset.antisymm hsub h.1

lemma car_acloc_continuousOn {n : ℕ} (x : ℝ → (Fin n → ℝ)) (a b : ℝ)
    (h : ACLocOnInterval x (Ioo a b)) : ContinuousOn x (Ioo a b) := by
  intro t ht
  have hε : 0 < min (t - a) (b - t) / 2 :=
    half_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))
  set ε := min (t - a) (b - t) / 2 with hεdef
  have h1 : ε ≤ (t - a) / 2 := by
    have := min_le_left (t - a) (b - t); rw [hεdef]; linarith
  have h2 : ε ≤ (b - t) / 2 := by
    have := min_le_right (t - a) (b - t); rw [hεdef]; linarith
  have hsub : Icc (t - ε) (t + ε) ⊆ Ioo a b := by
    intro s hs
    exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have hc := ac_implies_continuous x _ (h _ isCompact_Icc hsub)
  exact (hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-- Integrability of `s ↦ f (s, x s)` when the graph stays in a compact `K ⊆ Ω` over `Ioo c d`
(with `Ioo c d ⊆ Ioo a b`, `x` a solution on `Ioo a b`). -/
lemma car_integrable_of_graph_compact {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (x : ℝ → (Fin n → ℝ)) (a b : ℝ) (hSol : IsCaratheodorySolution f Ω x (Ioo a b))
    (K : Set (ℝ × (Fin n → ℝ))) (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    (c d : ℝ) (hcd : Ioo c d ⊆ Ioo a b)
    (hall : ∀ t ∈ Ioo c d, (t, x t) ∈ K) :
    IntegrableOn (fun s => f (s, x s)) (Ioo c d) := by
  classical
  have hcov : ∀ p ∈ K, ∃ δ > 0, ∃ Δ > 0, OpenCylinder p.1 p.2 δ Δ ⊆ Ω ∧
      ∃ (m : ℝ → ℝ), IntegrableOn m (Ioo (p.1 - δ) (p.1 + δ)) ∧
        (∀ y ∈ Metric.ball p.2 Δ, AEStronglyMeasurable (fun t => f (t, y))
          (volume.restrict (Ioo (p.1 - δ) (p.1 + δ)))) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo (p.1 - δ) (p.1 + δ))),
          ContinuousOn (fun y => f (t, y)) (Metric.ball p.2 Δ)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo (p.1 - δ) (p.1 + δ))),
          ∀ y ∈ Metric.ball p.2 Δ, ‖f (t, y)‖ ≤ m t) :=
    fun p hp => hCAR p (hK_sub hp)
  choose! δ0 hδ Δ0 hΔ hcyl m hm hmeas hcont hbound using hcov
  obtain ⟨T, hTK, hTcov⟩ := hK_comp.elim_nhds_subcover
    (fun p => OpenCylinder p.1 p.2 (δ0 p) (Δ0 p)) (fun p hp => by
      refine IsOpen.mem_nhds ?_ ?_
      · exact isOpen_Ioo.prod Metric.isOpen_ball
      · exact ⟨⟨by linarith [hδ p hp], by linarith [hδ p hp]⟩, Metric.mem_ball_self (hΔ p hp)⟩)
  set G : ℝ → ℝ := fun s => ∑ p ∈ T,
    (Ioo (p.1 - δ0 p) (p.1 + δ0 p)).indicator (fun s => ‖m p s‖) s with hG
  have hG_int : Integrable G volume :=
    integrable_finsetSum _ (fun p hp =>
      IntegrableOn.integrable_indicator
        (show IntegrableOn (fun s => ‖m p s‖) (Ioo (p.1 - δ0 p) (p.1 + δ0 p)) volume from
          (hm p (hTK p hp)).norm) measurableSet_Ioo)
  have hae1 : ∀ᵐ s : ℝ, ∀ p ∈ T, s ∈ Ioo (p.1 - δ0 p) (p.1 + δ0 p) →
      ∀ y ∈ Metric.ball p.2 (Δ0 p), ‖f (s, y)‖ ≤ m p s := by
    rw [Filter.eventually_all_finset]
    intro p hp
    exact (ae_restrict_iff' measurableSet_Ioo).1 (hbound p (hTK p hp))
  have hae : ∀ᵐ s ∂(volume.restrict (Ioo c d)), ‖f (s, x s)‖ ≤ G s := by
    filter_upwards [ae_restrict_of_ae hae1, ae_restrict_mem measurableSet_Ioo] with s hs hsmem
    have hsK := hall s hsmem
    obtain ⟨p, hpT, hpc⟩ := Set.mem_iUnion₂.1 (hTcov hsK)
    have hpc' : s ∈ Ioo (p.1 - δ0 p) (p.1 + δ0 p) ∧ x s ∈ Metric.ball p.2 (Δ0 p) := hpc
    have h1 := hs p hpT hpc'.1 (x s) hpc'.2
    have h2 : ‖m p s‖ ≤ G s := by
      have := Finset.single_le_sum (f := fun p => (Ioo (p.1 - δ0 p) (p.1 + δ0 p)).indicator
        (fun s => ‖m p s‖) s) (fun i _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _) hpT
      rw [Set.indicator_of_mem hpc'.1] at this
      exact this
    exact h1.trans ((le_abs_self _).trans (by simpa using h2))
  have hmeasF : AEStronglyMeasurable (fun s => f (s, x s)) (volume.restrict (Ioo c d)) := by
    have hd : ∀ᵐ s ∂(volume.restrict (Ioo c d)), HasDerivAt x (f (s, x s)) s :=
      ae_restrict_of_ae_restrict_of_subset hcd hSol.2.2
    refine ((measurable_deriv x).aestronglyMeasurable).congr ?_
    filter_upwards [hd] with s hs using hs.deriv
  exact Integrable.mono' hG_int.integrableOn hmeasF hae

/-- Transfer of AC from an integral representation on a compact-containing interval. -/
lemma car_ac_of_integral {n : ℕ} (w : ℝ → (Fin n → ℝ)) (h : ℝ → (Fin n → ℝ)) (t0 : ℝ)
    (c0 : Fin n → ℝ) (I J : Set ℝ) (hIord : OrdConnected I) (ht0 : t0 ∈ I) (hJI : J ⊆ I)
    (hint : IntegrableOn h I) (hw : ∀ t ∈ I, w t = c0 + ∫ s in t0..t, h s) :
    ACOnInterval w J := by
  have hΦ := L1_indefinite_integral_ac h I hIord t0 ht0 hint
  intro ε hε
  obtain ⟨δ', hδ', hδ⟩ := hΦ ε hε
  refine ⟨δ', hδ', fun k a b hab hdisj hsum => ?_⟩
  have := hδ k a b (fun i => ⟨hJI (hab i).1, hJI (hab i).2.1, (hab i).2.2⟩) hdisj hsum
  refine le_of_eq_of_le ?_ this
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hw _ (hJI (hab i).2.1), hw _ (hJI (hab i).1)]
  congr 1
  abel

/-- Solutions on an interval whose graph stays in a compact set can be extended to the right. -/
lemma car_right_extend {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hΩ : IsOpen Ω) (hCAR : CaratheodoryFun f Ω)
    (x : ℝ → (Fin n → ℝ)) (a b : ℝ) (hSol : IsCaratheodorySolution f Ω x (Ioo a b))
    (K : Set (ℝ × (Fin n → ℝ))) (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    (t0 : ℝ) (ht0 : t0 ∈ Ioo a b)
    (hall : ∀ t ∈ Ioo a b, t0 < t → (t, x t) ∈ K) :
    ∃ c > b, ∃ w : ℝ → (Fin n → ℝ), IsCaratheodorySolution f Ω w (Ioo a c) ∧
      ∀ t ∈ Ioo a b, w t = x t := by
  classical
  have hxc : ContinuousOn x (Ioo a b) := car_acloc_continuousOn x a b hSol.2.1
  have hb_lt : t0 < b := ht0.2
  have hxeq := (caratheodory_integral_equivalence f Ω hCAR x (Ioo a b) ordConnected_Ioo hxc
    hSol.1).1 hSol
  -- Step A : integrability and limit
  have hF_Ioo : IntegrableOn (fun s => f (s, x s)) (Ioo t0 b) :=
    car_integrable_of_graph_compact f Ω hCAR x a b hSol K hK_comp hK_sub t0 b
      (fun s hs => ⟨ht0.1.trans hs.1, hs.2⟩) (fun s hs => hall s ⟨ht0.1.trans hs.1, hs.2⟩ hs.1)
  have hF_Ioc : IntegrableOn (fun s => f (s, x s)) (Ioc t0 b) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hF_Ioo
  have hF_ii : IntervalIntegrable (fun s => f (s, x s)) volume t0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_lt.le).2 hF_Ioc
  set L : Fin n → ℝ := x t0 + ∫ s in t0..b, f (s, x s) with hL
  have hprim : ContinuousOn (fun t => ∫ s in t0..t, f (s, x s)) (uIcc t0 b) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le hb_lt.le]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb_lt.le).1 hF_ii)
  have hlim : Tendsto x (𝓝[<] b) (𝓝 L) := by
    have h1 : Tendsto (fun t => x t0 + ∫ s in t0..t, f (s, x s)) (𝓝[<] b)
        (𝓝 (x t0 + ∫ s in t0..b, f (s, x s))) := by
      refine tendsto_const_nhds.add ?_
      have hcw : ContinuousWithinAt (fun t => ∫ s in t0..t, f (s, x s)) (uIcc t0 b) b :=
        hprim b (by rw [uIcc_of_le hb_lt.le]; exact right_mem_Icc.2 hb_lt.le)
      exact hcw.tendsto.mono_left (nhdsWithin_le_of_mem (by
        rw [uIcc_of_le hb_lt.le]; exact Icc_mem_nhdsLT hb_lt))
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hb_lt] with s hs
    have := hxeq t0 ht0 s ⟨ht0.1.trans hs.1, hs.2⟩
    rw [← this]; abel
  have hbL : (b, L) ∈ K := by
    have hg : Tendsto (fun s => (s, x s)) (𝓝[<] b) (𝓝 (b, L)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim
    refine hK_comp.isClosed.mem_of_tendsto hg ?_
    filter_upwards [Ioo_mem_nhdsLT hb_lt] with s hs
    exact hall s ⟨ht0.1.trans hs.1, hs.2⟩ hs.1
  obtain ⟨δ, hδ, z, hzSol, hz0⟩ := peano_caratheodory_existence f Ω hΩ hCAR b L (hK_sub hbL)
  have hzc : ContinuousOn z (Ioo (b - δ) (b + δ)) := car_acloc_continuousOn z _ _ hzSol.2.1
  have hzeq := (caratheodory_integral_equivalence f Ω hCAR z _ ordConnected_Ioo hzc
    hzSol.1).1 hzSol
  have hbmem : b ∈ Ioo (b - δ) (b + δ) := ⟨by linarith, by linarith⟩
  set w : ℝ → (Fin n → ℝ) := fun t => if t < b then x t else z t with hw
  have hw_lt : ∀ t, t < b → w t = x t := fun t ht => by simp [hw, ht]
  have hw_ge : ∀ t, b ≤ t → w t = z t := fun t ht => by simp [hw, not_lt.2 ht]
  refine ⟨b + δ, by linarith, w, ⟨?_, ?_, ?_⟩, fun t ht => hw_lt t ht.2⟩
  · -- graph
    intro t ht
    by_cases htb : t < b
    · rw [hw_lt t htb]; exact hSol.1 t ⟨ht.1, htb⟩
    · rw [hw_ge t (not_lt.1 htb)]
      exact hzSol.1 t ⟨by linarith [not_lt.1 htb], ht.2⟩
  · -- AC loc
    have hne : ∀ᵐ s : ℝ, s ∉ ({b} : Set ℝ) := (Set.countable_singleton b).ae_notMem volume
    set Fw : ℝ → (Fin n → ℝ) := fun s => f (s, w s) with hFw
    have hFw_Ioc : IntegrableOn Fw (Ioc t0 b) := by
      refine hF_Ioc.congr_fun_ae ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
      filter_upwards [hne] with s hsb hs
      have : s < b := lt_of_le_of_ne hs.2 hsb
      simp [hFw, hw_lt s this]
    have hFw_z : ∀ v, b ≤ v → v < b + δ → IntegrableOn Fw (Icc b v) := by
      intro v hbv hv
      have hsub : Icc b v ⊆ Ioo (b - δ) (b + δ) :=
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have := caratheodory_integrableOn_compact f Ω hCAR z hzc hzSol.1 isCompact_Icc hsub
      exact this.congr_fun (fun s hs => by simp [hFw, hw_ge s hs.1]) measurableSet_Icc
    have hFw_x : ∀ u, a < u → u ≤ t0 → IntegrableOn Fw (Icc u t0) := by
      intro u hau hut
      have hsub : Icc u t0 ⊆ Ioo a b := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have := caratheodory_integrableOn_compact f Ω hCAR x hxc hSol.1 isCompact_Icc hsub
      exact this.congr_fun (fun s hs => by
        simp [hFw, hw_lt s (lt_of_le_of_lt hs.2 hb_lt)]) measurableSet_Icc
    have hFw_int : ∀ u v, a < u → u ≤ t0 → b ≤ v → v < b + δ → IntegrableOn Fw (Icc u v) := by
      intro u v hau hut hbv hv
      refine (((hFw_x u hau hut).union hFw_Ioc).union (hFw_z v hbv hv)).mono_set ?_
      intro s hs
      rcases le_or_gt s t0 with h1 | h1
      · exact Or.inl (Or.inl ⟨hs.1, h1⟩)
      · rcases le_or_gt s b with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr ⟨h2.le, hs.2⟩
    have hbase : ∀ t ∈ Ioo a (b + δ), w t = x t0 + ∫ s in t0..t, Fw s := by
      intro t ht
      by_cases htb : t < b
      · rw [hw_lt t htb]
        have h1 := hxeq t0 ht0 t ⟨ht.1, htb⟩
        have h2 : ∫ s in t0..t, Fw s = ∫ s in t0..t, f (s, x s) := by
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          have : s < b := by
            rcases Set.mem_uIcc.1 hs with h | h <;> linarith [h.2]
          simp [hFw, hw_lt s this]
        rw [h2, ← h1]; abel
      · have hbt : b ≤ t := not_lt.1 htb
        have hI1 : IntervalIntegrable Fw volume t0 b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_lt.le).2 hFw_Ioc
        have hI2 : IntervalIntegrable Fw volume b t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hbt).2 (hFw_z t hbt ht.2)
        have h1 : ∫ s in t0..t, Fw s = (∫ s in t0..b, Fw s) + ∫ s in b..t, Fw s :=
          (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
        have h2 : ∫ s in t0..b, Fw s = ∫ s in t0..b, f (s, x s) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hne] with s hsb hs
          rw [uIoc_of_le hb_lt.le] at hs
          have : s < b := lt_of_le_of_ne hs.2 hsb
          simp [hFw, hw_lt s this]
        have h3 : ∫ s in b..t, Fw s = ∫ s in b..t, f (s, z s) := by
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [uIcc_of_le hbt] at hs
          simp [hFw, hw_ge s hs.1]
        have h4 := hzeq b hbmem t ⟨by linarith [ht.1, hbt], ht.2⟩
        have h5 : z t = L + ∫ s in b..t, f (s, z s) := by rw [← hz0, ← h4]; abel
        rw [hw_ge t hbt, h1, h2, h3, h5, hL]; abel
    intro J hJ hJsub
    have hJ1c : IsCompact (insert t0 (insert b J)) := (hJ.insert b).insert t0
    have hJ1sub : insert t0 (insert b J) ⊆ Ioo a (b + δ) := by
      intro s hs
      rcases hs with h | h | h
      · rw [h]; exact ⟨ht0.1, by linarith [ht0.2]⟩
      · rw [h]; exact ⟨by linarith [ht0.1, ht0.2], by linarith⟩
      · exact hJsub h
    have hne1 : (insert t0 (insert b J)).Nonempty := ⟨t0, mem_insert _ _⟩
    have hu_mem := hJ1c.sInf_mem hne1
    have hv_mem := hJ1c.sSup_mem hne1
    have hut : sInf (insert t0 (insert b J)) ≤ t0 :=
      csInf_le hJ1c.bddBelow (mem_insert _ _)
    have hbv : b ≤ sSup (insert t0 (insert b J)) :=
      le_csSup hJ1c.bddAbove (mem_insert_of_mem _ (mem_insert _ _))
    have hau := (hJ1sub hu_mem).1
    have hvd := (hJ1sub hv_mem).2
    have hJsubI : J ⊆ Icc (sInf (insert t0 (insert b J))) (sSup (insert t0 (insert b J))) :=
      fun s hs => ⟨csInf_le hJ1c.bddBelow (mem_insert_of_mem _ (mem_insert_of_mem _ hs)),
        le_csSup hJ1c.bddAbove (mem_insert_of_mem _ (mem_insert_of_mem _ hs))⟩
    have hIsub := ordConnected_Ioo.out (hJ1sub hu_mem) (hJ1sub hv_mem)
    exact car_ac_of_integral w Fw t0 (x t0) _ J ordConnected_Icc ⟨hut, ht0.2.le.trans hbv⟩
      hJsubI (hFw_int _ _ hau hut hbv hvd) (fun t ht => hbase t (hIsub ht))
  · -- derivative a.e.
    have hx' := (ae_restrict_iff' measurableSet_Ioo).1 hSol.2.2
    have hz' := (ae_restrict_iff' measurableSet_Ioo).1 hzSol.2.2
    have hne : ∀ᵐ s : ℝ, s ∉ ({b} : Set ℝ) := (Set.countable_singleton b).ae_notMem volume
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [hx', hz', hne] with s hsx hsz hsb hs
    have hsb' : s ≠ b := hsb
    rcases lt_or_gt_of_ne hsb' with hlt | hgt
    · have h1 := hsx ⟨hs.1, hlt⟩
      have heq : w =ᶠ[𝓝 s] x := by
        filter_upwards [Iio_mem_nhds hlt] with u hu using hw_lt u hu
      rw [hw_lt s hlt]
      exact h1.congr_of_eventuallyEq heq
    · have h1 := hsz ⟨by linarith [hs.1, hgt], by linarith [hs.2]⟩
      have heq : w =ᶠ[𝓝 s] z := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu using hw_ge u hu.le
      rw [hw_ge s hgt.le]
      exact h1.congr_of_eventuallyEq heq

/-- Solutions on an interval whose graph stays in a compact set can be extended to the left. -/
lemma car_left_extend {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hΩ : IsOpen Ω) (hCAR : CaratheodoryFun f Ω)
    (x : ℝ → (Fin n → ℝ)) (a b : ℝ) (hSol : IsCaratheodorySolution f Ω x (Ioo a b))
    (K : Set (ℝ × (Fin n → ℝ))) (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    (t0 : ℝ) (ht0 : t0 ∈ Ioo a b)
    (hall : ∀ t ∈ Ioo a b, t < t0 → (t, x t) ∈ K) :
    ∃ c < a, ∃ w : ℝ → (Fin n → ℝ), IsCaratheodorySolution f Ω w (Ioo c b) ∧
      ∀ t ∈ Ioo a b, w t = x t := by
  classical
  have hxc : ContinuousOn x (Ioo a b) := car_acloc_continuousOn x a b hSol.2.1
  have ha_lt : a < t0 := ht0.1
  have hxeq := (caratheodory_integral_equivalence f Ω hCAR x (Ioo a b) ordConnected_Ioo hxc
    hSol.1).1 hSol
  have hF_Ioo : IntegrableOn (fun s => f (s, x s)) (Ioo a t0) :=
    car_integrable_of_graph_compact f Ω hCAR x a b hSol K hK_comp hK_sub a t0
      (fun s hs => ⟨hs.1, hs.2.trans ht0.2⟩) (fun s hs => hall s ⟨hs.1, hs.2.trans ht0.2⟩ hs.2)
  have hF_Ioc : IntegrableOn (fun s => f (s, x s)) (Ioc a t0) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hF_Ioo
  have hF_ii' : IntervalIntegrable (fun s => f (s, x s)) volume a t0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt.le).2 hF_Ioc
  have hF_ii : IntervalIntegrable (fun s => f (s, x s)) volume t0 a := hF_ii'.symm
  set L : Fin n → ℝ := x t0 + ∫ s in t0..a, f (s, x s) with hL
  have hprim : ContinuousOn (fun t => ∫ s in t0..t, f (s, x s)) (uIcc t0 a) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_comm, uIcc_of_le ha_lt.le]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha_lt.le).1 hF_ii')
  have hlim : Tendsto x (𝓝[>] a) (𝓝 L) := by
    have h1 : Tendsto (fun t => x t0 + ∫ s in t0..t, f (s, x s)) (𝓝[>] a)
        (𝓝 (x t0 + ∫ s in t0..a, f (s, x s))) := by
      refine tendsto_const_nhds.add ?_
      have hcw : ContinuousWithinAt (fun t => ∫ s in t0..t, f (s, x s)) (uIcc t0 a) a :=
        hprim a (by rw [uIcc_comm, uIcc_of_le ha_lt.le]; exact left_mem_Icc.2 ha_lt.le)
      exact hcw.tendsto.mono_left (nhdsWithin_le_of_mem (by
        rw [uIcc_comm, uIcc_of_le ha_lt.le]; exact Icc_mem_nhdsGT ha_lt))
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha_lt] with s hs
    have := hxeq t0 ht0 s ⟨hs.1, hs.2.trans ht0.2⟩
    rw [← this]; abel
  have haL : (a, L) ∈ K := by
    have hg : Tendsto (fun s => (s, x s)) (𝓝[>] a) (𝓝 (a, L)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim
    refine hK_comp.isClosed.mem_of_tendsto hg ?_
    filter_upwards [Ioo_mem_nhdsGT ha_lt] with s hs
    exact hall s ⟨hs.1, hs.2.trans ht0.2⟩ hs.2
  obtain ⟨δ, hδ, z, hzSol, hz0⟩ := peano_caratheodory_existence f Ω hΩ hCAR a L (hK_sub haL)
  have hzc : ContinuousOn z (Ioo (a - δ) (a + δ)) := car_acloc_continuousOn z _ _ hzSol.2.1
  have hzeq := (caratheodory_integral_equivalence f Ω hCAR z _ ordConnected_Ioo hzc
    hzSol.1).1 hzSol
  have hamem : a ∈ Ioo (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
  set w : ℝ → (Fin n → ℝ) := fun t => if a < t then x t else z t with hw
  have hw_gt : ∀ t, a < t → w t = x t := fun t ht => by simp [hw, ht]
  have hw_le : ∀ t, t ≤ a → w t = z t := fun t ht => by simp [hw, not_lt.2 ht]
  refine ⟨a - δ, by linarith, w, ⟨?_, ?_, ?_⟩, fun t ht => hw_gt t ht.1⟩
  · intro t ht
    by_cases hta : a < t
    · rw [hw_gt t hta]; exact hSol.1 t ⟨hta, ht.2⟩
    · rw [hw_le t (not_lt.1 hta)]
      exact hzSol.1 t ⟨ht.1, by linarith [not_lt.1 hta]⟩
  · have hne : ∀ᵐ s : ℝ, s ∉ ({a} : Set ℝ) := (Set.countable_singleton a).ae_notMem volume
    set Fw : ℝ → (Fin n → ℝ) := fun s => f (s, w s) with hFw
    have hFw_Ioc : IntegrableOn Fw (Ioc a t0) :=
      hF_Ioc.congr_fun (fun s hs => by simp [hFw, hw_gt s hs.1]) measurableSet_Ioc
    have hFw_z : ∀ v, a - δ < v → v ≤ a → IntegrableOn Fw (Icc v a) := by
      intro v hv hva
      have hsub : Icc v a ⊆ Ioo (a - δ) (a + δ) :=
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have := caratheodory_integrableOn_compact f Ω hCAR z hzc hzSol.1 isCompact_Icc hsub
      exact this.congr_fun (fun s hs => by simp [hFw, hw_le s hs.2]) measurableSet_Icc
    have hFw_x : ∀ v, t0 ≤ v → v < b → IntegrableOn Fw (Icc t0 v) := by
      intro v hv hvb
      have hsub : Icc t0 v ⊆ Ioo a b := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have := caratheodory_integrableOn_compact f Ω hCAR x hxc hSol.1 isCompact_Icc hsub
      exact this.congr_fun (fun s hs => by
        simp [hFw, hw_gt s (lt_of_lt_of_le ha_lt hs.1)]) measurableSet_Icc
    have hFw_int : ∀ u v, a - δ < u → u ≤ a → t0 ≤ v → v < b → IntegrableOn Fw (Icc u v) := by
      intro u v hu hua htv hvb
      refine (((hFw_z u hu hua).union hFw_Ioc).union (hFw_x v htv hvb)).mono_set ?_
      intro s hs
      rcases le_or_gt s a with h1 | h1
      · exact Or.inl (Or.inl ⟨hs.1, h1⟩)
      · rcases le_or_gt s t0 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr ⟨h2.le, hs.2⟩
    have hbase : ∀ t ∈ Ioo (a - δ) b, w t = x t0 + ∫ s in t0..t, Fw s := by
      intro t ht
      by_cases hta : a < t
      · rw [hw_gt t hta]
        have h1 := hxeq t0 ht0 t ⟨hta, ht.2⟩
        have h2 : ∫ s in t0..t, Fw s = ∫ s in t0..t, f (s, x s) := by
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          have : a < s := by
            rcases Set.mem_uIcc.1 hs with h | h <;> linarith [h.1]
          simp [hFw, hw_gt s this]
        rw [h2, ← h1]; abel
      · have hat : t ≤ a := not_lt.1 hta
        have hI1 : IntervalIntegrable Fw volume t0 a :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt.le).2 hFw_Ioc).symm
        have hI2 : IntervalIntegrable Fw volume a t :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hat).2 (hFw_z t ht.1 hat)).symm
        have h1 : ∫ s in t0..t, Fw s = (∫ s in t0..a, Fw s) + ∫ s in a..t, Fw s :=
          (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
        have h2 : ∫ s in t0..a, Fw s = ∫ s in t0..a, f (s, x s) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hne] with s hsa hs
          rw [uIoc_of_ge ha_lt.le] at hs
          simp [hFw, hw_gt s hs.1]
        have h3 : ∫ s in a..t, Fw s = ∫ s in a..t, f (s, z s) := by
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [uIcc_of_ge hat] at hs
          simp [hFw, hw_le s hs.2]
        have h4 := hzeq a hamem t ⟨ht.1, by linarith [hat]⟩
        have h5 : z t = L + ∫ s in a..t, f (s, z s) := by rw [← hz0, ← h4]; abel
        rw [hw_le t hat, h1, h2, h3, h5, hL]; abel
    intro J hJ hJsub
    have hJ1c : IsCompact (insert t0 (insert a J)) := (hJ.insert a).insert t0
    have hJ1sub : insert t0 (insert a J) ⊆ Ioo (a - δ) b := by
      intro s hs
      rcases hs with h | h | h
      · rw [h]; exact ⟨by linarith [ht0.1], ht0.2⟩
      · rw [h]; exact ⟨by linarith, ht0.1.trans ht0.2⟩
      · exact hJsub h
    have hne1 : (insert t0 (insert a J)).Nonempty := ⟨t0, mem_insert _ _⟩
    have hu_mem := hJ1c.sInf_mem hne1
    have hv_mem := hJ1c.sSup_mem hne1
    have hua : sInf (insert t0 (insert a J)) ≤ a :=
      csInf_le hJ1c.bddBelow (mem_insert_of_mem _ (mem_insert _ _))
    have htv : t0 ≤ sSup (insert t0 (insert a J)) :=
      le_csSup hJ1c.bddAbove (mem_insert _ _)
    have hau := (hJ1sub hu_mem).1
    have hvb := (hJ1sub hv_mem).2
    have hJsubI : J ⊆ Icc (sInf (insert t0 (insert a J))) (sSup (insert t0 (insert a J))) :=
      fun s hs => ⟨csInf_le hJ1c.bddBelow (mem_insert_of_mem _ (mem_insert_of_mem _ hs)),
        le_csSup hJ1c.bddAbove (mem_insert_of_mem _ (mem_insert_of_mem _ hs))⟩
    have hIsub := ordConnected_Ioo.out (hJ1sub hu_mem) (hJ1sub hv_mem)
    exact car_ac_of_integral w Fw t0 (x t0) _ J ordConnected_Icc ⟨hua.trans ha_lt.le, htv⟩
      hJsubI (hFw_int _ _ hau hua htv hvb) (fun t ht => hbase t (hIsub ht))
  · have hx' := (ae_restrict_iff' measurableSet_Ioo).1 hSol.2.2
    have hz' := (ae_restrict_iff' measurableSet_Ioo).1 hzSol.2.2
    have hne : ∀ᵐ s : ℝ, s ∉ ({a} : Set ℝ) := (Set.countable_singleton a).ae_notMem volume
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [hx', hz', hne] with s hsx hsz hsa hs
    have hsa' : s ≠ a := hsa
    rcases lt_or_gt_of_ne hsa' with hlt | hgt
    · have h1 := hsz ⟨hs.1, by linarith [hlt]⟩
      have heq : w =ᶠ[𝓝 s] z := by
        filter_upwards [Iio_mem_nhds hlt] with u hu using hw_le u hu.le
      rw [hw_le s hlt.le]
      exact h1.congr_of_eventuallyEq heq
    · have h1 := hsx ⟨hgt, hs.2⟩
      have heq : w =ᶠ[𝓝 s] x := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu using hw_gt u hu
      rw [hw_gt s hgt]
      exact h1.congr_of_eventuallyEq heq

/-- Pražák Theorem 10 (Leaving the Compact Set):
    Let `f ∈ CAR(Ω)` with open `Ω ⊆ ℝ × ℝ^n`. If `(x, Ioo a b)` is a maximal solution in `Ω`
    and `K ⊂ Ω` is a compact set containing `(t0, x t0)` for some `t0 ∈ Ioo a b`,
    then `x` leaves `K` towards both endpoints:
    there exist `t1 > t0` and `t2 < t0` in `Ioo a b` such that `(t1, x t1) ∉ K` and `(t2, x t2) ∉ K`. -/
theorem caratheodory_leaving_compact {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hΩ : IsOpen Ω) (hCAR : CaratheodoryFun f Ω)
    (x : ℝ → (Fin n → ℝ)) (a b : ℝ) (hab : a < b) (hMax : IsMaximalSolution f Ω x (Ioo a b))
    (K : Set (ℝ × (Fin n → ℝ))) (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    (t0 : ℝ) (ht0 : t0 ∈ Ioo a b) (h_in_K : (t0, x t0) ∈ K) :
    (∃ t1 ∈ Ioo a b, t0 < t1 ∧ (t1, x t1) ∉ K) ∧
    (∃ t2 ∈ Ioo a b, t2 < t0 ∧ (t2, x t2) ∉ K) := by
  obtain ⟨hSol, hMax⟩ := hMax
  -- Suppose for contradiction that (t, x t) stays in K for all t ∈ (t0, b). Then the
  -- omega-limit set is nonempty and compact, and we can extend the solution beyond b.
  have h_right : ∃ t1 ∈ Ioo a b, t0 < t1 ∧ (t1, x t1) ∉ K := by
    by_contra! h_all_in
    -- h_all_in: ∀ t ∈ Ioo a b, t0 < t → (t, x t) ∈ K
    -- Then the graph of x on (t0, b) is contained in the compact set K.
    -- Show we can extend x past b to get a contradiction with maximality.
    obtain ⟨c, hc, w, hwSol, hwx⟩ :=
      car_right_extend f Ω hΩ hCAR x a b hSol K hK_comp hK_sub t0 ht0 h_all_in
    have hEq := hMax w (Ioo a c) isOpen_Ioo ordConnected_Ioo hwSol
      (fun t ht => ⟨ht.1, ht.2.trans hc⟩) (fun t ht => hwx t ht)
    have hb : b ∈ Ioo a c := ⟨hab, hc⟩
    rw [← hEq] at hb
    exact lt_irrefl b hb.2
  have h_left : ∃ t2 ∈ Ioo a b, t2 < t0 ∧ (t2, x t2) ∉ K := by
    -- Symmetric argument
    by_contra! h_all_in
    obtain ⟨c, hc, w, hwSol, hwx⟩ :=
      car_left_extend f Ω hΩ hCAR x a b hSol K hK_comp hK_sub t0 ht0 h_all_in
    have hEq := hMax w (Ioo c b) isOpen_Ioo ordConnected_Ioo hwSol
      (fun t ht => ⟨hc.trans ht.1, ht.2⟩) (fun t ht => hwx t ht)
    have ha : a ∈ Ioo c b := ⟨hc, hab⟩
    rw [← hEq] at ha
    exact lt_irrefl a ha.1
  exact ⟨h_right, h_left⟩

end SteinGate
