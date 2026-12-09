/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Combining the empirical and population grids

`OPEN_OBLIGATIONS.md` Obligation #11's chaining step needs a single grid point that is
simultaneously close to a target point `pt` in *two* senses: the empirical-disagreement sense
`cornerLe_uIcc_grid` supplies (`CvMOrthantGrid.lean`, sample-dependent quantile buckets), and the
population `cornerCdf` sense `cornerCdf_grid` supplies (`CvMCornerCdfGrid.lean`, a fixed
Lebesgue-uniform mesh). Those two grids are built by genuinely different constructions and do
not share grid points, so neither alone suffices.

**The combining idea.** Per coordinate `k`, both constructions round the target `t` on the
*correct side* (`c k` determines which): the empirical grid rounds to a point `g₁` with
`t`/`g₁` on the correct side and the interval between them carrying at most `ε/d` empirical
weight; the population grid rounds to a point `g₂` on the *same* side (this file adds the
missing "round up" mirror, `exists_uniform_grid_point_up`, alongside the existing "round down"
`exists_uniform_grid_point`) with raw distance `< ε/d`. Taking `max g₁ g₂` (round-down case) or
`min g₁ g₂` (round-up case) gives a single combined point that is *sandwiched* between `t` and
each of `g₁`, `g₂` individually — so by monotonicity, it inherits **both** bounds at once, at the
harmless cost of a combined grid `G₁ ∪ G₂` (additive, not multiplicative, in cardinality).

**What this closes.** `cornerLe_and_cornerCdf_grid`: for a fixed corner `c`, a finite sample `X`,
and `ε > 0`, a finite grid of size `≤ (⌈4d/ε⌉₊ + ⌈d/ε⌉₊ + 4)^d` — still polynomial in `1/ε` —
such that every evaluation point `pt` has a grid point simultaneously satisfying the
`cornerLe_uIcc_grid`-style empirical bound and the `cornerCdf_grid`-style population bound, both
`≤ ε`. Zero `sorry`.

**Honest scope.** The conditional Dudley-chaining step on `radCvmProcessRel`, and final wiring
through `cvmProcessRel_finiteSup_le_radCvmProcessRel`, remain.
-/
import SteinGate.CvM.CvMOrthantGrid
import SteinGate.CvM.CvMCornerCdfGrid
import SteinGate.CvM.CvMCornerCdfLipschitz

open Finset Set SteinGate
open scoped Classical

namespace SteinGate

/-- Ceiling-direction mirror of `exists_uniform_grid_point`, capped at `1` so the produced grid
point stays in `[0,1]` unconditionally. -/
theorem exists_uniform_grid_point_up {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ m : ℕ, m ≤ ⌈(1 : ℝ) / δ⌉₊ + 1 ∧ t ≤ min ((m : ℝ) * δ) 1 ∧
      min ((m : ℝ) * δ) 1 - t < δ := by
  set m := ⌈t / δ⌉₊ with hmdef
  have htnonneg : 0 ≤ t / δ := div_nonneg ht.1 hδ.le
  have hmge : t / δ ≤ (m : ℝ) := Nat.le_ceil _
  have hmlt : (m : ℝ) < t / δ + 1 := Nat.ceil_lt_add_one htnonneg
  have hb1 : t ≤ (m : ℝ) * δ := by rw [div_le_iff₀ hδ] at hmge; linarith
  have hb2 : (m : ℝ) * δ - t < δ := by
    have hstep : (m : ℝ) * δ < (t / δ + 1) * δ := mul_lt_mul_of_pos_right hmlt hδ
    have heq : (t / δ + 1) * δ = t + δ := by field_simp
    linarith
  refine ⟨m, ?_, le_min hb1 ht.2, ?_⟩
  · have h1 : t / δ ≤ 1 / δ := by gcongr; exact ht.2
    have h4 : (1 : ℝ) / δ ≤ (⌈(1 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (m : ℝ) ≤ (⌈(1 : ℝ) / δ⌉₊ : ℝ) + 1 := by linarith
    exact_mod_cast h3
  · rcases le_total ((m : ℝ) * δ) 1 with h | h
    · rw [min_eq_left h]; exact hb2
    · rw [min_eq_right h]; linarith [ht.2]

/-- **The combined empirical + population `d`-coordinate grid.** For a fixed corner `c`, a
finite sample `X`, and `ε > 0`, there is a finite grid such that every evaluation point `pt` has
a grid point `g` simultaneously close to `pt` in *both* the empirical-disagreement sense
(`cornerLe_uIcc_grid`) and the population `cornerCdf` sense (`cornerCdf_grid`). See the file
docstring for the full statement and proof idea. -/
theorem cornerLe_and_cornerCdf_grid {d N : ℕ} (hd : 0 < d) (c : Corner d) (X : Fin N → Fin d → ℝ)
    (hX : ∀ i k, X i k ∈ Icc (0 : ℝ) 1) (hXinj : ∀ k, Function.Injective (fun i => X i k))
    (ε : ℝ) (hε : 0 < ε) (hN : (0 : ℝ) < N) (hNε : (1 : ℝ) / N ≤ ε / (4 * d)) :
    ∃ Gd : Finset (Fin d → ℝ),
      Gd.card ≤ (⌈(4 * d : ℝ) / ε⌉₊ + ⌈(d : ℝ) / ε⌉₊ + 4) ^ d ∧
      ∀ pt : Fin d → ℝ, (∀ k, pt k ∈ Icc (0 : ℝ) 1) →
        ∃ pt' ∈ Gd, (∀ k, pt' k ∈ Icc (0 : ℝ) 1) ∧
          ((univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe c (X i) pt')).card : ℝ) / N
            ≤ ε ∧
          |cornerCdf c pt - cornerCdf c pt'| ≤ ε := by
  classical
  have hwsum : ∀ k : Fin d, ∑ _i : Fin N, (1 : ℝ) / N = 1 := by
    intro k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hwε : ∀ i : Fin N, (1 : ℝ) / N ≤ (ε / d) / 4 := by
    intro i
    have heq : ε / (4 * d) = (ε / d) / 4 := by ring
    linarith [hNε, heq.symm.le, heq.le]
  have cumIcc_shrink_left : ∀ (v : Fin N → ℝ) (a a' b : ℝ), a ≤ a' →
      cumIcc v (fun _ : Fin N => (1 : ℝ) / N) a' b ≤
        cumIcc v (fun _ : Fin N => (1 : ℝ) / N) a b := by
    intro v a a' b hle
    unfold cumIcc
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp only [mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hle.trans hj.1, hj.2⟩
    · intro j _ _; positivity
  have cumIcc_shrink_right : ∀ (v : Fin N → ℝ) (a b b' : ℝ), b' ≤ b →
      cumIcc v (fun _ : Fin N => (1 : ℝ) / N) a b' ≤
        cumIcc v (fun _ : Fin N => (1 : ℝ) / N) a b := by
    intro v a b b' hle
    unfold cumIcc
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp only [mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1, hj.2.trans hle⟩
    · intro j _ _; positivity
  set B : ℕ := ⌈(4 * d : ℝ) / ε⌉₊ + ⌈(d : ℝ) / ε⌉₊ + 4 with hBdef
  have hgrid : ∀ k : Fin d, ∃ Gk : Finset ℝ, Gk.card ≤ B ∧
      ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∃ g ∈ Gk, g ∈ Icc (0 : ℝ) 1 ∧
        (if c k then g ≤ t ∧ cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) g t ≤ ε / d
         else t ≤ g ∧ cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) t g ≤ ε / d) ∧
        |t - g| ≤ ε / d := by
    intro k
    set δ := ε / d with hδdef
    have hδpos : 0 < δ := by positivity
    by_cases hck : c k
    · obtain ⟨G1, hG1card, hG1⟩ := quantile_bucket_uIcc_down (fun i => X i k)
        (fun _ => (1 : ℝ) / N) (fun _ => by positivity) (le_of_eq (hwsum k)) (fun i => (hX i k).1)
        δ hδpos hwε (hXinj k)
      set G2 : Finset ℝ := (Finset.range (⌈(1 : ℝ) / δ⌉₊ + 1)).image (fun m : ℕ => (m : ℝ) * δ)
        with hG2def
      have hG2card : G2.card ≤ ⌈(1 : ℝ) / δ⌉₊ + 1 :=
        (Finset.card_image_le).trans (by rw [Finset.card_range])
      have hcardeq1 : ⌈(4 : ℝ) / δ⌉₊ = ⌈(4 * d : ℝ) / ε⌉₊ := by
        rw [hδdef]; congr 1; field_simp
      have hcardeq2 : ⌈(1 : ℝ) / δ⌉₊ = ⌈(d : ℝ) / ε⌉₊ := by
        rw [hδdef]; congr 1; field_simp
      refine ⟨G1 ∪ G2, ?_, ?_⟩
      · calc (G1 ∪ G2).card ≤ G1.card + G2.card := Finset.card_union_le _ _
          _ ≤ (⌈(4 : ℝ) / δ⌉₊ + 2) + (⌈(1 : ℝ) / δ⌉₊ + 1) := by omega
          _ ≤ B := by rw [hcardeq1, hcardeq2, hBdef]; omega
      · intro t ht
        obtain ⟨g1, hg1G1, hg1t, hgap1⟩ := hG1 t ht.1
        obtain ⟨m, hmle, hmgap⟩ := exists_uniform_grid_point hδpos t ht
        set g2 : ℝ := (m : ℝ) * δ with hg2def
        have hg2nonneg : 0 ≤ g2 := by rw [hg2def]; positivity
        have hg2G2 : g2 ∈ G2 := by
          rw [hG2def]; simp only [Finset.mem_image, Finset.mem_range]
          exact ⟨m, Nat.lt_succ_of_le hmle, rfl⟩
        have hg2t : g2 ≤ t := by linarith [hmgap.1]
        refine ⟨max g1 g2, ?_, ?_, ?_, ?_⟩
        · rcases max_choice g1 g2 with hm | hm <;> rw [hm] <;>
            simp [Finset.mem_union, hg1G1, hg2G2]
        · exact ⟨hg2nonneg.trans (le_max_right g1 g2), (max_le hg1t hg2t).trans ht.2⟩
        · simp only [hck, ite_true]
          refine ⟨max_le hg1t hg2t, ?_⟩
          calc cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) (max g1 g2) t
              ≤ cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) g1 t :=
                cumIcc_shrink_left _ g1 (max g1 g2) t (le_max_left _ _)
            _ ≤ δ := hgap1
        · have hstep : t - max g1 g2 ≤ t - g2 := by
            have := le_max_right g1 g2; linarith
          rw [abs_of_nonneg (by linarith [max_le hg1t hg2t])]
          linarith [hmgap.2]
    · obtain ⟨G1, hG1card, hG1⟩ := quantile_bucket_uIcc_up (fun i => X i k)
        (fun _ => (1 : ℝ) / N) (fun _ => by positivity) (le_of_eq (hwsum k)) (fun i => (hX i k).2)
        δ hδpos hwε (hXinj k)
      set G2 : Finset ℝ := (Finset.range (⌈(1 : ℝ) / δ⌉₊ + 2)).image
        (fun m : ℕ => min ((m : ℝ) * δ) 1) with hG2def
      have hG2card : G2.card ≤ ⌈(1 : ℝ) / δ⌉₊ + 2 :=
        (Finset.card_image_le).trans (by rw [Finset.card_range])
      have hcardeq1 : ⌈(4 : ℝ) / δ⌉₊ = ⌈(4 * d : ℝ) / ε⌉₊ := by
        rw [hδdef]; congr 1; field_simp
      have hcardeq2 : ⌈(1 : ℝ) / δ⌉₊ = ⌈(d : ℝ) / ε⌉₊ := by
        rw [hδdef]; congr 1; field_simp
      refine ⟨G1 ∪ G2, ?_, ?_⟩
      · calc (G1 ∪ G2).card ≤ G1.card + G2.card := Finset.card_union_le _ _
          _ ≤ (⌈(4 : ℝ) / δ⌉₊ + 2) + (⌈(1 : ℝ) / δ⌉₊ + 2) := by omega
          _ ≤ B := by rw [hcardeq1, hcardeq2, hBdef]; omega
      · intro t ht
        obtain ⟨g1, hg1G1, htg1, hgap1⟩ := hG1 t ht.2
        obtain ⟨m, hmle, htg2, hmgap⟩ := exists_uniform_grid_point_up hδpos t ht
        set g2 : ℝ := min ((m : ℝ) * δ) 1 with hg2def
        have hg2le1 : g2 ≤ 1 := by rw [hg2def]; exact min_le_right _ _
        have hg2G2 : g2 ∈ G2 := by
          rw [hG2def]; simp only [Finset.mem_image, Finset.mem_range]
          exact ⟨m, by omega, rfl⟩
        refine ⟨min g1 g2, ?_, ?_, ?_, ?_⟩
        · rcases min_choice g1 g2 with hm | hm <;> rw [hm] <;>
            simp [Finset.mem_union, hg1G1, hg2G2]
        · exact ⟨ht.1.trans (le_min htg1 htg2), (min_le_right g1 g2).trans hg2le1⟩
        · simp only [hck]
          refine ⟨le_min htg1 htg2, ?_⟩
          calc cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) t (min g1 g2)
              ≤ cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) t g1 :=
                cumIcc_shrink_right _ t g1 (min g1 g2) (min_le_left _ _)
            _ ≤ δ := hgap1
        · have hstep : min g1 g2 - t ≤ g2 - t := by
            have := min_le_right g1 g2; linarith
          rw [abs_of_nonpos (by linarith [le_min htg1 htg2])]
          linarith [hmgap]
  choose Gk hGkcard hGk using hgrid
  refine ⟨Fintype.piFinset Gk, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    calc ∏ k : Fin d, (Gk k).card ≤ ∏ _k : Fin d, B :=
          Finset.prod_le_prod (fun k _ => hGkcard k)
      _ = B ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro pt hpt
    choose g hgG hgIcc hgprop hgabs using fun k => hGk k (pt k) (hpt k)
    refine ⟨g, Fintype.mem_piFinset.mpr hgG, hgIcc, ?_, ?_⟩
    · -- Empirical bound: identical argument to `cornerLe_uIcc_grid`.
      have hsub : univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe c (X i) g)
          ⊆ univ.biUnion (fun k => univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))) := by
        intro i hi
        simp only [mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_biUnion, mem_filter, Finset.mem_univ, true_and]
        by_contra hcon
        push Not at hcon
        exact hi (propext (cornerLe_eq_of_forall_not_between c (X i) pt g hcon))
      have hcard_le : (univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe c (X i) g)).card
          ≤ ∑ k : Fin d, (univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))).card := by
        calc (univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe c (X i) g)).card
            ≤ (univ.biUnion (fun k => univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k)))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ k : Fin d, (univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))).card :=
              Finset.card_biUnion_le
      have hNne : N ≠ 0 := by intro h; rw [h] at hN; simp at hN
      have hNne' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNne
      have heach : ∀ k : Fin d,
          ((univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))).card : ℝ) / N ≤ ε / d := by
        intro k
        have hprop := hgprop k
        by_cases hck : c k
        · simp only [hck, ite_true] at hprop
          obtain ⟨hgt, hgap⟩ := hprop
          have hfeq : univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))
              = univ.filter (fun i => g k ≤ X i k ∧ X i k ≤ pt k) := by
            apply Finset.filter_congr
            intro i _
            rw [Set.uIcc_comm, Set.uIcc_of_le hgt, Set.mem_Icc]
          have hc2 : ((univ.filter (fun i => g k ≤ X i k ∧ X i k ≤ pt k)).card : ℝ)
              = N * cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) (g k) (pt k) := by
            unfold cumIcc; rw [Finset.sum_const, nsmul_eq_mul]; field_simp
          have hgoal : ((univ.filter (fun i => g k ≤ X i k ∧ X i k ≤ pt k)).card : ℝ) / N
              = cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) (g k) (pt k) := by
            rw [hc2]; field_simp
          rw [hfeq, hgoal]; exact hgap
        · simp only [hck] at hprop
          obtain ⟨htg, hgap⟩ := hprop
          have hfeq : univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))
              = univ.filter (fun i => pt k ≤ X i k ∧ X i k ≤ g k) := by
            apply Finset.filter_congr
            intro i _
            rw [Set.uIcc_of_le htg, Set.mem_Icc]
          have hc2 : ((univ.filter (fun i => pt k ≤ X i k ∧ X i k ≤ g k)).card : ℝ)
              = N * cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) (pt k) (g k) := by
            unfold cumIcc; rw [Finset.sum_const, nsmul_eq_mul]; field_simp
          have hgoal : ((univ.filter (fun i => pt k ≤ X i k ∧ X i k ≤ g k)).card : ℝ) / N
              = cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) (pt k) (g k) := by
            rw [hc2]; field_simp
          rw [hfeq, hgoal]; exact hgap
      calc ((univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe c (X i) g)).card : ℝ) / N
          ≤ (∑ k : Fin d, (univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))).card : ℝ) / N := by
            gcongr; exact_mod_cast hcard_le
        _ = ∑ k : Fin d, ((univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))).card : ℝ) / N := by
            rw [Finset.sum_div]
        _ ≤ ∑ _k : Fin d, ε / d := Finset.sum_le_sum (fun k _ => heach k)
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
            field_simp
    · -- Population (`cornerCdf`) bound: the raw-coordinate Lipschitz bound.
      have hle : |cornerCdf c pt - cornerCdf c g| ≤ ∑ k : Fin d, |pt k - g k| :=
        abs_cornerCdf_sub_cornerCdf_le c pt g hpt hgIcc
      refine hle.trans ?_
      calc ∑ k : Fin d, |pt k - g k| = ∑ k : Fin d, |g k - pt k| := by
            apply Finset.sum_congr rfl; intro k _; rw [abs_sub_comm]
        _ = ∑ k : Fin d, |pt k - pt k + (g k - pt k)| := by simp
        _ ≤ ∑ _k : Fin d, ε / d := by
            apply Finset.sum_le_sum; intro k _
            have := hgabs k
            rw [abs_sub_comm] at this
            simpa using this
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
            field_simp

end SteinGate
