/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Combining `d` coordinates: a genuine orthant covering-number bound

`OPEN_OBLIGATIONS.md` Obligation #11's tightness gap is being closed via van der Vaart &
Wellner (1996) Theorem 2.5.2: symmetrize first (`CvMSymmetrization.lean` /
`CvMSymmetrizationBridge.lean`, already closed), then chain the Rademacher sum conditionally
using a covering-number bound that is uniform over every finitely-supported empirical measure.
`CvMVCDimension.lean` supplies a VC-dimension route to that bound; `CvMQuantileGrid.lean`
supplies a more direct, elementary alternative (the quantile-grid construction) for a *single*
coordinate. This file combines `d` coordinates into a genuine covering-number bound for the full
orthant class `{cornerLe c : pt}` at a fixed corner `c`, via a product grid.

**What this closes.** `cornerLe_uIcc_grid`: for a fixed corner `c`, a finite sample
`X : Fin N → (Fin d → ℝ)` with cube-valued, per-coordinate-distinct entries, and `ε > 0` (in the
regime `1/N ≤ ε/(4d)`, i.e. `N` large enough relative to `ε` — the complementary regime is
handled elsewhere, trivially, by the full sample-count bound), there is a finite grid
`Gd ⊆ (Fin d → ℝ)` of size `≤ (⌈4d/ε⌉₊ + 2)^d` — genuinely **polynomial in `1/ε`**, with degree
`d` — such that every evaluation point `pt` has a grid point `pt'` whose corner-indicator
disagrees with `pt`'s on at most an `ε`-fraction of the sample. Zero `sorry`.

**Proof idea.** Apply `quantile_bucket_uIcc_up`/`_down` per coordinate `k` (direction depending
on `c k`) at tolerance `ε/d`, giving one 1-D grid per coordinate; combine via
`Fintype.piFinset` (product cardinality `∏_k |G_k| ≤ (poly bound)^d`). For the coverage
property: `cornerLe_eq_of_forall_not_between` (`CvMIndexLipschitz.lean`) says the two corner
memberships can only disagree at a sample point `X i` where *some* coordinate `k` has `X i k`
between `pt k` and the rounded `pt' k` — a union over `d` "bad" events, each controlled by the
corresponding 1-D grid's own `ε/d` bound, summing to `ε` total.

This file also combines the `2^d` corners into a single grid over `Corner d × (Fin d → ℝ)`
(`cornerLe_uIcc_grid_allCorners`) — a corner-preserving union (rounding never needs to cross
corners, only refine the point within the same corner), costing only a harmless `2^d`
multiplicative constant.

**Honest scope.** The conditional Dudley-chaining step on `radCvmProcessRel`, and final wiring
through `cvmProcessRel_finiteSup_le_radCvmProcessRel`, remain.
-/
import SteinGate.CvM.CvMQuantileBucketEmpirical
import SteinGate.CvM.CvMIndexLipschitz

open Finset SteinGate
open scoped Classical

namespace SteinGate

/-- **The combined `d`-coordinate orthant covering-number bound**, for a fixed corner `c`. See
the file docstring for the full statement and proof idea. -/
theorem cornerLe_uIcc_grid {d N : ℕ} (hd : 0 < d) (c : Corner d) (X : Fin N → Fin d → ℝ)
    (hX : ∀ i k, X i k ∈ Set.Icc (0 : ℝ) 1) (hXinj : ∀ k, Function.Injective (fun i => X i k))
    (ε : ℝ) (hε : 0 < ε) (hN : (0 : ℝ) < N) (hNε : (1 : ℝ) / N ≤ ε / (4 * d)) :
    ∃ Gd : Finset (Fin d → ℝ),
      Gd.card ≤ (⌈(4 * d : ℝ) / ε⌉₊ + 2) ^ d ∧
      ∀ pt : Fin d → ℝ, (∀ k, pt k ∈ Set.Icc (0 : ℝ) 1) →
        ∃ pt' ∈ Gd,
          ((univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe c (X i) pt')).card : ℝ) / N
            ≤ ε := by
  classical
  have hwsum : ∀ k : Fin d, ∑ _i : Fin N, (1 : ℝ) / N = 1 := by
    intro k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hwε : ∀ i : Fin N, (1 : ℝ) / N ≤ (ε / d) / 4 := by
    intro i
    have heq : ε / (4 * d) = (ε / d) / 4 := by ring
    linarith [hNε, heq.symm.le, heq.le]
  -- Per-coordinate grid, in the direction `c k` requires.
  have hgrid : ∀ k : Fin d, ∃ G : Finset ℝ, G.card ≤ ⌈(4 * d : ℝ) / ε⌉₊ + 2 ∧
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∃ g ∈ G,
        (if c k then g ≤ t ∧ cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) g t ≤ ε / d
         else t ≤ g ∧ cumIcc (fun i => X i k) (fun _ => (1 : ℝ) / N) t g ≤ ε / d) := by
    intro k
    by_cases hck : c k
    · obtain ⟨G, hGcard, hG⟩ := quantile_bucket_uIcc_down (fun i => X i k) (fun _ => (1 : ℝ) / N)
        (fun _ => by positivity) (le_of_eq (hwsum k)) (fun i => (hX i k).1) (ε / d) (by positivity)
        hwε (hXinj k)
      have hcardeq : ⌈(4 : ℝ) / (ε / d)⌉₊ = ⌈(4 * d : ℝ) / ε⌉₊ := by
        congr 1; field_simp
      refine ⟨G, hcardeq ▸ hGcard, ?_⟩
      intro t ht
      obtain ⟨g, hgG, hgt, hgap⟩ := hG t ht.1
      exact ⟨g, hgG, by simpa [hck, hgt] using hgap⟩
    · obtain ⟨G, hGcard, hG⟩ := quantile_bucket_uIcc_up (fun i => X i k) (fun _ => (1 : ℝ) / N)
        (fun _ => by positivity) (le_of_eq (hwsum k)) (fun i => (hX i k).2) (ε / d) (by positivity)
        hwε (hXinj k)
      have hcardeq : ⌈(4 : ℝ) / (ε / d)⌉₊ = ⌈(4 * d : ℝ) / ε⌉₊ := by
        congr 1; field_simp
      refine ⟨G, hcardeq ▸ hGcard, ?_⟩
      intro t ht
      obtain ⟨g, hgG, htg, hgap⟩ := hG t ht.2
      exact ⟨g, hgG, by simpa [hck, htg] using hgap⟩
  choose Gk hGkcard hGk using hgrid
  refine ⟨Fintype.piFinset Gk, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    calc ∏ k : Fin d, (Gk k).card ≤ ∏ _k : Fin d, (⌈(4 * d : ℝ) / ε⌉₊ + 2) :=
          Finset.prod_le_prod (fun k _ => hGkcard k)
      _ = (⌈(4 * d : ℝ) / ε⌉₊ + 2) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro pt hpt
    choose g hgG hgprop using fun k => hGk k (pt k) (hpt k)
    refine ⟨g, Fintype.mem_piFinset.mpr hgG, ?_⟩
    -- The pointwise trigger fact: disagreement forces some coordinate "in between."
    have hsub : univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe c (X i) g)
        ⊆ univ.biUnion (fun k => univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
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
    have hcnt_gen : ∀ (v : Fin N → ℝ) (a b : ℝ),
        ((univ.filter (fun i => v i ∈ Set.Icc a b)).card : ℝ)
          = N * cumIcc v (fun _ => (1 : ℝ) / N) a b := by
      intro v a b
      unfold cumIcc
      have hseteq : univ.filter (fun i => v i ∈ Set.Icc a b)
          = univ.filter (fun j => a ≤ v j ∧ v j ≤ b) := by
        apply Finset.filter_congr; intro i _; simp [Set.mem_Icc]
      rw [hseteq, Finset.sum_const, nsmul_eq_mul]
      field_simp
    -- Each "bad coordinate" event has weight ≤ ε/d, from the per-coordinate grid's own bound.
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
        rw [hfeq, hgoal]
        exact hgap
      · simp only [hck, ite_false] at hprop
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
        rw [hfeq, hgoal]
        exact hgap
    calc ((univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe c (X i) g)).card : ℝ) / N
        ≤ (∑ k : Fin d, (univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))).card : ℝ) / N := by
          gcongr
          exact_mod_cast hcard_le
      _ = ∑ k : Fin d, ((univ.filter (fun i => X i k ∈ Set.uIcc (pt k) (g k))).card : ℝ) / N := by
          rw [Finset.sum_div]
      _ ≤ ∑ _k : Fin d, ε / d := Finset.sum_le_sum (fun k _ => heach k)
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
          field_simp

/-- **All `2^d` corners combined into a single grid.** A corner-preserving union of
`cornerLe_uIcc_grid`'s per-corner grids: rounding never needs to cross corners, only refine the
point within the same corner, so the combined grid's coverage property just reuses the
per-corner one directly, at the cost of a harmless `2^d` multiplicative constant on the grid
size. -/
theorem cornerLe_uIcc_grid_allCorners {d N : ℕ} (hd : 0 < d) (X : Fin N → Fin d → ℝ)
    (hX : ∀ i k, X i k ∈ Set.Icc (0 : ℝ) 1) (hXinj : ∀ k, Function.Injective (fun i => X i k))
    (ε : ℝ) (hε : 0 < ε) (hN : (0 : ℝ) < N) (hNε : (1 : ℝ) / N ≤ ε / (4 * d)) :
    ∃ Gd : Finset (Corner d × (Fin d → ℝ)),
      Gd.card ≤ (2 : ℕ) ^ d * (⌈(4 * d : ℝ) / ε⌉₊ + 2) ^ d ∧
      ∀ (c : Corner d) (pt : Fin d → ℝ), (∀ k, pt k ∈ Set.Icc (0 : ℝ) 1) →
        ∃ j' ∈ Gd, j'.1 = c ∧
          ((univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe j'.1 (X i) j'.2)).card : ℝ) / N
            ≤ ε := by
  classical
  have hper : ∀ c : Corner d, ∃ Gc : Finset (Fin d → ℝ),
      Gc.card ≤ (⌈(4 * d : ℝ) / ε⌉₊ + 2) ^ d ∧
      ∀ pt : Fin d → ℝ, (∀ k, pt k ∈ Set.Icc (0 : ℝ) 1) →
        ∃ pt' ∈ Gc,
          ((univ.filter (fun i => cornerLe c (X i) pt ≠ cornerLe c (X i) pt')).card : ℝ) / N ≤ ε :=
    fun c => cornerLe_uIcc_grid hd c X hX hXinj ε hε hN hNε
  choose Gc hGccard hGc using hper
  refine ⟨univ.biUnion (fun c => (Gc c).image (fun pt' => (c, pt'))), ?_, ?_⟩
  · calc (univ.biUnion (fun c => (Gc c).image (fun pt' => (c, pt')))).card
        ≤ ∑ c : Corner d, ((Gc c).image (fun pt' => (c, pt'))).card := Finset.card_biUnion_le
      _ ≤ ∑ c : Corner d, (Gc c).card :=
          Finset.sum_le_sum (fun c _ => Finset.card_image_le)
      _ ≤ ∑ _c : Corner d, (⌈(4 * d : ℝ) / ε⌉₊ + 2) ^ d :=
          Finset.sum_le_sum (fun c _ => hGccard c)
      _ = (2 : ℕ) ^ d * (⌈(4 * d : ℝ) / ε⌉₊ + 2) ^ d := by
          rw [Finset.sum_const, Finset.card_univ]
          simp [mul_comm]
  · intro c pt hpt
    obtain ⟨pt', hpt'G, hpt'⟩ := hGc c pt hpt
    refine ⟨(c, pt'), ?_, rfl, hpt'⟩
    simp only [mem_biUnion, mem_image]
    exact ⟨c, mem_univ c, pt', hpt'G, rfl⟩

end SteinGate
