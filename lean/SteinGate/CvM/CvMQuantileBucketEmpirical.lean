/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Empirical-side quantile-bucket API (Obligation #11 support)

**Plan-id:** SB-P11-CONS-GRID (empirical half)

`CvMQuantileGrid.lean` carries the *population*-side measure-based quantile-grid
bracketing (for `CvMConsistencyFull.lean`). The *empirical*-side rounding that
Obligation #11's δ-ball chaining thread inspects — `cumF` (the weighted empirical
CDF) and `ceil_bracket` (the ceiling-of-quotient bracketing fact) — live here, in
`SteinGate.GeneralDCvM`, so that the counterexample (`CvMQuantileGridNotLipschitz`)
and the "locally constant away from crossings" thread
(`CvMQuantileRoundConsistency` and its lifts) import this module without depending
on the population-side measure API.

These definitions are self-contained (Mathlib only) and sorry-free.
-/
import Mathlib

open Finset

namespace SteinGate

/-- **The empirical CDF** of a finite weighted point set: the total weight of
points at or below `t`. -/
noncomputable def cumF {N : ℕ} (v w : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ univ.filter (fun j => v j ≤ t), w j

theorem cumF_mono {N : ℕ} (v w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Monotone (cumF v w) := by
  intro s t hst
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans hst⟩
  · intro j _ _; exact hw j

theorem cumF_le_one {N : ℕ} (v w : Fin N → ℝ) (hsum : ∑ i, w i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (t : ℝ) : cumF v w t ≤ 1 := by
  rw [cumF]
  calc ∑ j ∈ univ.filter (fun j => v j ≤ t), w j ≤ ∑ j, w j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hw j)
    _ ≤ 1 := hsum

/-- **The ceiling-of-quotient bracketing fact.** For `a ≥ 0, ε > 0`, `⌈a/ε⌉₊` is
the unique natural number `m` with `a` inside `((m - 1)·ε, m·ε]` — the elementary
fact the quantile-bucket construction hinges on. -/
theorem ceil_bracket (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε) :
    ((⌈a / ε⌉₊ : ℝ) - 1) * ε < a ∧ a ≤ (⌈a / ε⌉₊ : ℝ) * ε := by
  constructor
  · rcases Nat.eq_zero_or_pos ⌈a / ε⌉₊ with h0 | hpos
    · rw [h0]; push_cast; nlinarith
    · have hlt : ⌈a / ε⌉₊ - 1 < ⌈a / ε⌉₊ := by omega
      have hlt2 := (Nat.lt_ceil (n := ⌈a / ε⌉₊ - 1) (a := a / ε)).mp hlt
      have hcast : ((⌈a / ε⌉₊ - 1 : ℕ) : ℝ) = (⌈a / ε⌉₊ : ℝ) - 1 := by
        have h1 : (1 : ℕ) ≤ ⌈a / ε⌉₊ := hpos
        push_cast [Nat.cast_sub h1]; ring
      rw [hcast] at hlt2
      calc ((⌈a / ε⌉₊ : ℝ) - 1) * ε < (a / ε) * ε := by nlinarith
        _ = a := by field_simp
  · have hle := Nat.le_ceil (a / ε)
    calc a = (a / ε) * ε := by field_simp
      _ ≤ (⌈a / ε⌉₊ : ℝ) * ε := by nlinarith

/-- **The 1-D quantile grid.** For any finite weighted point set with total weight `≤ 1` and any
`ε > 0`, there is a grid of size `≤ ⌈1/ε⌉₊ + 1` such that every point has a grid point above it
with cumulative weight strictly between them at most `ε`. -/
theorem quantile_bucket {N : ℕ} (v w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Finset ℝ, G.card ≤ ⌈(1 : ℝ) / ε⌉₊ + 1 ∧
      ∀ i : Fin N, ∃ g ∈ G, v i ≤ g ∧ cumF v w g - cumF v w (v i) ≤ ε := by
  classical
  set m : Fin N → ℕ := fun i => ⌈cumF v w (v i) / ε⌉₊ with hmdef
  set h : ℕ → ℝ := fun ℓ =>
    if hℓ : ∃ i, m i = ℓ then (univ.filter (fun j => m j = ℓ)).image v |>.max' (by
      obtain ⟨i, hi⟩ := hℓ
      refine ⟨v i, ?_⟩
      simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨i, hi, rfl⟩)
    else 0 with hhdef
  set G : Finset ℝ := (univ.image m).image h with hGdef
  refine ⟨G, ?_, ?_⟩
  · calc G.card ≤ (univ.image m).card := Finset.card_image_le
      _ ≤ (Finset.range (⌈(1 : ℝ) / ε⌉₊ + 1)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [mem_image, mem_univ, true_and] at hx
          obtain ⟨i, hi⟩ := hx
          rw [Finset.mem_range]
          have hmi : m i ≤ ⌈(1 : ℝ) / ε⌉₊ := by
            rw [hmdef]
            simp only
            have h1 : cumF v w (v i) ≤ 1 := cumF_le_one v w hsum hw (v i)
            have h2 : cumF v w (v i) / ε ≤ (1 : ℝ) / ε := by gcongr
            exact Nat.ceil_le_ceil h2
          omega
      _ = ⌈(1 : ℝ) / ε⌉₊ + 1 := Finset.card_range _
  · intro i
    have hgi : h (m i) ∈ G := by
      rw [hGdef]
      simp only [mem_image, mem_univ, true_and]
      exact ⟨m i, ⟨i, rfl⟩, rfl⟩
    refine ⟨h (m i), hgi, ?_, ?_⟩
    · -- v i ≤ h (m i): the bucket's representative is the max value in that bucket.
      have hex : ∃ i', m i' = m i := ⟨i, rfl⟩
      rw [hhdef]
      simp only [dite_eq_left hex]
      apply Finset.le_max'
      simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨i, rfl, rfl⟩
    · -- cumF v w (h (m i)) - cumF v w (v i) ≤ ε: both share the same ceiling bracket.
      have hex : ∃ i', m i' = m i := ⟨i, rfl⟩
      have hmax_mem : h (m i) ∈ (univ.filter (fun j => m j = m i)).image v := by
        rw [hhdef]; simp only [dite_eq_left hex]
        apply Finset.max'_mem
      simp only [mem_image, mem_filter, mem_univ, true_and] at hmax_mem
      obtain ⟨j₀, hj0, hveq⟩ := hmax_mem
      have hcum_nonneg : ∀ t : ℝ, 0 ≤ cumF v w t := fun t =>
        Finset.sum_nonneg (fun j _ => hw j)
      have hb1 := ceil_bracket (cumF v w (v i)) ε (hcum_nonneg _) hε
      have hb2 := ceil_bracket (cumF v w (v j₀)) ε (hcum_nonneg _) hε
      have hmeq : (⌈cumF v w (v i) / ε⌉₊ : ℝ) = (⌈cumF v w (v j₀) / ε⌉₊ : ℝ) := by
        rw [show ⌈cumF v w (v j₀) / ε⌉₊ = m j₀ from rfl, hj0]
      rw [← hveq]
      have h1 := hb1.1
      have h2 := hb2.2
      rw [hmeq] at h1
      linarith

/-! ## Extending to arbitrary continuum points

`quantile_bucket` only rounds *sample* values `v i`. `CvMIndex`'s evaluation points range
over arbitrary reals in `[0,1]`, not just sample values, so the rounding property needs to hold
for every `t ∈ [0,1]`. The subtlety: the bucket representative for the sample `v i` can equal
`v i` itself when `v i` is the largest sample in its bucket — and then it can fail to dominate a
`t` strictly between `v i` and the next distinct sample value (the empirical CDF is constant on
that gap, but the fixed finite grid doesn't automatically contain a point in it). Two facts
specific to this application resolve it: every relevant point (both samples and the target `t`)
lives in `[0,1]`, so adding `1` as an explicit sentinel grid point covers the "`t` beyond every
sample" case exactly (the CDF is constant beyond the last sample); and for `t` between two
samples, using the *smallest* sample `v i₁` dominating `t` and its own bucket representative
costs only one extra weight jump `w i₁`, absorbed by requiring individual weights `≤ ε/2` (a
factor of `2` looser than `quantile_bucket`'s own scale, but harmless — same polynomial order). -/

/-- **The quantile grid, extended to every point of `[0,1]`, not just the samples.** Requires
`v`'s values (and `t`) to lie in `[0,1]`, distinct sample values (`Function.Injective v` — the
generic case; ties would need to bound the *combined* weight of a tied group, not just each
individual weight), and each individual weight `≤ ε/2` (harmless: in this project's application
weights are `1/n` each, and `ε < 1/n` is handled trivially elsewhere by the full sample-count
bound, not by refining this grid further). -/
theorem quantile_bucket_Icc {N : ℕ} (v w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1)
    (hv1 : ∀ i, v i ≤ 1) (ε : ℝ) (hε : 0 < ε) (hwε : ∀ i, w i ≤ ε / 2)
    (hvinj : Function.Injective v) :
    ∃ G : Finset ℝ, G.card ≤ ⌈(2 : ℝ) / ε⌉₊ + 2 ∧
      ∀ t : ℝ, t ≤ 1 → ∃ g ∈ G, t ≤ g ∧ cumF v w g - cumF v w t ≤ ε := by
  classical
  obtain ⟨G0, hG0card, hG0⟩ := quantile_bucket v w hw hsum (ε / 2) (by linarith)
  set G : Finset ℝ := insert 1 G0 with hGdef
  refine ⟨G, ?_, ?_⟩
  · calc G.card ≤ G0.card + 1 := by rw [hGdef]; exact Finset.card_insert_le _ _
      _ ≤ ⌈(2 : ℝ) / ε⌉₊ + 2 := by
          have heq : ⌈(1 : ℝ) / (ε / 2)⌉₊ = ⌈(2 : ℝ) / ε⌉₊ := by rw [one_div_div]
          omega
  · intro t ht
    by_cases hex : ∃ i, t ≤ v i
    · -- Some sample dominates `t`; use the *smallest* such sample.
      classical
      set S : Finset (Fin N) := univ.filter (fun i => t ≤ v i) with hSdef
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, by simp [hSdef, hi]⟩
      obtain ⟨i₁, hi₁S, hi₁min⟩ := S.exists_min_image v hSne
      simp only [hSdef, mem_filter, mem_univ, true_and] at hi₁S
      obtain ⟨g, hgG0, hvg, hgap⟩ := hG0 i₁
      refine ⟨g, by simp [hGdef, hgG0], hi₁S.trans hvg, ?_⟩
      have hgap2 : cumF v w (v i₁) - cumF v w t ≤ ε / 2 := by
        have heq : univ.filter (fun j => v j ≤ v i₁) \ univ.filter (fun j => v j ≤ t)
            ⊆ {i₁} := by
          intro j hj
          simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hj
          have hjS : j ∈ S := by simp [hSdef]; linarith [hj.1, hj.2]
          have hle := hi₁min j hjS
          have hveq : v j = v i₁ := le_antisymm hj.1 hle
          simp only [mem_singleton]
          exact hvinj hveq
        have hsub : univ.filter (fun j => v j ≤ t) ⊆ univ.filter (fun j => v j ≤ v i₁) := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          linarith [hi₁S]
        have hcum_eq : cumF v w (v i₁) - cumF v w t
            = ∑ j ∈ (univ.filter (fun j => v j ≤ v i₁) \ univ.filter (fun j => v j ≤ t)), w j := by
          unfold cumF
          rw [Finset.sum_sdiff_eq_sub hsub]
        rw [hcum_eq]
        calc ∑ j ∈ (univ.filter (fun j => v j ≤ v i₁) \ univ.filter (fun j => v j ≤ t)), w j
            ≤ ∑ j ∈ ({i₁} : Finset (Fin N)), w j :=
              Finset.sum_le_sum_of_subset_of_nonneg heq (fun j _ _ => hw j)
          _ = w i₁ := by simp
          _ ≤ ε / 2 := hwε i₁
      linarith [hgap, hgap2]
    · -- No sample dominates `t`: `t` exceeds every sample, so the CDF is flat up to `1`.
      push Not at hex
      refine ⟨1, by simp [hGdef], ht, ?_⟩
      have heq1 : cumF v w 1 = cumF v w t := by
        unfold cumF
        congr 1
        ext j
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro _; exact (hex j).le
        · intro _; exact hv1 j
      rw [heq1]; linarith

/-! ## Closed-interval (`uIcc`) weight bounds, and the mirrored "round down" direction

`cornerLe`'s per-coordinate condition compares `a k` to `pt k` with `≤` in *either* direction,
depending on the corner: `pt k ≤ a k` (round `pt k` **down** to shrink the "excluded" region) or
`a k ≤ pt k` (round `pt k` **up**, as `quantile_bucket_Icc` already does). Both directions need
the *closed*-interval (`Set.uIcc`) weight bound — the pointwise trigger fact this route relies
on (`CvMIndexLipschitz.lean::cornerLe_eq_of_forall_not_between`) is stated via `Set.uIcc`, not
the half-open interval `cumF`'s difference naturally computes — so this section closes that gap
(a single extra point's weight, absorbed by the same `Function.Injective`/`≤ ε` device as
before) and builds the mirrored "round down" grid by reflecting `t ↦ 1 - t`. -/

/-- **The weight of a closed interval.** -/
noncomputable def cumIcc {N : ℕ} (v w : Fin N → ℝ) (t g : ℝ) : ℝ :=
  ∑ j ∈ univ.filter (fun j => t ≤ v j ∧ v j ≤ g), w j

theorem cumIcc_eq {N : ℕ} (v w : Fin N → ℝ) (t g : ℝ) (htg : t ≤ g) :
    cumIcc v w t g = (cumF v w g - cumF v w t) + ∑ j ∈ univ.filter (fun j => v j = t), w j := by
  unfold cumIcc cumF
  have hunion : univ.filter (fun j => t ≤ v j ∧ v j ≤ g)
      = univ.filter (fun j => t < v j ∧ v j ≤ g) ∪ univ.filter (fun j => v j = t) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with h | h
      · right; exact h.symm
      · left; exact ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨h1.le, h2⟩
      · exact ⟨h.ge, h ▸ htg⟩
  have hdisj : Disjoint (univ.filter (fun j => t < v j ∧ v j ≤ g))
      (univ.filter (fun j => v j = t)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    rw [h2] at h1
    exact absurd h1.1 (lt_irrefl t)
  rw [hunion, Finset.sum_union hdisj]
  have hsub : univ.filter (fun j => v j ≤ t) ⊆ univ.filter (fun j => v j ≤ g) := by
    intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; linarith
  have heq2 : univ.filter (fun j => t < v j ∧ v j ≤ g)
      = univ.filter (fun j => v j ≤ g) \ univ.filter (fun j => v j ≤ t) := by
    ext j
    simp only [mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, not_le.mpr h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨not_le.mp h2, h1⟩
  rw [heq2, Finset.sum_sdiff_eq_sub hsub]

theorem cumIcc_le {N : ℕ} (v w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (hvinj : Function.Injective v)
    (hε : 0 ≤ ε) (hwε : ∀ i, w i ≤ ε) (t g : ℝ) (htg : t ≤ g) :
    cumIcc v w t g ≤ (cumF v w g - cumF v w t) + ε := by
  rw [cumIcc_eq v w t g htg]
  gcongr
  rcases (univ.filter (fun j => v j = t)).eq_empty_or_nonempty with he | ⟨j0, hj0⟩
  · rw [he]; simp; exact hε
  · simp only [mem_filter, mem_univ, true_and] at hj0
    have hsub1 : univ.filter (fun j => v j = t) ⊆ {j0} := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [mem_singleton]
      exact hvinj (hj.trans hj0.symm)
    calc ∑ j ∈ univ.filter (fun j => v j = t), w j ≤ ∑ j ∈ ({j0} : Finset (Fin N)), w j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun j _ _ => hw j)
      _ = w j0 := by simp
      _ ≤ ε := hwε j0

/-- **The final per-coordinate "round up" lemma**: a finite grid such that every `t ∈ [0,1]`
has a grid point `g ≥ t` with `Set.uIcc t g`'s cumulative weight `≤ ε`. This (and its "round
down" mirror below) is the object the "combine `d` coordinates" step of the Obligation #11
tightness route needs. -/
theorem quantile_bucket_uIcc_up {N : ℕ} (v w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i ≤ 1) (hv1 : ∀ i, v i ≤ 1) (ε : ℝ) (hε : 0 < ε) (hwε : ∀ i, w i ≤ ε / 4)
    (hvinj : Function.Injective v) :
    ∃ G : Finset ℝ, G.card ≤ ⌈(4 : ℝ) / ε⌉₊ + 2 ∧
      ∀ t : ℝ, t ≤ 1 → ∃ g ∈ G, t ≤ g ∧ cumIcc v w t g ≤ ε := by
  obtain ⟨G, hGcard, hG⟩ :=
    quantile_bucket_Icc v w hw hsum hv1 (ε / 2) (by linarith) (fun i => by linarith [hwε i]) hvinj
  refine ⟨G, ?_, ?_⟩
  · calc G.card ≤ ⌈(2 : ℝ) / (ε / 2)⌉₊ + 2 := hGcard
      _ ≤ ⌈(4 : ℝ) / ε⌉₊ + 2 := by
          have heq : (2 : ℝ) / (ε / 2) = 4 / ε := by field_simp; ring
          rw [heq]
  · intro t ht
    obtain ⟨g, hgG, htg, hgap⟩ := hG t ht
    refine ⟨g, hgG, htg, ?_⟩
    calc cumIcc v w t g ≤ (cumF v w g - cumF v w t) + ε / 4 :=
          cumIcc_le v w hw hvinj (by linarith) hwε t g htg
      _ ≤ ε / 2 + ε / 4 := by linarith
      _ ≤ ε := by linarith

/-- **The mirrored "round down" survival function**: the weight of samples at or above `t`. -/
noncomputable def cumG {N : ℕ} (v w : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ univ.filter (fun j => t ≤ v j), w j

theorem quantile_bucket_Icc_down {N : ℕ} (v w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i ≤ 1) (hv0 : ∀ i, 0 ≤ v i) (ε : ℝ) (hε : 0 < ε) (hwε : ∀ i, w i ≤ ε / 2)
    (hvinj : Function.Injective v) :
    ∃ G : Finset ℝ, G.card ≤ ⌈(2 : ℝ) / ε⌉₊ + 2 ∧
      ∀ t : ℝ, 0 ≤ t → ∃ g ∈ G, g ≤ t ∧ cumG v w g - cumG v w t ≤ ε := by
  obtain ⟨G0, hG0card, hG0⟩ :=
    quantile_bucket_Icc (fun i => 1 - v i) w hw hsum (fun i => by linarith [hv0 i]) ε hε hwε
      (fun i j hij => hvinj (by linarith [hij]))
  refine ⟨G0.image (fun x => 1 - x), (Finset.card_image_le).trans hG0card, ?_⟩
  intro t ht
  obtain ⟨g, hgG0, htg, hgap⟩ := hG0 (1 - t) (by linarith)
  refine ⟨1 - g, Finset.mem_image.mpr ⟨g, hgG0, rfl⟩, by linarith, ?_⟩
  have heq1 : cumG v w (1 - g) = cumF (fun i => 1 - v i) w g := by
    unfold cumG cumF
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j; simp; constructor <;> intro h <;> linarith
  have heq2 : cumG v w t = cumF (fun i => 1 - v i) w (1 - t) := by
    unfold cumG cumF
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j; simp; constructor <;> intro h <;> linarith
  rw [heq1, heq2]
  linarith

theorem cumG_gap_eq_cumIcc {N : ℕ} (v w : Fin N → ℝ) (g t : ℝ) (hgt : g ≤ t) :
    cumG v w g - cumG v w t = cumIcc v w g t - ∑ j ∈ univ.filter (fun j => v j = t), w j := by
  unfold cumG cumIcc
  have hunion : univ.filter (fun j => g ≤ v j)
      = univ.filter (fun j => g ≤ v j ∧ v j ≤ t) ∪ univ.filter (fun j => t < v j) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h
      by_cases h2 : v j ≤ t
      · left; exact ⟨h, h2⟩
      · right; exact not_le.mp h2
    · rintro (⟨h1, _⟩ | h1)
      · exact h1
      · linarith
  have hdisj : Disjoint (univ.filter (fun j => g ≤ v j ∧ v j ≤ t))
      (univ.filter (fun j => t < v j)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    linarith [h1.2]
  rw [hunion, Finset.sum_union hdisj]
  have hunion2 : univ.filter (fun j => t < v j)
      = univ.filter (fun j => t ≤ v j) \ univ.filter (fun j => v j = t) := by
    ext j
    simp only [mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨h.le, ne_of_gt h⟩
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
  have hsub2 : univ.filter (fun j => v j = t) ⊆ univ.filter (fun j => t ≤ v j) := by
    intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; linarith [hj]
  rw [hunion2, Finset.sum_sdiff_eq_sub hsub2]
  ring

theorem cumIcc_le' {N : ℕ} (v w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (hvinj : Function.Injective v)
    (hε : 0 ≤ ε) (hwε : ∀ i, w i ≤ ε) (g t : ℝ) (hgt : g ≤ t) :
    cumIcc v w g t ≤ (cumG v w g - cumG v w t) + ε := by
  rw [cumG_gap_eq_cumIcc v w g t hgt]
  have hbd : ∑ j ∈ univ.filter (fun j => v j = t), w j ≤ ε := by
    rcases (univ.filter (fun j => v j = t)).eq_empty_or_nonempty with he | ⟨j0, hj0⟩
    · rw [he]; simp; exact hε
    · simp only [mem_filter, mem_univ, true_and] at hj0
      have hsub1 : univ.filter (fun j => v j = t) ⊆ {j0} := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        simp only [mem_singleton]
        exact hvinj (hj.trans hj0.symm)
      calc ∑ j ∈ univ.filter (fun j => v j = t), w j ≤ ∑ j ∈ ({j0} : Finset (Fin N)), w j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun j _ _ => hw j)
        _ = w j0 := by simp
        _ ≤ ε := hwε j0
  linarith

/-- **The final per-coordinate "round down" lemma**: a finite grid such that every `t ∈ [0,1]`
has a grid point `g ≤ t` with `Set.uIcc g t`'s cumulative weight `≤ ε`. -/
theorem quantile_bucket_uIcc_down {N : ℕ} (v w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i ≤ 1) (hv0 : ∀ i, 0 ≤ v i) (ε : ℝ) (hε : 0 < ε) (hwε : ∀ i, w i ≤ ε / 4)
    (hvinj : Function.Injective v) :
    ∃ G : Finset ℝ, G.card ≤ ⌈(4 : ℝ) / ε⌉₊ + 2 ∧
      ∀ t : ℝ, 0 ≤ t → ∃ g ∈ G, g ≤ t ∧ cumIcc v w g t ≤ ε := by
  obtain ⟨G, hGcard, hG⟩ :=
    quantile_bucket_Icc_down v w hw hsum hv0 (ε / 2) (by linarith) (fun i => by linarith [hwε i])
      hvinj
  refine ⟨G, ?_, ?_⟩
  · calc G.card ≤ ⌈(2 : ℝ) / (ε / 2)⌉₊ + 2 := hGcard
      _ ≤ ⌈(4 : ℝ) / ε⌉₊ + 2 := by
          have heq : (2 : ℝ) / (ε / 2) = 4 / ε := by field_simp; ring
          rw [heq]
  · intro t ht
    obtain ⟨g, hgG, hgt, hgap⟩ := hG t ht
    refine ⟨g, hgG, hgt, ?_⟩
    calc cumIcc v w g t ≤ (cumG v w g - cumG v w t) + ε / 4 :=
          cumIcc_le' v w hw hvinj (by linarith) hwε g t hgt
      _ ≤ ε / 2 + ε / 4 := by linarith
      _ ≤ ε := by linarith

end SteinGate
