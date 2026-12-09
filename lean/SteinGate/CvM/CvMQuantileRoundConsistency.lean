/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The quantile rounding function is locally constant away from sample crossings

`CvMQuantileGridNotLipschitz.lean` machine-checked that `quantile_bucket_Icc`'s empirical-side
rounding is *not* coarsely Lipschitz in general — a genuine mathematical obstruction to the
"chain each point independently, compare via metric closeness of intermediate rounded points"
strategy for the δ-ball oscillation-modulus bound. A `/deep-research` pass against van der
Vaart & Wellner's actual proof of Theorem 2.5.2 (see `OPEN_OBLIGATIONS.md` Obligation #11)
reframed the target: the discontinuity locus of the rounding function is *known and finite* —
exactly the `N` sample coordinate values — so the right next step is not a general consistency
lemma (which would be false) but a precise "away from crossings, the rounding is exactly
constant" fact, feeding a finite union bound over the (at most `N`) crossing points instead.

This file supplies exactly that precise fact. `quantileRound` exposes `quantile_bucket_Icc`'s
internal "smallest dominating sample, then its bucket representative" construction explicitly
(mirroring `CvMCornerCdfGridLipschitz.lean`'s `uniformRound` for the population side), and
`quantileRound_eq_of_no_crossing` proves: if no sample value falls in `[t, t')`, the rounding is
*exactly* equal for `t` and `t'` — not merely close. The "smallest dominating sample" set only
changes when a sample enters or leaves the dominating set, which happens exactly at sample
values, so away from those `N` points the construction is locally constant, hence trivially
(vacuously) coarsely Lipschitz there.

Also proves the reconnection to `quantile_bucket_Icc`'s own approximation property:
`quantileRound_cumF_approx` shows `cumF v w (quantileRound v w ε t) - cumF v w t ≤ 3ε/2`
(the `3/2` factor — not exactly `ε` — comes from *not* halving `ε` before the bucket step the
way `quantile_bucket_Icc` itself does; the bucket step alone contributes `< ε`
(`ceil_bracket`, exactly as in `quantile_bucket`'s own proof) and the "smallest dominating
sample's own weight" cushion contributes `≤ ε/2` more (`hwε`), an asymptotically-irrelevant
constant difference from `quantile_bucket_Icc`'s exact `ε`, not a substantive one), and
`quantileRound_ge` shows `t ≤ quantileRound v w ε t` (the grid point is always on the correct
side).

**Honest scope.** This file does not assemble the finite union bound over sample crossings into
an actual δ-ball oscillation-modulus theorem, or handle the `d`-coordinate combination
(`cornerLe_uIcc_grid`) or the empirical+population combination (`cornerLe_and_cornerCdf_grid`)
this file's 1-D result would need to be lifted through. Each remains open.
-/
import SteinGate.CvM.CvMQuantileBucketEmpirical

open Finset SteinGate

variable {N : ℕ} (v w : Fin N → ℝ)

/-- The bucket-index function, as a function of a raw value (not a sample index) — matching
`quantile_bucket`'s internal `m i := ⌈cumF v w (v i)/ε⌉₊`, generalized to any `x`. -/
noncomputable def bucketOf (ε x : ℝ) : ℕ := ⌈cumF v w x / ε⌉₊

/-- The set of samples dominating `t`. -/
noncomputable def domSet (t : ℝ) : Finset (Fin N) := univ.filter (fun i => t ≤ v i)

/-- **The explicit "smallest dominating sample, then its bucket representative" rounding
function**, matching `quantile_bucket_Icc`'s internal construction exactly (case split on
whether some sample dominates `t`; if so, the *smallest* dominating sample's bucket
representative; else the sentinel `1`). -/
noncomputable def quantileRound (ε t : ℝ) : ℝ :=
  if h : (domSet v t).Nonempty then
    let vstar := ((domSet v t).image v).min' (h.image v)
    ((univ.filter (fun i => bucketOf v w ε (v i) = bucketOf v w ε vstar)).image v).max'
      (by
        refine ⟨vstar, ?_⟩
        simp only [mem_image, mem_filter, mem_univ, true_and]
        obtain ⟨i, hi, hveq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image v))
        exact ⟨i, by rw [hveq], hveq⟩)
  else 1

/-- The dominating-sample set is identical for `t` and `t'` (`t ≤ t'`) whenever no sample value
lies in `[t, t')` — the set of samples `≥ t` can only differ from the set of samples `≥ t'` via a
sample landing strictly between them. -/
theorem domSet_eq_of_no_crossing (t t' : ℝ) (htt' : t ≤ t')
    (hnocross : ∀ i, ¬ (t ≤ v i ∧ v i < t')) :
    domSet v t = domSet v t' := by
  ext i
  simp only [domSet, mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    by_contra hcon
    push Not at hcon
    exact hnocross i ⟨hi, hcon⟩
  · intro hi
    exact htt'.trans hi

/-- **Key consistency lemma**: if no sample value falls in `[t, t')`, `quantileRound` agrees
*exactly* for `t` and `t'` — not merely approximately. This is the foundational piece for
bounding the δ-ball oscillation modulus via a finite union bound over the (at most `N`) sample
crossing points, rather than a general (and false, per `CvMQuantileGridNotLipschitz.lean`)
coarse-Lipschitz property. -/
theorem quantileRound_eq_of_no_crossing (ε t t' : ℝ) (htt' : t ≤ t')
    (hnocross : ∀ i, ¬ (t ≤ v i ∧ v i < t')) :
    quantileRound v w ε t = quantileRound v w ε t' := by
  have hdeq := domSet_eq_of_no_crossing v t t' htt' hnocross
  simp only [quantileRound, hdeq]

/-- **`quantileRound` always rounds up**: the output is `≥ t`, matching `quantile_bucket_Icc`'s
own `t ≤ g` conclusion. -/
theorem quantileRound_ge (ε t : ℝ) (ht : t ≤ 1) :
    t ≤ quantileRound v w ε t := by
  unfold quantileRound
  by_cases h : (domSet v t).Nonempty
  · rw [dite_eq_left h]
    dsimp only
    have hmem := Finset.min'_mem ((domSet v t).image v) (h.image v)
    obtain ⟨i, hi, hveq⟩ := Finset.mem_image.mp hmem
    simp only [domSet, mem_filter, mem_univ, true_and] at hi
    have htvstar : t ≤ ((domSet v t).image v).min' (h.image v) := hveq ▸ hi
    refine htvstar.trans ?_
    apply Finset.le_max'
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨i, by rw [hveq], hveq⟩
  · rw [dite_eq_right h]
    exact ht

/-- **`quantileRound`'s approximation property**: `quantileRound`'s output stays within `3ε/2`
of `t` in `cumF`, mirroring `quantile_bucket_Icc`'s own conclusion (up to the constant — see the
file docstring). The proof mirrors `quantile_bucket`'s own `ceil_bracket`-based bucket-step
argument (for the "same bucket" half) and `quantile_bucket_Icc`'s own `Finset.sum_sdiff_eq_sub`
-based cushion argument (for the "smallest dominating sample's own weight" half), reconstructed
for the explicit `quantileRound` function rather than extracted from the existential
`quantile_bucket_Icc` statement. -/
theorem quantileRound_cumF_approx (hw : ∀ i, 0 ≤ w i) (_hsum : ∑ i, w i ≤ 1)
    (hv1 : ∀ i, v i ≤ 1) (ε : ℝ) (hε : 0 < ε) (hwε : ∀ i, w i ≤ ε / 2)
    (hvinj : Function.Injective v) (t : ℝ) (_ht : t ≤ 1) :
    cumF v w (quantileRound v w ε t) - cumF v w t ≤ 3 * ε / 2 := by
  have hcum_nonneg : ∀ s : ℝ, 0 ≤ cumF v w s := fun s => Finset.sum_nonneg (fun j _ => hw j)
  unfold quantileRound
  by_cases h : (domSet v t).Nonempty
  · rw [dite_eq_left h]
    dsimp only
    obtain ⟨i0, hidom, hveq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image v))
    simp only [domSet, mem_filter, mem_univ, true_and] at hidom
    have hle_vstar : t ≤ ((domSet v t).image v).min' (h.image v) := hveq ▸ hidom
    -- Bucket step: the representative's cumF is within ε of vstar's cumF.
    have hbucket : cumF v w
        (((univ.filter (fun i => bucketOf v w ε (v i)
            = bucketOf v w ε (((domSet v t).image v).min' (h.image v)))).image v).max'
          (⟨((domSet v t).image v).min' (h.image v), by
            simp only [mem_image, mem_filter, mem_univ, true_and]; exact ⟨i0, by rw [hveq], hveq⟩⟩))
        - cumF v w (((domSet v t).image v).min' (h.image v)) < ε := by
      set vstar := ((domSet v t).image v).min' (h.image v) with hvstardef
      have hmax_mem := Finset.max'_mem
        ((univ.filter (fun i => bucketOf v w ε (v i) = bucketOf v w ε vstar)).image v)
        (⟨vstar, by
          simp only [mem_image, mem_filter, mem_univ, true_and]; exact ⟨i0, by rw [hveq], hveq⟩⟩)
      simp only [mem_image, mem_filter, mem_univ, true_and] at hmax_mem
      obtain ⟨j₀, hbkt, hveqj₀⟩ := hmax_mem
      have hb1 := ceil_bracket (cumF v w vstar) ε (hcum_nonneg _) hε
      have hb2 := ceil_bracket (cumF v w (v j₀)) ε (hcum_nonneg _) hε
      unfold bucketOf at hbkt
      rw [← hveqj₀]
      have hmeq : (⌈cumF v w (v j₀) / ε⌉₊ : ℝ) = (⌈cumF v w vstar / ε⌉₊ : ℝ) := by
        exact_mod_cast hbkt
      rw [hmeq] at hb2
      linarith [hb1.1, hb2.2]
    -- Cushion step: cumF vstar - cumF t ≤ w i0 (only sample i0 itself lies in (t, vstar]).
    have hcushion : cumF v w (((domSet v t).image v).min' (h.image v)) - cumF v w t ≤ w i0 := by
      set vstar := ((domSet v t).image v).min' (h.image v) with hvstardef
      have heq : univ.filter (fun j => v j ≤ vstar) \ univ.filter (fun j => v j ≤ t) ⊆ {i0} := by
        intro j hj
        simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hj
        have hjdom : j ∈ domSet v t := by
          simp only [domSet, mem_filter, mem_univ, true_and]
          by_contra hcon
          push Not at hcon
          exact hj.2 (le_of_lt hcon)
        have hle2 : vstar ≤ v j := by
          rw [hvstardef]
          exact Finset.min'_le _ (v j) (Finset.mem_image.mpr ⟨j, hjdom, rfl⟩)
        have hveqj : v j = vstar := le_antisymm hj.1 hle2
        simp only [mem_singleton]
        exact hvinj (hveqj.trans hveq.symm)
      have hsub : univ.filter (fun j => v j ≤ t) ⊆ univ.filter (fun j => v j ≤ vstar) := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        linarith [hle_vstar]
      have hcum_eq : cumF v w vstar - cumF v w t
          = ∑ j ∈ (univ.filter (fun j => v j ≤ vstar) \ univ.filter (fun j => v j ≤ t)), w j := by
        unfold cumF
        rw [Finset.sum_sdiff_eq_sub hsub]
      rw [hcum_eq]
      calc ∑ j ∈ (univ.filter (fun j => v j ≤ vstar) \ univ.filter (fun j => v j ≤ t)), w j
          ≤ ∑ j ∈ ({i0} : Finset (Fin N)), w j :=
            Finset.sum_le_sum_of_subset_of_nonneg heq (fun j _ _ => hw j)
        _ = w i0 := by simp
    linarith [hwε i0]
  · rw [dite_eq_right h]
    simp only [domSet] at h
    have h' : ∀ i, ¬ (t ≤ v i) := by
      intro i hcon
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcon⟩⟩
    have heq1 : cumF v w 1 = cumF v w t := by
      unfold cumF
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro _; exact (not_le.mp (h' j)).le
      · intro _; exact hv1 j
    rw [heq1]; linarith
