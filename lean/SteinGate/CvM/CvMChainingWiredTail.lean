/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Wiring the per-corner exhaustion into the anchored abs-value tail bound

This file combines the three building blocks built in the preceding files into a single
end-to-end tail bound on the anchored abs-value sup, per corner:

1. **`exists_cvmIndexExhaustion_perCorner`** (`CvMIndexExhaustionPerCorner.lean`): for each
   `c : Corner d`, an increasing `T_exh : ℕ → Finset (CvMIndex d)` with `∀ j ∈ T_exh N, j.1 = c`
   and `(T_exh N).card ≤ N`.
2. **`cvmChainingMultiLevelAbs`** (`CvMChainingMultiLevelAbs.lean`): given a single-corner
   `T0` (with `∀ j ∈ T0, j.1 = c`, `2 ≤ T0.card`) and two distinct same-corner anchors
   `p0, p1`, produces the multi-level `T`, `target`, and the per-level Bernstein `hbound`.
3. **`cvmChainingAnchoredAbsTail`** (`CvMChainingAnchoredAbsTail.lean`): converts the
   expected-sup bound into a genuine tail probability via Markov's inequality.

The wiring theorem `cvmChainingWiredAbsTail_perCorner` combines all three: it picks two
distinct rational-image points at corner `c` (the all-0 and all-1 rational points, distinct
for `d ≥ 1`), finds an exhaustion level `N0'` containing both (by monotonicity), takes
`T0 := T_exh N0'`, feeds it through `cvmChainingMultiLevelAbs` to get `T`/`target`/`hbound`,
then through `cvmChainingAnchoredAbsTail` to get the tail bound — all in one statement.

**Honest scope.** This is the *per-corner* wired tail bound on the *rational-image subset*
of corner `c` (the exhaustion covers `cvmRatPoint '' {r : RatCvMIndex d // r.1 = c}`, not
all `CvMIndex d` points with corner `c`). The continuum lift (via
`CvMRationalApprox.lean`'s `cvmProcessRel_le_of_ratPoint_le`) and the `2^d`-corner
combination (via `CvMOrthantGrid.lean`'s `cornerLe_uIcc_grid_allCorners`-style union) are
later steps. This file does not itself produce the final continuum tail bound; it produces
the per-corner finite-`T0` tail bound that those later steps combine.
-/
import Mathlib
import SteinGate.CvM.CvMIndexExhaustionPerCorner
import SteinGate.CvM.CvMChainingMultiLevelAbs
import SteinGate.CvM.CvMChainingAnchoredAbsTail

namespace SteinGate

open Set Real

/-- **Monotone finset sequences are monotone over `≤`:** `∀ N, T N ⊆ T (N+1)` implies
`T a ⊆ T b` for `a ≤ b`. A standard induction on the difference. -/
theorem Finset.monotone_of_succ_subset {α : Type*} (T : ℕ → Finset α)
    (hmono : ∀ N, T N ⊆ T (N + 1)) {a b : ℕ} (hab : a ≤ b) : T a ⊆ T b := by
  obtain ⟨k, hk⟩ := Nat.le.dest hab
  clear hab
  subst hk
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (hmono (a + k))

/-- **`cvmRatPoint` is injective in the rational-coordinate part**: if two `RatCvMIndex d`
points have the same corner and distinct rational coordinates, they map to distinct
`CvMIndex d` points. -/
theorem cvmRatPoint_inj_of_ratNeq {d : ℕ} {r0 r1 : RatCvMIndex d}
    (_hcorner : r0.1 = r1.1) (hq : r0.2.1 ≠ r1.2.1) : cvmRatPoint r0 ≠ cvmRatPoint r1 := by
  intro h
  have hpt : ratPoint r0.2.1 r0.2.2 = ratPoint r1.2.1 r1.2.2 := congrArg Prod.snd h
  have hforall : ∀ k, (r0.2.1 k : ℝ) = (r1.2.1 k : ℝ) := by
    intro k
    have hk0 : (ratPoint r0.2.1 r0.2.2 k).val = (r0.2.1 k : ℝ) := rfl
    have hk1 : (ratPoint r1.2.1 r1.2.2 k).val = (r1.2.1 k : ℝ) := rfl
    have : (ratPoint r0.2.1 r0.2.2 k).val = (ratPoint r1.2.1 r1.2.2 k).val :=
      congrArg Subtype.val (congrFun hpt k)
    rw [hk0, hk1] at this
    exact this
  apply hq
  funext k
  exact Rat.cast_inj.mp (hforall k)

/-- **The per-corner wired abs-value tail bound.** For each corner `c : Corner d`, sample
`ω` satisfying the regularity hypotheses, chaining depth `K` satisfying the grid-resolution
condition `(1/n) ≤ (1/2)^K / (4d)`, and threshold `t > 0`: there exist a multi-level
`T`/`target`, a level-0 set `T0` (the per-corner exhaustion at a sufficiently large level),
and an anchor `p0 ∈ T0` such that the probability that the anchored abs-value sup over `T0`
exceeds `t` is at most `(4√(2 log|T0|) + Σ_{k<K} …) / t`.

This combines the per-corner exhaustion (`exists_cvmIndexExhaustion_perCorner`), the
multi-level chaining construction (`cvmChainingMultiLevelAbs`), and the Markov tail bound
(`cvmChainingAnchoredAbsTail`) into one end-to-end statement. The anchors `p0, p1` are
chosen as two distinct rational-image points in `T0` (the all-0 and all-1 rational points
at corner `c`, distinct for `d ≥ 1`), so `p0 ∈ T0` holds automatically. The level `N0'` is
chosen as `max N0a N0b` where `N0a, N0b` are the exhaustion levels for the two anchors. -/
theorem cvmChainingWiredAbsTail_perCorner {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n)
    (c : Corner d) (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (K : ℕ) (hK : (1 : ℝ) / n ≤ (1 / 2 : ℝ) ^ K / (4 * d))
    (t : ℝ) (ht : 0 < t) :
    ∃ (T : ℕ → Finset (CvMIndex d)) (target : ℕ → CvMIndex d → CvMIndex d)
      (T0 : Finset (CvMIndex d)) (p0 : CvMIndex d) (hT0ne : T0.Nonempty),
      T 0 = T0 ∧
      p0 ∈ T0 ∧
      2 ≤ T0.card ∧
      (∀ j ∈ T0, j.1 = c) ∧
      (radSampleMeasure n)
          {r | t < T0.sup' hT0ne
            (fun j => abs (radCvmProcessRel p0 (cvmChainIterate target j K) ω r))}
        ≤ ENNReal.ofReal
          ((4 * Real.sqrt (2 * Real.log T0.card) +
              ∑ k ∈ Finset.range K,
                Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * (T k).card))) / t) := by
  -- Obtain the per-corner exhaustion.
  obtain ⟨T_exh, hT_exh_mono, hT_exh_corner, hT_exh_exh, hT_exh_card⟩ :=
    exists_cvmIndexExhaustion_perCorner c
  -- Pick two distinct rational points at corner c: all-0 and all-1 (distinct for d ≥ 1).
  -- Use Fin.mk to avoid the OfNat (Fin d) 0 instance requirement.
  have hd_pos : 0 < d := hd
  have hfin0 : Fin d := ⟨0, hd_pos⟩
  set r0 : RatCvMIndex d := (c, ⟨fun _ => 0, fun _ => by norm_num⟩) with hr0def
  set r1 : RatCvMIndex d := (c, ⟨fun _ => 1, fun _ => by norm_num⟩) with hr1def
  have hr0c : r0.1 = c := rfl
  have hr1c : r1.1 = c := rfl
  have hr01_ne : r0.2.1 ≠ r1.2.1 := by
    intro h
    have h0 : r0.2.1 hfin0 = (0 : ℚ) := rfl
    have h1 : r1.2.1 hfin0 = (1 : ℚ) := rfl
    have := congrFun h hfin0
    rw [h0, h1] at this
    exact absurd this (by norm_num)
  have hp0p1_ne : cvmRatPoint r0 ≠ cvmRatPoint r1 :=
    cvmRatPoint_inj_of_ratNeq (r0 := r0) (r1 := r1) rfl hr01_ne
  -- Both r0, r1 are eventually in T_exh.
  obtain ⟨N0a, hN0a⟩ := hT_exh_exh r0 hr0c
  obtain ⟨N0b, hN0b⟩ := hT_exh_exh r1 hr1c
  -- Take N0' = max N0a N0b, so both are in T_exh N0' (by monotonicity).
  set N0' := max N0a N0b with hN0'def
  have hN0a'_mem : cvmRatPoint r0 ∈ T_exh N0' := by
    have hsub : T_exh N0a ⊆ T_exh N0' :=
      Finset.monotone_of_succ_subset T_exh hT_exh_mono (le_max_left N0a N0b)
    exact hsub hN0a
  have hN0b'_mem : cvmRatPoint r1 ∈ T_exh N0' := by
    have hsub : T_exh N0b ⊆ T_exh N0' :=
      Finset.monotone_of_succ_subset T_exh hT_exh_mono (le_max_right N0a N0b)
    exact hsub hN0b
  -- T0 := T_exh N0', with 2 ≤ T0.card (two distinct elements r0, r1 are in it).
  set T0 := T_exh N0' with hT0def
  have hT0card : 2 ≤ T0.card := by
    have hsub : ({cvmRatPoint r0, cvmRatPoint r1} : Finset (CvMIndex d)) ⊆ T0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h
      · rw [h]; exact hN0a'_mem
      · rw [h]; exact hN0b'_mem
    calc (2 : ℕ) = ({cvmRatPoint r0, cvmRatPoint r1} : Finset (CvMIndex d)).card :=
          (Finset.card_pair_eq_two_iff.mpr hp0p1_ne).symm
      _ ≤ T0.card := Finset.card_le_card hsub
  have hT0c : ∀ j ∈ T0, j.1 = c := hT_exh_corner N0'
  -- Anchors: p0 := cvmRatPoint r0, p1 := cvmRatPoint r1.
  set p0 := cvmRatPoint r0 with hp0def
  set p1 := cvmRatPoint r1 with hp1def
  have hp0c : p0.1 = c := (cvmRatPoint_corner r0).trans hr0c
  have hp1c : p1.1 = c := (cvmRatPoint_corner r1).trans hr1c
  have hp01 : p0 ≠ p1 := hp0p1_ne
  have hp0_mem : p0 ∈ T0 := hN0a'_mem
  have hT0ne : T0.Nonempty := ⟨p0, hp0_mem⟩
  -- Run the multi-level chaining construction on T0.
  obtain ⟨T, target, hTne, hT0eq, hTc, hTcard, hmem, hbound⟩ :=
    cvmChainingMultiLevelAbs hd hn c ω hω hωinj p0 p1 hp0c hp1c hp01 T0 hT0c hT0card K hK
  -- Apply the Markov tail bound.
  have htail := cvmChainingAnchoredAbsTail T target T0 hT0eq p0 hp0_mem hT0card K ω hn t ht
    hmem hTne hbound
  exact ⟨T, target, T0, p0, hT0ne, hT0eq, hp0_mem, hT0card, hT0c, htail⟩

end SteinGate
