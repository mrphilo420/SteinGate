/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Generalizing to arbitrary-order pairs, and the population side's exact consistency

`CvMCornerRoundConsistency.lean`'s `cornerRound_eq_of_no_crossing` needs `pt, pt'`
coordinatewise-ordered (`∀k, pt k ≤ pt' k`). This file drops that restriction (a per-coordinate
`min`/`max` case split, no new mathematical content) via `cornerRound_eq_of_no_crossing_symm`.

It also supplies the population-side counterpart the *actual* combined grid
(`cornerLe_and_cornerCdf_grid`, `CvMCombinedGrid.lean`) needs: `CvMCornerCdfGridLipschitz.lean`
only has a *coarse-Lipschitz bound* (`uniformRound_cornerCdf_close`) for `uniformRound`'s
population-side rounding, not an *exact* "unchanged away from crossings" fact analogous to the
empirical side's. `uniformRound_index_eq_of_no_crossing` supplies exactly that: `uniformRound`'s
underlying floor function is exactly constant on each interval between consecutive multiples of
the grid spacing `δ`, so two points with no grid-spacing multiple strictly between them (in the
half-open sense `(t, t']`) round to the *same* value, not just a close one.

**Why this matters for the combined grid.** `cornerLe_and_cornerCdf_grid`'s actual combined
point per coordinate is `max(g₁, g₂)` (or `min`, direction depending on the corner) where `g₁` is
the empirical rounding (`quantileRoundDown`/`Up`) and `g₂` is the population rounding
(`uniformRound`/its "up" mirror). Since `max`/`min` are pure functions of their two arguments,
if *both* `g₁` and `g₂` are unchanged between two query points, the combined point is too —
so having *exact* consistency facts for both halves (this file plus
`CvMCornerRoundConsistency.lean`) is what lets the combined construction inherit exact
agreement, not just closeness, away from the (now doubled) crossing locus.

**Honest scope.** This file does not yet build the explicit combined (`max`/`min`-based)
rounding function mirroring `cornerLe_and_cornerCdf_grid`'s own construction, nor assemble the
finite union bound over sample-and-grid crossings into an actual δ-ball oscillation-modulus
theorem. Both remain open.
-/
import SteinGate.CvM.CvMCornerRoundConsistency

open Finset SteinGate Set

variable {N : ℕ} (v w : Fin N → ℝ)

/-- **Symmetric version**: `quantileRoundUp` agrees for `t, t'` in *either* order, provided no
sample lies in the open-below/closed-above interval between them. -/
theorem quantileRoundUp_eq_of_no_crossing_symm (ε t t' : ℝ)
    (hnocross : ∀ i, ¬ (min t t' ≤ v i ∧ v i < max t t')) :
    quantileRoundUp v w ε t = quantileRoundUp v w ε t' := by
  rcases le_total t t' with h | h
  · rw [min_eq_left h, max_eq_right h] at hnocross
    exact quantileRoundUp_eq_of_no_crossing v w ε t t' h hnocross
  · rw [min_eq_right h, max_eq_left h] at hnocross
    exact (quantileRoundUp_eq_of_no_crossing v w ε t' t h hnocross).symm

theorem quantileRoundDown_eq_of_no_crossing_symm (ε t t' : ℝ)
    (hnocross : ∀ i, ¬ (min t t' < v i ∧ v i ≤ max t t')) :
    quantileRoundDown v w ε t = quantileRoundDown v w ε t' := by
  rcases le_total t t' with h | h
  · rw [min_eq_left h, max_eq_right h] at hnocross
    exact quantileRoundDown_eq_of_no_crossing v w ε t t' h hnocross
  · rw [min_eq_right h, max_eq_left h] at hnocross
    exact (quantileRoundDown_eq_of_no_crossing v w ε t' t h hnocross).symm

variable {d : ℕ}

/-- **`cornerRound` agrees exactly for *any* two points, provided no sample crosses in any
coordinate** — the fully general version of `cornerRound_eq_of_no_crossing`, dropping the
coordinatewise-ordering hypothesis. -/
theorem cornerRound_eq_of_no_crossing_symm (c : Corner d) (ε : ℝ) (X : Fin N → Fin d → ℝ)
    (pt pt' : Fin d → ℝ)
    (hnocross : ∀ k, if c k then ∀ i, ¬ (min (pt k) (pt' k) < X i k ∧ X i k ≤ max (pt k) (pt' k))
      else ∀ i, ¬ (min (pt k) (pt' k) ≤ X i k ∧ X i k < max (pt k) (pt' k))) :
    cornerRound c ε X pt = cornerRound c ε X pt' := by
  funext k
  unfold cornerRound
  split
  · rename_i hck
    have hnc := hnocross k
    rw [ite_eq_left hck] at hnc
    exact quantileRoundDown_eq_of_no_crossing_symm (fun i => X i k) (fun _ => (1:ℝ)/N) ε
      (pt k) (pt' k) hnc
  · rename_i hck
    have hnc := hnocross k
    rw [ite_eq_right hck] at hnc
    exact quantileRoundUp_eq_of_no_crossing_symm (fun i => X i k) (fun _ => (1:ℝ)/N) ε
      (pt k) (pt' k) hnc

/-- **`uniformRound`'s rounding is exactly constant away from multiples of `δ`**: for `0 ≤ t ≤
t'`, if no multiple of `δ` lies in `(t, t']`, the two roundings agree exactly (not just within
`δ`, as `uniformRound_cornerCdf_close` gives). -/
theorem uniformRound_index_eq_of_no_crossing {δ : ℝ} (hδ : 0 < δ) (t t' : ℝ) (ht : 0 ≤ t)
    (htt' : t ≤ t') (hnocross : ∀ n : ℕ, ¬ (t < (n : ℝ) * δ ∧ (n : ℝ) * δ ≤ t')) :
    (⌊t / δ⌋₊ : ℕ) = ⌊t' / δ⌋₊ := by
  set m := ⌊t / δ⌋₊ with hmdef
  have htnn : 0 ≤ t / δ := div_nonneg ht hδ.le
  have hm1 : (m : ℝ) * δ ≤ t := by
    rw [hmdef]; rw [← le_div_iff₀ hδ]; exact Nat.floor_le htnn
  have hm2 : t < ((m : ℝ) + 1) * δ := by
    rw [hmdef]
    have h := Nat.lt_floor_add_one (t / δ)
    rw [div_lt_iff₀ hδ] at h
    linarith
  have ht'lt : t' < ((m : ℝ) + 1) * δ := by
    by_contra hcon
    push Not at hcon
    exact hnocross (m + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  have ht'nn : 0 ≤ t' / δ := div_nonneg (le_trans ht htt') hδ.le
  have hm1' : (m : ℝ) ≤ t' / δ := by
    rw [le_div_iff₀ hδ]; linarith [hm1, htt']
  have hm2' : t' / δ < (m : ℝ) + 1 := by
    rw [div_lt_iff₀ hδ]; linarith [ht'lt]
  have := Nat.floor_eq_iff ht'nn (n := m) |>.mpr ⟨hm1', hm2'⟩
  exact this.symm

/-- **Corollary: `uniformRound` itself agrees exactly** (not just its floor index). -/
theorem uniformRound_eq_of_no_crossing {δ : ℝ} (hδ : 0 < δ) (t t' : ℝ) (ht : 0 ≤ t)
    (htt' : t ≤ t') (hnocross : ∀ n : ℕ, ¬ (t < (n : ℝ) * δ ∧ (n : ℝ) * δ ≤ t')) :
    (⌊t / δ⌋₊ : ℝ) * δ = (⌊t' / δ⌋₊ : ℝ) * δ := by
  rw [uniformRound_index_eq_of_no_crossing hδ t t' ht htt' hnocross]
