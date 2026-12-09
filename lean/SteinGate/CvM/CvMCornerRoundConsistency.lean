/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Lifting the quantile-round consistency lemma through the `uIcc` and `d`-coordinate combinations

`CvMQuantileRoundConsistency.lean` proves the 1-D consistency fact `quantileRound_eq_of_no_
crossing` for `quantile_bucket_Icc`'s own construction. But `cornerLe_uIcc_grid`
(`CvMOrthantGrid.lean`, the actual `d`-coordinate combined grid the chaining step uses) is built
from `quantile_bucket_uIcc_up`/`_down`, not `quantile_bucket_Icc` directly. This file lifts the
consistency fact through both wrapping layers.

**Layer 1 — `uIcc_up`/`uIcc_down`.** Checking their proofs: `quantile_bucket_uIcc_up`'s grid
point for a query `t` is *literally* `quantile_bucket_Icc`'s own output at halved tolerance
`ε/2` (same `v, w`) — so `quantileRoundUp v w ε t := quantileRound v w (ε/2) t` inherits
`quantileRound_eq_of_no_crossing` for free, no new argument needed.
`quantile_bucket_uIcc_down`'s grid point is `quantile_bucket_Icc_down`'s own output, itself
built by reflecting `t ↦ 1 - t` and calling `quantile_bucket_Icc` on the reflected sample
`1 - v` — so `quantileRoundDown v w ε t := 1 - quantileRound (1 - v) w (ε/2) (1 - t)` inherits
the consistency fact via one reflection argument (`quantileRoundDown_eq_of_no_crossing`).

**Layer 2 — the `d`-coordinate combination.** `cornerRound` mirrors `cornerLe_uIcc_grid`'s own
construction: round each coordinate up or down depending on the corner `c`.
`cornerRound_eq_of_no_crossing` shows exact agreement between two coordinatewise-ordered points
(`pt k ≤ pt' k` for every `k`), *provided no sample crosses in any coordinate* — a crossing in
even one of the `d` coordinates breaks exact agreement, so this is the `≤ N·d` (rather than
`≤ N`) crossing-point count the eventual δ-ball union bound needs to budget for.

**Honest scope.** `cornerRound_eq_of_no_crossing` assumes `pt, pt'` are coordinatewise-ordered
(`∀k, pt k ≤ pt' k`) — a natural special case, not yet generalized to arbitrary `cvmDist pt
pt' < δ` pairs (which can have `pt k > pt' k` in some coordinates); the general case needs a
per-coordinate case split, more bookkeeping but no new mathematical content. Combining this
`d`-coordinate (empirical) consistency fact with the population-side one
(`CvMCornerCdfGridLipschitz.lean`, already done) into a consistency fact for
`cornerLe_and_cornerCdf_grid`'s actual combined selection, and assembling the finite union bound
over sample crossings into an actual δ-ball oscillation-modulus theorem, remain open.
-/
import SteinGate.CvM.CvMQuantileRoundConsistency
import SteinGate.CvM.CornerSymmetrization

open Finset SteinGate

variable {N : ℕ} (v w : Fin N → ℝ)

/-- **The explicit "round up" rounding function**, matching `quantile_bucket_uIcc_up`'s internal
construction exactly: it calls `quantile_bucket_Icc` at *halved* tolerance `ε/2`, so its grid
point is literally `quantileRound v w (ε/2) t`. -/
noncomputable def quantileRoundUp (ε t : ℝ) : ℝ := quantileRound v w (ε / 2) t

theorem quantileRoundUp_ge (ε t : ℝ) (ht : t ≤ 1) :
    t ≤ quantileRoundUp v w ε t :=
  quantileRound_ge v w (ε / 2) t ht

theorem quantileRoundUp_cumF_approx (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1)
    (hv1 : ∀ i, v i ≤ 1) (ε : ℝ) (hε : 0 < ε) (hwε : ∀ i, w i ≤ ε / 4)
    (hvinj : Function.Injective v) (t : ℝ) (ht : t ≤ 1) :
    cumF v w (quantileRoundUp v w ε t) - cumF v w t ≤ 3 * ε / 4 := by
  have := quantileRound_cumF_approx v w hw hsum hv1 (ε / 2) (by linarith)
    (fun i => by linarith [hwε i]) hvinj t ht
  unfold quantileRoundUp
  linarith

/-- **`quantileRoundUp` inherits exact agreement away from sample crossings, for free**, since
it is literally `quantileRound` at a rescaled tolerance. -/
theorem quantileRoundUp_eq_of_no_crossing (ε t t' : ℝ) (htt' : t ≤ t')
    (hnocross : ∀ i, ¬ (t ≤ v i ∧ v i < t')) :
    quantileRoundUp v w ε t = quantileRoundUp v w ε t' :=
  quantileRound_eq_of_no_crossing v w (ε / 2) t t' htt' hnocross

/-- **The explicit "round down" rounding function**, matching `quantile_bucket_uIcc_down`'s
internal construction exactly: reflect via `t ↦ 1 - t`, round *up* the reflected query on the
reflected sample `1 - v` at halved tolerance, reflect the result back. -/
noncomputable def quantileRoundDown (ε t : ℝ) : ℝ :=
  1 - quantileRound (fun i => 1 - v i) w (ε / 2) (1 - t)

theorem quantileRoundDown_le (ε t : ℝ) (ht : 0 ≤ t) :
    quantileRoundDown v w ε t ≤ t := by
  unfold quantileRoundDown
  have h1t : 1 - t ≤ 1 := by linarith
  have := quantileRound_ge (fun i => 1 - v i) w (ε / 2) (1 - t) h1t
  linarith

/-- **`quantileRoundDown` inherits exact agreement away from sample crossings**, via the
reflection `t ↦ 1 - t` and `quantileRound_eq_of_no_crossing` applied to the reflected sample: no
original sample in `(t, t']` corresponds exactly to no reflected sample in `[1-t', 1-t)`. -/
theorem quantileRoundDown_eq_of_no_crossing (ε t t' : ℝ) (htt' : t ≤ t')
    (hnocross : ∀ i, ¬ (t < v i ∧ v i ≤ t')) :
    quantileRoundDown v w ε t = quantileRoundDown v w ε t' := by
  unfold quantileRoundDown
  have hrefl : (1 - t') ≤ (1 - t) := by linarith
  have hnocross' : ∀ i, ¬ ((1 - t') ≤ (fun i => 1 - v i) i ∧ (fun i => 1 - v i) i < 1 - t) := by
    intro i ⟨h1, h2⟩
    simp only at h1 h2
    exact hnocross i ⟨by linarith, by linarith⟩
  rw [quantileRound_eq_of_no_crossing (fun i => 1 - v i) w (ε / 2) (1 - t') (1 - t) hrefl hnocross']

variable {d : ℕ}

/-- **The explicit `d`-coordinate combined rounding function**, matching `cornerLe_uIcc_grid`'s
construction: round each coordinate up or down depending on the corner `c`. -/
noncomputable def cornerRound (c : Corner d) (ε : ℝ) (X : Fin N → Fin d → ℝ)
    (pt : Fin d → ℝ) : Fin d → ℝ :=
  fun k => if c k then quantileRoundDown (fun i => X i k) (fun _ => (1 : ℝ) / N) ε (pt k)
    else quantileRoundUp (fun i => X i k) (fun _ => (1 : ℝ) / N) ε (pt k)

/-- **`cornerRound` agrees exactly for two coordinatewise-ordered points, provided no sample
crosses in *any* coordinate.** The `d`-coordinate lift of `quantileRoundUp_eq_of_no_crossing` /
`quantileRoundDown_eq_of_no_crossing`: a crossing in even one coordinate can break exact
agreement, so the "no crossing" hypothesis is needed for every `k` simultaneously — this is the
`≤ N·d` (rather than `≤ N`) crossing-point count the δ-ball union bound will need to account
for. -/
theorem cornerRound_eq_of_no_crossing (c : Corner d) (ε : ℝ) (X : Fin N → Fin d → ℝ)
    (pt pt' : Fin d → ℝ) (hle : ∀ k, pt k ≤ pt' k)
    (hnocross : ∀ k, if c k then ∀ i, ¬ (pt k < X i k ∧ X i k ≤ pt' k)
      else ∀ i, ¬ (pt k ≤ X i k ∧ X i k < pt' k)) :
    cornerRound c ε X pt = cornerRound c ε X pt' := by
  funext k
  unfold cornerRound
  split
  · rename_i hck
    have hnc := hnocross k
    rw [ite_eq_left hck] at hnc
    exact quantileRoundDown_eq_of_no_crossing (fun i => X i k) (fun _ => (1:ℝ)/N) ε (pt k) (pt' k)
      (hle k) hnc
  · rename_i hck
    have hnc := hnocross k
    rw [ite_eq_right hck] at hnc
    exact quantileRoundUp_eq_of_no_crossing (fun i => X i k) (fun _ => (1:ℝ)/N) ε (pt k) (pt' k)
      (hle k) hnc
