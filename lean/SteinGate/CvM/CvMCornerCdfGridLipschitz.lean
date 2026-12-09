/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The `d`-coordinate lift of the uniform grid's coarse-Lipschitz property

`CvMUniformGridLipschitz.lean` proves the population-side grid's single-coordinate rounding
(`exists_uniform_grid_point`'s `m := ⌊t/δ⌋₊`) is coarsely Lipschitz. `CvMCornerCdfGrid.lean`'s
`cornerCdf_grid` applies this per-coordinate via a local, `choose!`-derived selection function
that isn't exported — so its consistency property can't be stated from outside that proof. This
file exposes the *explicit* rounding function directly (`uniformRound`, the closed form
`⌊pt k/δ⌋₊ · δ` per coordinate — no `Classical.choice` needed, since the witness is unique) and
proves both the approximation property `cornerCdf_grid` needs and the `d`-coordinate lift of the
coarse-Lipschitz consistency fact, via `abs_cornerCdf_sub_cornerCdf_le`'s per-coordinate
triangle-style sum bound.

**Honest scope.** This closes the population-side half. The empirical-side selection
(`cornerLe_uIcc_grid`'s `quantile_bucket`-based ceiling) is a different construction; the
combined consistency fact for `cornerLe_and_cornerCdf_grid`'s actual selection (the one the
chaining step uses) is **closed** in `CvMCombinedGrid.lean` (`cornerLe_and_cornerCdf_grid`).
-/
import SteinGate.CvM.CvMUniformGridLipschitz

open Set Finset SteinGate

/-- **The explicit uniform-grid rounding function**, one coordinate at a time:
`uniformRound δ pt k := ⌊pt k / δ⌋₊ * δ`. -/
noncomputable def uniformRound {d : ℕ} (δ : ℝ) (pt : Fin d → ℝ) : Fin d → ℝ :=
  fun k => (⌊pt k / δ⌋₊ : ℝ) * δ

/-- **The rounding residual, per coordinate**: `t - round(t) ∈ [0, δ)`. -/
theorem uniformRound_gap {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc (0:ℝ) 1) :
    t - (⌊t / δ⌋₊ : ℝ) * δ ∈ Ico (0:ℝ) δ := by
  obtain ⟨m, _, hmgap⟩ := exists_uniform_grid_point hδ t ht
  have hmeq : (⌊t / δ⌋₊ : ℕ) = m := by
    have hnn : 0 ≤ t / δ := div_nonneg ht.1 hδ.le
    have h1 : (m : ℝ) ≤ t / δ := by rw [le_div_iff₀ hδ]; linarith [hmgap.1]
    have h2 : t / δ < (m:ℝ) + 1 := by rw [div_lt_iff₀ hδ]; linarith [hmgap.2]
    exact Nat.floor_eq_iff hnn (n := m) |>.mpr ⟨h1, h2⟩
  rw [hmeq]; exact hmgap

theorem uniformRound_mem_Icc {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (pt : Fin d → ℝ)
    (hpt : ∀ k, pt k ∈ Icc (0:ℝ) 1) (k : Fin d) :
    uniformRound δ pt k ∈ Icc (0:ℝ) 1 := by
  have hgap := uniformRound_gap hδ (hpt k)
  unfold uniformRound
  constructor
  · nlinarith [hgap.1]
  · nlinarith [hgap.1, (hpt k).2]

/-- **The rounding stays within `ε` of `pt` in `cornerCdf`.** -/
theorem uniformRound_cornerCdf_approx {d : ℕ} (hd : 0 < d) (c : Corner d) {ε : ℝ} (hε : 0 < ε)
    (pt : Fin d → ℝ) (hpt : ∀ k, pt k ∈ Icc (0:ℝ) 1) :
    |cornerCdf c pt - cornerCdf c (uniformRound (ε / d) pt)| ≤ ε := by
  set δ := ε / d with hδdef
  have hδ : 0 < δ := by positivity
  have hgap : ∀ k, pt k - uniformRound δ pt k ∈ Ico (0:ℝ) δ := fun k => uniformRound_gap hδ (hpt k)
  have hround_mem : ∀ k, uniformRound δ pt k ∈ Icc (0:ℝ) 1 := uniformRound_mem_Icc hδ pt hpt
  have hle := abs_cornerCdf_sub_cornerCdf_le c pt (uniformRound δ pt) hpt hround_mem
  refine hle.trans ?_
  calc ∑ k : Fin d, |pt k - uniformRound δ pt k| ≤ ∑ _k : Fin d, δ := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_of_nonneg (hgap k).1]
        linarith [(hgap k).2]
    _ = (d:ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ε := by rw [hδdef]; field_simp

/-- **The uniform-grid rounding function is coarsely Lipschitz in `cornerCdf`-distance**: if
two points agree within `δ` in every coordinate, their roundings' `cornerCdf` values agree
within `d·δ`. This is the `d`-coordinate lift of `CvMUniformGridLipschitz.lean`'s
`uniformGridPoint_close`, combined via `abs_cornerCdf_sub_cornerCdf_le`'s own triangle-style
per-coordinate sum bound. -/
theorem uniformRound_cornerCdf_close {d : ℕ} (c : Corner d) {δ : ℝ} (hδ : 0 < δ)
    (pt pt' : Fin d → ℝ) (hpt : ∀ k, pt k ∈ Icc (0:ℝ) 1) (hpt' : ∀ k, pt' k ∈ Icc (0:ℝ) 1)
    (hclose : ∀ k, |pt k - pt' k| ≤ δ) :
    |cornerCdf c (uniformRound δ pt) - cornerCdf c (uniformRound δ pt')| ≤ (d : ℝ) * δ := by
  have hround_mem : ∀ k, uniformRound δ pt k ∈ Icc (0:ℝ) 1 := uniformRound_mem_Icc hδ pt hpt
  have hround_mem' : ∀ k, uniformRound δ pt' k ∈ Icc (0:ℝ) 1 := uniformRound_mem_Icc hδ pt' hpt'
  have hle := abs_cornerCdf_sub_cornerCdf_le c (uniformRound δ pt) (uniformRound δ pt')
    hround_mem hround_mem'
  refine hle.trans ?_
  calc ∑ k : Fin d, |uniformRound δ pt k - uniformRound δ pt' k|
      ≤ ∑ _k : Fin d, δ := by
        apply Finset.sum_le_sum
        intro k _
        exact uniformGridPoint_close hδ (pt k) (pt' k) (hpt k) (hpt' k) (hclose k)
    _ = (d:ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
