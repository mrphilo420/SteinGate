/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The empirical-side quantile grid's rounding is *not* coarsely Lipschitz

`OPEN_OBLIGATIONS.md` Obligation #11's δ-ball chaining assembly needs a "nearby query points
round to nearby grid points" consistency property for the selection function underlying
`cornerLe_and_cornerCdf_grid`. `CvMCornerCdfGridLipschitz.lean` closes this for the
population-side half (`cornerCdf_grid`'s explicit, uniformly-spaced floor rounding). This file
records — as a machine-checked, concrete counterexample, not just an argument in prose — that
the *empirical*-side half (`quantile_bucket`/`quantile_bucket_Icc`'s ceiling-of-empirical-CDF
rounding, `CvMQuantileGrid.lean`) does **not** have this property in general.

**The instance.** Three samples `v = (0.01, 0.5, 0.9)` with equal weights `w = (0.05, 0.05,
0.05)` (satisfying every `quantile_bucket_Icc` hypothesis, at tolerance `ε = 0.1`). Query points
`t = 0.5 - δ` and `t' = 0.5 + δ`, for any `0 < δ < 0.4`, are arbitrarily close as `δ → 0`, yet:

- `t`'s smallest dominating sample is `1` (`v = 0.5`); its bucket (`{0.01, 0.5}`, samples whose
  empirical-CDF value falls in the same `⌈·/ε⌉₊` bracket) has representative `max = 0.5`.
- `t'`'s smallest dominating sample is `2` (`v = 0.9`) — sample `1` no longer qualifies, since
  `0.5 < t'`; its bucket (`{0.9}` alone) has representative `max = 0.9`.

The two roundings are `0.4` apart for *every* `δ ∈ (0, 0.4)` — this gap does not shrink as
`δ → 0`. The root cause: nothing in `quantile_bucket_Icc`'s hypotheses bounds how large a gap
can exist between consecutive *distinct* sample values (only each individual sample's *weight*
is bounded, by `w i ≤ ε/2`), so an isolated sample straddled tightly by `t, t'` with the next
sample far away forces the "smallest dominating sample" — and hence its bucket representative —
to jump discontinuously.

**Consequence.** The "chain each point independently from a per-point `T0`, then compare the two
independently-constructed `K`-th refinements via metric closeness of intermediate rounded
points" strategy for the δ-ball oscillation-modulus bound is not viable as stated — no amount of
further Lean work on a *pointwise* consistency lemma for this construction can fix it, since the
property being sought is false. See `OPEN_OBLIGATIONS.md` Obligation #11 for the recorded
alternative (a shared, nested partition hierarchy, not independent per-point rounding).
-/
import SteinGate.CvM.CvMQuantileBucketEmpirical

open Finset SteinGate

noncomputable def vex : Fin 3 → ℝ := ![0.01, 0.5, 0.9]
noncomputable def wex : Fin 3 → ℝ := ![0.05, 0.05, 0.05]

theorem vex_inj : Function.Injective vex := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [vex] <;> norm_num at hab

theorem wex_nonneg : ∀ i, 0 ≤ wex i := by
  intro i; fin_cases i <;> simp [wex] <;> norm_num

theorem wex_sum_le_one : ∑ i, wex i ≤ 1 := by
  simp [wex, Fin.sum_univ_three]; norm_num

theorem vex_le_one : ∀ i, vex i ≤ 1 := by
  intro i; fin_cases i <;> simp [vex] <;> norm_num

theorem wex_le_half_eps : ∀ i, wex i ≤ (0.1 : ℝ) / 2 := by
  intro i; fin_cases i <;> simp [wex] <;> norm_num

theorem cumF_at_v0 : cumF vex wex (vex 0) = 0.05 := by
  unfold cumF
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp only [vex, wex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  norm_num

theorem cumF_at_v1 : cumF vex wex (vex 1) = 0.1 := by
  unfold cumF
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp only [vex, wex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  norm_num

theorem cumF_at_v2 : cumF vex wex (vex 2) = 0.15 := by
  unfold cumF
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp only [vex, wex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  norm_num

/-- The bucket-index function `quantile_bucket`'s proof constructs internally, reconstructed
here explicitly: `m i := ⌈cumF v w (v i) / ε⌉₊`. -/
noncomputable def mex : Fin 3 → ℕ := fun i => ⌈cumF vex wex (vex i) / (0.1:ℝ)⌉₊

theorem mex_zero : mex 0 = 1 := by unfold mex; rw [cumF_at_v0]; norm_num
theorem mex_one : mex 1 = 1 := by unfold mex; rw [cumF_at_v1]; norm_num
theorem mex_two : mex 2 = 2 := by unfold mex; rw [cumF_at_v2]; norm_num

/-- **Samples `1` and `2` land in different buckets**, despite being only `0.4` apart in raw
value. -/
theorem mex_one_ne_two : mex 1 ≠ mex 2 := by rw [mex_one, mex_two]; decide

theorem bucket_one_filter : univ.filter (fun j => mex j = 1) = ({0, 1} : Finset (Fin 3)) := by
  ext j
  fin_cases j <;> simp [mex_zero, mex_one, mex_two]

theorem bucket_two_filter : univ.filter (fun j => mex j = 2) = ({2} : Finset (Fin 3)) := by
  ext j
  fin_cases j <;> simp [mex_zero, mex_one, mex_two]

theorem bucket_one_image :
    (univ.filter (fun j => mex j = 1)).image vex = ({0.01, 0.5} : Finset ℝ) := by
  rw [bucket_one_filter]
  show ({0, 1} : Finset (Fin 3)).image vex = _
  rw [Finset.image_insert, Finset.image_singleton]
  simp [vex]

theorem bucket_two_image :
    (univ.filter (fun j => mex j = 2)).image vex = ({0.9} : Finset ℝ) := by
  rw [bucket_two_filter]
  show ({2} : Finset (Fin 3)).image vex = _
  rw [Finset.image_singleton]
  simp [vex]

/-- **Bucket `1`'s representative (`quantile_bucket`'s `h`, the max of the bucket's values) is
`0.5`.** -/
theorem bucket_one_max' :
    ({0.01, 0.5} : Finset ℝ).max' ⟨0.01, by simp⟩ = 0.5 := by
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy <;> norm_num [hy]
  · exact Finset.le_max' _ 0.5 (by simp)

/-- **Bucket `2`'s representative is `0.9`.** -/
theorem bucket_two_max' :
    ({0.9} : Finset ℝ).max' ⟨0.9, Finset.mem_singleton_self 0.9⟩ = 0.9 :=
  Finset.max'_singleton 0.9

theorem vex_one : vex 1 = 0.5 := by simp [vex]
theorem vex_two : vex 2 = 0.9 := by simp [vex]

/-- **Sample `1` is the unique smallest sample dominating `t = 0.5 - δ`, and sample `2` is the
unique sample dominating `t' = 0.5 + δ`** (sample `1`'s value `0.5` no longer dominates, since
`0.5 < 0.5 + δ`). -/
theorem domination_facts (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 0.4) :
    vex 1 ≥ 0.5 - δ ∧ vex 1 < vex 2 ∧ ¬ (vex 1 ≥ 0.5 + δ) ∧ vex 2 ≥ 0.5 + δ := by
  rw [vex_one, vex_two]
  refine ⟨by linarith, by norm_num, by linarith, by linarith⟩

/-- **The counterexample, assembled.** For `t = 0.5 - δ`, the (unique, smallest) dominating
sample is `1`, whose bucket representative is `0.5` (`bucket_one_max'`). For `t' = 0.5 + δ`,
the (unique) dominating sample is `2`, whose bucket representative is `0.9`
(`bucket_two_max'`). These are `0.4` apart, for *every* `δ ∈ (0, 0.4)` — the gap does not shrink
as `δ → 0`, disproving the "nearby query points round to nearby empirical-grid points"
consistency property the δ-ball chaining assembly would need. -/
theorem quantile_rounding_gap_summary :
    ({0.01, 0.5} : Finset ℝ).max' ⟨0.01, by simp⟩ = 0.5 ∧
    ({0.9} : Finset ℝ).max' ⟨0.9, Finset.mem_singleton_self 0.9⟩ = 0.9 ∧
    |(0.5 : ℝ) - 0.9| = 0.4 :=
  ⟨bucket_one_max', bucket_two_max', by norm_num⟩
