/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# FOLD-MONOTONE-REAL: monotonicity of `foldFhi` / `foldFlo` in the term histograms

Ledger item 12.21c, final bridge.  **`ℝ`-valued copy** of `FoldMonotone`.  `foldFhi N ps` folds
`fun F p k => ∑ j ∈ range N, p j * (if j ≤ k then F (k - j) else 0)` over the
term list `ps`, starting at `fun _ => 1`.  This module shows the fold is monotone
in the per-cell entries: if every term of `ps` is pointwise `≤` the corresponding
term of `qs` (same length), and `ps` is pointwise nonnegative, then
`foldFhi N ps k ≤ foldFhi N qs k`.  The `foldFlo` dual is identical with the
shifted condition `j + 1 ≤ k` and index `k - j - 1`.

## Roadmap

- ✔ `foldStepR_mono`, `foldStepR_nonneg` — one fold step.
- ✔ `foldl_mono` / `foldl_mono_lo_real` — induction over the term list.
- ✔ `foldFhi_mono`, `foldFlo_mono`.
-/
import SteinGate.Numerics.WeightedChiSquareConvolutionTail

open Finset
open SteinGate

namespace SteinGate

/-! ## §1 One `foldFhi` step -/

theorem foldStepR_mono {N : ℕ} {F G p q : ℕ → ℝ}
    (hF : ∀ k, 0 ≤ F k) (hFG : ∀ k, F k ≤ G k)
    (hp : ∀ m, 0 ≤ p m) (hpq : ∀ m, p m ≤ q m) :
    ∀ k, (∑ j ∈ Finset.range N, p j * (if j ≤ k then F (k - j) else 0))
      ≤ (∑ j ∈ Finset.range N, q j * (if j ≤ k then G (k - j) else 0)) := by
  intro k
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ≤ k
  · rw [if_pos hj, if_pos hj]
    exact mul_le_mul (hpq j) (hFG (k - j)) (hF _) (le_trans (hp j) (hpq j))
  · rw [if_neg hj, if_neg hj]; simp

theorem foldStepR_nonneg {N : ℕ} {F p : ℕ → ℝ}
    (hF : ∀ k, 0 ≤ F k) (hp : ∀ m, 0 ≤ p m) :
    ∀ k, 0 ≤ (∑ j ∈ Finset.range N, p j * (if j ≤ k then F (k - j) else 0)) := by
  intro k
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : j ≤ k
  · rw [if_pos hj]; exact mul_nonneg (hp j) (hF _)
  · rw [if_neg hj]; simp

/-! ## §2 Induction over the term list -/

theorem foldl_mono_real (N : ℕ) :
    ∀ (ps qs : List (ℕ → ℝ)) (F G : ℕ → ℝ),
      ps.length = qs.length →
      (∀ i, i < ps.length → ∀ m, ps.getD i (fun _ => 0) m ≤ qs.getD i (fun _ => 0) m) →
      (∀ i, i < ps.length → ∀ m, 0 ≤ ps.getD i (fun _ => 0) m) →
      (∀ k, 0 ≤ F k) → (∀ k, 0 ≤ G k) → (∀ k, F k ≤ G k) →
      ∀ k, (ps.foldl (fun F p k => ∑ j ∈ Finset.range N, p j *
              (if j ≤ k then F (k - j) else 0)) F) k
          ≤ (qs.foldl (fun F p k => ∑ j ∈ Finset.range N, p j *
              (if j ≤ k then F (k - j) else 0)) G) k := by
  intro ps
  induction ps with
  | nil =>
    intro qs F G hlen _ _ hF _ hFG k
    obtain rfl : qs = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    exact hFG k
  | cons p ps' ih =>
    intro qs F G hlen hpq hnn hF hG hFG k
    match qs, hlen with
    | q :: qs', hlen =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hpq' : ∀ i, i < ps'.length → ∀ m,
          ps'.getD i (fun _ => 0) m ≤ qs'.getD i (fun _ => 0) m := by
        intro i hi m
        have h := hpq (i + 1) (by simpa using Nat.succ_lt_succ hi) m
        simpa [List.getD_cons_succ] using h
      have hnn' : ∀ i, i < ps'.length → ∀ m, 0 ≤ ps'.getD i (fun _ => 0) m := by
        intro i hi m
        exact hnn (i + 1) (by simpa using Nat.succ_lt_succ hi) m
      have hp : ∀ m, 0 ≤ p m := by
        intro m; have h := hnn 0 (by simp) m; simpa using h
      have hpq0 : ∀ m, p m ≤ q m := by
        intro m; have h := hpq 0 (by simp) m; simpa using h
      have hnewF : ∀ k, 0 ≤ (∑ j ∈ Finset.range N, p j *
          (if j ≤ k then F (k - j) else 0)) := foldStepR_nonneg hF hp
      have hnewG : ∀ k, 0 ≤ (∑ j ∈ Finset.range N, q j *
          (if j ≤ k then G (k - j) else 0)) :=
        foldStepR_nonneg hG (fun m => le_trans (hp m) (hpq0 m))
      have hnewFG : ∀ k, (∑ j ∈ Finset.range N, p j *
            (if j ≤ k then F (k - j) else 0))
          ≤ (∑ j ∈ Finset.range N, q j * (if j ≤ k then G (k - j) else 0)) :=
        foldStepR_mono hF hFG hp hpq0
      exact ih qs' _ _ hlen hpq' hnn' hnewF hnewG hnewFG k
    | [], hlen => simp at hlen

/-- **`foldFhi` is monotone in the per-cell term entries.** -/
theorem foldFhi_mono {N : ℕ} {ps qs : List (ℕ → ℝ)}
    (hlen : ps.length = qs.length)
    (hpq : ∀ i, i < ps.length → ∀ m, ps.getD i (fun _ => 0) m ≤ qs.getD i (fun _ => 0) m)
    (hnn : ∀ i, i < ps.length → ∀ m, 0 ≤ ps.getD i (fun _ => 0) m)
    (k : ℕ) : foldFhi N ps k ≤ foldFhi N qs k :=
  foldl_mono_real N ps qs (fun _ => 1) (fun _ => 1) hlen hpq hnn
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => le_refl 1) k

/-! ## §3 The `foldFlo` dual -/

theorem foldStepLoR_mono {N : ℕ} {F G p q : ℕ → ℝ}
    (hF : ∀ k, 0 ≤ F k) (hFG : ∀ k, F k ≤ G k)
    (hp : ∀ m, 0 ≤ p m) (hpq : ∀ m, p m ≤ q m) :
    ∀ k, (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then F (k - j - 1) else 0))
      ≤ (∑ j ∈ Finset.range N, q j * (if j + 1 ≤ k then G (k - j - 1) else 0)) := by
  intro k
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j + 1 ≤ k
  · rw [if_pos hj, if_pos hj]
    exact mul_le_mul (hpq j) (hFG _) (hF _) (le_trans (hp j) (hpq j))
  · rw [if_neg hj, if_neg hj]; simp

theorem foldStepLoR_nonneg {N : ℕ} {F p : ℕ → ℝ}
    (hF : ∀ k, 0 ≤ F k) (hp : ∀ m, 0 ≤ p m) :
    ∀ k, 0 ≤ (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then F (k - j - 1) else 0)) := by
  intro k
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : j + 1 ≤ k
  · rw [if_pos hj]; exact mul_nonneg (hp j) (hF _)
  · rw [if_neg hj]; simp

theorem foldl_mono_lo_real (N : ℕ) :
    ∀ (ps qs : List (ℕ → ℝ)) (F G : ℕ → ℝ),
      ps.length = qs.length →
      (∀ i, i < ps.length → ∀ m, ps.getD i (fun _ => 0) m ≤ qs.getD i (fun _ => 0) m) →
      (∀ i, i < ps.length → ∀ m, 0 ≤ ps.getD i (fun _ => 0) m) →
      (∀ k, 0 ≤ F k) → (∀ k, 0 ≤ G k) → (∀ k, F k ≤ G k) →
      ∀ k, (ps.foldl (fun F p k => ∑ j ∈ Finset.range N, p j *
              (if j + 1 ≤ k then F (k - j - 1) else 0)) F) k
          ≤ (qs.foldl (fun F p k => ∑ j ∈ Finset.range N, p j *
              (if j + 1 ≤ k then F (k - j - 1) else 0)) G) k := by
  intro ps
  induction ps with
  | nil =>
    intro qs F G hlen _ _ hF _ hFG k
    obtain rfl : qs = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    exact hFG k
  | cons p ps' ih =>
    intro qs F G hlen hpq hnn hF hG hFG k
    match qs, hlen with
    | q :: qs', hlen =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hpq' : ∀ i, i < ps'.length → ∀ m,
          ps'.getD i (fun _ => 0) m ≤ qs'.getD i (fun _ => 0) m := by
        intro i hi m
        have h := hpq (i + 1) (by simpa using Nat.succ_lt_succ hi) m
        simpa [List.getD_cons_succ] using h
      have hnn' : ∀ i, i < ps'.length → ∀ m, 0 ≤ ps'.getD i (fun _ => 0) m := by
        intro i hi m
        exact hnn (i + 1) (by simpa using Nat.succ_lt_succ hi) m
      have hp : ∀ m, 0 ≤ p m := by
        intro m; have h := hnn 0 (by simp) m; simpa using h
      have hpq0 : ∀ m, p m ≤ q m := by
        intro m; have h := hpq 0 (by simp) m; simpa using h
      have hnewF : ∀ k, 0 ≤ (∑ j ∈ Finset.range N, p j *
          (if j + 1 ≤ k then F (k - j - 1) else 0)) := foldStepLoR_nonneg hF hp
      have hnewG : ∀ k, 0 ≤ (∑ j ∈ Finset.range N, q j *
          (if j + 1 ≤ k then G (k - j - 1) else 0)) :=
        foldStepLoR_nonneg hG (fun m => le_trans (hp m) (hpq0 m))
      have hnewFG : ∀ k, (∑ j ∈ Finset.range N, p j *
            (if j + 1 ≤ k then F (k - j - 1) else 0))
          ≤ (∑ j ∈ Finset.range N, q j * (if j + 1 ≤ k then G (k - j - 1) else 0)) :=
        foldStepLoR_mono hF hFG hp hpq0
      exact ih qs' _ _ hlen hpq' hnn' hnewF hnewG hnewFG k
    | [], hlen => simp at hlen

/-- **`foldFlo` is monotone in the per-cell term entries.** -/
theorem foldFlo_mono {N : ℕ} {ps qs : List (ℕ → ℝ)}
    (hlen : ps.length = qs.length)
    (hpq : ∀ i, i < ps.length → ∀ m, ps.getD i (fun _ => 0) m ≤ qs.getD i (fun _ => 0) m)
    (hnn : ∀ i, i < ps.length → ∀ m, 0 ≤ ps.getD i (fun _ => 0) m)
    (k : ℕ) : foldFlo N ps k ≤ foldFlo N qs k :=
  foldl_mono_lo_real N ps qs (fun _ => 1) (fun _ => 1) hlen hpq hnn
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => le_refl 1) k

end SteinGate
