/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl Theorem 3.5.13's stopping-time chain decomposition, as pure algebra

**Continues the M4 bracket-residual chaining thread** (`Ossiander.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`, `JensenLog.lean`) at the "Recommended next session's plan" step 5.
Giné–Nickl (2021) Theorem 3.5.13's proof decomposes, for each `f` in a bracketed function class, a
first-passage/stopping-time index `τ f` (the first dyadic level `k` at which the local oscillation
`ℓ_k f` exceeds a truncation threshold `α_{n,k}`) and rewrites `f − π_j f` (deviation from the
level-`j` projection) as a four-term sum (their eq. (3.206)):
```
f − π_j f = (f − π_j f)·I{τf = j} + (f − π_r f)·I{τf ≥ r}
          + Σ_{k=j+1}^{r−1} (f − π_k f)·I{τf = k}
          + Σ_{k=j+1}^{r}   (π_k f − π_{k−1} f)·I{τf ≥ k}
```
This is the algebraic skeleton the theorem's four separate expectation estimates ("first
term"/.../"fourth term" in the source) are each taken over — before any probability/measure
content enters, it is a pure real-number identity in the chain values `π_k f` and the stopping
index `τf`, driven entirely by the exhaustive-and-disjoint partition of `{τf ≥ j}` into `{τf = j}`,
`{τf = j+1}`, ..., `{τf = r−1}`, `{τf ≥ r}`. Following this project's decompose-verify convention
(`sub_zero_eq_sum_range_sub_succ`/`exists_link_containing` in `Ossiander.lean` for the analogous
`K`-link chain bound), this file isolates and kernel-proves exactly that identity, standalone, so a
future session's probabilistic estimate of each of the four terms (the actual multi-session
remainder of Theorem 3.5.13) has a verified algebraic scaffold to attach to.

**Scope note.** The identity requires `j < r` (equivalently `j + 1 ≤ r`): when `r = j` the two
events `{τf = j}` and `{τf ≥ r} = {τf ≥ j}` are not disjoint (the latter contains the former), so
the four-term sum double-counts the `f − π_j f` contribution. This matches the source's own use of
the identity, where `r → ∞` while `j` is fixed — `r = j` is not a case the asymptotic argument
ever needs.
-/
import Mathlib

namespace SteinGate

open Finset

/-- **Telescoping identity, shifted to `Finset.Ico`**: for `b ≤ c`, the sum of consecutive
differences of `a` over `Ico (b+1) (c+1)` collapses to `a c - a b`. The `Finset.Ico`-indexed
analogue of `sub_zero_eq_sum_range_sub_succ` (`Ossiander.lean`), proved directly by
`Nat.le_induction` rather than by reindexing, since the base point `b` varies here (there it was
fixed at `0`). -/
theorem telescope_sum_Ico_sub_succ (a : ℕ → ℝ) {b c : ℕ} (hbc : b ≤ c) :
    ∑ k ∈ Finset.Ico (b + 1) (c + 1), (a k - a (k - 1)) = a c - a b := by
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hstep : ∑ k ∈ Finset.Ico (b + 1) (n + 1 + 1), (a k - a (k - 1))
        = (∑ k ∈ Finset.Ico (b + 1) (n + 1), (a k - a (k - 1))) + (a (n + 1) - a ((n + 1) - 1)) :=
      Finset.sum_Ico_succ_top (by omega) _
    rw [hstep, ih]
    have hpred : (n + 1) - 1 = n := by omega
    rw [hpred]; ring

/-- **Giné–Nickl (2021) eq. (3.206), the stopping-time chain decomposition, as pure algebra.**
For a chain of real values `a : ℕ → ℝ` (`a k` standing for the level-`k` projection value `π_k f`),
a target value `f : ℝ`, levels `j < r`, and a stopping index `τ` with `j ≤ τ` (the source's `τf`
is always `≥ j` by construction, `min {k ≥ j : ...}`), the deviation `f - a j` decomposes into
exactly the four terms of (3.206): the "stopped at `j`" term, the "never stopped by `r`" term, the
sum over "stopped exactly at `k`" for the interior levels, and the sum of consecutive-link
increments over "not yet stopped before `k`". Proved by trichotomy on where `τ` falls relative to
`[j, r)`: `τ = j`, `j < τ < r`, or `r ≤ τ` — in each case both sides reduce, via
`telescope_sum_Ico_sub_succ`, to the same closed form. -/
theorem gineNickl_stoppingTime_decomposition
    (f : ℝ) (a : ℕ → ℝ) {j r : ℕ} (hjr : j < r) {τ : ℕ} (hτj : j ≤ τ) :
    f - a j
      = (f - a j) * (if τ = j then (1 : ℝ) else 0)
        + (f - a r) * (if r ≤ τ then (1 : ℝ) else 0)
        + ∑ k ∈ Finset.Ico (j + 1) r, (f - a k) * (if τ = k then (1 : ℝ) else 0)
        + ∑ k ∈ Finset.Ico (j + 1) (r + 1), (a k - a (k - 1)) * (if k ≤ τ then (1 : ℝ) else 0) := by
  -- Split first on whether `τ` has already reached `r` (Case C, `r ≤ τ`) or not (`τ < r`, then
  -- split again on `τ = j` vs `j < τ`). Avoids `subst`-ing `τ` against `j`/`r` (which would erase
  -- one of the theorem's own bound variables) in favor of carrying explicit equalities.
  rcases Nat.lt_or_ge τ r with hlt | hge
  · -- `τ < r`, together with `hτj : j ≤ τ` splits into `τ = j` or `j < τ`.
    have hnotge : ¬ r ≤ τ := not_le.mpr hlt
    rcases eq_or_lt_of_le hτj with hτeq | hτlt
    · -- Case A: `τ = j`. Every indicator besides the first vanishes.
      have hsum1 : ∑ k ∈ Finset.Ico (j + 1) r, (f - a k) * (if τ = k then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_Ico] at hk
        have hne : τ ≠ k := by omega
        rw [ite_eq_right hne, mul_zero]
      have hsum2 : ∑ k ∈ Finset.Ico (j + 1) (r + 1), (a k - a (k - 1)) *
          (if k ≤ τ then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_Ico] at hk
        have hnle : ¬ k ≤ τ := by omega
        rw [ite_eq_right hnle, mul_zero]
      rw [ite_eq_left hτeq.symm, ite_eq_right hnotge, hsum1, hsum2]
      ring
    · -- Case B: `j < τ < r`. The interior sum picks out `k = τ`; the increment sum telescopes
      -- from `j` to `τ`.
      have hind1 : τ ≠ j := by omega
      have hsum1 : ∑ k ∈ Finset.Ico (j + 1) r, (f - a k) * (if τ = k then (1 : ℝ) else 0)
          = f - a τ := by
        rw [Finset.sum_eq_single τ]
        · rw [ite_eq_left rfl, mul_one]
        · intro k hk hkτ
          have hne : τ ≠ k := fun h => hkτ h.symm
          rw [ite_eq_right hne, mul_zero]
        · intro hτnotmem
          exfalso
          apply hτnotmem
          simp only [Finset.mem_Ico]
          omega
      have hsum2 : ∑ k ∈ Finset.Ico (j + 1) (r + 1), (a k - a (k - 1)) *
          (if k ≤ τ then (1 : ℝ) else 0) = a τ - a j := by
        have hsplit : Finset.Ico (j + 1) (r + 1) = Finset.Ico (j + 1) (τ + 1) ∪
            Finset.Ico (τ + 1) (r + 1) := by
          rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
        have hdisj : Disjoint (Finset.Ico (j + 1) (τ + 1)) (Finset.Ico (τ + 1) (r + 1)) :=
          Finset.Ico_disjoint_Ico_consecutive (j + 1) (τ + 1) (r + 1)
        rw [hsplit, Finset.sum_union hdisj]
        have hleft : ∑ k ∈ Finset.Ico (j + 1) (τ + 1), (a k - a (k - 1)) *
            (if k ≤ τ then (1 : ℝ) else 0) = a τ - a j := by
          rw [← telescope_sum_Ico_sub_succ a (by omega : j ≤ τ)]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [Finset.mem_Ico] at hk
          have hle : k ≤ τ := by omega
          rw [ite_eq_left hle, mul_one]
        have hright : ∑ k ∈ Finset.Ico (τ + 1) (r + 1), (a k - a (k - 1)) *
            (if k ≤ τ then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          simp only [Finset.mem_Ico] at hk
          have hnle : ¬ k ≤ τ := by omega
          rw [ite_eq_right hnle, mul_zero]
        rw [hleft, hright, add_zero]
      rw [ite_eq_right hind1, ite_eq_right hnotge, hsum1, hsum2]
      ring
  · -- Case C: `r ≤ τ` (covers both `τ = r` and `τ > r`). The interior sum vanishes (every
    -- `k ∈ [j+1, r)` satisfies `k < r ≤ τ`, so `τ ≠ k`); the increment sum telescopes over the
    -- whole `[j, r]` range.
    have hind1 : τ ≠ j := by omega
    have hsum1 : ∑ k ∈ Finset.Ico (j + 1) r, (f - a k) * (if τ = k then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hne : τ ≠ k := by omega
      rw [ite_eq_right hne, mul_zero]
    have hsum2 : ∑ k ∈ Finset.Ico (j + 1) (r + 1), (a k - a (k - 1)) *
        (if k ≤ τ then (1 : ℝ) else 0) = a r - a j := by
      rw [← telescope_sum_Ico_sub_succ a (by omega : j ≤ r)]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hle : k ≤ τ := by omega
      rw [ite_eq_left hle, mul_one]
    rw [ite_eq_right hind1, ite_eq_left hge, hsum1, hsum2]
    ring

/-! ### The "first term" (3.207), deterministic pointwise core

The next piece of Theorem 3.5.13's proof bounds each of the four terms of the decomposition
above in expectation. The **first term**, `(f - π_j f)·I{τf = j}`, is controlled by the single
deterministic (non-random) pointwise inequality the source states without separate labeling:
`|f - π_j f|·I{τf=j} ≤ 2F·I(2F > α_{n,j})` (`F` the class envelope, `α_{n,j}` the level-`j`
truncation threshold), from which `E[...] ≤ 4√n·P[F·I(2F > √n·a_j)]` (their `(3.207)`) follows by
taking expectations and pulling out constants — routine once this pointwise step is available.
This isolates exactly that pointwise step, generically (no envelope/probability infrastructure
needed): if the local oscillation `ℓ_j f` bounding `|f - π_j f|` is itself bounded by `2F`, and
stopping at `j` (`τ = j`) forces `ℓ_j f` past the threshold `α`, then `2F` also exceeds `α`, and
`|f - π_j f|` is dominated by `2F` on that event. -/

/-- **First term (3.207), deterministic pointwise core.** Given `|f - a_j| ≤ ell` (the
oscillation bound `ℓ_j f`, `a_j` standing for `π_j f`), `ell ≤ 2F` (envelope domination of the
oscillation, `F ≥ 0`), and `τ = j → alpha < ell` (stopping at `j` forces the threshold `alpha`,
i.e. `α_{n,j}`, to be exceeded), the deviation term is dominated by the envelope-threshold term:
`|f - a_j|·I{τ=j} ≤ 2F·I(alpha < 2F)`. -/
theorem gineNickl_firstTerm_pointwise_le
    (f a_j F alpha ell : ℝ) (τ j : ℕ) (hF0 : 0 ≤ F) (hosc : |f - a_j| ≤ ell)
    (hell2F : ell ≤ 2 * F) (hthresh : τ = j → alpha < ell) :
    |f - a_j| * (if τ = j then (1 : ℝ) else 0)
      ≤ (2 * F) * (if alpha < 2 * F then (1 : ℝ) else 0) := by
  by_cases h : τ = j
  · have halpha_ell : alpha < ell := hthresh h
    have halpha2F : alpha < 2 * F := lt_of_lt_of_le halpha_ell hell2F
    rw [ite_eq_left h, ite_eq_left halpha2F, mul_one, mul_one]
    exact hosc.trans hell2F
  · rw [ite_eq_right h, mul_zero]
    by_cases h2 : alpha < 2 * F
    · rw [ite_eq_left h2, mul_one]; linarith
    · rw [ite_eq_right h2, mul_zero]

end SteinGate
