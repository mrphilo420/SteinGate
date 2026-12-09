/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl stopping time: the genuine first-passage construction

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `GineNicklFirstTermOuterProb.lean`, `GineNicklNestedPartition.lean`,
`GineNicklBracketCountingBound.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). Every result in this thread
so far treats the stopping time `τ` as an *abstract* `ℕ` satisfying `j ≤ τ` (the hypothesis
`hτj`/`hτj` throughout `GineNicklStoppingTime.lean`) — genuinely valid for the pure-algebra
decomposition and the pointwise term-1 core, but not yet connected to the source's actual
definition, LPRS/Giné–Nickl's `τ_f := min{k ≥ j : ℓ_k f(x) > α_{n,k}}` (convention `min ∅ = ∞`):
the first dyadic level at which the local oscillation of the cell containing `f` (available now
via `nestedCell`/`nestedCellFin`'s cell-inheritance, `GineNicklNestedPartition.lean`) exceeds a
truncation threshold. This file closes that gap: it builds the genuine first-passage stopping
time from an oscillation sequence and a threshold sequence, proves it satisfies `j ≤ τ`
(discharging `gineNickl_stoppingTime_decomposition`'s hypothesis for real, not just assumed), and
proves the "stopped exactly at `j`" characterization `τ = j ↔ α j < ℓ j` matching the source's own
`{τf = j} = {ℓ_j f > α_{n,j}}` (needed to discharge `gineNickl_firstTerm_pointwise_le`'s
`hthresh` hypothesis for real). The `r + 1` default below is the finite, range-bounded stand-in
for the source's `min ∅ = ∞` convention — exactly matching `gineNickl_stoppingTime_decomposition`'s
own Case C (`r ≤ τ`, "never stopped by `r`"), which this construction is built to trigger whenever
no exceedance occurs in `[j, r]`. -/
import Mathlib
import SteinGate.GineNickl.GineNicklStoppingTime

namespace SteinGate

open Classical in
/-- **The genuine Giné–Nickl first-passage stopping time**, bounded by a horizon `r`: given an
oscillation sequence `ℓ` (`ℓ k` standing for the level-`k` local oscillation `ℓ_k f(x)`, available
via cell inheritance once `ℓ` is built from an actual nested cover) and a threshold sequence `α`
(`α k` standing for `α_{n,k}`), `stoppingTimeUpTo ℓ α j r` is the least `k ∈ [j, r]` at which the
threshold is exceeded (`α k < ℓ k`), or `r + 1` (the finite stand-in for `∞`, chosen to fall into
`gineNickl_stoppingTime_decomposition`'s Case C, "never stopped by `r`") if no such `k` exists. -/
noncomputable def stoppingTimeUpTo (ℓ α : ℕ → ℝ) (j r : ℕ) : ℕ :=
  if h : ∃ k, j ≤ k ∧ k ≤ r ∧ α k < ℓ k then Nat.find h else r + 1

/-- **The stopping time is always `≥ j`** — the hypothesis `gineNickl_stoppingTime_decomposition`
needs, now discharged from the actual construction rather than assumed. Immediate: either the
search succeeds and its witness already satisfies `j ≤ k` by definition of the search predicate,
or it defaults to `r + 1 ≥ j` (using `j ≤ r`). -/
theorem le_stoppingTimeUpTo (ℓ α : ℕ → ℝ) {j r : ℕ} (hjr : j ≤ r) :
    j ≤ stoppingTimeUpTo ℓ α j r := by
  unfold stoppingTimeUpTo
  split
  · next h => exact (Nat.find_spec h).1
  · omega

/-- **"Stopped exactly at `j`" characterization**, matching the source's `{τf = j} = {ℓ_j f >
α_{n,j}}`: for `j < r`, the stopping time equals `j` if and only if the threshold is already
exceeded at the first level `j`. The forward direction uses `Nat.find_min'` (a witness at `j`
forces `Nat.find h ≤ j`, and the search predicate already forces `j ≤ Nat.find h`, so they're
equal by antisymmetry — hence the search branch was taken, `α j < ℓ j` follows from re-evaluating
the found witness at `j`); the reverse direction supplies `j` itself as a satisfying witness and
uses the same antisymmetry argument for `Nat.find h = j`. -/
theorem stoppingTimeUpTo_eq_j_iff (ℓ α : ℕ → ℝ) {j r : ℕ} (hjr : j < r) :
    stoppingTimeUpTo ℓ α j r = j ↔ α j < ℓ j := by
  unfold stoppingTimeUpTo
  constructor
  · intro heq
    split at heq
    · next h =>
      have hle : j ≤ Nat.find h := (Nat.find_spec h).1
      rw [heq] at hle
      -- `heq : Nat.find h = j`, so the found witness's defining property, evaluated at `j`,
      -- gives exactly the threshold exceedance at `j`.
      have hspec := Nat.find_spec h
      rw [heq] at hspec
      exact hspec.2.2
    · exact absurd heq (by omega)
  · intro hα
    have h : ∃ k, j ≤ k ∧ k ≤ r ∧ α k < ℓ k := ⟨j, le_refl j, hjr.le, hα⟩
    rw [dite_eq_left h]
    have hub : Nat.find h ≤ j := Nat.find_min' h ⟨le_refl j, hjr.le, hα⟩
    have hlb : j ≤ Nat.find h := (Nat.find_spec h).1
    omega

/-- **Minimality of the stopping time**: for any level `i` strictly before the stopping time
(within the search horizon `[j, r]`), the threshold has *not* been exceeded at `i` — matching the
source's own repeated use of "not yet stopped before `k`" (e.g. the derivation preceding their
`ℓ_k f ≤ ℓ_{k-1} f ≤ α_{n,k-1}` bound feeding the third term). Proved via `Nat.find_min'`
(contrapositive: if `α i < ℓ i` held, `i` would itself be a witness forcing `Nat.find h ≤ i`,
contradicting `i` being strictly before the stopping time) when the search succeeded, or directly
from the negation of existence (`push_neg`) when it defaulted to `r + 1`. -/
theorem le_of_lt_stoppingTimeUpTo (ℓ α : ℕ → ℝ) {j r i : ℕ}
    (hji : j ≤ i) (hir : i ≤ r) {k : ℕ} (hik : i < k) (hk : stoppingTimeUpTo ℓ α j r = k) :
    ℓ i ≤ α i := by
  by_contra hcon
  push Not at hcon
  unfold stoppingTimeUpTo at hk
  split at hk
  · next h =>
    have hle : Nat.find h ≤ i := Nat.find_min' h ⟨hji, hir, hcon⟩
    omega
  · next h =>
    push Not at h
    exact absurd hcon (not_lt.mpr (h i hji hir))

/-- **Minimality, restated directly against the stopping time itself** (no need to first pin down
its exact value `k`, unlike `le_of_lt_stoppingTimeUpTo`): for any level `i` in the search horizon
strictly before *wherever* the stopping time lands, the threshold has not been exceeded at `i`.
This is the form the fourth term needs, since `{k ≤ τ}` only bounds `τ` from below (`k - 1 < τ`)
without pinning down its exact value the way `{τ = k}` does for the third term. Same proof as
`le_of_lt_stoppingTimeUpTo`, with the redundant `hk : stoppingTimeUpTo ... = k` hypothesis dropped
in favor of stating the conclusion directly against `i < stoppingTimeUpTo ell α j r`. -/
theorem lt_stoppingTimeUpTo_imp_le (ℓ α : ℕ → ℝ) {j r i : ℕ}
    (hji : j ≤ i) (hir : i ≤ r) (hi : i < stoppingTimeUpTo ℓ α j r) :
    ℓ i ≤ α i := by
  by_contra hcon
  push Not at hcon
  unfold stoppingTimeUpTo at hi
  split at hi
  · next h => exact absurd hi (not_lt.mpr (Nat.find_min' h ⟨hji, hir, hcon⟩))
  · next h =>
    push Not at h
    exact absurd hcon (not_lt.mpr (h i hji hir))

/-- **Third term, deterministic pointwise core** (matching the source's derivation preceding
`(3.209)`: "Since `|f − π_k f|Iτf=k ≤ (ℓ_k f)Iτf=k`" combined with "on `{τf=k}` we have `ℓ_k f ≤
ℓ_{k−1} f ≤ α_{n,k−1}`"). Given the same-cell oscillation bound (`hosc`, matching term 1's
identically-named hypothesis) and a nesting-induced monotonicity fact (`hmono : ell k ≤ ell (k-1)`
— in a full instantiation this comes from `nestedCell_subset_of_le` plus diameter monotonicity
under `⊆`, not yet composed here), the deviation term on `{τ = k}` is dominated by the
*previous*-level threshold `alpha (k-1)`: minimality (`le_of_lt_stoppingTimeUpTo`, applied at
`i := k - 1`) supplies `ell (k-1) ≤ alpha (k-1)` for real, from the genuine stopping-time
construction. -/
theorem gineNickl_thirdTerm_pointwise_le
    (f : ℝ) (a ell alpha : ℕ → ℝ) {j r k : ℕ} (hjk : j < k) (hkr : k ≤ r)
    (hosc : |f - a k| ≤ ell k) (hmono : ell k ≤ ell (k - 1)) :
    |f - a k| * (if stoppingTimeUpTo ell alpha j r = k then (1 : ℝ) else 0)
      ≤ alpha (k - 1) * (if stoppingTimeUpTo ell alpha j r = k then (1 : ℝ) else 0) := by
  by_cases h : stoppingTimeUpTo ell alpha j r = k
  · rw [ite_eq_left h, mul_one, mul_one]
    have hminimal : ell (k - 1) ≤ alpha (k - 1) :=
      le_of_lt_stoppingTimeUpTo ell alpha (by omega : j ≤ k - 1) (by omega : k - 1 ≤ r)
        (by omega : k - 1 < k) h
    exact hosc.trans (hmono.trans hminimal)
  · rw [ite_eq_right h, mul_zero, mul_zero]

/-- **Fourth term, deterministic pointwise core** (matching the source's derivation preceding
`(3.211)`: the sup-norm bound `|(π_k f − π_{k−1} f)Iτf≥k| ≤ 2(ℓ_{k−1} f)I(ℓ_{k−1} f ≤ α_{n,k−1})`).
Given a consecutive-link deviation bound (`hosc`, `|a k − a (k-1)| ≤ ell (k-1)` — both
`π_k f`/`π_{k-1} f` lie in the level-`(k-1)` cell by nestedness, so their deviation is dominated by
that cell's own oscillation), the increment term on `{k ≤ τ}` is dominated by the *previous*-level
threshold `alpha (k-1)`: on that event `k - 1 < τ` (since `k - 1 < k ≤ τ`), so
`lt_stoppingTimeUpTo_imp_le` supplies `ell (k-1) ≤ alpha (k-1)` directly — no need for the exact
value of `τ`, unlike the third term. -/
theorem gineNickl_fourthTerm_pointwise_le
    (a ell alpha : ℕ → ℝ) {j r k : ℕ} (hjk : j < k) (hkr : k ≤ r)
    (hosc : |a k - a (k - 1)| ≤ ell (k - 1)) :
    |a k - a (k - 1)| * (if k ≤ stoppingTimeUpTo ell alpha j r then (1 : ℝ) else 0)
      ≤ alpha (k - 1) * (if k ≤ stoppingTimeUpTo ell alpha j r then (1 : ℝ) else 0) := by
  by_cases h : k ≤ stoppingTimeUpTo ell alpha j r
  · rw [ite_eq_left h, mul_one, mul_one]
    have hminimal : ell (k - 1) ≤ alpha (k - 1) :=
      lt_stoppingTimeUpTo_imp_le ell alpha (by omega : j ≤ k - 1) (by omega : k - 1 ≤ r)
        (by omega : k - 1 < stoppingTimeUpTo ell alpha j r)
    exact hosc.trans hminimal
  · rw [ite_eq_right h, mul_zero, mul_zero]

/-- **Composition with the stopping-time decomposition**: instantiating
`gineNickl_stoppingTime_decomposition` at `τ := stoppingTimeUpTo ℓ α j r` — the genuine
first-passage construction, not an abstract hypothesis. This is the concrete corollary a caller
with real oscillation/threshold data (`ℓ`, `α`) can apply directly, with no residual side
condition beyond `j < r`. -/
theorem gineNickl_stoppingTime_decomposition_of_oscillation
    (f : ℝ) (a ℓ α : ℕ → ℝ) {j r : ℕ} (hjr : j < r) :
    f - a j
      = (f - a j) * (if stoppingTimeUpTo ℓ α j r = j then (1 : ℝ) else 0)
        + (f - a r) * (if r ≤ stoppingTimeUpTo ℓ α j r then (1 : ℝ) else 0)
        + ∑ k ∈ Finset.Ico (j + 1) r,
            (f - a k) * (if stoppingTimeUpTo ℓ α j r = k then (1 : ℝ) else 0)
        + ∑ k ∈ Finset.Ico (j + 1) (r + 1),
            (a k - a (k - 1)) * (if k ≤ stoppingTimeUpTo ℓ α j r then (1 : ℝ) else 0) :=
  gineNickl_stoppingTime_decomposition f a hjr (le_stoppingTimeUpTo ℓ α hjr.le)

end SteinGate
