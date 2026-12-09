/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Certified rational bounds for `exp(-q)` (numerics, prerequisite for item 5)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, design item 5 (`Numerics/GaussianIntervalMass.lean`). Before a
Gaussian interval-mass checker can bound the density `(2π)^{-1/2}·exp(-x²/2)` on a
rational sub-interval, it needs a *kernel-checkable, exact-rational* two-sided bound for
`exp(-q)` at a given rational `q ≥ 0` — never a floating-point `exp` call. This file
supplies exactly that, generically (no Gaussian-specific content), via Taylor remainder
certificates plus range reduction by repeated squaring.

## Route

`Real.exp_bound` (already in Mathlib) gives, for `|x| ≤ 1`, `|exp x − Sₙ(x)| ≤ |x|ⁿ·(n+1)/
(n!·n)`, `Sₙ(x) := Σ_{m<n} xᵐ/m!` — a genuine Taylor-remainder certificate, not an
unverified numeric claim. Working entirely in `ℚ`, `expRatBoundsUnit x n` evaluates `Sₙ(x)`
and the remainder bound as *exact rationals* and brackets `exp x` for any rational `|x| ≤
1`. For `q` outside `[0, 1]`, `expNegRatBounds q k n` reduces via `exp(-q) = exp(-q/2^k)^
(2^k)` (`Real.exp_nat_mul`) — bracket `exp(-q/2^k)` with the unit bound (valid once `k` is
large enough that `q/2^k ≤ 1`), then raise both sides to the `2^k` power
(`pow_le_pow_left₀`, monotone for nonnegative bases — the lower bound is clamped to `0` to
guarantee nonnegativity even when the raw Taylor lower bound is negative).

## What this closes

* `expTaylorSum`, `expRatBoundsUnit`, **`expRatBoundsUnit_sound`** — the unit-interval
  Taylor-remainder certificate, brackets `exp x` for rational `|x| ≤ 1`.
* **`expNegRatBounds`**, **`expNegRatBounds_sound`** — the range-reduced bracket for
  `exp(-q)`, any rational `q ≥ 0`, via repeated squaring.
-/
import Mathlib

namespace SteinGate

open Finset

/-- The rational degree-`n` Taylor partial sum of `exp` at `x : ℚ`. -/
def expTaylorSum (x : ℚ) (n : ℕ) : ℚ :=
  ∑ m ∈ range n, x ^ m / m.factorial

theorem expTaylorSum_cast (x : ℚ) (n : ℕ) :
    ((expTaylorSum x n : ℚ) : ℝ) = ∑ m ∈ range n, (x : ℝ) ^ m / (m.factorial : ℝ) := by
  unfold expTaylorSum
  push_cast
  rfl

/-- **Rational Taylor-remainder bracket for `exp x`, `|x| ≤ 1`.** `(lo, hi)` with
`lo ≤ exp x ≤ hi`, both exact rationals. -/
def expRatBoundsUnit (x : ℚ) (n : ℕ) : ℚ × ℚ :=
  let s := expTaylorSum x n
  let e := |x| ^ n * (n + 1) / (n.factorial * n)
  (s - e, s + e)

/-- **Soundness of the unit-interval bracket.** -/
theorem expRatBoundsUnit_sound (x : ℚ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    ((expRatBoundsUnit x n).1 : ℝ) ≤ Real.exp (x : ℝ)
      ∧ Real.exp (x : ℝ) ≤ ((expRatBoundsUnit x n).2 : ℝ) := by
  have hxR : |(x : ℝ)| ≤ 1 := by
    rw [← Rat.cast_abs]
    exact_mod_cast hx
  have hbound := Real.exp_bound hxR hn
  rw [abs_sub_le_iff] at hbound
  obtain ⟨hb1, hb2⟩ := hbound
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at hb1 hb2
  have hcast : ((expTaylorSum x n : ℚ) : ℝ) = ∑ m ∈ range n, (x : ℝ) ^ m / (m.factorial : ℝ) :=
    expTaylorSum_cast x n
  have heR : (((|x| ^ n * (n + 1) / (n.factorial * n) : ℚ)) : ℝ)
      = |(x : ℝ)| ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * n)) := by
    push_cast
    ring
  unfold expRatBoundsUnit
  simp only [Rat.cast_sub, Rat.cast_add, hcast, heR]
  constructor
  · linarith [hb2]
  · linarith [hb1]

/-- **Range-reduced rational bracket for `exp(-q)`, `q ≥ 0`.** `k` should be chosen so that
`q / 2^k ≤ 1`; `n` is the Taylor order applied at that reduced scale. The lower bound is
clamped to `0` so it stays sound even if the raw Taylor lower bound at the reduced scale is
negative. -/
def expNegRatBounds (q : ℚ) (k n : ℕ) : ℚ × ℚ :=
  let r := q / (2 ^ k : ℕ)
  let b := expRatBoundsUnit (-r) n
  (max 0 b.1 ^ (2 ^ k), b.2 ^ (2 ^ k))

/-- **Soundness of the range-reduced bracket.** -/
theorem expNegRatBounds_sound (q : ℚ) (hq : 0 ≤ q) (k n : ℕ) (hn : 0 < n)
    (hk : q / (2 ^ k : ℕ) ≤ 1) :
    ((expNegRatBounds q k n).1 : ℝ) ≤ Real.exp (-(q : ℝ))
      ∧ Real.exp (-(q : ℝ)) ≤ ((expNegRatBounds q k n).2 : ℝ) := by
  set r : ℚ := q / (2 ^ k : ℕ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hrabs : |(-r)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg hr0]
    exact hk
  have hsound := expRatBoundsUnit_sound (-r) hrabs n hn
  rw [Rat.cast_neg] at hsound
  set b := expRatBoundsUnit (-r) n with hbdef
  have hqr : (q : ℝ) = (2 ^ k : ℕ) * (r : ℝ) := by
    have h2 : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hrdef]
    push_cast
    field_simp
  have hexpq : Real.exp (-(q : ℝ)) = Real.exp (-(r : ℝ)) ^ (2 ^ k) := by
    rw [show -(q : ℝ) = (2 ^ k : ℕ) * (-(r : ℝ)) from by rw [hqr]; ring,
      Real.exp_nat_mul]
  rw [hexpq]
  have hgoal : expNegRatBounds q k n = (max 0 b.1 ^ (2 ^ k), b.2 ^ (2 ^ k)) := by
    unfold expNegRatBounds
    rw [hbdef, hrdef]
  rw [hgoal]
  constructor
  · calc ((max 0 b.1 ^ (2 ^ k) : ℚ) : ℝ)
        = (max (0 : ℝ) (b.1 : ℝ)) ^ (2 ^ k) := by push_cast; rfl
      _ ≤ Real.exp (-(r : ℝ)) ^ (2 ^ k) :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le (Real.exp_pos _).le hsound.1) _
  · calc Real.exp (-(r : ℝ)) ^ (2 ^ k) ≤ (b.2 : ℝ) ^ (2 ^ k) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hsound.2 _
      _ = ((b.2 ^ (2 ^ k) : ℚ) : ℝ) := by push_cast; rfl

end SteinGate
