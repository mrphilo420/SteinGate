/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A computable rational square-root bracket generator (item 12.21c)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.21c.

**Purpose.** `WeightedChiSquareHistogram.lean`'s `ratSqrt_bounds` certifies a rational bracket
for `√q` *given* rationals `lo, hi` already satisfying `lo² ≤ q ≤ hi²` — but does not say how to
find such `lo, hi`. This file supplies that missing piece: a computable, `Nat.sqrt`-based
generator, closing the "algorithm for generating the rational sqrt-bracket data" follow-up
`WeightedChiSquareHistogram.lean`'s docstring flags.

**Route.** For `q ≥ 0` and a binary precision `prec`, scale `q` by `4^prec = (2^prec)²`, take the
*integer* square root of the floor (`Nat.sqrt`), and rescale back by `2^prec`. `Nat.sqrt`'s two
defining properties (`Nat.sqrt_le'` — `(Nat.sqrt m)² ≤ m` — and `Nat.lt_succ_sqrt'` —
`m < (Nat.sqrt m + 1)²`) immediately give the needed `lo² ≤ q` / `q ≤ hi²` brackets, at precision
`2^{-prec}` (each halving `1/prec` roughly doubles the number of correct binary digits).

**What this file proves:**
  ✔ `ratSqrtLo` / `ratSqrtHi` — the computable bracket
  ✔ `ratSqrtLo_nonneg` / `ratSqrtHi_nonneg` — both are nonnegative (needed by
    `ratSqrt_bounds`'s/`weightedChiSq1_cellMass_bounds`'s own hypotheses)
  ✔ `ratSqrtLo_sq_le` / `ratSqrtHi_sq_ge` — the certified bracket property

**Status.** This is the generator only. Actually calling `weightedChiSq1_cellMass_bounds`
(`WeightedChiSquareHistogram.lean`) once per cell per term to assemble a concrete
`WeightedChiSqFastCertificate` (`WeightedChiSquareHistogramAssembly.lean`) for the r = 32 pilot,
and wiring that certificate's numerator arrays to the executable `ntConvCRT` backend
(`ExactConvolutionCRT.lean`) for actual runtime evaluation, are deferred as item 12.21c — to
resume once the pilot's rank-32 weight set (`θ₁, …, θ₃₂`) exists.
-/
import Mathlib

namespace SteinGate

/-- **Computable rational lower bound for `√q`** (`q ≥ 0`), at binary precision `prec`: scale `q`
by `4^prec`, floor, take the integer square root, rescale by `2^prec`. -/
def ratSqrtLo (q : ℚ) (prec : ℕ) : ℚ := (Nat.sqrt ⌊q * (4 : ℚ) ^ prec⌋₊ : ℚ) / (2 : ℚ) ^ prec

/-- **Computable rational upper bound for `√q`**: `ratSqrtLo`'s integer square root, plus one
unit at the same precision. -/
def ratSqrtHi (q : ℚ) (prec : ℕ) : ℚ :=
  ((Nat.sqrt ⌊q * (4 : ℚ) ^ prec⌋₊ : ℚ) + 1) / (2 : ℚ) ^ prec

theorem ratSqrtLo_nonneg (q : ℚ) (prec : ℕ) : 0 ≤ ratSqrtLo q prec := by
  unfold ratSqrtLo; positivity

theorem ratSqrtHi_nonneg (q : ℚ) (prec : ℕ) : 0 ≤ ratSqrtHi q prec := by
  unfold ratSqrtHi; positivity

theorem four_pow_eq (prec : ℕ) : (4 : ℚ) ^ prec = ((2 : ℚ) ^ prec) ^ 2 := by
  rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, ← pow_mul, ← pow_mul, mul_comm]

/-- **`ratSqrtLo`'s square is a genuine lower-bounding fact**: `(ratSqrtLo q prec)² ≤ q`, for
`q ≥ 0`. Via `Nat.sqrt_le' : (Nat.sqrt m)² ≤ m` applied to `m = ⌊q · 4^prec⌋₊`. -/
theorem ratSqrtLo_sq_le (q : ℚ) (hq : 0 ≤ q) (prec : ℕ) : (ratSqrtLo q prec) ^ 2 ≤ q := by
  unfold ratSqrtLo
  set m := ⌊q * (4 : ℚ) ^ prec⌋₊ with hmdef
  have hm_le : (m : ℚ) ≤ q * (4 : ℚ) ^ prec := Nat.floor_le (by positivity)
  have hsqrt_sqQ : ((Nat.sqrt m : ℚ)) ^ 2 ≤ (m : ℚ) := by exact_mod_cast Nat.sqrt_le' m
  have hDpos : (0 : ℚ) < ((2 : ℚ) ^ prec) ^ 2 := by positivity
  rw [div_pow, div_le_iff₀ hDpos]
  calc ((Nat.sqrt m : ℚ)) ^ 2 ≤ (m : ℚ) := hsqrt_sqQ
    _ ≤ q * (4 : ℚ) ^ prec := hm_le
    _ = q * ((2 : ℚ) ^ prec) ^ 2 := by rw [four_pow_eq]

/-- **`ratSqrtHi`'s square is a genuine upper-bounding fact**: `q ≤ (ratSqrtHi q prec)²`, for
`q ≥ 0`. Via `Nat.lt_succ_sqrt' : m < (Nat.sqrt m + 1)²` applied to `m = ⌊q · 4^prec⌋₊`. -/
theorem ratSqrtHi_sq_ge (q : ℚ) (hq : 0 ≤ q) (prec : ℕ) : q ≤ (ratSqrtHi q prec) ^ 2 := by
  unfold ratSqrtHi
  set m := ⌊q * (4 : ℚ) ^ prec⌋₊ with hmdef
  have hm_lt : q * (4 : ℚ) ^ prec < (m : ℚ) + 1 := Nat.lt_floor_add_one _
  have hsqrt_leQ : ((m : ℚ) + 1) ≤ ((Nat.sqrt m : ℚ) + 1) ^ 2 := by
    have h2 : m + 1 ≤ (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
    have h3 : ((m : ℚ) + 1) ≤ (((Nat.sqrt m + 1) ^ 2 : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at h3
    linarith [h3]
  have hDpos : (0 : ℚ) < ((2 : ℚ) ^ prec) ^ 2 := by positivity
  rw [div_pow, le_div_iff₀ hDpos]
  calc q * ((2 : ℚ) ^ prec) ^ 2 = q * (4 : ℚ) ^ prec := by rw [four_pow_eq]
    _ ≤ (m : ℚ) + 1 := le_of_lt hm_lt
    _ ≤ ((Nat.sqrt m : ℚ) + 1) ^ 2 := hsqrt_leQ

end SteinGate
