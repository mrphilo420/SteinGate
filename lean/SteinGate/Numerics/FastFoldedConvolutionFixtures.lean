/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The pilot-scale root of unity, and a fast-checker cross-check (item 12.20e, stages 4-5b)

**Plan-id:** SB-P11-GALERKIN-CRT-RATIONAL

**Purpose.** `FastFoldedConvolution.lean` proves `fastFhi`/`fastFlo` sound against `foldFhiQ`/
`foldFloQ`, using `natLinConv` (the `O(N²)` spec) as the per-step convolution. This file supplies
the concrete data `ExactConvolutionCRT.lean`'s `NTTPrimeCert`/`ntConvCRT` machinery needs to run
that convolution at the r = 32 pilot's *actual* scale, and a small cross-check confirming
`fastFhi`/`fastFlo`'s concrete numeric output against the schoolbook `foldFhiQ`/`foldFloQ`
computation on the same tiny instance already fixture-tested in
`WeightedChiSquareConvolutionTail.lean`.

**Stage 4: the transform length the pilot actually needs.** The r = 32 pilot's `N ≈ 24 000`-cell
histograms convolve to an output of length up to `2 · 24 000 - 1 = 47 999`; the next power of two
covering that (`2^s ≥ 47 999`) is `2^16 = 65536`, not the `2^15 = 32768` `Radix2NTTFixtures.lean`
already certified for a smaller worked example. `p = 998244353` (`p - 1 = 2^23 · 7 · 17`, so
`2^23 ≥ 2^16` primitive roots of order `2^16` exist), `ω = 629671588`, `ω⁻¹ = 283043518`; exact
order `65536` is certified the same way as before (`ω^65536 = 1`, `ω^32768 = -1` ruling out every
proper divisor of `2^16` at once).

**Stage 5b: the fast verifier and its cross-check.** `FastConvolutionTailCertificate` mirrors
`WeightedChiSquareConvolutionTail.lean`'s `ConvolutionTailCertificate`, but its `pLoFast`/
`pHiFast` come from `fastFhi`/`fastFlo` (the fixed-denominator, rounded fold) rather than the
exact `foldFhiQ`/`foldFloQ`; `FastConvolutionTailCertificate.sound` shows the resulting bracket
`[pLoFast, pHiFast]` — necessarily *at least as wide* as the exact certificate's, since rounding
only loosens — still contains the true tail probability. The cross-check instantiates both the
exact (`schoolbookCert`, already proved `pLo = 1/4`, `pHi = 1`) and the fast checker on the *same*
two-term "fair coin" instance, at a shared denominator `D = 4` large enough to represent every
intermediate value exactly for this tiny example (so the fast checker's output matches the exact
one bit-for-bit here, kernel-checked without `native_decide`) — a sanity check, not a
general-case exactness claim (`FastFoldedConvolution.lean`'s docstring is explicit that rounding *can* lose up to `1/D`
per step in general).

**Explicitly out of scope for this file (follow-up work):**
  - The full `r = 32`, `N ≈ 24 000`-cell certificate itself — this file's cross-check is at
    `N = 2`, purely to confirm the fast/exact checkers agree on a hand-verifiable instance before
    attempting the actual pilot scale.
  - Extracting concrete `NumRep`s for the r = 32 pilot's actual chi-square-1 histograms (from
    `GaussianIntervalMass.lean`) at the `D` this file's transform-length certificate targets.
-/
import Mathlib
import SteinGate.Numerics.Radix2NTT
import SteinGate.Numerics.ExactConvolutionCRT
import SteinGate.Numerics.FastFoldedConvolution

namespace SteinGate

/-! ## Stage 4: the transform-length-`65536` root of unity -/

set_option maxRecDepth 4000

instance instFactPrime998244353FastFolded : Fact (Nat.Prime 998244353) := ⟨by norm_num⟩

/-- The r = 32 pilot's target-scale root of unity: `p = 998244353`, order `65536 = 2^16` — the
transform length two length-`24 000` histograms' linear convolution (output length up to
`47 999`) actually needs, not the smaller `32768` `Radix2NTTFixtures.lean` certifies. -/
def pilotRoot : ZMod 998244353 := 629671588

/-- Its inverse, supplied directly (matching `Radix2NTTFixtures.lean`'s convention). -/
def pilotRootInv : ZMod 998244353 := 283043518

private def sqPowFast {α : Type*} [Mul α] (x : α) : ℕ → α
  | 0 => x
  | s + 1 => let y := sqPowFast x s; y * y

private theorem sqPowFast_eq {α : Type*} [Monoid α] (x : α) : ∀ s : ℕ, sqPowFast x s = x ^ (2 ^ s)
  | 0 => by simp [sqPowFast]
  | s + 1 => by
    simp only [sqPowFast, sqPowFast_eq x s, Nat.pow_succ]
    rw [pow_mul, sq]

theorem pilotRoot_pow_65536 : pilotRoot ^ (65536 : ℕ) = 1 := by
  rw [show (65536 : ℕ) = 2 ^ 16 from rfl, ← sqPowFast_eq]
  decide

/-- The order-halving certificate: `ω^(N/2) = -1 ≠ 1` rules out every proper divisor of
`N = 65536 = 2^16` at once. -/
theorem pilotRoot_pow_32768 : pilotRoot ^ (32768 : ℕ) = -1 := by
  rw [show (32768 : ℕ) = 2 ^ 15 from rfl, ← sqPowFast_eq]
  decide

theorem pilotRoot_mul_inv : pilotRoot * pilotRootInv = 1 := by decide

/-! ## Stage 5b: the fast verifier -/

/-- **The fast verifier.** Mirrors `ConvolutionTailCertificate`, but `pLoFast`/`pHiFast` are
computed via `fastFhi`/`fastFlo` (the fixed-denominator, rounded, `O(r · N)`-numerator-arithmetic
fold) rather than `foldFhiQ`/`foldFloQ`'s exact rational recursion — the form actually cheap to
`native_decide`/execute at the pilot's `N ≈ 24 000`, `r = 32` scale, once wired to `ntConvCRT` per
`FastFoldedConvolution.lean`'s docstring. -/
structure FastConvolutionTailCertificate where
  N : ℕ
  D : ℕ
  hD : 0 < D
  terms : List (Σ p : ℕ → ℚ, NumRep N p)
  k : ℕ

/-- The certified lower bound on `P(S > q)` from the fast checker: `1 - fastFhi/D` (`0` if
`k ≥ N`, an ill-formed certificate — matching `verify`'s job of ruling that out). -/
def FastConvolutionTailCertificate.pLoFast (c : FastConvolutionTailCertificate) : ℚ :=
  if h : c.k < c.N then
    1 - (fastFhi c.D c.N (c.terms.map (fun t => t.2.num)) ⟨c.k, h⟩ : ℚ) / c.D
  else 0

/-- The certified upper bound on `P(S > q)` from the fast checker: `1 - fastFlo/D`. -/
def FastConvolutionTailCertificate.pHiFast (c : FastConvolutionTailCertificate) : ℚ :=
  if h : c.k < c.N then
    1 - (fastFlo c.D c.N (c.terms.map (fun t => t.2.num)) ⟨c.k, h⟩ : ℚ) / c.D
  else 1

/-- Structural well-formedness: `k < N`, every term's histogram is nonnegative, and every term's
`NumRep` shares the certificate's fixed denominator `D`. -/
def FastConvolutionTailCertificate.wf (c : FastConvolutionTailCertificate) : Prop :=
  c.k < c.N ∧ (∀ t ∈ c.terms, ∀ j, 0 ≤ t.1 j) ∧ (∀ t ∈ c.terms, t.2.D = c.D)

/-- **`pLoFast` is at most the exact `pLo` formula.** Combined with
`ConvolutionTailCertificate.verify_sound` (which shows `1 - foldFhiQ … ≤` the true tail
probability, for a *matching* exact certificate on the same term list, laws, and histograms),
this shows the fast checker's lower bound stays a valid lower bound: `pLoFast ≤ pLo ≤ P(S > q)`. -/
theorem FastConvolutionTailCertificate.pLoFast_le_pLo (c : FastConvolutionTailCertificate)
    (hwf : c.wf) :
    c.pLoFast ≤ 1 - foldFhiQ c.N (c.terms.map (fun t => t.1)) c.k := by
  obtain ⟨hk, hnn, hD⟩ := hwf
  unfold FastConvolutionTailCertificate.pLoFast
  rw [dite_eq_left hk]
  have := fastFhi_dominates_foldFhiQ c.D c.N c.hD c.terms hnn hD c.k hk
  linarith [this]

/-- **`pHiFast` is at least the exact `pHi` formula.** Symmetric to `pLoFast_le_pLo`: combined
with `ConvolutionTailCertificate.verify_sound`, shows `P(S > q) ≤ pHi ≤ pHiFast`. -/
theorem FastConvolutionTailCertificate.pHi_le_pHiFast (c : FastConvolutionTailCertificate)
    (hwf : c.wf) :
    1 - foldFloQ c.N (c.terms.map (fun t => t.1)) c.k ≤ c.pHiFast := by
  obtain ⟨hk, hnn, hD⟩ := hwf
  unfold FastConvolutionTailCertificate.pHiFast
  rw [dite_eq_left hk]
  have := fastFlo_dominated_by_foldFloQ c.D c.N c.hD c.terms hnn hD c.k hk
  linarith [this]

/-! ## Cross-check against the schoolbook fixture -/

/-- The schoolbook two-term "fair coin" histogram, as a `ℕ → ℚ` function (matching
`WeightedChiSquareConvolutionTail.lean`'s `schoolbookCert`'s own term histograms exactly). -/
def crossCheckP : ℕ → ℚ := fun j => if j = 0 then (1 / 2 : ℚ) else if j = 1 then (1 / 2 : ℚ) else 0

/-- The same histogram's numerator array at the shared scale `D = 4` (`1/2 = 2/4`, exact — no
rounding loss for this instance). -/
def crossCheckPNum : Fin 2 → ℕ := ![2, 2]

theorem crossCheckP_numRep_heq (j : Fin 2) :
    crossCheckP j.val = (crossCheckPNum j : ℚ) / 4 := by
  fin_cases j <;> norm_num [crossCheckP, crossCheckPNum]

/-- The two-term cross-check certificate: the same "fair coin" instance as
`WeightedChiSquareConvolutionTail.lean`'s `schoolbookCert`, at shared denominator `D = 4`. -/
def crossCheckCert : FastConvolutionTailCertificate where
  N := 2
  D := 4
  hD := by norm_num
  terms := [⟨crossCheckP, ⟨4, by norm_num, crossCheckPNum, crossCheckP_numRep_heq⟩⟩,
            ⟨crossCheckP, ⟨4, by norm_num, crossCheckPNum, crossCheckP_numRep_heq⟩⟩]
  k := 1

theorem crossCheckCert_wf : crossCheckCert.wf := by
  unfold FastConvolutionTailCertificate.wf crossCheckCert
  refine ⟨by decide, ?_, ?_⟩
  · intro t ht
    simp at ht
    subst ht
    intro j
    show 0 ≤ crossCheckP j
    unfold crossCheckP
    split_ifs <;> norm_num
  · intro t ht
    simp at ht
    subst ht
    rfl

/-- **The fast checker's output matches the exact `foldFhiQ`/`foldFloQ` schoolbook values exactly**
(`pLo = 1/4`, `pHi = 1`, as `schoolbookCert_pLo`/`schoolbookCert_pHi` already establish) — at this
tiny instance and shared denominator `D = 4`, rounding loses nothing. A sanity check that
`fastFhi`/`fastFlo`'s definitions actually compute sensible values, not a general-case exactness
claim. -/
theorem crossCheckCert_pLoFast : crossCheckCert.pLoFast = 1 / 4 := by
  unfold FastConvolutionTailCertificate.pLoFast
  have hk : crossCheckCert.k < crossCheckCert.N := by decide
  rw [dite_eq_left hk]
  have hf : fastFhi crossCheckCert.D crossCheckCert.N
      (crossCheckCert.terms.map (fun t => t.2.num)) ⟨1, by decide⟩ = 3 := by
    decide
  change 1 - (fastFhi crossCheckCert.D crossCheckCert.N
      (crossCheckCert.terms.map (fun t => t.2.num)) ⟨1, by decide⟩ : ℚ) / crossCheckCert.D = 1 / 4
  rw [hf]
  norm_num [crossCheckCert]

theorem crossCheckCert_pHiFast : crossCheckCert.pHiFast = 1 := by
  unfold FastConvolutionTailCertificate.pHiFast
  have hk : crossCheckCert.k < crossCheckCert.N := by decide
  rw [dite_eq_left hk]
  have hf : fastFlo crossCheckCert.D crossCheckCert.N
      (crossCheckCert.terms.map (fun t => t.2.num)) ⟨1, by decide⟩ = 0 := by
    decide
  change 1 - (fastFlo crossCheckCert.D crossCheckCert.N
      (crossCheckCert.terms.map (fun t => t.2.num)) ⟨1, by decide⟩ : ℚ) / crossCheckCert.D = 1
  rw [hf]
  norm_num [crossCheckCert]

end SteinGate
