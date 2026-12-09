/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# CRT reconstruction, exactness form (item 12.20d, part 1)

**Plan-id:** SB-P11-GALERKIN-CRT

**Purpose.** `Radix2NTT.lean` gives an `O(N log N)` NTT/INTT modulo a single prime `p`. A single
prime's modulus is not large enough to recover an *exact* (unbounded) natural-number convolution
value from its residue alone — the standard fix is to compute the residue modulo several
NTT-friendly primes and reconstruct the exact value via the Chinese Remainder Theorem, provided
the true value is known to be smaller than the product of the chosen primes. Mathlib already
supplies the CRT machinery itself (`Nat.chineseRemainderOfList` and its bound/uniqueness lemmas,
`Mathlib.Data.Nat.ChineseRemainder`); this file supplies the one missing corollary: reconstruction
is *exact*, not merely "the unique value congruent mod the product", precisely because the true
value is below that product.

**What this file proves:**
  ✔ `crt_reconstructs_exact_of_residues` — the exactness corollary, generic in the index type
    (so it can be indexed either by the primes themselves or by list position, as convenient at
    the call site — `ExactConvolutionCRT.lean` uses the latter).
-/
import Mathlib

open scoped Function

namespace SteinGate

variable {ι : Type*}

/-- **CRT reconstruction, exactness form.** Given a nonnegative integer `v` known to be strictly
below the product of a list of pairwise-coprime moduli, and a residue function `a` agreeing with
`v mod (s i)` at every index `i` in the list, the list's Chinese-remainder combination of `a`
reconstructs `v` itself — not merely "the unique value congruent to `v` mod the product", since
`v` itself is below that product, so it *is* that unique value.

Proof: `Nat.chineseRemainderOfList_modEq_unique` gives `v ≡ (result) [MOD ∏ s i]`;
`Nat.chineseRemainderOfList_lt_prod` gives `result < ∏ s i`; combined with the hypothesis
`v < ∏ s i`, `Nat.ModEq.eq_of_lt_of_lt` (two numbers below a modulus, congruent mod it, must be
equal) finishes it. -/
theorem crt_reconstructs_exact_of_residues (a s : ι → ℕ) (l : List ι)
    (co : l.Pairwise (Nat.Coprime on s)) (hpos : ∀ i ∈ l, s i ≠ 0)
    (v : ℕ) (hv : v < (l.map s).prod) (hr : ∀ i ∈ l, a i = v % s i) :
    (Nat.chineseRemainderOfList a s l co : ℕ) = v := by
  have hz : ∀ i ∈ l, v ≡ a i [MOD s i] := fun i hi => by
    rw [hr i hi]; exact (Nat.mod_modEq v (s i)).symm
  have huniq := Nat.chineseRemainderOfList_modEq_unique a s l co (z := v) hz
  have hlt := Nat.chineseRemainderOfList_lt_prod a s l co hpos
  exact (huniq.eq_of_lt_of_lt hv hlt).symm

end SteinGate
