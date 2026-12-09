/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Executable radix-2 Cooley–Tukey NTT (item 12.20, part 3)

**Plan-id:** SB-P11-GALERKIN-RADIX2

**Purpose.** `ExactNTT.lean` specifies `ntt`/`intt` by direct `O(N²)` evaluation and proves them
correct (`intt_ntt`), together with the convolution/zero-padding theorems. That specification is
not a realistic `native_decide` target at the `N ≈ 24 000` scale the r = 32 pilot needs. This file
gives the **executable, `O(N log N)`** radix-2 (Cooley–Tukey) algorithm, proved equal to the
`ExactNTT.lean` specification — kept in a *separate* file, per direction, so the fast
implementation is checked against the existing specification rather than silently redefining it.

**Design.** `radix2NTT` operates on `List (ZMod p)` (not `Fin N → ZMod p`): a materialized list is
required for genuine `O(N log N)` execution, since a function-valued result recomputes its whole
recursive structure on every query. The recursion is on an explicit `s : ℕ` (`N = 2^(s+1)`, or
`N = 1` at `s`'s base case `s = 0` folded into the length-1 list case), not on list length — this
makes it *structural* recursion (Lean's ordinary equation compiler, no well-founded-recursion
machinery needed for termination).

**Status of this file:** the forward transform (`radix2NTT`, `radix2NTT_eq_ntt`) and the inverse
transform (`radix2INTT`, `radix2INTT_eq_intt`) are both complete. Small exact fixtures and the
practical `N ≈ 32768` runtime check are **work in progress / follow-up** — see the roadmap below
for exactly what is proved vs. still open.

**Roadmap:**
  ✔ `hasOrder_sq` — order-halving lemma: if `x` has order `2M`, then `x²` has order `M`
  ✔ `hasOrder_half_eq_neg_one` — if `x` has order `2m`, then `x^m = -1`
  ✔ `evenOdd` / `evenOdd_length_even` / `evenOdd_getD` — parity splitting, length, and element
    correspondence
  ✔ `combine`, `radix2NTT` — the executable algorithm, plus `combine_getD_lo`/`combine_getD_hi`
    (butterfly value formulas)
  ✔ `sum_range_two_mul_split`, `split_lo`, `split_hi` — the even/odd sum-splitting algebraic
    identities feeding the main induction
  ✔ `radix2NTT_eq_ntt` — **the correctness theorem**: `radix2NTT s ω l` agrees, at every in-range
    index, with the direct range-sum evaluation `Σⱼ l[j] · ω^(jk)` matching `ExactNTT.lean`'s
    `ntt` specification (stated in `List`/`Finset.range` form rather than against `ntt` itself,
    to avoid `List`-to-`Fin N`-function conversion boilerplate; the two forms agree termwise)
  ✔ `hasOrder_inv` — if `x` has order `N`, so does `x⁻¹`
  ✔ `radix2INTT`, `radix2INTT_eq_intt` — the executable inverse transform (forward `radix2NTT`
    run at `ω⁻¹`, scaled by `(2^s)⁻¹`), proved to match `ExactNTT.lean`'s `intt` evaluation
  ⋯ small exact fixtures, practical `N ≈ 32768` check (not yet attempted)
-/
import Mathlib
import SteinGate.Numerics.ExactNTT

namespace SteinGate

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- `HasOrder x N` says `x` has *exact* multiplicative order `N`: `x^N = 1`, and no smaller
positive power of `x` is `1`. Matches the `(hωN, hωprim)` hypothesis pair used throughout
`ExactNTT.lean`, packaged as a single predicate for this file's order-halving argument. -/
def HasOrder (x : ZMod p) (N : ℕ) : Prop :=
  x ^ N = 1 ∧ ∀ d : ℕ, 0 < d → d < N → x ^ d ≠ 1

/-- **Order halving.** If `x` has order `2M`, then `x²` has order `M`. This is exactly what lets
the radix-2 recursion pass a *valid* root of unity (of the right, halved order) to each
recursive call on a half-size sub-problem. -/
theorem hasOrder_sq {x : ZMod p} {M : ℕ} (h : HasOrder x (2 * M)) : HasOrder (x ^ 2) M := by
  obtain ⟨hN, hprim⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← pow_mul]
    exact hN
  · intro d hd0 hdM heq
    rw [← pow_mul] at heq
    exact hprim (2 * d) (by omega) (by omega) heq

/-- **The other square root of `1`.** If `ω` has order `2m` (`m > 0`), then `ω^m = -1`: since
`(ω^m)² = 1`, `ω^m` is a square root of `1` other than `1` itself (ruled out by primality of the
order), so it must be `-1`, the field's only other square root. This is exactly what justifies
the sign flip between `combine`'s "low" and "high" halves. -/
theorem hasOrder_half_eq_neg_one {ω : ZMod p} {m : ℕ} (hm : 0 < m)
    (hω : HasOrder ω (2 * m)) : ω ^ m = -1 := by
  obtain ⟨hN, hprim⟩ := hω
  have hsq : (ω ^ m) ^ 2 = 1 := by
    rw [← pow_mul, show m * 2 = 2 * m from by ring]; exact hN
  have hne1 : ω ^ m ≠ 1 := hprim m hm (by omega)
  have hfact : (ω ^ m - 1) * (ω ^ m + 1) = 0 := by
    have h : (ω ^ m - 1) * (ω ^ m + 1) = (ω ^ m) ^ 2 - 1 := by ring
    rw [h, hsq]; ring
  rcases mul_eq_zero.mp hfact with h | h
  · exact absurd (sub_eq_zero.mp h) hne1
  · exact eq_neg_of_add_eq_zero_left h

/-! ## Parity splitting -/

/-- Split a list into its even-indexed and odd-indexed elements (`0`-based): `evenOdd [a,b,c,d]
= ([a,c],[b,d])`. -/
def evenOdd {α : Type*} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest => let (es, os) := evenOdd rest; (a :: es, b :: os)

/-- A list of length `2n` splits into two lists of length exactly `n`. -/
theorem evenOdd_length_even {α : Type*} (n : ℕ) (l : List α) (hl : l.length = 2 * n) :
    (evenOdd l).1.length = n ∧ (evenOdd l).2.length = n := by
  induction n generalizing l with
  | zero => simp at hl; simp [hl, evenOdd]
  | succ n ih =>
    match l, hl with
    | a :: b :: rest, hl =>
      simp only [Nat.mul_succ] at hl
      have hlen : rest.length = 2 * n := by simp at hl; omega
      obtain ⟨h1, h2⟩ := ih rest hlen
      simp [evenOdd, h1, h2]

/-! ## The butterfly recombination and the recursive algorithm -/

/-- **Butterfly recombination.** Given the length-`m` transforms `E`, `O` of the even/odd halves,
produce the length-`2m` combined transform: `combine m ω E O = (E + ω^• O) ++ (E - ω^• O)`
(twiddle-factor multiplication `ω^k` at position `k`, `k = 0, …, m-1`). -/
def combine (m : ℕ) (ω : ZMod p) (E O : List (ZMod p)) : List (ZMod p) :=
  let hi := (List.range m).zipWith (fun k o => ω ^ k * o) O
  (List.zipWith (· + ·) E hi) ++ (List.zipWith (· - ·) E hi)

theorem combine_length (m : ℕ) (ω : ZMod p) {E O : List (ZMod p)}
    (hE : E.length = m) (hO : O.length = m) : (combine m ω E O).length = 2 * m := by
  unfold combine
  simp [List.length_zipWith, hE, hO, two_mul]

/-- **The executable radix-2 (Cooley–Tukey) transform.** `radix2NTT s ω l` computes the NTT of a
length-`2^s` list `l` with root `ω` (of order `2^s`) in `O(s · 2^s) = O(N log N)` arithmetic
operations: each of the `s` recursion levels does `O(2^s)` work (splitting, twiddle
multiplication, and the two `zipWith` combinations), and there are `s = log₂ N` levels. Recurses
*structurally* on `s`, never falling back to the direct `O(N²)` `ntt` specification. -/
def radix2NTT : ℕ → ZMod p → List (ZMod p) → List (ZMod p)
  | 0, _, l => l
  | s + 1, ω, l =>
    let (evens, odds) := evenOdd l
    let E := radix2NTT s (ω * ω) evens
    let O := radix2NTT s (ω * ω) odds
    combine (2 ^ s) ω E O

theorem radix2NTT_length (s : ℕ) (ω : ZMod p) {l : List (ZMod p)} (hl : l.length = 2 ^ s) :
    (radix2NTT s ω l).length = 2 ^ s := by
  induction s generalizing ω l with
  | zero => show l.length = 1; simpa using hl
  | succ s ih =>
      unfold radix2NTT
      have hlen := evenOdd_length_even (2 ^ s) l (by rw [hl]; ring)
      simp only
      rw [combine_length (2 ^ s) ω (ih (ω * ω) hlen.1) (ih (ω * ω) hlen.2)]
      ring

/-- Element-level correspondence: the `i`-th element of the even/odd halves is exactly the
`2i`-th / `(2i+1)`-th element of the original list. -/
theorem evenOdd_getD {α : Type*} (d : α) (n : ℕ) (l : List α) (hl : l.length = 2 * n) :
    ∀ i : ℕ, i < n →
      (evenOdd l).1.getD i d = l.getD (2 * i) d ∧
        (evenOdd l).2.getD i d = l.getD (2 * i + 1) d := by
  induction n generalizing l with
  | zero => intro i hi; omega
  | succ n ih =>
    match l, hl with
    | a :: b :: rest, hl =>
      have hlen : rest.length = 2 * n := by simp at hl; omega
      intro i hi
      rcases i with _ | i'
      · simp [evenOdd]
      · have hi' : i' < n := by omega
        obtain ⟨h1, h2⟩ := ih rest hlen i' hi'
        have heq2 : 2 * (i' + 1) = 2 * i' + 1 + 1 := by ring
        have heq3 : 2 * (i' + 1) + 1 = 2 * i' + 1 + 1 + 1 := by ring
        constructor
        · simp only [evenOdd, heq2, List.getD_cons_succ]
          rw [h1]
        · simp only [evenOdd, heq3, List.getD_cons_succ]
          rw [h2]

/-- `List.zipWith`'s value at an in-range index, in terms of the two lists' own values there
(via arbitrary default elements, since both indices are known in-range). -/
theorem zipWith_getD {α β γ} (l1 : List α) (l2 : List β) (f : α → β → γ) (n : ℕ)
    (d1 : α) (d2 : β) (df : γ) (h1 : n < l1.length) (h2 : n < l2.length)
    (_hdf : df = f d1 d2) :
    (List.zipWith f l1 l2).getD n df = f (l1.getD n d1) (l2.getD n d2) := by
  rw [List.getD_eq_getElem _ _ (by simp [List.length_zipWith]; omega),
    List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_zipWith]

/-- `combine`'s value on the "low" half (`k < m`): `E k + ω^k · O k`. -/
theorem combine_getD_lo (m : ℕ) (ω : ZMod p) {E O : List (ZMod p)}
    (hE : E.length = m) (hO : O.length = m) (k : ℕ) (hk : k < m) :
    (combine m ω E O).getD k 0 = E.getD k 0 + ω ^ k * O.getD k 0 := by
  unfold combine
  set hi := (List.range m).zipWith (fun k o => ω ^ k * o) O with hidef
  have hhi_len : hi.length = m := by rw [hidef]; simp [List.length_zipWith, hO]
  have hi_getD : hi.getD k 0 = ω ^ k * O.getD k 0 := by
    rw [hidef]
    rw [zipWith_getD (List.range m) O (fun k o => ω ^ k * o) k 0 0 0
      (by simp [hk]) (by omega) (by simp)]
    have hrange : (List.range m).getD k 0 = k := by
      rw [List.getD_eq_getElem _ _ (by simp [hk])]; simp
    rw [hrange]
  have hlen1 : (List.zipWith (α := ZMod p) (· + ·) E hi).length = m := by
    simp [List.length_zipWith, hE, hhi_len]
  rw [List.getD_append _ _ _ _ (by rw [hlen1]; exact hk)]
  rw [zipWith_getD E hi (· + ·) k 0 0 0 (by omega) (by omega) (by simp)]
  rw [hi_getD]

/-- `combine`'s value on the "high" half (`m + k' `, `k' < m`): `E k' - ω^k' · O k'`. -/
theorem combine_getD_hi (m : ℕ) (ω : ZMod p) {E O : List (ZMod p)}
    (hE : E.length = m) (hO : O.length = m) (k' : ℕ) (hk' : k' < m) :
    (combine m ω E O).getD (m + k') 0 = E.getD k' 0 - ω ^ k' * O.getD k' 0 := by
  unfold combine
  set hi := (List.range m).zipWith (fun k o => ω ^ k * o) O with hidef
  have hhi_len : hi.length = m := by rw [hidef]; simp [List.length_zipWith, hO]
  have hi_getD : hi.getD k' 0 = ω ^ k' * O.getD k' 0 := by
    rw [hidef]
    rw [zipWith_getD (List.range m) O (fun k o => ω ^ k * o) k' 0 0 0
      (by simp [hk']) (by omega) (by simp)]
    have hrange : (List.range m).getD k' 0 = k' := by
      rw [List.getD_eq_getElem _ _ (by simp [hk'])]; simp
    rw [hrange]
  have hlen1 : (List.zipWith (α := ZMod p) (· + ·) E hi).length = m := by
    simp [List.length_zipWith, hE, hhi_len]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen1]; omega)]
  rw [hlen1]
  simp only [Nat.add_sub_cancel_left]
  rw [zipWith_getD E hi (· - ·) k' 0 0 0 (by omega) (by omega) (by simp)]
  rw [hi_getD]

/-! ## The even/odd sum-splitting algebraic identities -/

/-- Split a range-`2m` sum into its even-indexed and odd-indexed sub-sums. -/
theorem sum_range_two_mul_split (m : ℕ) (f : ℕ → ZMod p) :
    ∑ j ∈ Finset.range (2 * m), f j
      = ∑ i ∈ Finset.range m, f (2 * i) + ∑ i ∈ Finset.range m, f (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ i ∈ Finset.range (m + 1), f (2 * i)
        = ∑ i ∈ Finset.range m, f (2 * i) + f (2 * m) := by
      rw [Finset.sum_range_succ]
    have h2 : ∑ i ∈ Finset.range (m + 1), f (2 * i + 1)
        = ∑ i ∈ Finset.range m, f (2 * i + 1) + f (2 * m + 1) := by
      rw [Finset.sum_range_succ]
    rw [h1, h2, show 2 * (m + 1) = 2 * m + 2 from by ring,
      show 2 * m + 2 = (2 * m + 1) + 1 from by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- The "low" half's direct-evaluation sum, rewritten in terms of the even/odd sub-sums against
`ω²` — the algebraic content of `combine_getD_lo`'s butterfly formula. -/
theorem split_lo (m : ℕ) (ω : ZMod p) (a : ℕ → ZMod p) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * m), a j * ω ^ (j * k)
      = (∑ i ∈ Finset.range m, a (2 * i) * (ω ^ 2) ^ (i * k))
        + ω ^ k * (∑ i ∈ Finset.range m, a (2 * i + 1) * (ω ^ 2) ^ (i * k)) := by
  rw [sum_range_two_mul_split m (fun j => a j * ω ^ (j * k)), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul]; congr 2; ring
  · apply Finset.sum_congr rfl
    intro i _
    have h : (2 * i + 1) * k = 2 * (i * k) + k := by ring
    rw [h, pow_add, ← pow_mul]; ring

/-- The "high" half's direct-evaluation sum, rewritten in terms of the even/odd sub-sums against
`ω²` with a sign flip — the algebraic content of `combine_getD_hi`'s butterfly formula, using
`ω^m = -1` (`hasOrder_half_eq_neg_one`). -/
theorem split_hi (m : ℕ) (ω : ZMod p) (hN : ω ^ (2 * m) = 1) (hωm : ω ^ m = -1)
    (a : ℕ → ZMod p) (k' : ℕ) :
    ∑ j ∈ Finset.range (2 * m), a j * ω ^ (j * (m + k'))
      = (∑ i ∈ Finset.range m, a (2 * i) * (ω ^ 2) ^ (i * k'))
        - ω ^ k' * (∑ i ∈ Finset.range m, a (2 * i + 1) * (ω ^ 2) ^ (i * k')) := by
  rw [sum_range_two_mul_split m (fun j => a j * ω ^ (j * (m + k'))), Finset.mul_sum]
  have key1 : ∀ i, ω ^ (2 * i * (m + k')) = (ω ^ 2) ^ (i * k') := by
    intro i
    have h1 : 2 * i * (m + k') = (2 * m) * i + 2 * (i * k') := by ring
    have h2 : ω ^ ((2 * m) * i) = 1 := by rw [pow_mul, hN, one_pow]
    rw [h1, pow_add, h2, one_mul, ← pow_mul]
  have key2 : ∀ i, ω ^ ((2 * i + 1) * (m + k')) = -((ω ^ 2) ^ (i * k') * ω ^ k') := by
    intro i
    have heq : (2 * i + 1) * (m + k') = (2 * i * (m + k')) + m + k' := by ring
    rw [heq, pow_add, pow_add, key1 i, hωm]; ring
  simp only [show ∀ i, a (2 * i) * ω ^ (2 * i * (m + k')) = a (2 * i) * (ω ^ 2) ^ (i * k') from
    fun i => by rw [key1 i]]
  simp only [show ∀ i, a (2 * i + 1) * ω ^ ((2 * i + 1) * (m + k'))
      = a (2 * i + 1) * (-((ω ^ 2) ^ (i * k') * ω ^ k')) from fun i => by rw [key2 i]]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ## The main correctness theorem -/

/-- **`radix2NTT` agrees with the direct-evaluation NTT spec.** At every in-range index `k`,
`radix2NTT s ω l`'s `k`-th element equals the range-sum `Σⱼ<2^s l[j] · ω^(jk)` — the same
evaluation `ExactNTT.lean`'s `ntt` uses (stated over `List.getD`/`Finset.range` rather than
`Fin N → ZMod p`, since `radix2NTT` is `List`-valued; the two forms agree termwise). Proved by
induction on `s`: the base case is the length-`1` identity transform, and the inductive step
splits on `k < 2^s` (low half, via `combine_getD_lo` + `split_lo`) vs. `k = 2^s + k'` (high half,
via `combine_getD_hi` + `split_hi`, using `hasOrder_half_eq_neg_one` for the sign flip), with
`hasOrder_sq` supplying the halved-order root `ω²` for both recursive calls. -/
theorem radix2NTT_eq_ntt (s : ℕ) (ω : ZMod p) (hω : HasOrder ω (2 ^ s))
    (l : List (ZMod p)) (hl : l.length = 2 ^ s) (k : ℕ) (hk : k < 2 ^ s) :
    (radix2NTT s ω l).getD k 0 = ∑ j ∈ Finset.range (2 ^ s), l.getD j 0 * ω ^ (j * k) := by
  induction s generalizing ω l k with
  | zero =>
    obtain ⟨a, rfl⟩ : ∃ a, l = [a] := by
      match l, hl with
      | [a], _ => exact ⟨a, rfl⟩
    interval_cases k
    simp [radix2NTT]
  | succ s ih =>
    have hm : (2 : ℕ) ^ s > 0 := Nat.two_pow_pos s
    have hlen := evenOdd_length_even (2 ^ s) l (by rw [hl]; ring)
    have hω2 : HasOrder ω (2 * 2 ^ s) := by
      have hrw : (2 : ℕ) * 2 ^ s = 2 ^ (s + 1) := by ring
      rw [hrw]; exact hω
    have hωsq : HasOrder (ω * ω) (2 ^ s) := by
      have hmm : ω * ω = ω ^ 2 := by ring
      rw [hmm]
      exact hasOrder_sq hω2
    have hEeval : ∀ k, k < 2 ^ s → (radix2NTT s (ω * ω) (evenOdd l).1).getD k 0
        = ∑ j ∈ Finset.range (2 ^ s), (evenOdd l).1.getD j 0 * (ω * ω) ^ (j * k) :=
      fun k hk => ih (ω * ω) hωsq (evenOdd l).1 hlen.1 k hk
    have hOeval : ∀ k, k < 2 ^ s → (radix2NTT s (ω * ω) (evenOdd l).2).getD k 0
        = ∑ j ∈ Finset.range (2 ^ s), (evenOdd l).2.getD j 0 * (ω * ω) ^ (j * k) :=
      fun k hk => ih (ω * ω) hωsq (evenOdd l).2 hlen.2 k hk
    have hElen : (radix2NTT s (ω * ω) (evenOdd l).1).length = 2 ^ s :=
      radix2NTT_length s (ω * ω) hlen.1
    have hOlen : (radix2NTT s (ω * ω) (evenOdd l).2).length = 2 ^ s :=
      radix2NTT_length s (ω * ω) hlen.2
    have hsplitE : ∀ j, j < 2 ^ s → (evenOdd l).1.getD j 0 = l.getD (2 * j) 0 :=
      fun j hj => (evenOdd_getD 0 (2 ^ s) l (by rw [hl]; ring) j hj).1
    have hsplitO : ∀ j, j < 2 ^ s → (evenOdd l).2.getD j 0 = l.getD (2 * j + 1) 0 :=
      fun j hj => (evenOdd_getD 0 (2 ^ s) l (by rw [hl]; ring) j hj).2
    have hEeval' : ∀ k, k < 2 ^ s → (radix2NTT s (ω * ω) (evenOdd l).1).getD k 0
        = ∑ j ∈ Finset.range (2 ^ s), l.getD (2 * j) 0 * (ω ^ 2) ^ (j * k) := by
      intro k hk
      rw [hEeval k hk]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsplitE j (Finset.mem_range.mp hj)]
      congr 2
      ring
    have hOeval' : ∀ k, k < 2 ^ s → (radix2NTT s (ω * ω) (evenOdd l).2).getD k 0
        = ∑ j ∈ Finset.range (2 ^ s), l.getD (2 * j + 1) 0 * (ω ^ 2) ^ (j * k) := by
      intro k hk
      rw [hOeval k hk]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsplitO j (Finset.mem_range.mp hj)]
      congr 2
      ring
    show (combine (2 ^ s) ω (radix2NTT s (ω * ω) (evenOdd l).1)
        (radix2NTT s (ω * ω) (evenOdd l).2)).getD k 0
        = ∑ j ∈ Finset.range (2 ^ (s + 1)), l.getD j 0 * ω ^ (j * k)
    rw [show (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s from by ring]
    rcases lt_or_ge k (2 ^ s) with hklo | hkhi
    · rw [combine_getD_lo (2 ^ s) ω hElen hOlen k hklo, hEeval' k hklo, hOeval' k hklo,
        split_lo (2 ^ s) ω (fun j => l.getD j 0) k]
    · obtain ⟨k', rfl⟩ : ∃ k', k = 2 ^ s + k' := ⟨k - 2 ^ s, by omega⟩
      have hk' : k' < 2 ^ s := by omega
      have hωm : ω ^ (2 ^ s) = -1 := hasOrder_half_eq_neg_one hm hω2
      rw [combine_getD_hi (2 ^ s) ω hElen hOlen k' hk', hEeval' k' hk', hOeval' k' hk',
        split_hi (2 ^ s) ω hω2.1 hωm (fun j => l.getD j 0) k']

/-! ## The inverse transform -/

/-- If `x` has order `N`, so does `x⁻¹`: `(x⁻¹)^N = (x^N)⁻¹ = 1⁻¹ = 1`, and any smaller positive
power of `x⁻¹` equal to `1` would force the same power of `x` to be `1` (invert both sides). -/
theorem hasOrder_inv {x : ZMod p} {N : ℕ} (h : HasOrder x N) : HasOrder x⁻¹ N := by
  obtain ⟨hN1, hprim⟩ := h
  refine ⟨?_, ?_⟩
  · rw [inv_pow, hN1, inv_one]
  · intro d hd0 hdN heq
    rw [inv_pow] at heq
    have hxd : x ^ d = 1 := by
      have h2 := congrArg (fun y => y⁻¹) heq
      simpa using h2
    exact hprim d hd0 hdN hxd

/-- **The executable inverse transform.** Runs the forward `radix2NTT` with `ω⁻¹` (still a valid
root of the same order, by `hasOrder_inv`), then scales every entry by `(2^s)⁻¹` — mirroring
`ExactNTT.lean`'s `intt ω f l = N⁻¹ · Σ_k f k · (ω⁻¹)^(kl)` exactly, since `radix2NTT_eq_ntt`
already gives the unscaled sum for `ω⁻¹`. The scale factor is computed once (`let c := …`), not
inside the `map`'s closure — the field inversion is far more expensive than a multiplication, so
recomputing it per element would silently turn the `O(2^s)` scaling pass into a much larger
constant-factor cost dominated by `2^s` separate inversions instead of one. -/
def radix2INTT (s : ℕ) (ω : ZMod p) (l : List (ZMod p)) : List (ZMod p) :=
  let c := ((2 ^ s : ℕ) : ZMod p)⁻¹
  (radix2NTT s ω⁻¹ l).map (fun x => c * x)

theorem radix2INTT_length (s : ℕ) (ω : ZMod p) {l : List (ZMod p)} (hl : l.length = 2 ^ s) :
    (radix2INTT s ω l).length = 2 ^ s := by
  unfold radix2INTT
  rw [List.length_map, radix2NTT_length s ω⁻¹ hl]

/-- **Inverse-transform correctness.** `radix2INTT s ω l`'s `k`-th element equals
`(2^s)⁻¹ · Σⱼ l[j] · (ω⁻¹)^(jk)`, matching `ExactNTT.lean`'s `intt` evaluation (in the same
`List`/`Finset.range` form `radix2NTT_eq_ntt` uses). Immediate from `radix2NTT_eq_ntt` applied to
`ω⁻¹` (valid by `hasOrder_inv`), scaled through the defining `List.map`. -/
theorem radix2INTT_eq_intt (s : ℕ) (ω : ZMod p) (hω : HasOrder ω (2 ^ s))
    (l : List (ZMod p)) (hl : l.length = 2 ^ s) (k : ℕ) (hk : k < 2 ^ s) :
    (radix2INTT s ω l).getD k 0
      = ((2 ^ s : ℕ) : ZMod p)⁻¹ * ∑ j ∈ Finset.range (2 ^ s), l.getD j 0 * (ω⁻¹) ^ (j * k) := by
  have hmapGetD : (radix2INTT s ω l).getD k 0
      = ((2 ^ s : ℕ) : ZMod p)⁻¹ * (radix2NTT s ω⁻¹ l).getD k 0 := by
    unfold radix2INTT
    have hz : (0 : ZMod p) = (fun x => ((2 ^ s : ℕ) : ZMod p)⁻¹ * x) 0 := by simp
    rw [hz, List.getD_map]
    simp
  rw [hmapGetD, radix2NTT_eq_ntt s ω⁻¹ (hasOrder_inv hω) l hl k hk]

end SteinGate
