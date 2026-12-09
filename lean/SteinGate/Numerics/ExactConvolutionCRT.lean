/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Exact NTT/CRT convolution backend (item 12.20d, part 2)

**Plan-id:** SB-P11-GALERKIN-CRT

**Purpose.** `Radix2NTT.lean` gives the executable, `O(N log N)` NTT/INTT modulo a single prime.
`CRTReconstruction.lean` gives the exactness corollary of the Chinese Remainder Theorem. This file
wires the two together: an **exact**, natural-number-valued linear convolution, computed by
running the executable radix-2 NTT modulo several certified primes and CRT-combining the results
— the "exact NTT/CRT backend" flagged as future work in `WeightedChiSquareConvolutionTail.lean`'s
and `ExactNTT.lean`'s docstrings.

**Architecture:**
  ✔ `natLinConv` — the ground-truth `ℕ`-valued linear convolution (no modulus, no wraparound;
    matches `ExactNTT.lean`'s `cyclicConv_zpad_eq_linear` RHS shape exactly, just over `ℕ`
    instead of `ZMod p`)
  ✔ `radix2NTT_eq_ntt_fin` / `radix2INTT_eq_intt_fin` — restate `Radix2NTT.lean`'s executable-vs-
    spec equivalence theorems in `ExactNTT.lean`'s own `Fin N → ZMod p` idiom, so the rest of this
    file can reuse `ntt_cyclicConv` / `intt_ntt` / `cyclicConv_zpad_eq_linear` unchanged
  ✔ `ntConvModP` / `ntConvModP_correct` — the executable convolution modulo a *single* certified
    prime, proved to compute the true `ℕ`-convolution's residue mod that prime
  ✔ `NTTPrimeCert` / `ntConvCRT` / `ntConvCRT_correct` — **the main theorem**: CRT-combining the
    single-prime residues across a certified prime list recovers the *exact* `ℕ`-convolution
    value, given a magnitude bound (`natLinConv … < ∏ certified primes`)

**Certificate philosophy (consistent with the rest of this project).** Each prime/root pair in an
`NTTPrimeCert` is supplied as data (`ω`, `hω : HasOrder ω (2^s)`, `hNp`), not derived — exactly as
`ExactNTT.lean`'s `(hωN, hωprim)` and `Radix2NTT.lean`'s `HasOrder` are hypotheses rather than
existence-theorem outputs. Concrete prime/root witnesses (e.g. the `p = 998244353`,
`ω = 968855178` pair `Radix2NTTFixtures.lean` already certifies) are exactly the kind of data an
`NTTPrimeCert` bundles; picking a *list* of such primes whose product exceeds the actual histogram
magnitudes the r = 32 pilot needs is a downstream, numeric task, not attempted here.

**Explicitly out of scope for this file (follow-up work, not attempted here):**
  - **Wiring directly into `foldFloQ`/`foldFhiQ`.** Those functions operate on `ℕ → ℚ` histograms
    (unbounded domain, rational entries), not the `Fin n₁ → ℕ` / `Fin n₂ → ℕ` naturals `natLinConv`
    takes. The connection is exact but requires an explicit numerator/common-denominator adapter:
    `foldFhiQ`'s step `Σⱼ p j * (if j ≤ k then Fhi (k-j) else 0)` is *literally* `natLinConv p Fhi
    k` once `p`, `Fhi` are restricted to `Fin N` domains (the `j ≤ k`/range-`N` guards make the
    restriction lossless); `foldFloQ`'s step needs one more move — the shift `Flo_shift m := Flo
    (m-1)` for `m ≥ 1`, `Flo_shift 0 := 0` — after which it is `natLinConv p Flo_shift k`. Turning
    a `ℕ → ℚ` histogram into a `Fin N → ℕ` numerator array over a *common* denominator (and
    tracking how that denominator grows across an `r`-term fold) is a separate, genuinely new
    piece of bignum-rational infrastructure, not attempted here.
  - Choosing a *concrete* list of NTT-friendly primes large enough in product to cover the r = 32
    pilot's actual `N ≈ 24 000`-cell histogram magnitudes, and discharging their pairwise
    coprimality (`List.Pairwise (Nat.Coprime on certModuli certs)`) and order certificates
    (`HasOrder ω (2^s)`) as concrete `native_decide` facts (as `Radix2NTTFixtures.lean` already
    does for the single prime `998244353`) — a numeric/search task, not a proof-theoretic one.
-/
import Mathlib
import SteinGate.Numerics.ExactNTT
import SteinGate.Numerics.Radix2NTT
import SteinGate.Numerics.CRTReconstruction

open scoped Function

namespace SteinGate

variable {p : ℕ} [Fact p.Prime]

/-! ## Zero-padding a `ℕ`-valued list to a fixed length, as `ZMod p` -/

/-- Cast and zero-pad `a : List ℕ` to a fixed length `n`, as a `List (ZMod p)` — the input shape
`radix2NTT`/`radix2INTT` need. Beyond `a`'s own length, entries are `0`; entries within `a`'s
length are `a`'s cast values. Matches `ExactNTT.lean`'s `zpad`'s behavior exactly (see
`zpadNatList_getD` below), just phrased as an executable `List` rather than a `Fin n → ZMod p`
function. -/
def zpadNatList (n : ℕ) (a : List ℕ) : List (ZMod p) :=
  (List.range n).map (fun i => if h : i < a.length then ((a.getD i 0 : ℕ) : ZMod p) else 0)

theorem zpadNatList_length (n : ℕ) (a : List ℕ) : (zpadNatList (p := p) n a).length = n := by
  unfold zpadNatList; simp

theorem zpadNatList_getD (n : ℕ) (a : List ℕ) (i : ℕ) (hi : i < n) :
    (zpadNatList (p := p) n a).getD i 0
      = if h : i < a.length then ((a.getD i 0 : ℕ) : ZMod p) else 0 := by
  unfold zpadNatList
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp [List.getElem_map]

/-! ## The ground-truth `ℕ`-valued linear convolution -/

/-- **Ground-truth linear convolution**, over `ℕ` rather than `ZMod p`: matches
`ExactNTT.lean`'s `cyclicConv_zpad_eq_linear`'s right-hand side exactly, term for term. No
modulus, no wraparound — the honest, unbounded value a schoolbook convolution would compute. -/
def natLinConv {n₁ n₂ : ℕ} (A : Fin n₁ → ℕ) (B : Fin n₂ → ℕ) (l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (l + 1),
    (if hi : i < n₁ then A ⟨i, hi⟩ else 0) * (if hj : l - i < n₂ then B ⟨l - i, hj⟩ else 0)

/-- Casting `natLinConv`'s `ℕ` value into `ZMod p` commutes with the sum/product structure —
the bridge that lets `natLinConv`'s ground truth be compared against `ZMod p`-valued NTT output. -/
theorem natLinConv_cast {n₁ n₂ : ℕ} (A : Fin n₁ → ℕ) (B : Fin n₂ → ℕ) (l : ℕ) :
    ((natLinConv A B l : ℕ) : ZMod p)
      = ∑ i ∈ Finset.range (l + 1),
          (if hi : i < n₁ then ((A ⟨i, hi⟩ : ℕ) : ZMod p) else 0) *
          (if hj : l - i < n₂ then ((B ⟨l - i, hj⟩ : ℕ) : ZMod p) else 0) := by
  unfold natLinConv
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> push_cast <;> ring

/-! ## Restating the executable/spec equivalence in `ExactNTT.lean`'s own idiom -/

/-- `Radix2NTT.lean`'s `radix2NTT_eq_ntt`, restated with the query index as a `Fin (2^s)` and the
input as a `Fin (2^s) → ZMod p` function (`ExactNTT.lean`'s own idiom for `ntt`), via
`Fin.sum_univ_eq_sum_range`. Lets the rest of this file invoke `ntt_cyclicConv`/`intt_ntt`
directly instead of re-deriving them for `List`-indexed data. -/
theorem radix2NTT_eq_ntt_fin (s : ℕ) (ω : ZMod p) (hω : HasOrder ω (2 ^ s))
    (l : List (ZMod p)) (hl : l.length = 2 ^ s) (k : Fin (2 ^ s)) :
    (radix2NTT s ω l).getD k.val 0 = ntt ω (2 ^ s) (fun j : Fin (2 ^ s) => l.getD j.val 0) k := by
  rw [radix2NTT_eq_ntt s ω hω l hl k.val k.isLt]
  unfold ntt
  rw [← Fin.sum_univ_eq_sum_range (fun j => l.getD j 0 * ω ^ (j * k.val)) (2 ^ s)]

/-- `Radix2NTT.lean`'s `radix2INTT_eq_intt`, restated in `ExactNTT.lean`'s `intt` idiom, the same
way as `radix2NTT_eq_ntt_fin` above. -/
theorem radix2INTT_eq_intt_fin (s : ℕ) (ω : ZMod p) (hω : HasOrder ω (2 ^ s))
    (l : List (ZMod p)) (hl : l.length = 2 ^ s) (k : Fin (2 ^ s)) :
    (radix2INTT s ω l).getD k.val 0 = intt ω (2 ^ s) (fun j : Fin (2 ^ s) => l.getD j.val 0) k := by
  rw [radix2INTT_eq_intt s ω hω l hl k.val k.isLt]
  unfold intt
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => l.getD j 0 * (ω⁻¹) ^ (j * k.val)) (2 ^ s)]

/-! ## Exact convolution modulo a single certified prime -/

/-- **The executable convolution, modulo a single prime.** Zero-pads `a`, `b` to length `2^s`,
runs the executable `radix2NTT` on each, multiplies pointwise, then `radix2INTT`s the product —
the standard "transform, multiply, inverse-transform" convolution algorithm, at `O(s · 2^s)`. -/
def ntConvModP (s : ℕ) (ω : ZMod p) (a b : List ℕ) : List (ZMod p) :=
  let A := zpadNatList (p := p) (2 ^ s) a
  let B := zpadNatList (p := p) (2 ^ s) b
  radix2INTT s ω (List.zipWith (· * ·) (radix2NTT s ω A) (radix2NTT s ω B))

/-- **Single-prime convolution correctness.** `ntConvModP`'s output at index `l` (`l` in range,
no wraparound: `l + 1 < a.length + b.length`, `a.length + b.length ≤ 2^s + 1`) is exactly the
cast of `natLinConv a b l` into `ZMod p` — i.e. the true convolution value's residue mod `p`.
Chains: `radix2NTT_eq_ntt_fin` (both forward transforms match `ntt`) → `ntt_cyclicConv` (their
pointwise product is the NTT of the cyclic convolution) → `radix2INTT_eq_intt_fin` +
`intt_ntt` (the inverse transform recovers that cyclic convolution) → `cyclicConv_zpad_eq_linear`
+ `natLinConv_cast` (zero-padded cyclic convolution is the plain linear one, cast). -/
theorem ntConvModP_correct (s : ℕ) (ω : ZMod p) (hω : HasOrder ω (2 ^ s))
    (hNp : ((2 ^ s : ℕ) : ZMod p) ≠ 0) (a b : List ℕ)
    (hn1 : a.length ≤ 2 ^ s) (hn2 : b.length ≤ 2 ^ s) (hpad : a.length + b.length ≤ 2 ^ s + 1)
    (l : ℕ) (hl : l < 2 ^ s) (hwrap : l + 1 < a.length + b.length) :
    (ntConvModP s ω a b).getD l 0
      = ((natLinConv (fun i : Fin a.length => a.getD i 0) (fun i : Fin b.length => b.getD i 0) l
          : ℕ) : ZMod p) := by
  set A := zpadNatList (p := p) (2 ^ s) a with hAdef
  set B := zpadNatList (p := p) (2 ^ s) b with hBdef
  have hAlen : A.length = 2 ^ s := zpadNatList_length (2 ^ s) a
  have hBlen : B.length = 2 ^ s := zpadNatList_length (2 ^ s) b
  set lk : Fin (2 ^ s) := ⟨l, hl⟩ with hlkdef
  set A' : Fin (2 ^ s) → ZMod p := fun j => A.getD j.val 0 with hA'def
  set B' : Fin (2 ^ s) → ZMod p := fun j => B.getD j.val 0 with hB'def
  have hFA : ∀ k : Fin (2 ^ s), (radix2NTT s ω A).getD k.val 0 = ntt ω (2 ^ s) A' k :=
    fun k => radix2NTT_eq_ntt_fin s ω hω A hAlen k
  have hFB : ∀ k : Fin (2 ^ s), (radix2NTT s ω B).getD k.val 0 = ntt ω (2 ^ s) B' k :=
    fun k => radix2NTT_eq_ntt_fin s ω hω B hBlen k
  have hprod_len :
      (List.zipWith (· * ·) (radix2NTT s ω A) (radix2NTT s ω B)).length = 2 ^ s := by
    rw [List.length_zipWith, radix2NTT_length s ω hAlen, radix2NTT_length s ω hBlen, min_self]
  have hprodEq : ∀ k : Fin (2 ^ s),
      (List.zipWith (· * ·) (radix2NTT s ω A) (radix2NTT s ω B)).getD k.val 0
        = ntt ω (2 ^ s) (cyclicConv (2 ^ s) A' B') k := by
    intro k
    rw [zipWith_getD (radix2NTT s ω A) (radix2NTT s ω B) (· * ·) k.val 0 0 0
      (by rw [radix2NTT_length s ω hAlen]; exact k.isLt)
      (by rw [radix2NTT_length s ω hBlen]; exact k.isLt) (by simp)]
    rw [hFA k, hFB k, ← ntt_cyclicConv ω (2 ^ s) hω.1 A' B' k]
  have hintt_ntt : ∀ k : Fin (2 ^ s), intt ω (2 ^ s) (ntt ω (2 ^ s) (cyclicConv (2 ^ s) A' B')) k
      = cyclicConv (2 ^ s) A' B' k :=
    fun k => congrFun (intt_ntt ω (2 ^ s) hω.1 hω.2 hNp (cyclicConv (2 ^ s) A' B')) k
  have hfinal : ∀ k : Fin (2 ^ s), (ntConvModP s ω a b).getD k.val 0
      = cyclicConv (2 ^ s) A' B' k := by
    intro k
    unfold ntConvModP
    rw [radix2INTT_eq_intt_fin s ω hω _ hprod_len k]
    have heq : (fun j : Fin (2 ^ s) =>
        (List.zipWith (· * ·) (radix2NTT s ω A) (radix2NTT s ω B)).getD j.val 0)
        = ntt ω (2 ^ s) (cyclicConv (2 ^ s) A' B') := funext hprodEq
    rw [heq, hintt_ntt k]
  rw [hfinal lk]
  have hA'eq : A' = zpad (2 ^ s) hn1 (fun i : Fin a.length => ((a.getD i.val 0 : ℕ) : ZMod p)) := by
    funext j
    show A.getD j.val 0 = _
    rw [hAdef, zpadNatList_getD (2 ^ s) a j.val j.isLt]
    rfl
  have hB'eq : B' = zpad (2 ^ s) hn2 (fun i : Fin b.length => ((b.getD i.val 0 : ℕ) : ZMod p)) := by
    funext j
    show B.getD j.val 0 = _
    rw [hBdef, zpadNatList_getD (2 ^ s) b j.val j.isLt]
    rfl
  rw [hA'eq, hB'eq]
  rw [cyclicConv_zpad_eq_linear (2 ^ s) hn1 hn2 hpad
    (fun i : Fin a.length => ((a.getD i.val 0 : ℕ) : ZMod p))
    (fun i : Fin b.length => ((b.getD i.val 0 : ℕ) : ZMod p)) lk (by simpa using hwrap)]
  rw [natLinConv_cast]

/-! ## Combining across several certified primes via CRT -/

/-- **One certified NTT-friendly prime.** A prime `p`, a root `ω : ZMod p` of order `2^s`, and the
`intt`-nonzero-cast hypothesis — exactly the data `ntConvModP_correct` needs, bundled so a *list*
of these can be CRT-combined. Supplied as data, not derived (this project's certificate
philosophy throughout — see `ExactNTT.lean`'s and `Radix2NTT.lean`'s docstrings). -/
structure NTTPrimeCert (s : ℕ) where
  p : ℕ
  hp : Fact p.Prime
  ω : ZMod p
  hω : @HasOrder p hp ω (2 ^ s)
  hNp : ((2 ^ s : ℕ) : ZMod p) ≠ 0

/-- One certified prime's residue: `ntConvModP`'s output at index `l`, read off as a natural
number via `.val`. -/
def NTTPrimeCert.residue {s : ℕ} (c : NTTPrimeCert s) (a b : List ℕ) (l : ℕ) : ℕ :=
  @ZMod.val c.p ((@ntConvModP c.p c.hp s c.ω a b).getD l 0)

/-- The prime list's moduli, indexed by list position (`Fin certs.length`) rather than by prime
value — avoids needing the primes to be syntactically distinguishable as an index type. -/
def certModuli {s : ℕ} (certs : List (NTTPrimeCert s)) : Fin certs.length → ℕ :=
  fun i => (certs.get i).p

/-- The prime list's residues at index `l`, indexed the same way as `certModuli`. -/
def certResidues {s : ℕ} (certs : List (NTTPrimeCert s)) (a b : List ℕ) (l : ℕ) :
    Fin certs.length → ℕ :=
  fun i => (certs.get i).residue a b l

/-- **The multi-prime CRT-combined exact convolution.** Combines every certified prime's residue
(each computed by the executable `radix2NTT`/`radix2INTT` pipeline) into a single natural number
via `Nat.chineseRemainderOfList`. -/
def ntConvCRT {s : ℕ} (certs : List (NTTPrimeCert s))
    (co : (List.finRange certs.length).Pairwise (Nat.Coprime on certModuli certs))
    (a b : List ℕ) (l : ℕ) : ℕ :=
  Nat.chineseRemainderOfList (certResidues certs a b l) (certModuli certs)
    (List.finRange certs.length) co

/-- **Multi-prime CRT-reconstruction correctness — the main theorem of this file.** Given the
shared wraparound/order side conditions (all certs share the transform-length exponent `s`) and a
magnitude bound (`natLinConv A B l` below the product of the certified primes), `ntConvCRT`
exactly recovers the true `ℕ`-valued linear convolution — the "exact NTT/CRT backend" this file
exists to build. Proof: each cert's residue matches `natLinConv A B l % (its prime)` (by
`ntConvModP_correct`, read off via `ZMod.val_natCast`); `crt_reconstructs_exact_of_residues`
(`CRTReconstruction.lean`) then reconstructs the exact value from those residues, using the
magnitude bound. -/
theorem ntConvCRT_correct {s : ℕ} (certs : List (NTTPrimeCert s))
    (co : (List.finRange certs.length).Pairwise (Nat.Coprime on certModuli certs))
    (a b : List ℕ) (hn1 : a.length ≤ 2 ^ s) (hn2 : b.length ≤ 2 ^ s)
    (hpad : a.length + b.length ≤ 2 ^ s + 1) (l : ℕ) (hl : l < 2 ^ s)
    (hwrap : l + 1 < a.length + b.length)
    (hbound : natLinConv (fun i : Fin a.length => a.getD i 0) (fun i : Fin b.length => b.getD i 0) l
      < (certs.map (·.p)).prod) :
    ntConvCRT certs co a b l
      = natLinConv (fun i : Fin a.length => a.getD i 0) (fun i : Fin b.length => b.getD i 0) l := by
  set A := fun i : Fin a.length => a.getD i 0
  set B := fun i : Fin b.length => b.getD i 0
  have hmodprod : (List.finRange certs.length |>.map (certModuli certs)).prod
      = (certs.map (·.p)).prod := by
    unfold certModuli
    conv_rhs => rw [← List.map_get_finRange (l := certs)]
    rw [List.map_map]
    rfl
  have hbound' : natLinConv A B l < (List.finRange certs.length |>.map (certModuli certs)).prod := by
    rw [hmodprod]; exact hbound
  have hpos : ∀ i ∈ List.finRange certs.length, certModuli certs i ≠ 0 := by
    intro i _
    exact (certs.get i).hp.out.ne_zero
  have hr : ∀ i ∈ List.finRange certs.length,
      certResidues certs a b l i = natLinConv A B l % certModuli certs i := by
    intro i _
    have := (certs.get i).hp
    unfold certResidues certModuli NTTPrimeCert.residue
    rw [ntConvModP_correct s (certs.get i).ω (certs.get i).hω (certs.get i).hNp a b hn1 hn2 hpad l
      hl hwrap]
    exact ZMod.val_natCast (certs.get i).p (natLinConv A B l)
  exact crt_reconstructs_exact_of_residues (certResidues certs a b l) (certModuli certs)
    (List.finRange certs.length) co hpos (natLinConv A B l) hbound' hr

end SteinGate
