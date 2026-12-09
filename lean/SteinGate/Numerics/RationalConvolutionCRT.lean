/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The rational numerator/CRT adapter into `foldFloQ`/`foldFhiQ` (item 12.20e)

**Plan-id:** SB-P11-GALERKIN-CRT-RATIONAL

**Purpose.** `ExactConvolutionCRT.lean` gives an exact, `ℕ`-valued convolution via NTT/CRT
(`ntConvCRT`, `ntConvCRT_correct`), but `WeightedChiSquareConvolutionTail.lean`'s `foldFloQ`/
`foldFhiQ` operate on `ℕ → ℚ` histograms with unbounded domain. This file is the adapter flagged
as follow-up in `ExactConvolutionCRT.lean`'s docstring: it represents a `ℚ`-valued histogram/
accumulator as a shared-denominator numerator array, proves the two single-step recursions
(`foldFhiQ`'s and `foldFloQ`'s) are *literally* `natLinConv` on those numerator arrays (the latter
after a one-place shift), bounds the resulting numerator's magnitude, and finally proves each
single recursion step equals `ntConvCRT`'s output divided by the denominator product — the actual
wiring of the exact NTT/CRT backend into `foldFloQ`/`foldFhiQ`'s update rule.

**Architecture:**
  ✔ `NumRep` — a common-denominator numerator array representing a `ℕ → ℚ` function's values on
    `[0, N)` (**Step 1**: common-denominator numerator arrays)
  ✔ `shiftNum`, `fhiStep_numRep`, `floStep_numRep` — `foldFhiQ`'s step is `natLinConv` on the two
    numerator arrays directly; `foldFloQ`'s step is `natLinConv` against the *shifted* accumulator
    numerator array (**Step 2**: upper and shifted-lower convolution identities)
  ✔ `natLinConv_le`, `NumRep.num_le`, `shiftNum_le` — a crude but sufficient bound on the
    resulting numerator, from bounding each input numerator by its own denominator (valid since
    every histogram/accumulator entry in this project is a probability or CDF-bracket value,
    hence `≤ 1`) (**Step 3**: denominator/magnitude bounds)
  ✔ `natLinConv_ofFn`, `fhiStep_ntConvCRT`, `floStep_ntConvCRT` — **the main theorems**: a single
    `foldFhiQ`/`foldFloQ` recursion step equals `ntConvCRT`'s exact NTT/CRT-computed output,
    divided by the denominator product, given a certified prime list whose product exceeds the
    resulting numerator's magnitude (**Step 4**: the actual `foldFloQ`/`foldFhiQ` wiring)

**Certificate philosophy (as throughout this project).** `NumRep`'s denominator/numerator data and
the prime-list magnitude bound (`hbound`) are hypotheses, supplied by whoever generates the
concrete numerator arrays and prime list, not derived from an existence theorem — matching
`NTTPrimeCert`'s own philosophy in `ExactConvolutionCRT.lean`.

**Explicitly out of scope for this file (follow-up work, not attempted here):**
  - **Deriving concrete `NumRep`s from concrete rational histograms** (e.g. extracting a common
    denominator via `Rat.den`/LCM from an arbitrary `ℕ → ℚ` function) — this file takes the
    numerator/denominator representation as certified input data, exactly as `NTTPrimeCert` takes
    its prime/root data, rather than deriving one from scratch.
-/
import Mathlib
import SteinGate.Numerics.ExactConvolutionCRT
import SteinGate.Numerics.WeightedChiSquareConvolutionTail

open scoped Function

namespace SteinGate

/-! ## Step 1: common-denominator numerator arrays -/

/-- A numerator/denominator representation of a `ℕ → ℚ` function's values on `[0, N)`:
`f j = num j / D` for `j < N`, for a shared positive denominator `D`. Supplied as certified data
(not derived from `f`) — the certificate generator that produces a histogram/accumulator's exact
rational values in the first place is expected to already know a common denominator for them. -/
structure NumRep (N : ℕ) (f : ℕ → ℚ) where
  D : ℕ
  hD : 0 < D
  num : Fin N → ℕ
  heq : ∀ j : Fin N, f j.val = (num j : ℚ) / D

/-! ## Step 2: the upper (`foldFhiQ`) and shifted-lower (`foldFloQ`) convolution identities -/

/-- Shift a length-`N` numerator array to length `N+1`, prepending a `0` — matches
`foldFloQ`'s off-by-one accumulator access `Flo (k - j - 1)` (valid exactly when `j + 1 ≤ k`,
i.e. the shifted index `k - j ≥ 1`; the shift's `0` at index `0` absorbs the vacuous `j = k`
case, where the original recursion also contributes nothing). -/
def shiftNum {N : ℕ} (num : Fin N → ℕ) : Fin (N + 1) → ℕ :=
  fun i => if h : i.val = 0 then 0 else num ⟨i.val - 1, by omega⟩

/-- **`foldFhiQ`'s single-step recursion is `natLinConv`.** Given numerator representations of
`p` (the term histogram) and `Fhi` (the running accumulator), the step
`Σⱼ p j · (if j ≤ k then Fhi (k-j) else 0)` is exactly `natLinConv rp.num rFhi.num k`, divided by
the product of the two denominators. -/
theorem fhiStep_numRep {N : ℕ} {p Fhi : ℕ → ℚ} (rp : NumRep N p) (rFhi : NumRep N Fhi)
    (k : ℕ) (hk : k < N) :
    (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
      = (natLinConv rp.num rFhi.num k : ℚ) / (rp.D * rFhi.D) := by
  have hsub : Finset.range (k + 1) ⊆ Finset.range N := Finset.range_subset_range.mpr (by omega)
  have hrange : (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
      = ∑ j ∈ Finset.range (k + 1), p j * Fhi (k - j) := by
    rw [← Finset.sum_subset hsub (f := fun j => p j * (if j ≤ k then Fhi (k - j) else 0))
      (by
        intro j hjN hjk
        simp only [Finset.mem_range, not_lt] at hjk
        have : ¬ j ≤ k := by omega
        simp [this])]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [Nat.lt_succ_iff.mp hj]
  rw [hrange]
  unfold natLinConv
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [dite_eq_left (by omega : j < N), dite_eq_left (by omega : k - j < N)]
  rw [rp.heq ⟨j, by omega⟩, rFhi.heq ⟨k - j, by omega⟩]
  rw [div_mul_div_comm]

/-- **`foldFloQ`'s single-step recursion is `natLinConv` against the shifted accumulator.**
Given numerator representations of `p` and `Flo`, the step
`Σⱼ p j · (if j+1 ≤ k then Flo (k-j-1) else 0)` is exactly `natLinConv rp.num (shiftNum rFlo.num)
k`, divided by the product of the two denominators. -/
theorem floStep_numRep {N : ℕ} {p Flo : ℕ → ℚ} (rp : NumRep N p) (rFlo : NumRep N Flo)
    (k : ℕ) (hk : k < N) :
    (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
      = (natLinConv rp.num (shiftNum rFlo.num) k : ℚ) / (rp.D * rFlo.D) := by
  have hsub : Finset.range k ⊆ Finset.range N := Finset.range_subset_range.mpr (by omega)
  have hrange : (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
      = ∑ j ∈ Finset.range k, p j * Flo (k - j - 1) := by
    rw [← Finset.sum_subset hsub (f := fun j => p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
      (by
        intro j hjN hjk
        simp only [Finset.mem_range, not_lt] at hjk
        have : ¬ j + 1 ≤ k := by omega
        simp [this])]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [show j + 1 ≤ k from hj]
  rw [hrange]
  unfold natLinConv
  rw [Finset.sum_range_succ]
  have hlast : (if hi : k < N then (rp.num ⟨k, hi⟩ : ℕ) else 0) *
      (if hj : k - k < N + 1 then shiftNum rFlo.num ⟨k - k, hj⟩ else 0) = 0 := by
    have hz : shiftNum rFlo.num ⟨k - k, by omega⟩ = 0 := by unfold shiftNum; simp
    simp only [dite_eq_left hk, hz]
    split_ifs <;> ring
  rw [hlast]
  push_cast
  rw [add_zero, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [dite_eq_left (by omega : j < N), dite_eq_left (by omega : k - j < N + 1)]
  have hshift : shiftNum rFlo.num ⟨k - j, by omega⟩ = rFlo.num ⟨k - j - 1, by omega⟩ := by
    unfold shiftNum
    rw [dite_eq_right (by omega : ¬ k - j = 0)]
  rw [hshift]
  rw [rp.heq ⟨j, by omega⟩, rFlo.heq ⟨k - j - 1, by omega⟩]
  rw [div_mul_div_comm]

/-! ## Step 3: denominator/magnitude bounds -/

/-- **Magnitude bound.** If every entry of `A`, `B` is at most `CA`, `CB` respectively, the
`l`-th linear-convolution numerator is at most `(l+1) * CA * CB` — a crude but sufficient bound
for choosing a certified prime list whose product exceeds it. -/
theorem natLinConv_le {n₁ n₂ : ℕ} {A : Fin n₁ → ℕ} {B : Fin n₂ → ℕ} {CA CB : ℕ}
    (hA : ∀ i, A i ≤ CA) (hB : ∀ i, B i ≤ CB) (l : ℕ) :
    natLinConv A B l ≤ (l + 1) * (CA * CB) := by
  unfold natLinConv
  calc ∑ i ∈ Finset.range (l + 1),
        (if hi : i < n₁ then A ⟨i, hi⟩ else 0) * (if hj : l - i < n₂ then B ⟨l - i, hj⟩ else 0)
      ≤ ∑ _i ∈ Finset.range (l + 1), CA * CB := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with h1 h2 h2
        · exact Nat.mul_le_mul (hA _) (hB _)
        · simp
        · simp
        · simp
    _ = (l + 1) * (CA * CB) := by rw [Finset.sum_const, Finset.card_range]; ring

/-- If `f`'s values are all `≤ 1` on `[0, N)` (as every probability/CDF-bracket entry in this
project is), its numerator representation's entries are bounded by the denominator itself. -/
theorem NumRep.num_le {N : ℕ} {f : ℕ → ℚ} (rep : NumRep N f) (hf1 : ∀ j : Fin N, f j.val ≤ 1)
    (i : Fin N) : rep.num i ≤ rep.D := by
  have h := hf1 i
  rw [rep.heq i] at h
  have hDpos : (0 : ℚ) < rep.D := by exact_mod_cast rep.hD
  rw [div_le_one hDpos] at h
  exact_mod_cast h

/-- `shiftNum`'s entries stay bounded by whatever bounds the original array's entries (`0` at
index `0`, a copy of an original entry everywhere else). -/
theorem shiftNum_le {N : ℕ} (num : Fin N → ℕ) (D : ℕ) (h : ∀ i, num i ≤ D) (i : Fin (N + 1)) :
    shiftNum num i ≤ D := by
  unfold shiftNum
  split_ifs with h0
  · omega
  · exact h _

/-! ## Step 4: the actual `foldFloQ`/`foldFhiQ` wiring -/

/-- Bridges `natLinConv` on `Fin n → ℕ` functions to the `List ℕ`/`.getD` form
`ntConvCRT_correct` (`ExactConvolutionCRT.lean`) needs, via `List.ofFn`. -/
theorem natLinConv_ofFn {n₁ n₂ : ℕ} (A : Fin n₁ → ℕ) (B : Fin n₂ → ℕ) (l : ℕ) :
    natLinConv (fun i : Fin (List.ofFn A).length => (List.ofFn A).getD i 0)
        (fun i : Fin (List.ofFn B).length => (List.ofFn B).getD i 0) l
      = natLinConv A B l := by
  have hlA : (List.ofFn A).length = n₁ := List.length_ofFn
  have hlB : (List.ofFn B).length = n₂ := List.length_ofFn
  unfold natLinConv
  apply Finset.sum_congr rfl
  intro i _
  have hAeq : (if h : i < (List.ofFn A).length then (List.ofFn A).getD i 0 else 0)
      = (if h : i < n₁ then A ⟨i, h⟩ else 0) := by
    by_cases h1 : i < n₁
    · rw [dite_eq_left h1, dite_eq_left (hlA.symm ▸ h1),
        List.getD_eq_getElem _ _ (hlA.symm ▸ h1)]
      simp
    · rw [dite_eq_right h1, dite_eq_right (show ¬ i < (List.ofFn A).length by rw [hlA]; exact h1)]
  have hBeq : (if h : l - i < (List.ofFn B).length then (List.ofFn B).getD (l - i) 0 else 0)
      = (if h : l - i < n₂ then B ⟨l - i, h⟩ else 0) := by
    by_cases h2 : l - i < n₂
    · rw [dite_eq_left h2, dite_eq_left (hlB.symm ▸ h2),
        List.getD_eq_getElem _ _ (hlB.symm ▸ h2)]
      simp
    · rw [dite_eq_right h2, dite_eq_right (show ¬ l - i < (List.ofFn B).length by rw [hlB]; exact h2)]
  show (if h : i < (List.ofFn A).length then (List.ofFn A).getD i 0 else 0) *
      (if h : l - i < (List.ofFn B).length then (List.ofFn B).getD (l - i) 0 else 0)
      = (if h : i < n₁ then A ⟨i, h⟩ else 0) * (if h : l - i < n₂ then B ⟨l - i, h⟩ else 0)
  rw [hAeq, hBeq]

/-- **`foldFhiQ`-step wiring — the exact NTT/CRT backend, actually applied.** A single step of
`foldFhiQ`'s recursion, given numerator representations of the term histogram and accumulator and
a certified prime list whose product exceeds the resulting numerator's magnitude, equals
`ntConvCRT`'s output (computed by the certified, executable radix-2 NTT modulo each prime,
CRT-combined) divided by the product of the two denominators — replacing the schoolbook `O(N²)`
sum with the `O(r · 2^s log 2^s)`-per-prime exact backend. -/
theorem fhiStep_ntConvCRT {N s : ℕ} {p Fhi : ℕ → ℚ} (rp : NumRep N p) (rFhi : NumRep N Fhi)
    (certs : List (NTTPrimeCert s))
    (co : (List.finRange certs.length).Pairwise (Nat.Coprime on certModuli certs))
    (hn1 : N ≤ 2 ^ s) (hn2 : N ≤ 2 ^ s) (hpad : N + N ≤ 2 ^ s + 1)
    (k : ℕ) (hk : k < N) (hwrap : k + 1 < N + N)
    (hbound : natLinConv rp.num rFhi.num k < (certs.map (·.p)).prod) :
    (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
      = (ntConvCRT certs co (List.ofFn rp.num) (List.ofFn rFhi.num) k : ℚ) / (rp.D * rFhi.D) := by
  rw [fhiStep_numRep rp rFhi k hk]
  congr 2
  rw [ntConvCRT_correct certs co (List.ofFn rp.num) (List.ofFn rFhi.num)
    (by rw [List.length_ofFn]; exact hn1) (by rw [List.length_ofFn]; exact hn2)
    (by rw [List.length_ofFn, List.length_ofFn]; exact hpad) k
    (by omega) (by rw [List.length_ofFn, List.length_ofFn]; exact hwrap)
    (by rw [natLinConv_ofFn]; exact hbound)]
  rw [natLinConv_ofFn]

/-- **`foldFloQ`-step wiring.** The `foldFloQ` analogue of `fhiStep_ntConvCRT`, against the
*shifted* accumulator numerator array (`shiftNum rFlo.num`, of length `N+1`). -/
theorem floStep_ntConvCRT {N s : ℕ} {p Flo : ℕ → ℚ} (rp : NumRep N p) (rFlo : NumRep N Flo)
    (certs : List (NTTPrimeCert s))
    (co : (List.finRange certs.length).Pairwise (Nat.Coprime on certModuli certs))
    (hn1 : N ≤ 2 ^ s) (hn2 : N + 1 ≤ 2 ^ s) (hpad : N + (N + 1) ≤ 2 ^ s + 1)
    (k : ℕ) (hk : k < N) (hwrap : k + 1 < N + (N + 1))
    (hbound : natLinConv rp.num (shiftNum rFlo.num) k < (certs.map (·.p)).prod) :
    (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
      = (ntConvCRT certs co (List.ofFn rp.num) (List.ofFn (shiftNum rFlo.num)) k : ℚ)
        / (rp.D * rFlo.D) := by
  rw [floStep_numRep rp rFlo k hk]
  congr 2
  rw [ntConvCRT_correct certs co (List.ofFn rp.num) (List.ofFn (shiftNum rFlo.num))
    (by rw [List.length_ofFn]; exact hn1) (by rw [List.length_ofFn]; exact hn2)
    (by rw [List.length_ofFn, List.length_ofFn]; exact hpad) k
    (by omega) (by rw [List.length_ofFn, List.length_ofFn]; exact hwrap)
    (by rw [natLinConv_ofFn]; exact hbound)]
  rw [natLinConv_ofFn]

/-! ## Step 5: the full `r`-term fold, executed by the exact NTT/CRT backend -/

/-- The list of denominator values of a term list's `NumRep`s, multiplied together — the
overall denominator the full `foldFhiQ`/`foldFloQ` acquires after folding every term (each
step multiplies in the current term's denominator). -/
def numRepDenProd {N : ℕ} (terms : List (Σ p : ℕ → ℚ, NumRep N p)) : ℕ :=
  (terms.map (fun t => t.2.D)).prod

/-- The CRT-executed `foldFhiQ` accumulator stack: fold the term numerator arrays left-to-right;
at each step the running array is *replaced* by `ntConvCRT` of the current term's numerator
against the running array (pointwise in the output index), starting from the initial numerator
`num0`. This is a purely natural-number `foldl` — the rational-fold denominator is carried
separately by `foldl_foldFhi_crt`, which shows `num0 = (fun _ => 1)` corresponds to the
real fold's start `1`. -/
def crtFhiNumsFrom {N s : ℕ} (certs : List (NTTPrimeCert s))
    (co : (List.finRange certs.length).Pairwise (Nat.Coprime on certModuli certs))
    (num0 : Fin N → ℕ) (termNums : List (Fin N → ℕ)) : Fin N → ℕ :=
  termNums.foldl (fun acc tNum k' => ntConvCRT certs co (List.ofFn tNum) (List.ofFn acc) k'.val)
    num0

/-- The CRT-executed `foldFloQ` accumulator stack — the `foldFloQ` analogue of `crtFhiNumsFrom`:
each step convolves the term's numerator against the *shifted* running array (`shiftNum`),
matching `floStep_ntConvCRT`'s off-by-one access. -/
def crtFloNumsFrom {N s : ℕ} (certs : List (NTTPrimeCert s))
    (co : (List.finRange certs.length).Pairwise (Nat.Coprime on certModuli certs))
    (num0 : Fin N → ℕ) (termNums : List (Fin N → ℕ)) : Fin N → ℕ :=
  termNums.foldl (fun acc tNum k' =>
      ntConvCRT certs co (List.ofFn tNum) (List.ofFn (shiftNum acc)) k'.val) num0

/-- **The full `foldFhiQ` fold, executed by the exact NTT/CRT backend — induction form.**
Generalizes `fhiStep_ntConvCRT` to the whole `List.foldl` over the term list: the rational
fold is reproduced from the CRT-executed numerator arrays, divided by the product of the
start denominator and every term's denominator. At each step the running accumulator's
numerator array + denominator feed the next step's input — so the denominator grows by one
factor per term, exactly the growth the per-step bound hypothesis `hb` tracks.

The accumulator state is carried *bare* (no `NumRep` wrapper in the induction): `(Fhi,
num0, D0, hF0)` are the start function, its numerator array, its shared denominator, and
the heq, threaded through `ih` so the induction hypothesis is free of `sorry`. `hbStep0`
extracts the step-0 bound by normalizing `(t :: rest).take 0` to `[]` (→ `num0`) via
`List.take_zero`/`List.map_nil`/`crtFhiNumsFrom`, and `hb'` shifts each `hb (i+1)` by the
`cons`/`take_succ_cons`/`getElem_cons_succ` rewrites that line up the `(t :: rest)` indexing
with `rest`. -/
theorem foldl_foldFhi_crt {N s : ℕ} (terms : List (Σ p : ℕ → ℚ, NumRep N p))
    (F0 : ℕ → ℚ) (num0 : Fin N → ℕ) (D0 : ℕ) (hD0 : 0 < D0)
    (hF0 : ∀ j : Fin N, F0 j.val = (num0 j : ℚ) / D0)
    (certs : List (NTTPrimeCert s))
    (co : (List.finRange certs.length).Pairwise (Nat.Coprime on certModuli certs))
    (hn1 : N ≤ 2 ^ s) (hn2 : N ≤ 2 ^ s) (hpad : N + N ≤ 2 ^ s + 1)
    (hb : ∀ (i : ℕ) (hi : i < terms.length) (k : Fin N),
        natLinConv (terms.get ⟨i, hi⟩).2.num
            (crtFhiNumsFrom certs co num0 (terms.take i |>.map (fun t => t.2.num))) k.val
          < (certs.map (·.p)).prod)
    (k : ℕ) (hk : k < N) :
    (terms.foldl (fun Fhi t k' => ∑ j ∈ Finset.range N, t.1 j *
        (if j ≤ k' then Fhi (k' - j) else 0)) F0 k)
      = (((crtFhiNumsFrom certs co num0 (terms.map (fun t => t.2.num))) ⟨k, hk⟩ : ℕ) : ℚ)
        / (D0 * numRepDenProd terms) := by
  revert F0 num0 D0 hD0 hF0
  induction terms with
  | nil =>
    intro F0 num0 D0 hD0 hF0 _hb
    simp [crtFhiNumsFrom, numRepDenProd]
    exact hF0 ⟨k, hk⟩
  | cons t rest ih =>
    intro F0 num0 D0 hD0 hF0 hb
    set F1D : ℕ := t.2.D * D0 with hF1Ddef
    set F1 : ℕ → ℚ :=
        (fun Fhi t k' => ∑ j ∈ Finset.range N, t.1 j * (if j ≤ k' then Fhi (k' - j) else 0)) F0 t
      with hF1def
    set num1 : Fin N → ℕ :=
        (fun k' => ntConvCRT certs co (List.ofFn t.2.num) (List.ofFn num0) k'.val)
      with hnum1def
    have hbStep0 (j : Fin N) :
        natLinConv t.2.num num0 j.val < (certs.map (·.p)).prod := by
      have hb0 := hb 0 (by simp) j
      simp only [List.take_zero, List.map_nil, crtFhiNumsFrom] at hb0
      exact hb0
    have hF1eq : ∀ j : Fin N, F1 j = (num1 j : ℚ) / F1D := by
      intro j
      simp only [hF1def, hnum1def, hF1Ddef]
      rw [Nat.cast_mul]
      exact fhiStep_ntConvCRT t.2 (⟨D0, hD0, num0, hF0⟩ : NumRep N F0) certs co hn1 hn2 hpad
        j.val j.isLt (by omega) (hbStep0 j)
    have hb' : ∀ (i : ℕ) (hi : i < rest.length) (k : Fin N),
        natLinConv (rest.get ⟨i, hi⟩).2.num
            (crtFhiNumsFrom certs co num1 (rest.take i |>.map (fun t => t.2.num))) k.val
          < (certs.map (·.p)).prod := by
      intro i hi k
      have hi' : i + 1 < (t :: rest).length := by
        simpa [List.length_cons] using (Nat.succ_lt_succ hi)
      have hbmain := hb (i + 1) hi' k
      have hpre :
          crtFhiNumsFrom certs co num0 ((t :: rest).take (i + 1) |>.map (fun t => t.2.num))
          = crtFhiNumsFrom certs co num1 (rest.take i |>.map (fun t => t.2.num)) := by
        simp [crtFhiNumsFrom, hnum1def, List.take_succ_cons]
      simp only [hpre] at hbmain
      exact hbmain
    have hnum :
        crtFhiNumsFrom certs co num1 (rest.map (fun t => t.2.num))
        = crtFhiNumsFrom certs co num0 ((t :: rest).map (fun t => t.2.num)) := by
      simp [crtFhiNumsFrom, hnum1def]
    calc
      ((t :: rest).foldl (fun Fhi t k' => ∑ j ∈ Finset.range N, t.1 j *
          (if j ≤ k' then Fhi (k' - j) else 0)) F0 k)
        = rest.foldl (fun Fhi t k' => ∑ j ∈ Finset.range N, t.1 j *
            (if j ≤ k' then Fhi (k' - j) else 0)) F1 k := by
        rw [List.foldl_cons, hF1def]
      _ = (((crtFhiNumsFrom certs co num1 (rest.map (fun t => t.2.num))) ⟨k, hk⟩ : ℕ) : ℚ)
          / (F1D * numRepDenProd rest) := by
        exact ih F1 num1 F1D (mul_pos t.2.hD hD0) hF1eq hb'
      _ = (((crtFhiNumsFrom certs co num0 ((t :: rest).map (fun t => t.2.num))) ⟨k, hk⟩ : ℕ) : ℚ)
          / (D0 * numRepDenProd (t :: rest)) := by
        have hd : F1D * numRepDenProd rest = D0 * numRepDenProd (t :: rest) := by
          simp [hF1Ddef, numRepDenProd, List.map_cons, List.prod_cons]
          ring
        rw [hnum, ← Nat.cast_mul, hd, Nat.cast_mul]

/-- **The full `foldFhiQ` fold, executed by the exact NTT/CRT backend — closed form**
(the `F0 = 1`, `num0 = 1`, `D0 = 1` instantiation of `foldl_foldFhi_crt`). The denominator
collapses to `numRepDenProd terms` since the rational fold starts from the scalar `1`. -/
theorem foldFhiQ_crt {N s : ℕ} (terms : List (Σ p : ℕ → ℚ, NumRep N p))
    (certs : List (NTTPrimeCert s))
    (co : (List.finRange certs.length).Pairwise (Nat.Coprime on certModuli certs))
    (hn1 : N ≤ 2 ^ s) (hn2 : N ≤ 2 ^ s) (hpad : N + N ≤ 2 ^ s + 1)
    (hb : ∀ (i : ℕ) (hi : i < terms.length) (k : Fin N),
        natLinConv (terms.get ⟨i, hi⟩).2.num
            (crtFhiNumsFrom certs co (fun _ => 1) (terms.take i |>.map (fun t => t.2.num))) k.val
          < (certs.map (·.p)).prod)
    (k : ℕ) (hk : k < N) :
    (terms.foldl (fun Fhi t k' => ∑ j ∈ Finset.range N, t.1 j *
        (if j ≤ k' then Fhi (k' - j) else 0)) (fun _ : ℕ => (1 : ℚ)) k)
      = (((crtFhiNumsFrom certs co (fun _ => 1) (terms.map (fun t => t.2.num))) ⟨k, hk⟩ : ℕ) : ℚ)
        / numRepDenProd terms := by
  have hD0 : 0 < (1 : ℕ) := by omega
  have hF0 : ∀ j : Fin N, ((fun _ : ℕ => (1 : ℚ)) j.val) = ((fun _ => 1) j : ℚ) / 1 := by
    intro j; norm_num
  simpa [numRepDenProd, Nat.one_mul] using
    foldl_foldFhi_crt terms (fun _ : ℕ => (1 : ℚ)) (fun _ => 1) 1 hD0 hF0
      certs co hn1 hn2 hpad hb k hk

end SteinGate

