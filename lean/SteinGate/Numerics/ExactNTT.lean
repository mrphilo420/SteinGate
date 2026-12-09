/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Exact number-theoretic transform: core correctness (item 12.20, part 1)

**Plan-id:** SB-P11-GALERKIN-NTT

**Purpose.** `WeightedChiSquareConvolutionTail.lean`'s sequential convolution replaced the
box-tail checker's `m^r` blowup with `O(r·N²)` schoolbook convolution — a large win, but the
r = 32 pilot's `N ≈ 24 000`-cell resolution still needs `O(r·N log N)` to be a realistic
`native_decide`/kernel-reduction target. This file lays the **first, load-bearing piece** of the
exact NTT/CRT backend recorded as follow-up in that file's docstring: the number-theoretic
transform's own correctness, over `ZMod p` for a prime `p` and a supplied root of unity `ω` of
exact order `N`.

**Design choice (certificate philosophy, consistent with the rest of this project).** The pair
`(p, ω)` is not derived by an existence theorem here — it is a hypothesis (`hωN : ω ^ N = 1`,
`hωprim : ∀ d, 0 < d → d < N → ω ^ d ≠ 1`), exactly as `WeightedChiSquareBoxTail.lean`'s weight
brackets and `ConvolutionTailCertificate`'s histograms are hypotheses rather than derived
quantities. An external generator supplies `(p, ω)` (e.g. `p = 2^k·N + 1` for a suitable `k`,
found by search outside Lean); `hωN`/`hωprim` are themselves decidable and cheap to check.

**What this file proves:**
  ✔ `geom_sum_eq_zero_of_pow_eq_one` — orthogonality of roots of unity: `x^N = 1 ∧ x ≠ 1 ⟹
    Σᵢ<ₙ xⁱ = 0`, via `geom_sum_mul` and field cancellation
  ✔ `ntt_orthogonality` — the double-sum identity `Σₖ ω^(jk) ω^(-kl) = N` if `j = l`, `0`
    otherwise, for `j, l < N` — the algebraic heart of Fourier inversion
  ✔ `ntt` / `intt` — the forward/inverse transforms, defined by direct evaluation (matrix-vector
    product form, not yet the recursive radix-2 algorithm)
  ✔ `intt_ntt` — **the core correctness theorem**: `intt ω (ntt ω f) = f`
  ✔ `cyclicConv` / `ntt_cyclicConv` — **the convolution theorem**: the NTT of the cyclic
    convolution `(f ⊛ g) l = Σᵢ f i · g (l - i)` (using `Fin N`'s native modular subtraction) is
    the pointwise product `ntt f · ntt g`; combined with `intt_ntt` this gives the standard
    "transform, multiply, inverse-transform" convolution algorithm's *correctness*
  ✔ `zpad` / `cyclicConv_zpad_eq_linear` — **zero-padding reduces cyclic to linear convolution**:
    if `n₁ + n₂ ≤ N + 1` (no wraparound room), the cyclic convolution of two zero-padded sequences
    equals the ordinary `ℕ`-indexed linear convolution, for every output index

**Explicitly out of scope for this file (recorded as further follow-up):**
  - The **recursive radix-2 (Cooley–Tukey) implementation** that actually realizes `O(N log N)`
    when compiled/executed is not given here; `ntt`/`intt` above are the direct `O(N²)`
    evaluation-form specification, and the convolution/zero-padding theorems are proved against
    that specification, not against a fast implementation. A future file should define the
    recursive algorithm and prove it computes the *same* function as `ntt`/`intt` (by structural
    induction on the splitting) — deliberately kept separate from this file's algebraic
    specification, per design, so a later performance-oriented implementation cannot silently
    change what is being verified.
  - **CRT reconstruction** (combining results mod several primes `p₁, …, p_s` back to an exact
    integer/rational answer) and **wiring into `foldFloQ`/`foldFhiQ`** are separate remaining
    pieces of item 12.20, not attempted here.
-/
import Mathlib

namespace SteinGate

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- **Orthogonality of roots of unity.** If `x ^ N = 1` and `x ≠ 1` in a field, the geometric
sum `Σᵢ<ₙ xⁱ` vanishes. (No primitivity of `x` itself is required — only that it is *some*
`N`-th root of unity other than `1`.) -/
theorem geom_sum_eq_zero_of_pow_eq_one {x : ZMod p} {N : ℕ} (hx1 : x ^ N = 1) (hxne : x ≠ 1) :
    ∑ i ∈ Finset.range N, x ^ i = 0 := by
  have h := geom_sum_mul x N
  rw [hx1, sub_self] at h
  have hne : x - 1 ≠ 0 := sub_ne_zero_of_ne hxne
  exact (mul_eq_zero.mp h).resolve_right hne

section Transform

variable (ω : ZMod p) (N : ℕ) (hωN : ω ^ N = 1)
  (hωprim : ∀ d : ℕ, 0 < d → d < N → ω ^ d ≠ 1)

/-- **The forward transform** (direct `O(N²)` evaluation form): `ntt ω f k = Σⱼ f j · ω^(jk)`. -/
def ntt (f : Fin N → ZMod p) (k : Fin N) : ZMod p :=
  ∑ j : Fin N, f j * ω ^ (j.val * k.val)

/-- **The inverse transform**: `intt ω f l = N⁻¹ · Σ_k f k · ω^(-kl)`, using `ω⁻¹` for the
negative exponent (valid since `ω` is a unit: `ω · ω^(N-1) = ω^N = 1`). -/
def intt (f : Fin N → ZMod p) (l : Fin N) : ZMod p :=
  (N : ZMod p)⁻¹ * ∑ k : Fin N, f k * (ω⁻¹) ^ (k.val * l.val)

include hωN hωprim in
/-- **The key double-sum identity.** For `j l : Fin N`, `Σ_k ω^(jk) · ω⁻¹^(kl) = N` if `j = l`,
and `= 0` otherwise. This is exactly the orthogonality relation underlying Fourier inversion. -/
theorem ntt_orthogonality (j l : Fin N) :
    ∑ k : Fin N, ω ^ (j.val * k.val) * (ω⁻¹) ^ (k.val * l.val)
      = if j = l then (N : ZMod p) else 0 := by
  -- `M := N - 1`, phrased additively (`N = M + 1`) to avoid ever rewriting the numeral `N`
  -- that appears in the *types* of `j, k, l : Fin N` (which breaks `rw`'s motive check).
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos hNpos).symm⟩
  -- `hM ▸ ·` substitutes inside a *standalone* hypothesis's type (no ambient `Fin N`-typed
  -- variable dependency), which typechecks; a plain `rw [hM]`/`rw [← hM]` on a goal that
  -- mentions `↑j`/`↑k`/`↑l` does not, since `j, k, l : Fin N` are already in the local
  -- context and Lean cannot safely generalize `N` past their types.
  have hωN' : ω ^ (M + 1) = 1 := hM ▸ hωN
  have hωunit : ω * ω ^ M = 1 := by rw [← pow_succ']; exact hωN'
  have hωinv : ω⁻¹ = ω ^ M := (eq_inv_of_mul_eq_one_right hωunit).symm
  have hstep : ∀ k : Fin N, ω ^ (j.val * k.val) * (ω⁻¹) ^ (k.val * l.val)
      = ω ^ (j.val * k.val + M * (k.val * l.val)) := by
    intro k
    rw [hωinv, ← pow_mul, ← pow_add]
  simp_rw [hstep]
  by_cases hjl : j = l
  · subst hjl
    have heq : ∀ k : Fin N,
        j.val * k.val + M * (k.val * j.val) = (M + 1) * (k.val * j.val) := by
      intro k; ring
    have hpow1 : ∀ k : Fin N, ω ^ (j.val * k.val + M * (k.val * j.val)) = 1 := by
      intro k
      rw [heq k, pow_mul, hωN', one_pow]
    simp [hpow1]
  · simp only [ite_eq_right hjl]
    have hωne0 : ω ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : N ≠ 0)] at hωN
      exact zero_ne_one hωN
    have hle_case : ∀ a b : ℕ, a < N → b < N → a ≤ b → ω ^ a = ω ^ b → a = b := by
      intro a b ha hb hab hpow
      by_contra hne
      have hb' : b = a + (b - a) := by omega
      rw [hb', pow_add] at hpow
      have hpow' : ω ^ a * 1 = ω ^ a * ω ^ (b - a) := by rw [mul_one]; exact hpow
      have h1 : (1 : ZMod p) = ω ^ (b - a) := mul_left_cancel₀ (pow_ne_zero a hωne0) hpow'
      exact hωprim (b - a) (by omega) (by omega) h1.symm
    have hinj : ∀ a b : ℕ, a < N → b < N → ω ^ a = ω ^ b → a = b := by
      intro a b ha hb hpow
      rcases le_total a b with hab | hab
      · exact hle_case a b ha hb hab hpow
      · exact (hle_case b a hb ha hab hpow.symm).symm
    have hne : ω ^ (j.val + M * l.val) ≠ 1 := by
      intro heq1
      have hidentity : j.val + M * l.val + l.val = j.val + (M + 1) * l.val := by ring
      have hstep2 : ω ^ (j.val + M * l.val) * ω ^ l.val = ω ^ j.val := by
        rw [← pow_add, hidentity, pow_add, pow_mul, hωN', one_pow, mul_one]
      rw [heq1, one_mul] at hstep2
      exact hjl (Fin.ext (hinj j.val l.val j.isLt l.isLt hstep2.symm))
    have hxN' : (ω ^ (j.val + M * l.val)) ^ (M + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hωN', one_pow]
    have hxN : (ω ^ (j.val + M * l.val)) ^ N = 1 := hM.symm ▸ hxN'
    have hfactor : ∀ k : Fin N,
        j.val * k.val + M * (k.val * l.val) = k.val * (j.val + M * l.val) := by
      intro k; ring
    have hcongr : ∑ k : Fin N, ω ^ (j.val * k.val + M * (k.val * l.val))
        = ∑ k : Fin N, (ω ^ (j.val + M * l.val)) ^ k.val := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hfactor k, mul_comm k.val, pow_mul]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun i => (ω ^ (j.val + M * l.val)) ^ i)]
    exact geom_sum_eq_zero_of_pow_eq_one hxN hne

include hωN hωprim in
/-- **The core correctness theorem: `intt` inverts `ntt`.** Requires `(N : ZMod p) ≠ 0` (i.e.
`p ∤ N`), so that the `N⁻¹` normalization in `intt` is genuinely a two-sided inverse. -/
theorem intt_ntt (hNp : (N : ZMod p) ≠ 0) (f : Fin N → ZMod p) :
    intt ω N (ntt ω N f) = f := by
  funext l
  unfold intt ntt
  have hswap : ∑ k : Fin N, (∑ j : Fin N, f j * ω ^ (j.val * k.val)) * (ω⁻¹) ^ (k.val * l.val)
      = ∑ j : Fin N, f j * ∑ k : Fin N, ω ^ (j.val * k.val) * (ω⁻¹) ^ (k.val * l.val) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hswap]
  simp_rw [ntt_orthogonality ω N hωN hωprim, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ l (fun j => f j * (N : ZMod p))]
  simp only [Finset.mem_univ, ite_true]
  rw [mul_comm (f l) (N : ZMod p), ← mul_assoc, inv_mul_cancel₀ hNp, one_mul]

include hωN in
/-- `ω^m` depends only on `m mod N`: the period-`N` reduction used throughout the convolution
argument below. -/
theorem ntt_pow_periodic (a : ℕ) : ω ^ a = ω ^ (a % N) := by
  conv_lhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, hωN, one_pow, one_mul]

/-- **Cyclic convolution** of two length-`N` sequences: `(f ⊛ g) l = Σᵢ f i · g (l - i)`, using
`Fin N`'s native modular subtraction (`Fin.sub`, `(a - b).val = ((N - b.val) + a.val) % N`). -/
def cyclicConv (f g : Fin N → ZMod p) (l : Fin N) : ZMod p :=
  ∑ i : Fin N, f i * g (l - i)

include hωN in
/-- **The convolution theorem.** The NTT of the cyclic convolution is the pointwise product of
the NTTs: `ntt (f ⊛ g) = ntt f · ntt g`. Combined with `intt_ntt`, this gives
`f ⊛ g = intt (fun k => ntt f k * ntt g k)` — the standard "transform, multiply pointwise,
inverse-transform" convolution algorithm, whose *correctness* (not yet its `O(N log N)`
performance — see the module docstring) is now fully certified. -/
theorem ntt_cyclicConv [NeZero N] (f g : Fin N → ZMod p) (k : Fin N) :
    ntt ω N (cyclicConv N f g) k = ntt ω N f k * ntt ω N g k := by
  unfold ntt cyclicConv
  have hdist : ∑ l : Fin N, (∑ i : Fin N, f i * g (l - i)) * ω ^ (l.val * k.val)
      = ∑ i : Fin N, f i * ∑ l : Fin N, g (l - i) * ω ^ (l.val * k.val) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hdist]
  have hcongr_pow : ∀ a b : ℕ, a % N = b % N → ω ^ a = ω ^ b := by
    intro a b hab
    rw [ntt_pow_periodic ω N hωN a, ntt_pow_periodic ω N hωN b, hab]
  have hreindex : ∀ i : Fin N, ∑ l : Fin N, g (l - i) * ω ^ (l.val * k.val)
      = ∑ m : Fin N, g m * ω ^ (m.val * k.val) * ω ^ (i.val * k.val) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.addRight i) (fun l => g (l - i) * ω ^ (l.val * k.val))]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    have hval_congr : ((m + i).val) ≡ (m.val + i.val) [MOD N] := by
      unfold Nat.ModEq; rw [Fin.val_add, Nat.mod_mod]
    have hexp_congr : ((m + i).val * k.val) % N = ((m.val + i.val) * k.val) % N :=
      hval_congr.mul_right k.val
    rw [hcongr_pow _ _ hexp_congr, show (m.val + i.val) * k.val = m.val * k.val + i.val * k.val
      from by ring, pow_add, mul_assoc]
  simp_rw [hreindex, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-! ## Zero-padding: cyclic convolution reduces to linear convolution -/

/-- Embed a length-`n` sequence into a length-`N ≥ n` one by zero-padding. -/
def zpad {n : ℕ} (_hn : n ≤ N) (f : Fin n → ZMod p) : Fin N → ZMod p :=
  fun i => if h : i.val < n then f ⟨i.val, h⟩ else 0

/-- **Zero-padding correctness.** If `f` has length `n₁`, `g` has length `n₂`, and the padded
length `N` is large enough to rule out wraparound (`n₁ + n₂ ≤ N + 1`, i.e. every genuine linear
convolution index `l < n₁ + n₂ - 1` is `< N`), then the cyclic convolution of the zero-padded
sequences at index `l` equals the ordinary **linear** convolution `Σᵢ f i · g (l - i)` (plain
`ℕ`-indexed, no wraparound) for every `l` in that range. The two other potential wraparound
contributions — terms where `i > l.val` (needing `g` at a negative linear index) or where
`l.val - i.val ≥ n₂` (`g` out of its support) — vanish because `zpad` is `0` there. -/
theorem cyclicConv_zpad_eq_linear {n₁ n₂ : ℕ} (hn₁ : n₁ ≤ N) (hn₂ : n₂ ≤ N)
    (hpad : n₁ + n₂ ≤ N + 1)
    (f : Fin n₁ → ZMod p) (g : Fin n₂ → ZMod p) (l : Fin N) (_hl : l.val + 1 < n₁ + n₂) :
    cyclicConv N (zpad N hn₁ f) (zpad N hn₂ g) l
      = ∑ i ∈ Finset.range (l.val + 1),
          (if hi : i < n₁ then f ⟨i, hi⟩ else 0) *
          (if hj : l.val - i < n₂ then g ⟨l.val - i, hj⟩ else 0) := by
  unfold cyclicConv zpad
  set s : Finset (Fin N) := Finset.univ.filter (fun i => i.val ≤ l.val) with hsdef
  have hvanish : ∀ i : Fin N, i ∉ s →
      (if hi : i.val < n₁ then f ⟨i.val, hi⟩ else 0) *
      (if hj : (l - i).val < n₂ then g ⟨(l - i).val, hj⟩ else 0) = 0 := by
    intro i his
    rw [hsdef, Finset.mem_filter] at his
    push Not at his
    have hilt : l.val < i.val := his (Finset.mem_univ i)
    by_cases hi : i.val < n₁
    · have hival_sub : (l - i).val = N - i.val + l.val := by
        rw [Fin.val_sub, Nat.mod_eq_of_lt]
        omega
      have hj_ge : ¬ (l - i).val < n₂ := by
        rw [hival_sub]; omega
      simp [hi, hj_ge]
    · simp [hi]
  have hzero_not : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val ≤ l.val),
      ((if hi : i.val < n₁ then f ⟨i.val, hi⟩ else 0) *
        (if hj : (l - i).val < n₂ then g ⟨(l - i).val, hj⟩ else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_filter] at hi
    have hnotmem : i ∉ s := by
      rw [hsdef, Finset.mem_filter]
      exact fun hc => hi.2 hc.2
    exact hvanish i hnotmem
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val ≤ l.val),
    hzero_not, add_zero, ← hsdef]
  apply Finset.sum_bij' (fun (i : Fin N) (_ : i ∈ s) => i.val)
    (fun (k : ℕ) (hk : k ∈ Finset.range (l.val + 1)) =>
      (⟨k, by have := l.isLt; simp only [Finset.mem_range] at hk; omega⟩ : Fin N))
  case hi =>
    intro i hi
    rw [hsdef, Finset.mem_filter] at hi
    simp only [Finset.mem_range]
    omega
  case hj =>
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [hsdef, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show k ≤ l.val
    omega
  case left_neg => intro i _; rfl
  case right_neg => intro k _; rfl
  case h =>
    intro i hi
    rw [hsdef, Finset.mem_filter] at hi
    have hile : i.val ≤ l.val := hi.2
    have hival_sub : (l - i).val = l.val - i.val := by
      rw [Fin.val_sub]
      have heq : N - i.val + l.val = N + (l.val - i.val) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hival_sub]

end Transform

end SteinGate
