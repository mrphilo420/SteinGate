/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.Lattice.LeeYang
import SteinGate.Lattice.LeeYangIID
import SteinGate.Lattice.LeeYangRecentered

/-!
# Obligation #7, Layer C — the drifted cubic center envelope `henv` (LPRS Lemma 3.11), CLOSED

This file proves the cubic Gaussian-weighted center envelope
`‖charFun ν t − ĝ_{μ,σ}(t)‖ ≤ κ·W·t³·e^{−(cW)t²}` for the iid occupancy law
(`henv_iidOccupancyFin`) — formerly the sole remaining input for the unconditional sharp
`|F|⁻¹` iid local-CLT — and chains it through the recentered endpoint
(`lean/SteinGate/LeeYangRecentered.lean`) into the **unconditional capstone**
`iidOccupancy_sharp_lclt` at the end of this file. Obligation #7 is closed in the kernel
for the independent-occupancy regime; only the general (dependent-field) envelope remains
open .

The route is the **symmetric two-sided telescoping** (no complex logarithm). Writing
`charFun ν t = ∏_j a_j`, `a_j = (1−p_j) + p_j e^{it}`, and `ĝ_{μ,σ} = ∏_j g_j`,
`g_j = exp(ip_j t − p_j(1−p_j)t²/2)`, the hybrid expansion gives
`‖∏a_j − ∏g_j‖ ≤ ∑_k (∏_{j<k}‖a_j‖)·‖a_k − g_k‖·(∏_{j>k}‖g_j‖)`. The product of the two one-sided
norm factors recovers the **full** Gaussian envelope (Mathlib's unweighted `dist_prod_prod_le`
loses it, yielding only the `|F|^{−1/3}` rate).

This file starts with the weighted telescoping inequality (`norm_prod_sub_prod_weighted`), the
general algebraic backbone; the per-site norm bounds and the per-site cubic estimate follow.
-/

namespace SteinGate

open Real MeasureTheory
open scoped BigOperators

/-- **Weighted hybrid telescoping for a finite product difference.** *For `a g : ℕ → ℂ` and `n`,*
`‖∏_{i<n} a_i − ∏_{i<n} g_i‖ ≤ ∑_{k<n} (∏_{i<k}‖a_i‖)·‖a_k − g_k‖·(∏_{k<i<n}‖g_i‖)`.

The two-sided weights `∏_{i<k}‖a_i‖` and `∏_{k<i<n}‖g_i‖` are what let the Gaussian envelope be
recovered in the application (the unweighted `dist_prod_prod_le` discards them). *Proof:* induction
on `n` via `X·Y − Z·W = X·(Y−W) + (X−Z)·W` with `X = ∏_{<n}a`, `Y = a n`, `Z = ∏_{<n}g`,
`W = g n`; the first term is the `k = n` summand (`‖∏_{<n}a‖ = ∏_{<n}‖a‖`, empty
`g`-tail), the second feeds the inductive bound an extra `‖g n‖` that extends each
`Ico (k+1) n` product to `Ico (k+1) (n+1)`. -/
theorem norm_prod_sub_prod_weighted (a g : ℕ → ℂ) (n : ℕ) :
    ‖∏ i ∈ Finset.range n, a i - ∏ i ∈ Finset.range n, g i‖
      ≤ ∑ k ∈ Finset.range n,
          (∏ i ∈ Finset.range k, ‖a i‖) * ‖a k - g k‖ * (∏ i ∈ Finset.Ico (k + 1) n, ‖g i‖) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ a, Finset.prod_range_succ g, Finset.sum_range_succ]
    -- X·Y − Z·W = X·(Y−W) + (X−Z)·W,  X=∏a, Y=a n, Z=∏g, W=g n
    have hsplit : (∏ i ∈ Finset.range n, a i) * a n - (∏ i ∈ Finset.range n, g i) * g n
        = (∏ i ∈ Finset.range n, a i) * (a n - g n)
          + ((∏ i ∈ Finset.range n, a i) - ∏ i ∈ Finset.range n, g i) * g n := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hterm1 : ‖(∏ i ∈ Finset.range n, a i) * (a n - g n)‖
        = (∏ i ∈ Finset.range n, ‖a i‖) * ‖a n - g n‖
          * (∏ i ∈ Finset.Ico (n + 1) (n + 1), ‖g i‖) := by
      rw [norm_mul, norm_prod]; simp
    have hterm2 : ‖((∏ i ∈ Finset.range n, a i) - ∏ i ∈ Finset.range n, g i) * g n‖
        ≤ (∑ k ∈ Finset.range n,
            (∏ i ∈ Finset.range k, ‖a i‖) * ‖a k - g k‖ * (∏ i ∈ Finset.Ico (k + 1) n, ‖g i‖))
          * ‖g n‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ih (norm_nonneg _)
    rw [hterm1, add_comm]
    refine add_le_add ?_ (le_refl _)
    -- distribute `‖g n‖` into the sum and extend each `Ico (k+1) n` to `Ico (k+1) (n+1)`
    refine hterm2.trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    rw [Finset.prod_Ico_succ_top hkn]
    ring

/-! ## Per-site factors and their norm bounds (step 2) -/

/-- **Per-site Bernoulli CF factor** `a_j(t) = (1−p) + p·e^{it}` (`charFun ν t = ∏_j a_j`). -/
noncomputable def bernoulliFactor (p t : ℝ) : ℂ :=
  ((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

/-- **Per-site drifted-Gaussian factor** `g_j(t) = exp(i p t − p(1−p)t²/2)` (`ĝ_{μ,σ} = ∏_j g_j`
with `μ = ∑ p_j`, `σ² = ∑ p_j(1−p_j)`). -/
noncomputable def gaussFactor (p t : ℝ) : ℂ :=
  Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I - ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)

/-- `‖g_j(t)‖ = exp(−p(1−p)t²/2)` (the drift is unimodular). -/
lemma norm_gaussFactor (p t : ℝ) :
    ‖gaussFactor p t‖ = Real.exp (-(p * (1 - p)) * t ^ 2 / 2) := by
  rw [gaussFactor, Complex.norm_exp]
  congr 1
  rw [show (p : ℂ) * (t : ℂ) * Complex.I - ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2
      = ((p * t : ℝ) : ℂ) * Complex.I + (((-(p * (1 - p)) * t ^ 2 / 2 : ℝ)) : ℂ) by
        push_cast; ring]
  rw [Complex.add_re, Complex.ofReal_re]
  simp

/-- `Complex.normSq (a_j(t)) = 1 − 2p(1−p)(1−cos t)`. -/
lemma normSq_bernoulliFactor (p t : ℝ) :
    Complex.normSq (bernoulliFactor p t) = 1 - 2 * (p * (1 - p)) * (1 - Real.cos t) := by
  have hz : bernoulliFactor p t
      = ((1 - p + p * Real.cos t : ℝ) : ℂ) + ((p * Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [bernoulliFactor, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hz, Complex.normSq_add_mul_I]
  linear_combination (p ^ 2) * Real.sin_sq_add_cos_sq t

/-- **Per-site Bernoulli factor magnitude bound** `‖a_j(t)‖ ≤ exp(−(2/π²)p(1−p)t²)` on `[−π,π]`.
*Proof:* `‖a_j‖² = 1 − 2p(1−p)(1−cos t) ≤ exp(−2p(1−p)(1−cos t))` (`1−x ≤ e^{−x}`), and
`1−cos t ≥ (2/π²)t²` (`cos_quad_bound`); take square roots. -/
lemma norm_bernoulliFactor_le (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ π) :
    ‖bernoulliFactor p t‖ ≤ Real.exp (-(2 / π ^ 2) * (p * (1 - p)) * t ^ 2) := by
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hcos := cos_quad_bound t ht
  set R := Real.exp (-(p * (1 - p)) * ((2 / π ^ 2) * t ^ 2)) with hR
  have hRpos : 0 < R := Real.exp_pos _
  have hsq : ‖bernoulliFactor p t‖ ^ 2 ≤ R ^ 2 := by
    rw [Complex.sq_norm, normSq_bernoulliFactor, hR, ← Real.exp_nat_mul]
    have hexp : 1 - 2 * (p * (1 - p)) * (1 - Real.cos t)
        ≤ Real.exp (-(2 * (p * (1 - p)) * (1 - Real.cos t))) := by
      have h := Real.add_one_le_exp (-(2 * (p * (1 - p)) * (1 - Real.cos t)))
      linarith [h]
    refine hexp.trans (Real.exp_le_exp.mpr ?_)
    have hmono : (2 / π ^ 2) * t ^ 2 ≤ 1 - Real.cos t := hcos
    nlinarith [hmono, hpp]
  have hnn : (0 : ℝ) ≤ ‖bernoulliFactor p t‖ := norm_nonneg _
  calc ‖bernoulliFactor p t‖ = Real.sqrt (‖bernoulliFactor p t‖ ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hsq
    _ = R := Real.sqrt_sq hRpos.le
    _ = Real.exp (-(2 / π ^ 2) * (p * (1 - p)) * t ^ 2) := by rw [hR]; ring_nf

/-- `charFun (iidOccupancyLaw p) t = ∏_i a_i(t)` — restating `iidOccupancyLaw_charFun` with the
named per-site factor. -/
lemma charFun_eq_prod_bernoulliFactor {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (t : ℝ) :
    charFun (iidOccupancyLaw p) t = ∏ i, bernoulliFactor (p i) t := by
  rw [iidOccupancyLaw_charFun p hp0 hp1 t]
  simp only [bernoulliFactor]

/-- `driftedGaussianCharFun (∑ p_i) (√(∑ p_i(1−p_i))) t = ∏_i g_i(t)` — the per-site Gaussian
factors multiply to the drifted Gaussian CF with `μ = ∑ p_i`, `σ² = ∑ p_i(1−p_i)`. -/
lemma driftedGaussianCharFun_eq_prod_gaussFactor {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (t : ℝ) :
    driftedGaussianCharFun (∑ i, p i) (Real.sqrt (∑ i, p i * (1 - p i))) t
      = ∏ i, gaussFactor (p i) t := by
  have hSnn : 0 ≤ ∑ i, p i * (1 - p i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (by linarith [hp1 i])
  rw [driftedGaussianCharFun]
  simp only [gaussFactor]
  rw [← Complex.exp_sum]
  congr 1
  rw [show ((Real.sqrt (∑ i, p i * (1 - p i)) : ℝ) : ℂ) ^ 2 = ((∑ i, p i * (1 - p i) : ℝ) : ℂ) by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hSnn]]
  push_cast
  simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]

/-! ## Per-site cubic estimate (step 4 — the analytic crux) -/

/-- `‖((r : ℝ) : ℂ)‖ = |r|`. -/
lemma cnorm_ofReal (r : ℝ) : ‖((r : ℝ) : ℂ)‖ = |r| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- `∑_{m<3} z^m/m! = 1 + z + z²/2`. -/
lemma sum_range_three_div_factorial (z : ℂ) :
    ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + z + z ^ 2 / 2 := by
  simp [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1200000 in
-- The `nlinarith`/`field_simp` chain below on the cubic remainder bound needs more
-- than the default heartbeat budget to close.
/-- **Per-site cubic estimate (sharp `p(1−p)`-coefficient form).** *For `0 ≤ p ≤ 1` and `|t| ≤ 1`,*
`‖a_p(t) − g_p(t)‖ ≤ p(1−p)·|t|³`. *Proof:* factor `a_p − g_p = e^{ipt}·B` with the **centered**
bracket `B = (1−p)e^{−ipt} + p·e^{i(1−p)t} − e^{−p(1−p)t²/2}` (`‖a_p − g_p‖ = ‖B‖` since
`e^{ipt}` is unimodular). `B` vanishes at `p = 0, 1`, and
`B = (1−p)·rem₁ + p·rem₂ − (e^{−s}−1+s)`, `s = p(1−p)t²/2`, where
`rem₁ = e^{−ipt} − (1−ipt+(−ipt)²/2)`, `rem₂ = e^{i(1−p)t} − (…)` are 2nd-order exp
remainders (the two matched quadratics sum to `1−s`). Every piece carries the `p(1−p)` factor:
`(1−p)‖rem₁‖ ≤ (1−p)p³|t|³/3 ≤ p(1−p)|t|³/3`, symmetrically `p‖rem₂‖ ≤ p(1−p)|t|³/3`, and
`|e^{−s}−1+s| ≤ (3/4)s² ≤ 3p(1−p)|t|³/64`. Total `≤ p(1−p)|t|³`. This drops the `μ ≤ M·W` side
condition (the crude `3p|t|³` form summed to `μ = ∑p_k`; this sums to `W = ∑p_k(1−p_k)`). -/
lemma norm_bernoulliFactor_sub_gaussFactor_le (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : |t| ≤ 1) :
    ‖bernoulliFactor p t - gaussFactor p t‖ ≤ p * (1 - p) * |t| ^ 3 := by
  have htnn : (0 : ℝ) ≤ |t| := abs_nonneg t
  have h1p : (0 : ℝ) ≤ 1 - p := by linarith
  have hpp : (0 : ℝ) ≤ p * (1 - p) := mul_nonneg hp0 h1p
  have hpp4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have ht2le1 : t ^ 2 ≤ 1 := by nlinarith [ht, htnn, sq_abs t]
  have ht4le3 : |t| ^ 4 ≤ |t| ^ 3 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; nlinarith [pow_nonneg htnn 3, ht]
  have hp3 : p ^ 3 ≤ p := by nlinarith [hp0, hp1, sq_nonneg p]
  have h1p3 : (1 - p) ^ 3 ≤ 1 - p := by nlinarith [h1p, hp1, sq_nonneg (1 - p)]
  set s : ℝ := p * (1 - p) * t ^ 2 / 2 with hs
  have hsnn : 0 ≤ s := by rw [hs]; positivity
  have hsle1 : s ≤ 1 := by
    rw [hs]; nlinarith [mul_le_mul_of_nonneg_right hpp4 (sq_nonneg t), ht2le1, hpp]
  set x1 : ℂ := (↑(-(p * t)) : ℂ) * Complex.I with hx1
  set x2 : ℂ := (↑((1 - p) * t) : ℂ) * Complex.I with hx2
  set B : ℂ := (↑(1 - p) : ℂ) * Complex.exp x1 + (↑p : ℂ) * Complex.exp x2
      - (↑(Real.exp (-s)) : ℂ) with hB
  -- (1) factorization  a − g = e^{ipt}·B  ⟹  ‖a − g‖ = ‖B‖
  have he1 : Complex.exp ((↑(p * t) : ℂ) * Complex.I) * Complex.exp x1 = 1 := by
    rw [hx1, ← Complex.exp_add,
      show (↑(p * t) : ℂ) * Complex.I + (↑(-(p * t)) : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero]
  have he2 : Complex.exp ((↑(p * t) : ℂ) * Complex.I) * Complex.exp x2
      = Complex.exp ((↑t : ℂ) * Complex.I) := by
    rw [hx2, ← Complex.exp_add]; congr 1; push_cast; ring
  have he3 : Complex.exp ((↑(p * t) : ℂ) * Complex.I) * (↑(Real.exp (-s)) : ℂ)
      = gaussFactor p t := by
    rw [gaussFactor, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; rw [hs]; push_cast; ring
  have hfact : bernoulliFactor p t - gaussFactor p t
      = Complex.exp ((↑(p * t) : ℂ) * Complex.I) * B := by
    rw [hB, mul_sub, mul_add,
      show Complex.exp ((↑(p * t) : ℂ) * Complex.I) * ((↑(1 - p) : ℂ) * Complex.exp x1)
        = (↑(1 - p) : ℂ) * (Complex.exp ((↑(p * t) : ℂ) * Complex.I) * Complex.exp x1) by ring,
      show Complex.exp ((↑(p * t) : ℂ) * Complex.I) * ((↑p : ℂ) * Complex.exp x2)
        = (↑p : ℂ) * (Complex.exp ((↑(p * t) : ℂ) * Complex.I) * Complex.exp x2) by ring,
      he1, he2, he3, bernoulliFactor]
    ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- (2) B = (1−p)·rem₁ + p·rem₂ − (e^{−s}−1+s)
  have hBre : B = (↑(1 - p) : ℂ) * (Complex.exp x1 - (1 + x1 + x1 ^ 2 / 2))
      + (↑p : ℂ) * (Complex.exp x2 - (1 + x2 + x2 ^ 2 / 2))
      - (↑(Real.exp (-s) - 1 + s) : ℂ) := by
    rw [hB, hx1, hx2, hs]; push_cast
    simp only [mul_pow, Complex.I_sq]
    ring
  rw [hBre]
  -- (3) per-piece norm bounds
  have hx1n : ‖x1‖ = p * |t| := by
    rw [hx1, norm_mul, Complex.norm_I, mul_one, cnorm_ofReal, abs_neg, abs_mul, abs_of_nonneg hp0]
  have hx2n : ‖x2‖ = (1 - p) * |t| := by
    rw [hx2, norm_mul, Complex.norm_I, mul_one, cnorm_ofReal, abs_mul, abs_of_nonneg h1p]
  have hrem1 : ‖Complex.exp x1 - (1 + x1 + x1 ^ 2 / 2)‖ ≤ (p * |t|) ^ 3 / 3 := by
    have hle : ‖x1‖ / ((3 : ℕ).succ : ℝ) ≤ 1 / 2 := by
      rw [hx1n, show ((3 : ℕ).succ : ℝ) = 4 by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
      nlinarith [ht, htnn, hp0, hp1]
    have h := Complex.exp_bound' (x := x1) (n := 3) hle
    rw [sum_range_three_div_factorial] at h
    refine h.trans (le_of_eq ?_)
    rw [hx1n, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]]; ring
  have hrem2 : ‖Complex.exp x2 - (1 + x2 + x2 ^ 2 / 2)‖ ≤ ((1 - p) * |t|) ^ 3 / 3 := by
    have hle : ‖x2‖ / ((3 : ℕ).succ : ℝ) ≤ 1 / 2 := by
      rw [hx2n, show ((3 : ℕ).succ : ℝ) = 4 by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
      nlinarith [ht, htnn, h1p, hp1]
    have h := Complex.exp_bound' (x := x2) (n := 3) hle
    rw [sum_range_three_div_factorial] at h
    refine h.trans (le_of_eq ?_)
    rw [hx2n, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]]; ring
  have hB2 : |Real.exp (-s) - 1 + s| ≤ 3 / 4 * s ^ 2 := by
    have hsle : |(-s : ℝ)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hsnn]; exact hsle1
    have h := Real.exp_bound hsle (n := 2) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 2, (-s) ^ m / ((m).factorial : ℝ) = 1 - s := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one]; ring
    rw [hsum, abs_neg, abs_of_nonneg hsnn] at h
    norm_num [Nat.factorial] at h
    rw [show Real.exp (-s) - 1 + s = Real.exp (-s) - (1 - s) from by ring]
    linarith [h]
  -- (4) combine
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (le_refl _)).trans ?_
  rw [norm_mul, norm_mul, cnorm_ofReal, cnorm_ofReal, abs_of_nonneg h1p, abs_of_nonneg hp0]
  have hb1 : (1 - p) * ‖Complex.exp x1 - (1 + x1 + x1 ^ 2 / 2)‖ ≤ p * (1 - p) * |t| ^ 3 / 3 := by
    have := mul_le_mul_of_nonneg_left hrem1 h1p
    have hpow : (1 - p) * (p * |t|) ^ 3 / 3 ≤ p * (1 - p) * |t| ^ 3 / 3 := by
      have : (1 - p) * (p * |t|) ^ 3 = p ^ 3 * ((1 - p) * |t| ^ 3) := by ring
      nlinarith [hp3, mul_nonneg h1p (pow_nonneg htnn 3), mul_nonneg hpp (pow_nonneg htnn 3), htnn]
    calc (1 - p) * ‖_‖ ≤ (1 - p) * ((p * |t|) ^ 3 / 3) := this
      _ = (1 - p) * (p * |t|) ^ 3 / 3 := by ring
      _ ≤ p * (1 - p) * |t| ^ 3 / 3 := hpow
  have hb2 : p * ‖Complex.exp x2 - (1 + x2 + x2 ^ 2 / 2)‖ ≤ p * (1 - p) * |t| ^ 3 / 3 := by
    have := mul_le_mul_of_nonneg_left hrem2 hp0
    have hpow : p * ((1 - p) * |t|) ^ 3 / 3 ≤ p * (1 - p) * |t| ^ 3 / 3 := by
      have : p * ((1 - p) * |t|) ^ 3 = (1 - p) ^ 3 * (p * |t| ^ 3) := by ring
      nlinarith [h1p3, mul_nonneg hp0 (pow_nonneg htnn 3), mul_nonneg hpp (pow_nonneg htnn 3), htnn]
    calc p * ‖_‖ ≤ p * (((1 - p) * |t|) ^ 3 / 3) := this
      _ = p * ((1 - p) * |t|) ^ 3 / 3 := by ring
      _ ≤ p * (1 - p) * |t| ^ 3 / 3 := hpow
  have hb3 : ‖(↑(Real.exp (-s) - 1 + s) : ℂ)‖ ≤ p * (1 - p) * |t| ^ 3 / 3 := by
    rw [cnorm_ofReal]
    refine hB2.trans ?_
    -- 3/4·s² = 3/16·(p(1−p))²·|t|⁴ ≤ p(1−p)|t|³/3
    have hs2 : s ^ 2 = (p * (1 - p)) ^ 2 * |t| ^ 4 / 4 := by
      rw [hs, show t ^ 2 = |t| ^ 2 from (sq_abs t).symm,
        show |t| ^ 4 = (|t| ^ 2) ^ 2 by rw [show (4:ℕ)=2*2 by rfl, pow_mul]]
      ring
    rw [hs2]
    have hsq : (p * (1 - p)) ^ 2 ≤ (1 / 4) * (p * (1 - p)) := by nlinarith [hpp, hpp4]
    nlinarith [hsq, ht4le3, mul_nonneg hpp (pow_nonneg htnn 4),
      mul_nonneg hpp (pow_nonneg htnn 3), pow_nonneg htnn 4]
  linarith [hb1, hb2, hb3]

/-! ## Envelope assembly (step 3) -/

set_option maxHeartbeats 1600000 in
-- The finite-product telescoping/triangle-inequality assembly over `range n` below
-- needs more than the default heartbeat budget to close.
/-- **Assembled cubic Gaussian envelope over `range n`.** *For per-site occupancies `P k ∈ [0,1]`
and `|t| ≤ 1`,*
`‖∏_{k<n} a_{P_k}(t) − ∏_{k<n} g_{P_k}(t)‖ ≤ 3·e^{1/2}·(∑_{k<n} P_k)·|t|³·e^{−(2/π²)W t²}`,
`W = ∑_{k<n} P_k(1−P_k)`.

Combines `norm_prod_sub_prod_weighted` (two-sided telescoping) with the per-site norm bounds
(`norm_bernoulliFactor_le`, `norm_gaussFactor`) and the per-site cubic
(`norm_bernoulliFactor_sub_gaussFactor_le`). The product of the two one-sided weights recovers the
full envelope: `(∏_{i<k}‖a_i‖)(∏_{i>k}‖g_i‖) ≤ e^{1/2}·e^{−(2/π²)W t²}` because the exponent is
`≥ (2/π²)(W − P_k(1−P_k))t²` (using `2/π² ≤ 1/2`) and `(2/π²)P_k(1−P_k)t² ≤ 1/2`. -/
lemma prod_bernoulli_sub_prod_gauss_le (P : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ P k) (hP1 : ∀ k, P k ≤ 1)
    (t : ℝ) (ht : |t| ≤ 1) (n : ℕ) :
    ‖(∏ k ∈ Finset.range n, bernoulliFactor (P k) t)
        - ∏ k ∈ Finset.range n, gaussFactor (P k) t‖
      ≤ Real.exp (1 / 2) * (∑ k ∈ Finset.range n, P k * (1 - P k)) * |t| ^ 3
        * Real.exp (-(2 / π ^ 2) * (∑ k ∈ Finset.range n, P k * (1 - P k)) * t ^ 2) := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have htpi : |t| ≤ π := le_trans ht (by nlinarith [Real.pi_gt_three])
  have ht2nn : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have ht2le1 : t ^ 2 ≤ 1 := by nlinarith [ht, abs_nonneg t, sq_abs t]
  have hPP : ∀ k, 0 ≤ P k * (1 - P k) := fun k => mul_nonneg (hP0 k) (by linarith [hP1 k])
  have hPP4 : ∀ k, P k * (1 - P k) ≤ 1 / 4 := fun k => by nlinarith [sq_nonneg (P k - 1 / 2)]
  set W := ∑ k ∈ Finset.range n, P k * (1 - P k) with hW
  set E := Real.exp (-(2 / π ^ 2) * W * t ^ 2) with hE
  refine (norm_prod_sub_prod_weighted _ _ n).trans ?_
  have key : ∀ k ∈ Finset.range n,
      (∏ i ∈ Finset.range k, ‖bernoulliFactor (P i) t‖)
          * ‖bernoulliFactor (P k) t - gaussFactor (P k) t‖
          * (∏ i ∈ Finset.Ico (k + 1) n, ‖gaussFactor (P i) t‖)
        ≤ (Real.exp (1 / 2) * |t| ^ 3 * E) * (P k * (1 - P k)) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    -- one-sided norm products
    have ha : (∏ i ∈ Finset.range k, ‖bernoulliFactor (P i) t‖)
        ≤ Real.exp (-(2 / π ^ 2) * (∑ i ∈ Finset.range k, P i * (1 - P i)) * t ^ 2) := by
      rw [show -(2 / π ^ 2) * (∑ i ∈ Finset.range k, P i * (1 - P i)) * t ^ 2
            = ∑ i ∈ Finset.range k, (-(2 / π ^ 2) * (P i * (1 - P i)) * t ^ 2) from by
            rw [Finset.mul_sum, Finset.sum_mul], Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
      exact norm_bernoulliFactor_le (P i) t (hP0 i) (hP1 i) htpi
    have hg : (∏ i ∈ Finset.Ico (k + 1) n, ‖gaussFactor (P i) t‖)
        = Real.exp (-(1 / 2) * (∑ i ∈ Finset.Ico (k + 1) n, P i * (1 - P i)) * t ^ 2) := by
      simp only [norm_gaussFactor]
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    -- envelope: exp(-(2/π²)S< t²)·exp(-(1/2)S> t²) ≤ exp(1/2)·E
    set Sl := ∑ i ∈ Finset.range k, P i * (1 - P i) with hSl
    set Sr := ∑ i ∈ Finset.Ico (k + 1) n, P i * (1 - P i) with hSr
    have hSlnn : 0 ≤ Sl := Finset.sum_nonneg fun i _ => hPP i
    have hSrnn : 0 ≤ Sr := Finset.sum_nonneg fun i _ => hPP i
    have hsplit : W = Sl + P k * (1 - P k) + Sr := by
      rw [hW, hSl, hSr, ← Finset.sum_range_add_sum_Ico _ (le_of_lt hkn),
        Finset.sum_eq_sum_Ico_succ_bot hkn]
      ring
    have henv : Real.exp (-(2 / π ^ 2) * Sl * t ^ 2) * Real.exp (-(1 / 2) * Sr * t ^ 2)
        ≤ Real.exp (1 / 2) * E := by
      rw [← Real.exp_add, hE, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcoef : (2 / π ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < π ^ 2)]; nlinarith [Real.pi_gt_three]
      have h1 : (2 / π ^ 2) * (P k * (1 - P k)) * t ^ 2 ≤ 1 / 2 := by
        have h4 : (4 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < π ^ 2)]
        nlinarith [mul_le_mul_of_nonneg_right (hPP4 k) ht2nn, ht2le1, h4, hPP k, ht2nn]
      have h2 : (2 / π ^ 2) * Sr * t ^ 2 ≤ (1 / 2) * Sr * t ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hSrnn) ht2nn
      have hexp : (2 / π ^ 2) * W * t ^ 2
          = (2 / π ^ 2) * Sl * t ^ 2 + (2 / π ^ 2) * (P k * (1 - P k)) * t ^ 2
            + (2 / π ^ 2) * Sr * t ^ 2 := by rw [hsplit]; ring
      have hbig : -(2 / π ^ 2) * Sl * t ^ 2 + -(1 / 2) * Sr * t ^ 2
          ≤ 1 / 2 + -(2 / π ^ 2) * W * t ^ 2 := by linarith [h1, h2, hexp]
      linarith [hbig]
    calc (∏ i ∈ Finset.range k, ‖bernoulliFactor (P i) t‖)
            * ‖bernoulliFactor (P k) t - gaussFactor (P k) t‖
            * (∏ i ∈ Finset.Ico (k + 1) n, ‖gaussFactor (P i) t‖)
        ≤ Real.exp (-(2 / π ^ 2) * Sl * t ^ 2) * (P k * (1 - P k) * |t| ^ 3)
            * Real.exp (-(1 / 2) * Sr * t ^ 2) := by
          rw [hg]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact mul_le_mul ha
            (norm_bernoulliFactor_sub_gaussFactor_le (P k) t (hP0 k) (hP1 k) ht)
            (norm_nonneg _) (Real.exp_nonneg _)
      _ = (P k * (1 - P k) * |t| ^ 3)
            * (Real.exp (-(2 / π ^ 2) * Sl * t ^ 2) * Real.exp (-(1 / 2) * Sr * t ^ 2)) := by ring
      _ ≤ (P k * (1 - P k) * |t| ^ 3) * (Real.exp (1 / 2) * E) := by
          gcongr
          exact mul_nonneg (hPP k) (pow_nonneg (abs_nonneg t) 3)
      _ = (Real.exp (1 / 2) * |t| ^ 3 * E) * (P k * (1 - P k)) := by ring
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  ring

/-! ## The drifted cubic envelope `henv` for the iid occupancy law -/

/-- `charFun` of the `Fin n`-indexed iid occupancy law as a `range n` product. -/
lemma charFun_iidOccupancyFin_eq_prod_range (P : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ P k) (hP1 : ∀ k, P k ≤ 1)
    (n : ℕ) (t : ℝ) :
    charFun (iidOccupancyLaw (fun i : Fin n => P i.val)) t
      = ∏ k ∈ Finset.range n, bernoulliFactor (P k) t := by
  rw [charFun_eq_prod_bernoulliFactor (fun i : Fin n => P i.val)
      (fun i => hP0 i.val) (fun i => hP1 i.val) t]
  exact Fin.prod_univ_eq_prod_range (fun k => bernoulliFactor (P k) t) n

/-- The drifted Gaussian CF (`μ = ∑ P_k`, `σ² = ∑ P_k(1−P_k)`) as a `range n` product. -/
lemma driftedGaussianCharFun_iidOccupancyFin (P : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ P k) (hP1 : ∀ k, P k ≤ 1)
    (n : ℕ) (t : ℝ) :
    driftedGaussianCharFun (∑ k ∈ Finset.range n, P k)
        (Real.sqrt (∑ k ∈ Finset.range n, P k * (1 - P k))) t
      = ∏ k ∈ Finset.range n, gaussFactor (P k) t := by
  have h1 : (∑ i : Fin n, (fun i : Fin n => P i.val) i) = ∑ k ∈ Finset.range n, P k :=
    Fin.sum_univ_eq_sum_range P n
  have h2 : (∑ i : Fin n, (fun i : Fin n => P i.val) i * (1 - (fun i : Fin n => P i.val) i))
      = ∑ k ∈ Finset.range n, P k * (1 - P k) :=
    Fin.sum_univ_eq_sum_range (fun k => P k * (1 - P k)) n
  rw [← h1, ← h2,
    driftedGaussianCharFun_eq_prod_gaussFactor (fun i : Fin n => P i.val)
      (fun i => hP0 i.val) (fun i => hP1 i.val) t]
  exact Fin.prod_univ_eq_prod_range (fun k => gaussFactor (P k) t) n

/-- **The drifted cubic center envelope `henv` for the iid occupancy law (LPRS Lemma 3.11).**
*For per-site occupancies `P k ∈ [0,1]` (indexed by `Fin n`) and `|t| ≤ 1`,*
`‖charFun ν t − ĝ_{μ,σ}(t)‖ ≤ e^{1/2}·W·|t|³·e^{−(2/π²)W t²}`,
*where `ν = iidOccupancyLaw`, `μ = ∑_k P_k`, `σ² = W = ∑_k P_k(1−P_k)`.*

This discharges the center-envelope hypothesis of
`leeYang_sharp_halfline_integral_drift_le_charFun` (with `c = 2/π²` and cubic
coefficient `e^{1/2}·W`); combined with the magnitude bridge
(`iidOccupancyLaw_hmag`), `IsLatticeMeasure` (`isLatticeMeasure_iidOccupancyLaw`), and
the recentered pointwise endpoint (`leeYang_lclt_pointwise_drift_le`) it yields the
**unconditional sharp `|F|⁻¹`
iid local-CLT with no side condition** — the cubic coefficient is `W` (not `μ`), thanks to the sharp
`p(1−p)` per-site cubic `norm_bernoulliFactor_sub_gaussFactor_le`. -/
lemma henv_iidOccupancyFin (P : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ P k) (hP1 : ∀ k, P k ≤ 1)
    (n : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    ‖charFun (iidOccupancyLaw (fun i : Fin n => P i.val)) t
        - driftedGaussianCharFun (∑ k ∈ Finset.range n, P k)
            (Real.sqrt (∑ k ∈ Finset.range n, P k * (1 - P k))) t‖
      ≤ Real.exp (1 / 2) * (∑ k ∈ Finset.range n, P k * (1 - P k)) * |t| ^ 3
        * Real.exp (-(2 / π ^ 2) * (∑ k ∈ Finset.range n, P k * (1 - P k)) * t ^ 2) := by
  rw [charFun_iidOccupancyFin_eq_prod_range P hP0 hP1 n t,
    driftedGaussianCharFun_iidOccupancyFin P hP0 hP1 n t]
  exact prod_bernoulli_sub_prod_gauss_le P hP0 hP1 t ht n

/-! ## Capstone — the unconditional sharp `|F|⁻¹` iid pointwise local-CLT -/

set_option maxHeartbeats 1600000 in
-- The capstone assembly composes the cubic envelope, the Gaussian tail bound, and the
-- inversion identity in one proof, which needs more than the default heartbeat budget.
/-- **Unconditional sharp `|F|⁻¹` iid pointwise local-CLT (LPRS Theorem 3.7,
independent-occupancy case).** *For strictly-positive occupancies `P k ∈ (0,1]`
(indexed by `Fin n`) with positive total variance `W = ∑_k P_k(1−P_k) > 0`, the
occupation count `X = ∑_k 𝟙{site occupied}` (law `ν`) satisfies, for every integer
`m`,*
```
  |ν{m} − W^{−1/2}(2π)^{−1/2} e^{−(m−μ)²/(2W)}|
    ≤ (1/π)·(e^{1/2}/(2(2/π²)²) + (π−1)π²)/W + (Wπ²)^{−1} e^{−Wπ²/2},   μ = ∑_k P_k.
```
The right side is `O(1/W) = O(1/Var(X)) = O(|F|⁻¹)` — the sharp LPRS rate, **with no
side condition**
(vs. the Stein/α-mixing route's `|F|⁻¹ᐟ⁵⁴`). This is the capstone of the iid Layer-C
programme: it chains the four kernel-closed inputs — the Lee–Yang magnitude
`iidOccupancyLaw_hmag`, integer support
`isLatticeMeasure_iidOccupancyLaw`, the drifted cubic center envelope `henv_iidOccupancyFin` (sharp
`p(1−p)` per-site cubic), and the recentered Fourier-inversion endpoint
`Stein.leeYang_lclt_pointwise_drift_le` — through the drifted half-line assembly
`Stein.leeYang_sharp_halfline_integral_drift_le_charFun` and the `T`-optimization
`leeYang_sharp_rate_bound` (at truncation `T = 1`, Gaussian rate `σ² = W`). -/
theorem iidOccupancy_sharp_lclt (P : ℕ → ℝ) (hP0 : ∀ k, 0 < P k) (hP1 : ∀ k, P k ≤ 1) (n : ℕ)
    (hWpos : 0 < ∑ k ∈ Finset.range n, P k * (1 - P k)) (m : ℤ) :
    |(iidOccupancyLaw (fun i : Fin n => P i.val)).real {(m : ℝ)}
        - (Real.sqrt (∑ k ∈ Finset.range n, P k * (1 - P k)))⁻¹ * (Real.sqrt (2 * π))⁻¹
          * Real.exp (-((m : ℝ) - ∑ k ∈ Finset.range n, P k) ^ 2
              / (2 * ∑ k ∈ Finset.range n, P k * (1 - P k)))|
      ≤ (1 / π) * ((Real.exp (1 / 2) / (2 * (2 / π ^ 2) ^ 2) + (π - 1) * π ^ 2)
            / ∑ k ∈ Finset.range n, P k * (1 - P k))
        + (1 / ((∑ k ∈ Finset.range n, P k * (1 - P k)) * π ^ 2))
          * Real.exp (-((∑ k ∈ Finset.range n, P k * (1 - P k)) * π ^ 2) / 2) := by
  set ν := iidOccupancyLaw (fun i : Fin n => P i.val) with hνdef
  set μ := ∑ k ∈ Finset.range n, P k with hμdef
  set W := ∑ k ∈ Finset.range n, P k * (1 - P k) with hWdef
  set σ := Real.sqrt W with hσdef
  have hπ : 0 < π := Real.pi_pos
  have hπ1 : (1 : ℝ) ≤ π := by nlinarith [Real.pi_gt_three]
  have hσ2 : σ ^ 2 = W := by rw [hσdef]; exact Real.sq_sqrt hWpos.le
  have hσpos : 0 < σ := by rw [hσdef]; exact Real.sqrt_pos.mpr hWpos
  have hcpos : (0 : ℝ) < 2 / π ^ 2 := by positivity
  have hc12 : (2 : ℝ) / π ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < π ^ 2)]; nlinarith [Real.pi_gt_three]
  -- probability measure instance
  haveI hpm : ∀ i, IsProbabilityMeasure (bernoulliReal ((fun j : Fin n => P j.val) i)) :=
    fun i => isProbabilityMeasure_bernoulliReal _ (hP0 i.val).le (hP1 i.val)
  haveI hνprob : IsProbabilityMeasure ν := by
    rw [hνdef, iidOccupancyLaw]
    exact Measure.isProbabilityMeasure_map
      (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).aemeasurable
  -- (a) magnitude hypothesis on (0,π]
  have hmag : ∀ t ∈ Set.Ioc (0 : ℝ) π, ‖charFun ν t‖ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * W) := by
    intro t ht
    have h := iidOccupancyLaw_hmag (fun i : Fin n => P i.val) (fun i => hP0 i.val)
      (fun i => hP1 i.val) t ht
    rwa [Fin.sum_univ_eq_sum_range (fun k => P k * (1 - P k)) n] at h
  -- (b) drifted cubic center envelope on (0,1]
  have henv : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖charFun ν t - driftedGaussianCharFun μ σ t‖
        ≤ Real.exp (1 / 2) * W * t ^ 3 * Real.exp (-((2 / π ^ 2) * W) * t ^ 2) := by
    intro t ht
    have htabs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have h := henv_iidOccupancyFin P (fun k => (hP0 k).le) hP1 n t htabs
    rw [abs_of_pos ht.1,
      show (-(2 / π ^ 2) * W * t ^ 2 : ℝ) = -((2 / π ^ 2) * W) * t ^ 2 from by ring] at h
    exact h
  -- (c) half-line inversion-distance bound, then T-optimization to O(1/W)
  have hhalf := leeYang_sharp_halfline_integral_drift_le_charFun ν μ (Real.exp (1 / 2))
    (2 / π ^ 2) W σ 1 hcpos hWpos (Real.exp_pos _).le hσpos.le (by norm_num) hπ1 hmag henv
  have hrate := leeYang_sharp_rate_bound (Real.exp (1 / 2)) (2 / π ^ 2) W (σ ^ 2 / 2) 1
    hcpos hWpos (Real.exp_pos _).le
    (by rw [hσ2]; nlinarith [mul_le_mul_of_nonneg_right hc12 hWpos.le]) (by norm_num) hπ1
  have hhalf' : (∫ t in Set.Ioc (0 : ℝ) π, ‖charFun ν t - driftedGaussianCharFun μ σ t‖)
      ≤ (Real.exp (1 / 2) / (2 * (2 / π ^ 2) ^ 2) + (π - 1) * π ^ 2) / W := by
    refine (hhalf.trans hrate).trans_eq ?_
    norm_num
  have hBnn : (0 : ℝ) ≤ (Real.exp (1 / 2) / (2 * (2 / π ^ 2) ^ 2) + (π - 1) * π ^ 2) / W := by
    apply div_nonneg _ hWpos.le
    have : (0:ℝ) ≤ (π - 1) * π ^ 2 := by nlinarith [hπ1, hπ]
    positivity
  -- (d) recentered pointwise endpoint
  have hlclt := leeYang_lclt_pointwise_drift_le ν
    (isLatticeMeasure_iidOccupancyLaw (fun i : Fin n => P i.val)
      (fun i => (hP0 i.val).le) (fun i => hP1 i.val)) μ hσpos _ hBnn hhalf' m
  rwa [hσ2] at hlclt

end SteinGate
