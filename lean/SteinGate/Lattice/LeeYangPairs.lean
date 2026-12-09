/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7, Layer A′ — Lee–Yang magnitude bound for complex conjugate-pair roots

`lean/SteinGate/LeeYang.lean` formalizes LPRS Lemma 3.10 for **real nonnegative
roots** — the independent-occupancy regime, where the Lee–Yang hypothesis is
kernel-provable.  For **dependent** fields (ferromagnetic lattice gases, the
LPRS setting proper) the partition-function zeros are complex: the Lee–Yang
property only puts them in the closed left half-plane `Re λ ≥ 0` (after the
`z ↦ −z` normalization used here), in conjugate pairs, since the PGF has real
coefficients.

A *single* complex factor admits no magnitude bound — writing `λ = a + bi`,
`|λ + e^{it}|²/|λ+1|² = 1 − (2a(1−cos t) − 2b sin t)/|λ+1|²` and the `b sin t`
term is signless.  The correct unit is the **conjugate pair**: the paired
product is `(1−u)² − v²` with `u = 2a(1−cos t)/|λ+1|² ∈ [0,1]` and
`v = 2b sin t/|λ+1|²`, so the signless term only *helps*, and

  `‖(λ+e^{it})(λ̄+e^{it})‖ / |λ+1|² ≤ exp(−(2/π²)·t²·2a/|λ+1|²)`,

each pair contributing `Re λ + Re λ̄ = 2·Re λ` over `|λ+1|²` — exactly the
per-root additive form `W = Σ_j Re λ_j / |λ_j+1|²` of LPRS Lemma 3.10 in full
generality.  This file proves:

* `leeYang_pair_magSq_le` — the per-pair squared-magnitude bound;
* `leeYang_pairs_charFun_magnitude_le` — the product bound over a finite
  family of conjugate pairs;
* `leeYang_mixed_charFun_magnitude_le` — **LPRS Lemma 3.10, general form**:
  real nonnegative roots and conjugate pairs together, with
  `W = Σ_real λ/(λ+1)² + Σ_pairs 2·Re λ/|λ+1|²`;
* `LeeYangPairProperty` + `hmag_of_leeYangPairProperty` — the hypothesis
  interface for a dependent-field law `ν` whose characteristic function
  carries the Lee–Yang factorization, and its projection to the `hmag`
  input of the Layer-B/C machinery (`leeYang_lclt_pointwise_drift_le`,
  `leeYang_sharp_halfline_integral_drift_le_charFun`).

**What stays user-side** (mirroring the `ExpDecayMixing`/Dobrushin
discipline): the Lee–Yang property *itself* for a concrete ferromagnetic
measure — Asano contraction / LPRS §2, the Lee–Yang circle theorem — is the
named published-theorem residual.  Once the user supplies the factorization,
the sharp-rate magnitude input is kernel-checked here, for dependent fields.

**Reference.** Lebowitz, Pittel, Ruelle, Speer (2016), *J. Combin. Theory A*
**141**, 147–183, Lemma 3.10; Lee & Yang (1952), *Phys. Rev.* **87**, 410–419.
-/
import Mathlib
import SteinGate.Lattice.LeeYang

namespace SteinGate

open Real MeasureTheory
open scoped ComplexConjugate

/-! ## The per-pair bound (real arithmetic core) -/

/-- **Per-pair squared-magnitude bound.**  *For `λ = a + bi` with `a ≥ 0` and
`|t| ≤ π`,*
`(|λ+e^{it}|²·|λ̄+e^{it}|²)/|λ+1|⁴ ≤ exp(−(4/π²)·t²·(2a/((a+1)²+b²)))`.
The paired numerator is `(N−2a(1−cos t))² − (2b sin t)²` with
`N = (a+1)²+b²`; dropping the (favorable) sine term and using `1−x ≤ e^{−x}`
twice with the cosine quadratic bound gives the claim. -/
theorem leeYang_pair_magSq_core (a b t : ℝ) (ha : 0 ≤ a) (ht : |t| ≤ π) :
    ((a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t + 2 * b * Real.sin t)
      * (a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t - 2 * b * Real.sin t))
      / ((a + 1) ^ 2 + b ^ 2) ^ 2
      ≤ Real.exp (-(4 / π ^ 2) * t ^ 2 * (2 * a / ((a + 1) ^ 2 + b ^ 2))) := by
  set N : ℝ := (a + 1) ^ 2 + b ^ 2 with hN_def
  have hN : (0:ℝ) < N := by positivity
  set u : ℝ := 2 * a * (1 - Real.cos t) / N with hu_def
  have hcos1 : Real.cos t ≤ 1 := Real.cos_le_one t
  have hu0 : 0 ≤ u := by
    apply div_nonneg _ hN.le
    have : 0 ≤ 1 - Real.cos t := by linarith
    positivity
  have hu1 : u ≤ 1 := by
    rw [hu_def, div_le_one hN]
    have h1 : 2 * a * (1 - Real.cos t) ≤ 4 * a := by
      nlinarith [Real.neg_one_le_cos t]
    nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  -- the paired numerator identity and the sine drop
  have hnum : (a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t + 2 * b * Real.sin t)
      * (a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t - 2 * b * Real.sin t)
      = (N - 2 * a * (1 - Real.cos t)) ^ 2 - (2 * b * Real.sin t) ^ 2 := by
    rw [hN_def]; ring
  have hM0 : 0 ≤ N - 2 * a * (1 - Real.cos t) := by
    have := hu1
    rw [hu_def, div_le_one hN] at this
    linarith
  have hstep1 : ((a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t + 2 * b * Real.sin t)
      * (a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t - 2 * b * Real.sin t)) / N ^ 2
      ≤ (1 - u) ^ 2 := by
    rw [hnum, hu_def]
    have hMN : (N - 2 * a * (1 - Real.cos t)) / N = 1 - 2 * a * (1 - Real.cos t) / N := by
      field_simp
    calc ((N - 2 * a * (1 - Real.cos t)) ^ 2 - (2 * b * Real.sin t) ^ 2) / N ^ 2
        ≤ (N - 2 * a * (1 - Real.cos t)) ^ 2 / N ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg (2 * b * Real.sin t)]
      _ = ((N - 2 * a * (1 - Real.cos t)) / N) ^ 2 := by
          rw [div_pow]
      _ = (1 - 2 * a * (1 - Real.cos t) / N) ^ 2 := by rw [hMN]
  -- (1−u)² ≤ exp(−2u)
  have hstep2 : (1 - u) ^ 2 ≤ Real.exp (-(2 * u)) := by
    have h1 : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u)
      linarith
    have h2 : (1 - u) ^ 2 ≤ (Real.exp (-u)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    calc (1 - u) ^ 2 ≤ (Real.exp (-u)) ^ 2 := h2
      _ = Real.exp (-(2 * u)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  -- −2u ≤ the stated exponent, via the cosine quadratic bound
  have hstep3 : -(2 * u) ≤ -(4 / π ^ 2) * t ^ 2 * (2 * a / N) := by
    have hcos := cos_quad_bound t ht
    have hquad : (2 / π ^ 2) * t ^ 2 * (2 * a) ≤ 2 * a * (1 - Real.cos t) := by
      nlinarith [mul_le_mul_of_nonneg_left hcos (by linarith : (0:ℝ) ≤ 2 * a)]
    have : (2 / π ^ 2) * t ^ 2 * (2 * a) / N ≤ u := by
      rw [hu_def]
      exact div_le_div_of_nonneg_right hquad hN.le
    have hgoal : (4 / π ^ 2) * t ^ 2 * (2 * a / N) = 2 * ((2 / π ^ 2) * t ^ 2 * (2 * a) / N) := by
      field_simp
      ring
    nlinarith [this]
  calc ((a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t + 2 * b * Real.sin t)
      * (a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t - 2 * b * Real.sin t)) / N ^ 2
      ≤ (1 - u) ^ 2 := hstep1
    _ ≤ Real.exp (-(2 * u)) := hstep2
    _ ≤ Real.exp (-(4 / π ^ 2) * t ^ 2 * (2 * a / N)) := Real.exp_le_exp.mpr hstep3

/-! ## normSq computations for the pair factors -/

/-- `|λ + e^{it}|² = a² + b² + 1 + 2a·cos t + 2b·sin t` for `λ = a + bi`. -/
lemma normSq_add_exp (a b t : ℝ) :
    Complex.normSq (((a : ℂ) + (b : ℂ) * Complex.I) + Complex.exp (t * Complex.I))
      = a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t + 2 * b * Real.sin t := by
  have hz : ((a : ℂ) + (b : ℂ) * Complex.I) + Complex.exp (t * Complex.I)
      = ((a + Real.cos t : ℝ) : ℂ) + ((b + Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hz, Complex.normSq_add_mul_I]
  linear_combination Real.sin_sq_add_cos_sq t

/-- `|λ + 1|² = (a+1)² + b²` for `λ = a + bi`. -/
lemma normSq_add_one (a b : ℝ) :
    Complex.normSq (((a : ℂ) + (b : ℂ) * Complex.I) + 1)
      = (a + 1) ^ 2 + b ^ 2 := by
  have hz : ((a : ℂ) + (b : ℂ) * Complex.I) + 1
      = ((a + 1 : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, Complex.normSq_add_mul_I]

/-- `|λ̄ + e^{it}|² = a² + b² + 1 + 2a·cos t − 2b·sin t` for `λ = a + bi`. -/
lemma normSq_conj_add_exp (a b t : ℝ) :
    Complex.normSq (((a : ℂ) - (b : ℂ) * Complex.I) + Complex.exp (t * Complex.I))
      = a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t - 2 * b * Real.sin t := by
  have hz : ((a : ℂ) - (b : ℂ) * Complex.I) + Complex.exp (t * Complex.I)
      = ((a + Real.cos t : ℝ) : ℂ) + ((Real.sin t - b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hz, Complex.normSq_add_mul_I]
  linear_combination Real.sin_sq_add_cos_sq t

/-- `|λ̄ + 1|² = (a+1)² + b²` for `λ = a + bi`. -/
lemma normSq_conj_add_one (a b : ℝ) :
    Complex.normSq (((a : ℂ) - (b : ℂ) * Complex.I) + 1)
      = (a + 1) ^ 2 + b ^ 2 := by
  have hz : ((a : ℂ) - (b : ℂ) * Complex.I) + 1
      = ((a + 1 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, Complex.normSq_add_mul_I]
  ring

/-! ## The family bound over conjugate pairs -/

set_option maxHeartbeats 800000 in
/-- **LPRS Lemma 3.10, conjugate-pair form.**  *For complex roots `λ_j`
(`j ∈ s`) with `Re λ_j ≥ 0`, each appearing with its conjugate, and
`|t| ≤ π`:*
`‖∏_j (λ_j+e^{it})(λ̄_j+e^{it}) / ((λ_j+1)(λ̄_j+1))‖
  ≤ exp(−(2/π²)·t²·Σ_j 2·Re λ_j/|λ_j+1|²)`.
Each pair contributes `Re λ_j + Re λ̄_j = 2·Re λ_j` over `|λ_j+1|²` — the
per-root additive `W` of LPRS Lemma 3.10 in full (dependent-field)
generality. -/
theorem leeYang_pairs_charFun_magnitude_le {ι : Type*} (s : Finset ι)
    (lam : ι → ℂ) (hre : ∀ j ∈ s, 0 ≤ (lam j).re) (t : ℝ) (ht : |t| ≤ π) :
    ‖∏ j ∈ s, ((lam j + Complex.exp (t * Complex.I))
        * (conj (lam j) + Complex.exp (t * Complex.I)))
        / ((lam j + 1) * (conj (lam j) + 1))‖
      ≤ Real.exp (-(2 / π ^ 2) * t ^ 2
          * ∑ j ∈ s, 2 * (lam j).re / Complex.normSq (lam j + 1)) := by
  set W := ∑ j ∈ s, 2 * (lam j).re / Complex.normSq (lam j + 1) with hW
  -- per-pair normSq computation
  have hfac : ∀ j ∈ s,
      Complex.normSq (((lam j + Complex.exp (t * Complex.I))
          * (conj (lam j) + Complex.exp (t * Complex.I)))
          / ((lam j + 1) * (conj (lam j) + 1)))
      = (((lam j).re ^ 2 + (lam j).im ^ 2 + 1
            + 2 * (lam j).re * Real.cos t + 2 * (lam j).im * Real.sin t)
          * ((lam j).re ^ 2 + (lam j).im ^ 2 + 1
            + 2 * (lam j).re * Real.cos t - 2 * (lam j).im * Real.sin t))
          / (((lam j).re + 1) ^ 2 + (lam j).im ^ 2) ^ 2 := by
    intro j _
    set a := (lam j).re
    set b := (lam j).im
    have hlam_eq : lam j = (a : ℂ) + (b : ℂ) * Complex.I :=
      (Complex.re_add_im (lam j)).symm
    have hconj_eq : conj (lam j) = (a : ℂ) - (b : ℂ) * Complex.I := by
      rw [hlam_eq]
      simp [Complex.ext_iff]
    rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul,
      hconj_eq, hlam_eq]
    rw [normSq_add_exp a b t, normSq_conj_add_exp a b t,
      normSq_add_one a b, normSq_conj_add_one a b]
    congr 1
    ring
  -- squared-norm product bound
  have habs2 : ‖∏ j ∈ s, ((lam j + Complex.exp (t * Complex.I))
        * (conj (lam j) + Complex.exp (t * Complex.I)))
        / ((lam j + 1) * (conj (lam j) + 1))‖ ^ 2
      = ∏ j ∈ s, (((lam j).re ^ 2 + (lam j).im ^ 2 + 1
            + 2 * (lam j).re * Real.cos t + 2 * (lam j).im * Real.sin t)
          * ((lam j).re ^ 2 + (lam j).im ^ 2 + 1
            + 2 * (lam j).re * Real.cos t - 2 * (lam j).im * Real.sin t))
          / (((lam j).re + 1) ^ 2 + (lam j).im ^ 2) ^ 2 := by
    rw [Complex.sq_norm, map_prod]
    exact Finset.prod_congr rfl hfac
  have hprod : ∏ j ∈ s, (((lam j).re ^ 2 + (lam j).im ^ 2 + 1
            + 2 * (lam j).re * Real.cos t + 2 * (lam j).im * Real.sin t)
          * ((lam j).re ^ 2 + (lam j).im ^ 2 + 1
            + 2 * (lam j).re * Real.cos t - 2 * (lam j).im * Real.sin t))
          / (((lam j).re + 1) ^ 2 + (lam j).im ^ 2) ^ 2
      ≤ Real.exp (-(4 / π ^ 2) * t ^ 2 * W) := by
    rw [hW, show -(4 / π ^ 2) * t ^ 2
          * ∑ j ∈ s, 2 * (lam j).re / Complex.normSq (lam j + 1)
        = ∑ j ∈ s, (-(4 / π ^ 2) * t ^ 2
          * (2 * (lam j).re / Complex.normSq (lam j + 1))) from by
        rw [Finset.mul_sum], Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro j hj
      -- nonnegativity : the numerator is a product of two normSq values
      have hn1 : 0 ≤ (lam j).re ^ 2 + (lam j).im ^ 2 + 1
          + 2 * (lam j).re * Real.cos t + 2 * (lam j).im * Real.sin t := by
        rw [← normSq_add_exp (lam j).re (lam j).im t]
        exact Complex.normSq_nonneg _
      have hn2 : 0 ≤ (lam j).re ^ 2 + (lam j).im ^ 2 + 1
          + 2 * (lam j).re * Real.cos t - 2 * (lam j).im * Real.sin t := by
        rw [← normSq_conj_add_exp (lam j).re (lam j).im t]
        exact Complex.normSq_nonneg _
      positivity
    · intro j hj
      have hcore := leeYang_pair_magSq_core (lam j).re (lam j).im t
        (hre j hj) ht
      have hNeq : Complex.normSq (lam j + 1)
          = ((lam j).re + 1) ^ 2 + (lam j).im ^ 2 := by
        have hlam_eq : lam j = ((lam j).re : ℂ) + ((lam j).im : ℂ) * Complex.I :=
          (Complex.re_add_im (lam j)).symm
        rw [hlam_eq, normSq_add_one]
        simp
      rw [hNeq]
      exact hcore
  -- take square roots
  have hexp2 : (Real.exp (-(2 / π ^ 2) * t ^ 2 * W)) ^ 2
      = Real.exp (-(4 / π ^ 2) * t ^ 2 * W) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hsq : ‖∏ j ∈ s, ((lam j + Complex.exp (t * Complex.I))
        * (conj (lam j) + Complex.exp (t * Complex.I)))
        / ((lam j + 1) * (conj (lam j) + 1))‖ ^ 2
      ≤ (Real.exp (-(2 / π ^ 2) * t ^ 2 * W)) ^ 2 := by
    rw [habs2, hexp2]
    exact hprod
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at h1

/-! ## The general mixed form (real roots + conjugate pairs) -/

/-- **LPRS Lemma 3.10, general form.**  *A characteristic function that
factors as a product over real nonnegative roots `μ_i` (`i ∈ sr`) and
conjugate pairs `λ_j, λ̄_j` (`j ∈ sc`, `Re λ_j ≥ 0`) satisfies, for
`|t| ≤ π`,* `‖φ(t)‖ ≤ exp(−(2/π²)·t²·W)` *with the additive*
`W = Σ_i μ_i/(μ_i+1)² + Σ_j 2·Re λ_j/|λ_j+1|²`.
This is the dependent-field magnitude input: for ferromagnetic lattice-gas
measures the factorization is the Lee–Yang theorem (LPRS §2, Asano
contraction), and every root of the real-coefficient PGF is either real
nonnegative or a member of such a conjugate pair. -/
theorem leeYang_mixed_charFun_magnitude_le {ι κ : Type*}
    (sr : Finset ι) (mu : ι → ℝ) (hmu : ∀ i ∈ sr, 0 ≤ mu i)
    (sc : Finset κ) (lam : κ → ℂ) (hre : ∀ j ∈ sc, 0 ≤ (lam j).re)
    (t : ℝ) (ht : |t| ≤ π) :
    ‖(∏ i ∈ sr, ((mu i : ℂ) + Complex.exp (t * Complex.I)) / ((mu i : ℂ) + 1))
      * ∏ j ∈ sc, ((lam j + Complex.exp (t * Complex.I))
          * (conj (lam j) + Complex.exp (t * Complex.I)))
          / ((lam j + 1) * (conj (lam j) + 1))‖
      ≤ Real.exp (-(2 / π ^ 2) * t ^ 2
          * ((∑ i ∈ sr, mu i / (mu i + 1) ^ 2)
            + ∑ j ∈ sc, 2 * (lam j).re / Complex.normSq (lam j + 1))) := by
  rw [norm_mul]
  have h1 := leeYang_charFun_magnitude_le sr mu hmu t ht
  have h2 := leeYang_pairs_charFun_magnitude_le sc lam hre t ht
  calc ‖∏ i ∈ sr, ((mu i : ℂ) + Complex.exp (t * Complex.I)) / ((mu i : ℂ) + 1)‖
        * ‖∏ j ∈ sc, ((lam j + Complex.exp (t * Complex.I))
            * (conj (lam j) + Complex.exp (t * Complex.I)))
            / ((lam j + 1) * (conj (lam j) + 1))‖
      ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ i ∈ sr, mu i / (mu i + 1) ^ 2)
        * Real.exp (-(2 / π ^ 2) * t ^ 2
            * ∑ j ∈ sc, 2 * (lam j).re / Complex.normSq (lam j + 1)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (-(2 / π ^ 2) * t ^ 2
          * ((∑ i ∈ sr, mu i / (mu i + 1) ^ 2)
            + ∑ j ∈ sc, 2 * (lam j).re / Complex.normSq (lam j + 1))) := by
        rw [← Real.exp_add]; ring_nf

/-! ## The dependent-field hypothesis interface -/

/-- **Lee–Yang property for a dependent-field law** (hypothesis interface,
mirroring the `ExpDecayMixing`/Dobrushin discipline).  The user supplies the
Lee–Yang factorization of the characteristic function of `ν` — real
nonnegative roots plus conjugate pairs with nonnegative real part — as
established for ferromagnetic lattice-gas measures by the Lee–Yang theorem
(LPRS 2016 §2; Lee–Yang 1952; Asano contraction).  The proof of the Lee–Yang
theorem itself is *not* formalized: it lives in the user's application. -/
structure LeeYangPairProperty (ν : Measure ℝ) where
  /-- Number of real roots. -/
  nr : ℕ
  /-- The real roots. -/
  mu : Fin nr → ℝ
  /-- Real roots are nonnegative. -/
  mu_nonneg : ∀ i, 0 ≤ mu i
  /-- Number of conjugate pairs. -/
  nc : ℕ
  /-- One representative per conjugate pair. -/
  lam : Fin nc → ℂ
  /-- Pair representatives lie in the closed right half-plane
  (Lee–Yang property after the sign normalization). -/
  lam_re_nonneg : ∀ j, 0 ≤ (lam j).re
  /-- **The Lee–Yang factorization** (the user's Lee–Yang theorem): the
  characteristic function of `ν` is the normalized root product. -/
  factorization : ∀ t : ℝ,
    charFun ν t
      = (∏ i, ((mu i : ℂ) + Complex.exp (t * Complex.I)) / ((mu i : ℂ) + 1))
        * ∏ j, ((lam j + Complex.exp (t * Complex.I))
            * (conj (lam j) + Complex.exp (t * Complex.I)))
            / ((lam j + 1) * (conj (lam j) + 1))

namespace LeeYangPairProperty

variable {ν : Measure ℝ} (h : LeeYangPairProperty ν)

/-- The variance-like constant `W` of the factorization. -/
noncomputable def W : ℝ :=
  (∑ i, h.mu i / (h.mu i + 1) ^ 2)
    + ∑ j, 2 * (h.lam j).re / Complex.normSq (h.lam j + 1)

/-- **Projection: the `hmag` input of the Layer-B/C machinery.**  *A law with
the Lee–Yang factorization satisfies the CF-magnitude decay*
`‖charFun ν t‖ ≤ exp(−(2/π²)·t²·W)` *on `(0, π]`* — the exact hypothesis
consumed by `Stein.leeYang_sharp_halfline_integral_drift_le_charFun` and
`Stein.leeYang_lclt_pointwise_drift_le`, now available for **dependent**
occupancy fields. -/
theorem hmag : ∀ t ∈ Set.Ioc (0 : ℝ) π,
    ‖charFun ν t‖ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * h.W) := by
  intro t htmem
  have ht : |t| ≤ π := by
    rw [abs_of_pos htmem.1]
    exact htmem.2
  rw [h.factorization t]
  exact leeYang_mixed_charFun_magnitude_le Finset.univ h.mu
    (fun i _ => h.mu_nonneg i) Finset.univ h.lam
    (fun j _ => h.lam_re_nonneg j) t ht

end LeeYangPairProperty

end SteinGate
