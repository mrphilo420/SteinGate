/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7, Layer A — Lee–Yang characteristic-function magnitude bound

Lean 4 formalization of **LPRS Lemma 3.10** (Lebowitz–Pittel–Ruelle–Speer 2016,
*J. Combin. Theory A* **141**, 147–183, "Central limit theorems, Lee–Yang zeros, and
graph-counting polynomials"), the **CF-magnitude decay** that the Stein/α-mixing route of
`lean/SteinGate/BerryEsseen.lean` cannot produce (Stein gives only CF-*distance*).

## The result

For a probability generating function with all roots in the closed left half-plane —
written `P(z) = c·∏_j (z + λ_j)` with `Re λ_j ≥ 0` (the **Lee–Yang property**) — the
characteristic function `φ(t) = P(e^{it})/P(1) = ∏_j (λ_j + e^{it})/(λ_j + 1)` satisfies a
*magnitude* bound, uniform on `[−π, π]`:

    ‖φ(t)‖ ≤ exp(-(2/π²)·t²·W),    W := Σ_j λ_j/(λ_j+1)²   (= Var in the iid case).

We formalize the **real-root case** (`λ_j ∈ ℝ, λ_j ≥ 0`), which is exactly the
independent-occupancy / iid-Bernoulli regime of the SCvM lattice — there `λ_j = (1-p_j)/p_j`
and `W = Σ_j p_j(1-p_j) = Var(X)` (see `leeYang_W_eq_bernoulliVar`). In that regime the
Lee–Yang hypothesis is *kernel-provable* (roots are real, nonnegative), so this lemma
delivers the sharp-rate ingredient unconditionally. The 3-layer plan (this file is Layer A;
Layer B is the LCLT by Fourier inversion, reusing the M5d `latticeInversion`; Layer C is the
iid discharge in `lean/SteinGate/LeeYangIID.lean` + `lean/SteinGate/LeeYangCubic.lean`, closed by
`iidOccupancy_sharp_lclt`) is complete for the independent-occupancy regime. For the
dependent/ferromagnetic-Gibbs case the magnitude mechanism is now kernel-proved in
`lean/SteinGate/LeeYangPairs.lean` (conjugate-pair roots, `leeYang_mixed_charFun_magnitude_le`);
the Lee–Yang property itself for a concrete Gibbs measure stays the user-side residual.

**Keystones.**
- `cos_quad_bound` — `(2/π²)t² ≤ 1 − cos t` on `[−π,π]` (Jordan inequality via
  `mul_abs_le_abs_sin`).
- `leeYang_magSq_le` — the magnitude-*squared* decay `∏ ratio_j ≤ exp(-(4/π²)t² W)` (the
  elementary `1+u ≤ eᵘ` argument of LPRS Lemma 3.10).
- `leeYang_charFun_magnitude_le` — the genuine CF magnitude bound `‖φ(t)‖ ≤ exp(-(2/π²)t² W)`.
- `leeYang_W_eq_bernoulliVar` — the iid bridge: real-nonneg roots + `W = p(1−p)` per site.
-/
import Mathlib
import SteinGate.Lattice.BerryEsseen

namespace SteinGate

open Real MeasureTheory intervalIntegral
open scoped ComplexConjugate

/--
**Quadratic lower bound for `1 − cos`** (Jordan's inequality form). *For `|t| ≤ π`,*
`(2/π²) t² ≤ 1 − cos t`. *Proof:* `1 − cos t = 2 sin²(t/2)` and `|sin(t/2)| ≥ (2/π)|t/2|`
(`Real.mul_abs_le_abs_sin`, valid since `|t/2| ≤ π/2`), so `sin²(t/2) ≥ t²/π²`.
-/
theorem cos_quad_bound (t : ℝ) (ht : |t| ≤ π) : (2 / π ^ 2) * t ^ 2 ≤ 1 - Real.cos t := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hhalf : |t / 2| ≤ π / 2 := by rw [abs_div, abs_two]; linarith
  have hjor : 2 / π * |t / 2| ≤ |Real.sin (t / 2)| := Real.mul_abs_le_abs_sin hhalf
  have hb : |t| / π ≤ |Real.sin (t / 2)| := by
    have hrw : 2 / π * |t / 2| = |t| / π := by rw [abs_div, abs_two]; ring
    linarith [hrw ▸ hjor]
  have hsin2 : t ^ 2 ≤ π ^ 2 * Real.sin (t / 2) ^ 2 := by
    have h0 : (0 : ℝ) ≤ |t| / π := by positivity
    have hsq : (|t| / π) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
      calc (|t| / π) ^ 2 ≤ |Real.sin (t / 2)| ^ 2 := by gcongr
        _ = Real.sin (t / 2) ^ 2 := sq_abs _
    rw [show (|t| / π) ^ 2 = t ^ 2 / π ^ 2 by rw [div_pow, sq_abs],
      div_le_iff₀ (by positivity : (0 : ℝ) < π ^ 2)] at hsq
    linarith [hsq]
  have hnn : (0 : ℝ) ≤ (1 - Real.cos t) / 2 := by have := Real.cos_le_one t; linarith
  have hid : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h2 : Real.sin (t / 2) ^ 2 = (1 - Real.cos t) / 2 := by
      rw [← sq_abs, Real.abs_sin_half, Real.sq_sqrt hnn]
    linarith [h2]
  rw [hid, show (2 : ℝ) / π ^ 2 * t ^ 2 = 2 * t ^ 2 / π ^ 2 by ring,
    div_le_iff₀ (by positivity : (0 : ℝ) < π ^ 2)]
  nlinarith [hsin2]

/--
**LPRS Lemma 3.10, magnitude-squared form (real roots).** *For nonnegative reals
`λ_j` (`j ∈ s`) and `|t| ≤ π`,*
`∏_j (λ_j² + 2λ_j cos t + 1)/(λ_j+1)² ≤ exp(-(4/π²) t² · Σ_j λ_j/(λ_j+1)²)`.

The left side is `‖φ(t)‖²` for the characteristic function `φ(t) = ∏_j (λ_j+e^{it})/(λ_j+1)`
(see `leeYang_charFun_magnitude_le`). *Proof:* each factor equals
`1 − 2λ_j(1−cos t)/(λ_j+1)² ≤ exp(−2λ_j(1−cos t)/(λ_j+1)²)` by `1+u ≤ eᵘ`; summing and
applying `cos_quad_bound` gives the `t²` rate. This is the CF-magnitude decay the
Stein/α-mixing route provably cannot supply (it controls only the distance to the Gaussian
CF, not `‖φ‖` itself). -/
theorem leeYang_magSq_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (hlam : ∀ j ∈ s, 0 ≤ lam j) (t : ℝ) (ht : |t| ≤ π) :
    ∏ j ∈ s, (lam j ^ 2 + 2 * lam j * Real.cos t + 1) / (lam j + 1) ^ 2
      ≤ Real.exp (-(4 / π ^ 2) * t ^ 2 * ∑ j ∈ s, lam j / (lam j + 1) ^ 2) := by
  have hcos := cos_quad_bound t ht
  have hpi2 : (0 : ℝ) < π ^ 2 := by positivity
  have hcos2 : 2 * t ^ 2 ≤ π ^ 2 * (1 - Real.cos t) := by
    have h := hcos; rw [div_mul_eq_mul_div, div_le_iff₀ hpi2] at h; linarith [h]
  rw [show -(4 / π ^ 2) * t ^ 2 * ∑ j ∈ s, lam j / (lam j + 1) ^ 2
        = ∑ j ∈ s, (-(4 / π ^ 2) * t ^ 2 * (lam j / (lam j + 1) ^ 2)) from by
        rw [Finset.mul_sum], Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j hj
    have hlj := hlam j hj
    have hnn : 0 ≤ lam j ^ 2 + 2 * lam j * Real.cos t + 1 := by
      nlinarith [Real.neg_one_le_cos t, hlj, sq_nonneg (lam j - 1),
        mul_nonneg hlj (by linarith [Real.neg_one_le_cos t] : (0 : ℝ) ≤ Real.cos t + 1)]
    exact div_nonneg hnn (by positivity)
  · intro j hj
    have hlj := hlam j hj
    have hden : (0 : ℝ) < (lam j + 1) ^ 2 := by positivity
    have hratio : (lam j ^ 2 + 2 * lam j * Real.cos t + 1) / (lam j + 1) ^ 2
        = 1 + (-(2 * lam j * (1 - Real.cos t))) / (lam j + 1) ^ 2 := by field_simp; ring
    rw [hratio]
    have hub : (-(2 * lam j * (1 - Real.cos t))) / (lam j + 1) ^ 2
        ≤ -(4 / π ^ 2) * t ^ 2 * (lam j / (lam j + 1) ^ 2) := by
      rw [mul_div_assoc']
      gcongr
      rw [show -(4 / π ^ 2) * t ^ 2 * lam j = -(4 * t ^ 2 * lam j) / π ^ 2 by ring,
        le_div_iff₀ hpi2]
      nlinarith [mul_le_mul_of_nonneg_left hcos2 hlj]
    calc 1 + (-(2 * lam j * (1 - Real.cos t))) / (lam j + 1) ^ 2
        = (-(2 * lam j * (1 - Real.cos t))) / (lam j + 1) ^ 2 + 1 := by ring
      _ ≤ Real.exp ((-(2 * lam j * (1 - Real.cos t))) / (lam j + 1) ^ 2) := Real.add_one_le_exp _
      _ ≤ Real.exp (-(4 / π ^ 2) * t ^ 2 * (lam j / (lam j + 1) ^ 2)) := Real.exp_le_exp.mpr hub

/--
**LPRS Lemma 3.10 — Lee–Yang characteristic-function magnitude bound (real roots).**
*For nonnegative reals `λ_j` (`j ∈ s`) and `|t| ≤ π`, the characteristic function*
`φ(t) = ∏_j (λ_j + e^{it})/(λ_j + 1)` *satisfies*
`‖φ(t)‖ ≤ exp(-(2/π²) t² · Σ_j λ_j/(λ_j+1)²)`.

This is the genuine **CF-magnitude decay** required for the sharp local-CLT / `|F|⁻¹` rate
(Layer B), and is exactly the ingredient the Stein/α-mixing endpoint cannot deliver.
*Proof:* `‖φ(t)‖² = ∏_j (λ_j²+2λ_j cos t+1)/(λ_j+1)²` (computing `normSq(λ + e^{it})`), bounded
by `leeYang_magSq_le`; take square roots. -/
theorem leeYang_charFun_magnitude_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (hlam : ∀ j ∈ s, 0 ≤ lam j) (t : ℝ) (ht : |t| ≤ π) :
    ‖∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1)‖
      ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ j ∈ s, lam j / (lam j + 1) ^ 2) := by
  set W := ∑ j ∈ s, lam j / (lam j + 1) ^ 2 with hW
  have hfac : ∀ j ∈ s,
      Complex.normSq (((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1))
        = (lam j ^ 2 + 2 * lam j * Real.cos t + 1) / (lam j + 1) ^ 2 := by
    intro j hj
    have hz : (lam j : ℂ) + Complex.exp (t * Complex.I)
        = ((lam j + Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    rw [Complex.normSq_div, hz, Complex.normSq_add_mul_I,
      show (lam j : ℂ) + 1 = ((lam j + 1 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal,
      pow_two (lam j + 1)]
    congr 1
    linear_combination Real.sin_sq_add_cos_sq t
  have habs2 :
      ‖∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1)‖ ^ 2
        = ∏ j ∈ s, (lam j ^ 2 + 2 * lam j * Real.cos t + 1) / (lam j + 1) ^ 2 := by
    rw [Complex.sq_norm, map_prod]
    exact Finset.prod_congr rfl hfac
  have hexp2 : (Real.exp (-(2 / π ^ 2) * t ^ 2 * W)) ^ 2
      = Real.exp (-(4 / π ^ 2) * t ^ 2 * W) := by rw [← Real.exp_nat_mul]; ring_nf
  have hsq :
      ‖∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1)‖ ^ 2
        ≤ (Real.exp (-(2 / π ^ 2) * t ^ 2 * W)) ^ 2 := by
    rw [habs2, hexp2]; exact leeYang_magSq_le s lam hlam t ht
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at h1

/--
**iid bridge: Bernoulli occupancy satisfies the Lee–Yang hypothesis with `W = Var`.**
*For an occupancy probability `p ∈ (0, 1]`, the root `λ := (1-p)/p` is real and nonnegative,
and its variance contribution is `λ/(λ+1)² = p(1-p)`.*

Consequently, for independent occupancy the SCvM count `X = Σ_t 𝟙{t occupied}` has generating
function `∏_t (1-p_t + p_t z) = ∏_t p_t·(z + λ_t)` with real nonnegative `λ_t`, so the Lee–Yang
hypothesis of `leeYang_charFun_magnitude_le` holds **in the kernel** and the constant
`W = Σ_t λ_t/(λ_t+1)² = Σ_t p_t(1-p_t) = Var(X)`. This is why obligation #7's sharp `|F|⁻¹`
rate is *fully closable* in the independent-occupancy regime (Layer A here + Layer B). -/
theorem leeYang_W_eq_bernoulliVar (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ (1 - p) / p ∧ ((1 - p) / p) / ((1 - p) / p + 1) ^ 2 = p * (1 - p) := by
  refine ⟨div_nonneg (by linarith) hp.le, ?_⟩
  have hpne : p ≠ 0 := ne_of_gt hp
  field_simp
  ring

/-! ## Obligation #7, Layer B (tail mechanism)

The local CLT (LPRS Theorem 3.7) is obtained by Fourier inversion
`Pr(X=m) = (1/2π)∫_{−π}^{π} φ(t) e^{−itm} dt` (the project's `latticeInversion`, M5d), splitting
`[−π,π] = [−T,T] ∪ (T < |t| ≤ π)`: the center `[−T,T]` uses the Taylor expansion (Lemma 3.11),
the **tail** uses the magnitude bound (`leeYang_charFun_magnitude_le`, Layer A). The lemma below
is the tail half — it is precisely where Layer A's magnitude decay does its work, producing an
**exponentially small** tail (`∝ exp(−c·T²·W)`). This is what the Stein/α-mixing distance route
cannot achieve: it can only bound the *whole* `[−π,π]` integral by the cubic distance envelope,
giving the slow `|F|^{−1/54}` rate, whereas the magnitude tail collapses the tail to `O(e^{−cT²W})`
and (with the center Taylor) yields the sharp `O(1/Var)=O(|F|⁻¹)` rate. -/

/--
**Layer B tail bound: the Lee–Yang magnitude decay makes the inversion tail exponentially small.**
*For nonnegative reals `λ_j` (`j ∈ s`), `0 ≤ T ≤ π`, the tail of the inversion integral over
`(T, π]` of the CF magnitude is bounded by* `(π − T)·exp(−(2/π²) T² · Σ_j λ_j/(λ_j+1)²)`.

Since `Σ_j λ_j/(λ_j+1)² = W ≍ Var(X) ≍ |F|`, the bound is `O(e^{−cT²|F|})` — the
exponentially-small tail that drives the sharp `|F|⁻¹` local-CLT rate (vs. the distance route's
`|F|^{−1/54}`). *Proof:* on `(T,π]` the integrand `‖φ(t)‖ ≤ exp(−(2/π²)t²W)` (Layer A) is
`≤ exp(−(2/π²)T²W)` (since `t ≥ T ≥ 0`, `W ≥ 0`); integrate the constant bound over an interval
of length `π − T`. -/
theorem leeYang_tail_integral_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (hlam : ∀ j ∈ s, 0 ≤ lam j) (T : ℝ) (hT0 : 0 ≤ T) (hTpi : T ≤ π) :
    ∫ t in Set.Ioc T π,
        ‖∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1)‖
      ≤ (π - T) * Real.exp (-(2 / π ^ 2) * T ^ 2 * ∑ j ∈ s, lam j / (lam j + 1) ^ 2) := by
  set W := ∑ j ∈ s, lam j / (lam j + 1) ^ 2 with hW
  have hWnn : 0 ≤ W := Finset.sum_nonneg fun j hj => by have := hlam j hj; positivity
  set f := fun t : ℝ =>
    ‖∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1)‖ with hf
  have hcont : Continuous f := by rw [hf]; fun_prop
  set C := Real.exp (-(2 / π ^ 2) * T ^ 2 * W) with hC
  have hbound : ∀ t ∈ Set.Ioc T π, f t ≤ C := by
    intro t ht
    obtain ⟨hTt, htpi⟩ := ht
    have htabs : |t| ≤ π := by rw [abs_of_nonneg (by linarith)]; exact htpi
    have h1 : f t ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * W) :=
      leeYang_charFun_magnitude_le s lam hlam t htabs
    have ht2 : T ^ 2 ≤ t ^ 2 := by nlinarith [hTt, hT0]
    have h2 : Real.exp (-(2 / π ^ 2) * t ^ 2 * W) ≤ C := by
      rw [hC]; apply Real.exp_le_exp.mpr
      rw [show -(2 / π ^ 2) * t ^ 2 * W = -(2 * t ^ 2 * W) / π ^ 2 by ring,
        show -(2 / π ^ 2) * T ^ 2 * W = -(2 * T ^ 2 * W) / π ^ 2 by ring]
      gcongr
    linarith [h1, h2]
  have hintf : IntegrableOn f (Set.Ioc T π) := hcont.integrableOn_Ioc
  have hintC : IntegrableOn (fun _ : ℝ => C) (Set.Ioc T π) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc ∫ t in Set.Ioc T π, f t
      ≤ ∫ _t in Set.Ioc T π, C := setIntegral_mono_on hintf hintC measurableSet_Ioc hbound
    _ = (π - T) * C := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hTpi, smul_eq_mul]

/--
**Layer B, full inversion-distance tail (both terms).** *The tail `(T,π]` of the
inversion-distance integrand `‖φ(t) − e^{−sg·t²}‖` is exponentially small:*
`∫_{(T,π]} ‖φ(t) − e^{−sg·t²}‖ dt ≤ (π−T)·(exp(−(2/π²)T²W) + exp(−sg·T²))`,
*for nonnegative reals `λ_j`, `sg ≥ 0`, `0 ≤ T ≤ π`.*

Here `e^{−sg·t²}` is the modulus of the Gaussian characteristic function (`sg = σ²/2`). By the
triangle inequality `‖φ − ĝ‖ ≤ ‖φ‖ + ‖ĝ‖`, both pieces decay: `‖φ(t)‖` via the Lee–Yang
magnitude bound (`leeYang_charFun_magnitude_le`, Layer A) and `‖ĝ(t)‖ = e^{−sg t²}` directly.
This is the **complete tail contribution** to the M5e Fourier-inversion endpoint
`(1/2π)∫_{−π}^{π} ‖ψ_μ − e^{−σ²t²/2}‖`; combined with the center bound below it gives the
half-line assembly `leeYang_halfline_integral_le`. -/
theorem leeYang_distance_tail_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (hlam : ∀ j ∈ s, 0 ≤ lam j) (sg : ℝ) (hsg : 0 ≤ sg) (T : ℝ) (hT0 : 0 ≤ T) (hTpi : T ≤ π) :
    ∫ t in Set.Ioc T π,
        ‖(∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1))
          - (Real.exp (-sg * t ^ 2) : ℂ)‖
      ≤ (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * ∑ j ∈ s, lam j / (lam j + 1) ^ 2)
          + Real.exp (-sg * T ^ 2)) := by
  set W := ∑ j ∈ s, lam j / (lam j + 1) ^ 2 with hW
  have hWnn : 0 ≤ W := Finset.sum_nonneg fun j hj => by have := hlam j hj; positivity
  set f := fun t : ℝ =>
    ‖(∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1))
      - (Real.exp (-sg * t ^ 2) : ℂ)‖ with hf
  have hcont : Continuous f := by rw [hf]; fun_prop
  set C := Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-sg * T ^ 2) with hC
  have hbound : ∀ t ∈ Set.Ioc T π, f t ≤ C := by
    intro t ht
    obtain ⟨hTt, htpi⟩ := ht
    have htabs : |t| ≤ π := by rw [abs_of_nonneg (by linarith)]; exact htpi
    have ht2 : T ^ 2 ≤ t ^ 2 := by nlinarith [hTt, hT0]
    have hφ : ‖∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1)‖
        ≤ Real.exp (-(2 / π ^ 2) * T ^ 2 * W) := by
      refine (leeYang_charFun_magnitude_le s lam hlam t htabs).trans ?_
      apply Real.exp_le_exp.mpr
      rw [show -(2 / π ^ 2) * t ^ 2 * W = -(2 * t ^ 2 * W) / π ^ 2 by ring,
        show -(2 / π ^ 2) * T ^ 2 * W = -(2 * T ^ 2 * W) / π ^ 2 by ring]
      gcongr
    have hg : ‖(Real.exp (-sg * t ^ 2) : ℂ)‖ ≤ Real.exp (-sg * T ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr; nlinarith [ht2, hsg]
    calc f t ≤ ‖∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1)‖
              + ‖(Real.exp (-sg * t ^ 2) : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [hC]; exact add_le_add hφ hg
  have hintf : IntegrableOn f (Set.Ioc T π) := hcont.integrableOn_Ioc
  have hintC : IntegrableOn (fun _ : ℝ => C) (Set.Ioc T π) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc ∫ t in Set.Ioc T π, f t
      ≤ ∫ _t in Set.Ioc T π, C := setIntegral_mono_on hintf hintC measurableSet_Ioc hbound
    _ = (π - T) * C := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hTpi, smul_eq_mul]

/--
**Layer B, half-line assembly (center + tail).** *Given a cubic center envelope
`‖φ(t) − e^{−sg t²}‖ ≤ a·t + b·t² + c·t³` on `(0, T]`, the half-line inversion-distance integral
splits as*
`∫_{(0,π]} ‖φ(t) − e^{−sg t²}‖ dt ≤ (a T²/2 + b T³/3 + c T⁴/4)
    + (π−T)·(exp(−(2/π²)T²W) + exp(−sg T²))`.

This is the **assembly** of obligation #7 Layer B at the integrand level: the center
`(0,T]` uses the cubic envelope (the project's `charFun_sub_gaussian_le_cubic_symm`, supplied
here as a hypothesis), and the tail `(T,π]` uses `leeYang_distance_tail_le` (Layer A magnitude
+ Gaussian). Fed into the M5e Fourier-inversion endpoint (`latticeInversion`, M5d) at the
optimal truncation `T`, the cubic center and the exponentially-small tail balance to produce
the sharp `O(1/Var) = O(|F|⁻¹)` local-CLT rate of LPRS Theorem 3.7 — versus the `|F|^{-1/54}`
of the distance-only route. The remaining gaps for the full theorem are the inversion identity
for the specific field CF (Layer C: the field must be Lee–Yang) and the explicit
`T`-optimization. By evenness of `‖φ‖` and the Gaussian, the full `[−π,π]` endpoint integral is
twice this half-line bound. -/
theorem leeYang_halfline_integral_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (hlam : ∀ j ∈ s, 0 ≤ lam j) (sg : ℝ) (hsg : 0 ≤ sg) (a b c T : ℝ) (hT0 : 0 ≤ T) (hTpi : T ≤ π)
    (henv : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖(∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1))
        - (Real.exp (-sg * t ^ 2) : ℂ)‖ ≤ a * t + b * t ^ 2 + c * t ^ 3) :
    ∫ t in Set.Ioc (0 : ℝ) π,
        ‖(∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1))
          - (Real.exp (-sg * t ^ 2) : ℂ)‖
      ≤ (a * T ^ 2 / 2 + b * T ^ 3 / 3 + c * T ^ 4 / 4)
        + (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * ∑ j ∈ s, lam j / (lam j + 1) ^ 2)
            + Real.exp (-sg * T ^ 2)) := by
  set g := fun t : ℝ =>
    ‖(∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1))
      - (Real.exp (-sg * t ^ 2) : ℂ)‖ with hg
  have hcont : Continuous g := by rw [hg]; fun_prop
  have hintC : IntegrableOn g (Set.Ioc 0 T) := hcont.integrableOn_Ioc
  have hintT : IntegrableOn g (Set.Ioc T π) := hcont.integrableOn_Ioc
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioc T π) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => (not_lt.mpr hx1.2) hx2.1
  have hcenter : ∫ t in Set.Ioc (0 : ℝ) T, g t ≤ a * T ^ 2 / 2 + b * T ^ 3 / 3 + c * T ^ 4 / 4 := by
    have hpolyI : IntegrableOn (fun t => a * t + b * t ^ 2 + c * t ^ 3) (Set.Ioc 0 T) :=
      (by fun_prop : Continuous _).integrableOn_Ioc
    calc ∫ t in Set.Ioc (0 : ℝ) T, g t
        ≤ ∫ t in Set.Ioc (0 : ℝ) T, (a * t + b * t ^ 2 + c * t ^ 3) :=
          setIntegral_mono_on hintC hpolyI measurableSet_Ioc henv
      _ = ∫ t in (0 : ℝ)..T, (a * t + b * t ^ 2 + c * t ^ 3) :=
          (intervalIntegral.integral_of_le hT0).symm
      _ = a * T ^ 2 / 2 + b * T ^ 3 / 3 + c * T ^ 4 / 4 := by
          have h1 : IntervalIntegrable (fun t => a * t) volume 0 T :=
            (by fun_prop : Continuous _).intervalIntegrable _ _
          have h2 : IntervalIntegrable (fun t => b * t ^ 2) volume 0 T :=
            (by fun_prop : Continuous _).intervalIntegrable _ _
          have h3 : IntervalIntegrable (fun t => c * t ^ 3) volume 0 T :=
            (by fun_prop : Continuous _).intervalIntegrable _ _
          rw [integral_add (h1.add h2) h3, integral_add h1 h2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
          norm_num; ring
  rw [← Set.Ioc_union_Ioc_eq_Ioc hT0 hTpi, setIntegral_union hdisj measurableSet_Ioc hintC hintT]
  exact add_le_add hcenter (leeYang_distance_tail_le s lam hlam sg hsg T hT0 hTpi)

/--
**Layer B `T`-optimization (scalar).** *Substituting the truncation `T = W^{−1/3}` into the
half-line assembly bound collapses it to an explicit rate in `W` (`= Σ_j λ_j/(λ_j+1)² ≍ Var`):*
for `W ≥ 1` and Gaussian rate `sg` with `(2/π²)W ≤ sg`,
```
  (a T²/2 + b T³/3 + c T⁴/4) + (π−T)(exp(−(2/π²)T²W) + exp(−sg T²))
    ≤ a/2·W^{−2/3} + b/3·W^{−1} + c/4·W^{−4/3} + 2π·exp(−(2/π²) W^{1/3}).
```

The **center** collapses to a polynomial in `W^{−1/3}` (the powers `T²=W^{−2/3}`, `T³=W^{−1}`,
`T⁴=W^{−4/3}`), and the **tail** to `2π·exp(−(2/π²)W^{1/3})` — *super-polynomially negligible*
(the condition `(2/π²)W ≤ sg` makes the Gaussian tail dominated by the magnitude tail). For the
LCLT-relevant case (centered, variance-matched ⇒ `a = b = 0`, cubic coefficient `c ≍ Var ≍ W`)
this gives the rate `c/4·W^{−4/3} ≍ W^{−1/3} = |F|^{−1/3}` — a large improvement over the
distance-route `|F|^{−1/54}`.

**Honest caveat.** The sharp `|F|⁻¹` of LPRS Theorem 3.7 needs a *Gaussian-weighted* center
envelope `e^{−Wt²/2}·κ|t|³W` (Lemma 3.11), whose center integral is `O(1/W)` for any `T`; the
bare-polynomial envelope used in `leeYang_halfline_integral_le` optimizes only to `|F|^{−1/3}`.
That refinement is the remaining Layer B work. -/
theorem leeYang_Topt_rate (W a b c sg : ℝ) (hW : 1 ≤ W) (hsg : (2 / π ^ 2) * W ≤ sg) :
    (a * (W ^ (-(1:ℝ)/3)) ^ 2 / 2 + b * (W ^ (-(1:ℝ)/3)) ^ 3 / 3 + c * (W ^ (-(1:ℝ)/3)) ^ 4 / 4)
      + (π - W ^ (-(1:ℝ)/3)) * (Real.exp (-(2 / π ^ 2) * (W ^ (-(1:ℝ)/3)) ^ 2 * W)
          + Real.exp (-sg * (W ^ (-(1:ℝ)/3)) ^ 2))
      ≤ a / 2 * W ^ (-(2:ℝ)/3) + b / 3 * W ^ (-(1:ℝ)) + c / 4 * W ^ (-(4:ℝ)/3)
        + 2 * π * Real.exp (-(2 / π ^ 2) * W ^ ((1:ℝ)/3)) := by
  have hWpos : (0:ℝ) < W := by linarith
  have hpi : (0:ℝ) < π := Real.pi_pos
  set T := W ^ (-(1:ℝ)/3) with hT
  have hTpos : 0 < T := Real.rpow_pos_of_pos hWpos _
  have hsq : T ^ 2 = W ^ (-(2:ℝ)/3) := by rw [hT, pow_two, ← Real.rpow_add hWpos]; norm_num
  have hcube : T ^ 3 = W ^ (-(1:ℝ)) := by
    rw [show (3:ℕ) = 2 + 1 by rfl, pow_succ, hsq, hT, ← Real.rpow_add hWpos]; norm_num
  have h4 : T ^ 4 = W ^ (-(4:ℝ)/3) := by
    rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, hsq, pow_two, ← Real.rpow_add hWpos]; norm_num
  have hT2W : T ^ 2 * W = W ^ ((1:ℝ)/3) := by rw [hsq, ← Real.rpow_add_one hWpos.ne']; norm_num
  have hcenter_eq : a * T ^ 2 / 2 + b * T ^ 3 / 3 + c * T ^ 4 / 4
      = a / 2 * W ^ (-(2:ℝ)/3) + b / 3 * W ^ (-(1:ℝ)) + c / 4 * W ^ (-(4:ℝ)/3) := by
    rw [hsq, hcube, h4]; ring
  have he1 : Real.exp (-(2 / π ^ 2) * T ^ 2 * W) = Real.exp (-(2 / π ^ 2) * W ^ ((1:ℝ)/3)) := by
    rw [mul_assoc, hT2W]
  have he2 : Real.exp (-sg * T ^ 2) ≤ Real.exp (-(2 / π ^ 2) * W ^ ((1:ℝ)/3)) := by
    apply Real.exp_le_exp.mpr
    have hWp : (0:ℝ) ≤ T ^ 2 := by positivity
    have hkey : (2 / π ^ 2) * W ^ ((1:ℝ)/3) ≤ sg * T ^ 2 := by
      have heq : (2 / π ^ 2) * W * T ^ 2 = (2 / π ^ 2) * W ^ ((1:ℝ)/3) := by
        rw [mul_assoc, mul_comm W (T ^ 2), hT2W]
      nlinarith [mul_le_mul_of_nonneg_right hsg hWp, heq]
    nlinarith [hkey]
  have htail : (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-sg * T ^ 2))
      ≤ 2 * π * Real.exp (-(2 / π ^ 2) * W ^ ((1:ℝ)/3)) := by
    rw [he1]
    calc (π - T) * (Real.exp (-(2 / π ^ 2) * W ^ ((1:ℝ)/3)) + Real.exp (-sg * T ^ 2))
        ≤ π * (Real.exp (-(2 / π ^ 2) * W ^ ((1:ℝ)/3))
            + Real.exp (-(2 / π ^ 2) * W ^ ((1:ℝ)/3))) := by
          apply mul_le_mul (by linarith [hTpos.le]) (by linarith [he2]) (by positivity)
            (by linarith)
      _ = 2 * π * Real.exp (-(2 / π ^ 2) * W ^ ((1:ℝ)/3)) := by ring
  rw [hcenter_eq]
  linarith [htail]

/-! ## Obligation #7, Layer B (sharp rate)

The `T`-optimization above used the *bare-polynomial* center envelope `‖φ − e^{−sg t²}‖ ≤
a t + b t² + c t³`, which provably optimizes only to `|F|^{−1/3}`. The sharp `|F|⁻¹` rate of LPRS
Theorem 3.7 needs instead the **Gaussian-weighted** center envelope of Lemma 3.11,
`‖φ(t) − e^{−sg t²}‖ ≤ κ·W·t³·e^{−(cW)t²}`: its center integral is `O(1/W)` **for every truncation
`T`**, so the tail (exponentially small via Layer A) is dominated without a delicate balance.
The three lemmas below are the kernel-provable sharp-rate spine:

* `leeYang_center_gaussian_integral_le` — the center integral is `≤ κ/(2c²W)` (the antiderivative
  `−κ((cW)t²+1)e^{−cWt²}` has derivative `2κc²W²t³e^{−cWt²}`; pure calculus, no Lee–Yang structure).
* `leeYang_sharp_halfline_integral_le` — the half-line assembly
  `∫_{(0,π]}‖φ−e^{−sg t²}‖ ≤ κ/(2c²W) + (π−T)(e^{−(2/π²)T²W}+e^{−sg T²})` (center
  Gaussian integral + `leeYang_distance_tail_le`).
* `leeYang_sharp_rate_bound` — with variance-matched Gaussian `sg ≥ (2/π²)W`, the tail collapses
  to `O(1/W)` via `e^{−x} ≤ 1/x`, giving the sharp `O(1/W) = O(|F|⁻¹)` rate.

The Gaussian-weighted center envelope itself (Lemma 3.11) is a *hypothesis* here — it is the
Layer C identification (discharged in the iid/independent-occupancy case via the existing
`charFun_sub_gaussian_le_cubic_symm` + `leeYang_W_eq_bernoulliVar` bridge); the assembly and
sharp rate are unconditional. -/

/--
**Layer B-center (calculus): the Gaussian-weighted center integral is `O(1/W)`.**
*For `0 < c`, `0 < W`, `0 ≤ κ`, `0 ≤ T`:*
`∫_{(0,T]} κ·W·t³·e^{−(cW)t²} dt ≤ κ/(2c²W)`.

The Gaussian weight `e^{−cWt²}` (with `cW > 0`) is the decisive ingredient: it makes the center
integral `O(1/W)` **for every `T`**, the property the bare-polynomial envelope of
`leeYang_halfline_integral_le` cannot deliver (it yields only `|F|^{−1/3}`). *Proof:*
the antiderivative `F(t) = −κ·((cW)t²+1)·e^{−cWt²}` has
`F'(t) = 2κc²W²·t³·e^{−cWt²} = (2c²W)·(κWt³e^{−cWt²})`, so
`∫_0^T κWt³e^{−cWt²} = (F(T)−F(0))/(2c²W) = κ(1−(cWT²+1)e^{−cWT²})/(2c²W) ≤ κ/(2c²W)`. -/
theorem leeYang_center_gaussian_integral_le (κ c W T : ℝ) (hc : 0 < c) (hW : 0 < W)
    (hκ : 0 ≤ κ) (hT : 0 ≤ T) :
    ∫ t in Set.Ioc (0 : ℝ) T, κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)
      ≤ κ / (2 * c ^ 2 * W) := by
  have hden : 0 < 2 * c ^ 2 * W := by positivity
  -- Antiderivative F(t) = -κ * (((cW)t² + 1) * exp(-(cW)t²)), F'(t) = 2κc²W² t³ exp(-(cW)t²).
  have hF : ∀ x : ℝ,
      HasDerivAt (fun t => -κ * (((c * W) * t ^ 2 + 1) * Real.exp (-(c * W) * t ^ 2)))
        (2 * κ * c ^ 2 * W ^ 2 * x ^ 3 * Real.exp (-(c * W) * x ^ 2)) x := by
    -- F(t) = -κ · ((cW·t² + 1) · exp(-(cW)·t²)); product rule on (cW·t²+1)·exp, then const · (-κ).
    intro x
    have hG : HasDerivAt (fun t => -(c * W) * t ^ 2) (-(c * W) * 2 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-(c * W)) using 1 <;> first | rfl | (push_cast; ring)
    have hE : HasDerivAt (fun t => Real.exp (-(c * W) * t ^ 2))
        (-(2 * (c * W) * x) * Real.exp (-(c * W) * x ^ 2)) x := by
      convert hG.exp using 1; first | rfl | ring
    have hP : HasDerivAt (fun t => (c * W) * t ^ 2 + 1) (2 * (c * W) * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (c * W) |>.add (hasDerivAt_const x 1) using 1
        <;> first | rfl | (push_cast; ring)
    convert (hP.mul hE).const_mul (-κ) using 1 <;> first | rfl | ring
  have hII2 : IntervalIntegrable (fun t => 2 * κ * c ^ 2 * W ^ 2 * t ^ 3
        * Real.exp (-(c * W) * t ^ 2)) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  -- Antiderivative evaluation: ∫_0..T (2κc²W² t³ exp) = F T - F 0.
  have hanti : ∫ t in (0 : ℝ)..T, 2 * κ * c ^ 2 * W ^ 2 * t ^ 3 * Real.exp (-(c * W) * t ^ 2)
      = (fun t : ℝ => -κ * (((c * W) * t ^ 2 + 1) * Real.exp (-(c * W) * t ^ 2))) T
        - (fun t : ℝ => -κ * (((c * W) * t ^ 2 + 1) * Real.exp (-(c * W) * t ^ 2))) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hII2
  have hF0 : (fun t : ℝ => -κ * (((c * W) * t ^ 2 + 1) * Real.exp (-(c * W) * t ^ 2))) 0 = -κ := by
    change -κ * (((c * W) * (0 : ℝ) ^ 2 + 1) * Real.exp (-(c * W) * (0 : ℝ) ^ 2)) = -κ
    have h02 : (0 : ℝ) ^ 2 = 0 := by norm_num
    simp only [h02, Real.exp_zero, mul_zero, zero_add, mul_one]
  have hFT : (fun t : ℝ => -κ * (((c * W) * t ^ 2 + 1) * Real.exp (-(c * W) * t ^ 2))) T
      = -κ * (((c * W) * T ^ 2 + 1) * Real.exp (-(c * W) * T ^ 2)) := rfl
  rw [hFT, hF0] at hanti
  -- Factor: (2c²W) · ∫_0..T (κW t³ exp) = ∫_0..T (2κc²W² t³ exp).
  have hfac : (2 * c ^ 2 * W) * ∫ t in (0 : ℝ)..T, κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)
      = ∫ t in (0 : ℝ)..T, 2 * κ * c ^ 2 * W ^ 2 * t ^ 3 * Real.exp (-(c * W) * t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul (2 * c ^ 2 * W)
        (fun t => κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2))]
    congr 1; funext t; ring
  -- Reduce the goal to the antiderivative bound. `mul_comm` is given explicit arguments so it
  -- flips the outer `*` (between the integral and `2c²W`), not the leftmost `*` inside the
  -- integrand.
  rw [← intervalIntegral.integral_of_le hT, le_div_iff₀ hden,
    mul_comm (∫ t in (0 : ℝ)..T, κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)) (2 * c ^ 2 * W),
    hfac, hanti]
  -- Goal: -κ * ((cW T² + 1) * exp(-(cW T²))) - (-κ) ≤ κ, i.e. κ·((cW)T²+1)·exp ≥ 0.
  rw [show -κ * (((c * W) * T ^ 2 + 1) * Real.exp (-(c * W) * T ^ 2))
        = -(κ * (((c * W) * T ^ 2 + 1) * Real.exp (-(c * W) * T ^ 2))) from by ring]
  have hB : 0 ≤ (c * W) * T ^ 2 + 1 := by nlinarith [sq_nonneg T, mul_pos hc hW]
  have hE : 0 ≤ Real.exp (-(c * W) * T ^ 2) := (Real.exp_pos _).le
  have hκE : 0 ≤ κ * (((c * W) * T ^ 2 + 1) * Real.exp (-(c * W) * T ^ 2)) :=
    mul_nonneg hκ (mul_nonneg hB hE)
  linarith [hκE]

/--
**Layer B-sharp: half-line assembly with the Gaussian-weighted center.** *Given the
Gaussian-weighted center envelope `‖φ(t) − e^{−sg t²}‖ ≤ κ·W·t³·e^{−(cW)t²}` on `(0,T]`
(LPRS Lemma 3.11), the half-line inversion-distance integral is*
`∫_{(0,π]} ‖φ − e^{−sg t²}‖ ≤ κ/(2c²W) + (π−T)(exp(−(2/π²)T²W) + exp(−sg T²))`.

The center `(0,T]` is `O(1/W)` via `leeYang_center_gaussian_integral_le` (Gaussian-weighted,
**independent of `T`**); the tail `(T,π]` is exponentially small via `leeYang_distance_tail_le`
(Layer A magnitude + Gaussian). This is the sharp-rate counterpart of
`leeYang_halfline_integral_le` (which used the bare-polynomial envelope and optimized only to
`|F|^{−1/3}`). By evenness of `‖φ‖` and the Gaussian, the full `[−π,π]` endpoint integral is
twice this half-line bound. -/
theorem leeYang_sharp_halfline_integral_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (hlam : ∀ j ∈ s, 0 ≤ lam j) (sg κ c W T : ℝ) (hsg : 0 ≤ sg) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hW : 0 < W) (hT0 : 0 ≤ T) (hTpi : T ≤ π)
    (henv : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖(∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1))
        - (Real.exp (-sg * t ^ 2) : ℂ)‖ ≤ κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)) :
    ∫ t in Set.Ioc (0 : ℝ) π,
        ‖(∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1))
          - (Real.exp (-sg * t ^ 2) : ℂ)‖
      ≤ κ / (2 * c ^ 2 * W)
        + (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * ∑ j ∈ s, lam j / (lam j + 1) ^ 2)
            + Real.exp (-sg * T ^ 2)) := by
  set g := fun t : ℝ =>
    ‖(∏ j ∈ s, ((lam j : ℂ) + Complex.exp (t * Complex.I)) / ((lam j : ℂ) + 1))
      - (Real.exp (-sg * t ^ 2) : ℂ)‖ with hg
  have hcont : Continuous g := by rw [hg]; fun_prop
  have hintC : IntegrableOn g (Set.Ioc 0 T) := hcont.integrableOn_Ioc
  have hintT : IntegrableOn g (Set.Ioc T π) := hcont.integrableOn_Ioc
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioc T π) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => (not_lt.mpr hx1.2) hx2.1
  have hcenter : ∫ t in Set.Ioc (0 : ℝ) T, g t ≤ κ / (2 * c ^ 2 * W) := by
    have henvI : IntegrableOn
        (fun t => κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)) (Set.Ioc 0 T) :=
      (by fun_prop : Continuous _).integrableOn_Ioc
    calc ∫ t in Set.Ioc (0 : ℝ) T, g t
        ≤ ∫ t in Set.Ioc (0 : ℝ) T, (κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)) :=
          setIntegral_mono_on hintC henvI measurableSet_Ioc henv
      _ ≤ κ / (2 * c ^ 2 * W) := leeYang_center_gaussian_integral_le κ c W T hc hW hκ hT0
  rw [← Set.Ioc_union_Ioc_eq_Ioc hT0 hTpi, setIntegral_union hdisj measurableSet_Ioc hintC hintT]
  exact add_le_add hcenter (leeYang_distance_tail_le s lam hlam sg hsg T hT0 hTpi)

/--
**Layer B-sharp rate: variance-matched Gaussian collapses the tail to `O(1/W)`.** *For
`0 < c`, `0 < W`, `0 ≤ κ`, `0 < T ≤ π`, and a variance-matched Gaussian `sg ≥ (2/π²)·W`,*
```
  κ/(2c²W) + (π−T)·(exp(−(2/π²)T²W) + exp(−sg T²))
    ≤ (κ/(2c²) + (π−T)·π²/T²) / W .
```
*Proof:* `sg ≥ (2/π²)W` makes the Gaussian tail `e^{−sg T²} ≤ e^{−(2/π²)T²W}`, so both tail terms
share the exponent `αW` with `α = (2/π²)T² > 0`; `e^{−αW} ≤ 1/(αW)` (from `αW ≤ e^{αW}`, i.e.
`Real.add_one_le_exp`), giving `(π−T)·2·e^{−αW} ≤ (π−T)·2/(αW) = (π−T)π²/(T²W)`. Hence the half-line
inversion-distance integral is `O(1/W) = O(|F|⁻¹)` — the sharp LPRS rate, vs. the distance route's
`|F|^{−1/54}`. -/
theorem leeYang_sharp_rate_bound (κ c W sg T : ℝ) (_hc : 0 < c) (hW : 0 < W) (_hκ : 0 ≤ κ)
    (hsg : (2 / π ^ 2) * W ≤ sg) (hT0 : 0 < T) (hTpi : T ≤ π) :
    κ / (2 * c ^ 2 * W) + (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-sg * T ^ 2))
      ≤ (κ / (2 * c ^ 2) + (π - T) * π ^ 2 / T ^ 2) / W := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hTpi_nn : 0 ≤ π - T := by linarith
  have hα : 0 < (2 / π ^ 2) * T ^ 2 := by positivity
  have hαW : 0 < (2 / π ^ 2) * T ^ 2 * W := by positivity
  -- Gaussian tail dominated by the magnitude tail: exp(-sg T²) ≤ exp(-(2/π²) T² W).
  have hgauss : Real.exp (-sg * T ^ 2) ≤ Real.exp (-(2 / π ^ 2) * T ^ 2 * W) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hsg, sq_nonneg T, hW]
  -- exp(-αW) ≤ 1/(αW)  (from αW ≤ 1 + αW ≤ exp(αW)).
  have hxx : (2 / π ^ 2) * T ^ 2 * W ≤ Real.exp ((2 / π ^ 2) * T ^ 2 * W) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith
  -- exp(-αW) ≤ (αW)⁻¹  (from αW ≤ exp(αW), reciprocated; kept in ⁻¹ form so
  -- `mul_le_mul_of_nonneg_left` unifies cleanly — `a / b` is not defeq `a * b⁻¹` in Mathlib).
  -- The arg `-(2/π²)·T²·W` parses as `(-(2/π²))·T²·W` (head `*`), so normalize it to
  -- `-((2/π²)·T²·W)` (head `-`) before `Real.exp_neg` can fire.
  have hneg : Real.exp (-(2 / π ^ 2) * T ^ 2 * W) ≤ ((2 / π ^ 2) * T ^ 2 * W)⁻¹ := by
    have hkey : -(2 / π ^ 2) * T ^ 2 * W = -((2 / π ^ 2) * T ^ 2 * W) := by ring
    rw [hkey, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hαW]
    exact hxx
  -- 2·exp(-αW) ≤ π²/(T²·W)  (since 2·(αW)⁻¹ = π²/(T²W) and 2·exp(-αW) ≤ 2·(αW)⁻¹ ≤ π²/(T²W)).
  have hbase : 2 * Real.exp (-(2 / π ^ 2) * T ^ 2 * W) ≤ π ^ 2 / (T ^ 2 * W) := by
    have h2 : 2 * Real.exp (-(2 / π ^ 2) * T ^ 2 * W) ≤ 2 * ((2 / π ^ 2) * T ^ 2 * W)⁻¹ :=
      mul_le_mul_of_nonneg_left hneg (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * ((2 / π ^ 2) * T ^ 2 * W)⁻¹ = π ^ 2 / (T ^ 2 * W) := by field_simp
    rw [heq] at h2; exact h2
  -- Tail: (π−T)(exp(...) + exp(-sg T²)) ≤ (π−T)·π²/(T² W).
  have htail : (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-sg * T ^ 2))
      ≤ (π - T) * π ^ 2 / T ^ 2 / W := by
    have hsum : Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-sg * T ^ 2)
        ≤ π ^ 2 / (T ^ 2 * W) := by linarith [hgauss, hbase]
    calc (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-sg * T ^ 2))
        ≤ (π - T) * (π ^ 2 / (T ^ 2 * W)) := mul_le_mul_of_nonneg_left hsum hTpi_nn
      _ = (π - T) * π ^ 2 / T ^ 2 / W := by ring
  -- Combine center + tail into the sharp O(1/W) = O(|F|⁻¹) bound.
  calc κ / (2 * c ^ 2 * W)
        + (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-sg * T ^ 2))
      ≤ κ / (2 * c ^ 2 * W) + (π - T) * π ^ 2 / T ^ 2 / W := by linarith [htail]
    _ = (κ / (2 * c ^ 2) + (π - T) * π ^ 2 / T ^ 2) / W := by ring

/--
**Layer B-assembly: generic-CF inversion-distance tail.** *For a lattice probability
measure `ν` whose characteristic function satisfies the Lee–Yang magnitude bound
`‖ψ_ν(t)‖ ≤ exp(−(2/π²)t²W)` on `(0,π]`, the inversion-distance tail is*
`∫_{(T,π]} ‖ψ_ν − ĝ_σ‖ ≤ (π−T)(exp(−(2/π²)T²W) + exp(−σ²T²/2))`,
*where `ĝ_σ(t) = exp(−σ²t²/2)`.* This is the `charFun`-generic counterpart of
`leeYang_distance_tail_le` (which is product-form-specific): the magnitude comes from the
`hmag` hypothesis (Layer A, supplied in the application), and the Gaussian term uses
`‖Complex.exp(−σ²t²/2)‖ = exp(−σ²t²/2) ≤ exp(−σ²T²/2)`. -/
theorem leeYang_distance_tail_le_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W σ T : ℝ) (hW : 0 ≤ W) (_hσ : 0 ≤ σ) (hT0 : 0 ≤ T) (hTpi : T ≤ π)
    (hmag : ∀ t ∈ Set.Ioc (0 : ℝ) π, ‖charFun ν t‖ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * W)) :
    ∫ t in Set.Ioc T π,
        ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖
      ≤ (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-(σ ^ 2 / 2) * T ^ 2)) := by
  set f := fun t : ℝ => ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ with hf
  have hcont : Continuous f := by rw [hf]; fun_prop
  set C := Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-(σ ^ 2 / 2) * T ^ 2) with hC
  have hbound : ∀ t ∈ Set.Ioc T π, f t ≤ C := by
    intro t ht
    obtain ⟨hTt, htpi⟩ := ht
    have ht2 : T ^ 2 ≤ t ^ 2 := by nlinarith [hTt, hT0]
    have h0 : (0 : ℝ) < t := by linarith
    have hφ : ‖charFun ν t‖ ≤ Real.exp (-(2 / π ^ 2) * T ^ 2 * W) := by
      refine (hmag t ⟨h0, htpi⟩).trans ?_
      apply Real.exp_le_exp.mpr
      rw [show -(2 / π ^ 2) * t ^ 2 * W = -(2 * t ^ 2 * W) / π ^ 2 by ring,
          show -(2 / π ^ 2) * T ^ 2 * W = -(2 * T ^ 2 * W) / π ^ 2 by ring]
      gcongr
    have hg : ‖Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖
        ≤ Real.exp (-(σ ^ 2 / 2) * T ^ 2) := by
      rw [Complex.norm_exp]
      have hre : ((-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) : ℂ).re = -(σ ^ 2 / 2 * t ^ 2) := by
        rw [show (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) = ((-(σ ^ 2 * t ^ 2 / 2) : ℝ) : ℂ) by
            push_cast; ring, Complex.ofReal_re]
        ring
      rw [hre]
      apply Real.exp_le_exp.mpr
      nlinarith [ht2, sq_nonneg σ]
    calc f t
        ≤ ‖charFun ν t‖ + ‖Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ := norm_sub_le _ _
      _ ≤ Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-(σ ^ 2 / 2) * T ^ 2) := by
        exact add_le_add hφ hg
  have hintf : IntegrableOn f (Set.Ioc T π) := hcont.integrableOn_Ioc
  have hintC : IntegrableOn (fun _ : ℝ => C) (Set.Ioc T π) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc ∫ t in Set.Ioc T π, f t
      ≤ ∫ _t in Set.Ioc T π, C := setIntegral_mono_on hintf hintC measurableSet_Ioc hbound
    _ = (π - T) * C := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hTpi, smul_eq_mul]

/--
**Layer B-assembly: generic-CF half-line (sharp-rate, Gaussian-weighted center).** *For a
lattice probability measure `ν` with Lee–Yang magnitude `hmag` and the Gaussian-weighted
center envelope `henv : ‖ψ_ν(t) − ĝ_σ(t)‖ ≤ κ·W·t³·e^{−(cW)t²}` on `(0,T]` (LPRS Lemma 3.11),
the half-line inversion-distance integral is*
`∫_{(0,π]} ‖ψ_ν − ĝ_σ‖ ≤ κ/(2c²W) + (π−T)(exp(−(2/π²)T²W) + exp(−σ²T²/2))`.
This is the `charFun`-generic counterpart of `leeYang_sharp_halfline_integral_le` (product-form);
it discharges the `hhalf` hypothesis of the pointwise wrapper `leeYang_lclt_pointwise_le` for any
lattice measure carrying the Layer-A magnitude and Layer-C center-envelope identifications. -/
theorem leeYang_sharp_halfline_integral_le_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (κ c W σ T : ℝ) (hc : 0 < c) (hW : 0 < W) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ)
    (hT0 : 0 ≤ T) (hTpi : T ≤ π)
    (hmag : ∀ t ∈ Set.Ioc (0 : ℝ) π, ‖charFun ν t‖ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * W))
    (henv : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖
        ≤ κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)) :
    ∫ t in Set.Ioc (0 : ℝ) π,
        ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖
      ≤ κ / (2 * c ^ 2 * W)
        + (π - T) * (Real.exp (-(2 / π ^ 2) * T ^ 2 * W) + Real.exp (-(σ ^ 2 / 2) * T ^ 2)) := by
  set g := fun t : ℝ => ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ with hg
  have hcont : Continuous g := by rw [hg]; fun_prop
  have hintC : IntegrableOn g (Set.Ioc 0 T) := hcont.integrableOn_Ioc
  have hintT : IntegrableOn g (Set.Ioc T π) := hcont.integrableOn_Ioc
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioc T π) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => (not_lt.mpr hx1.2) hx2.1
  have hcenter : ∫ t in Set.Ioc (0 : ℝ) T, g t ≤ κ / (2 * c ^ 2 * W) := by
    have henvI : IntegrableOn
        (fun t => κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)) (Set.Ioc 0 T) :=
      (by fun_prop : Continuous _).integrableOn_Ioc
    calc ∫ t in Set.Ioc (0 : ℝ) T, g t
        ≤ ∫ t in Set.Ioc (0 : ℝ) T, (κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)) :=
          setIntegral_mono_on hintC henvI measurableSet_Ioc henv
      _ ≤ κ / (2 * c ^ 2 * W) := leeYang_center_gaussian_integral_le κ c W T hc hW hκ hT0
  rw [← Set.Ioc_union_Ioc_eq_Ioc hT0 hTpi, setIntegral_union hdisj measurableSet_Ioc hintC hintT]
  exact add_le_add hcenter
    (leeYang_distance_tail_le_charFun ν W σ T hW.le hσ hT0 hTpi hmag)

/--
**Layer B-assembly: the `[-π,π]` pointwise local-CLT endpoint (Theorem 3.7).** *Given the
half-line inversion-distance bound `∫_{(0,π]} ‖ψ_ν − ĝ_σ‖ ≤ B` (discharged by
`leeYang_sharp_halfline_integral_le_charFun` from the Layer-A magnitude and Layer-C center
envelope), the pointwise local-CLT bound is*
`|Pr_ν(X = m) − φ_σ(m)| ≤ (1/π)·B + (1/(σ²π²))·exp(−σ²π²/2)`,
*where `φ_σ(m) = σ⁻¹(2π)^{−1/2} exp(−m²/(2σ²))` is the Gaussian pmf.*

This is the standard `[-π,π]` wrapper, not new mathematics:
1. **Evenness** — `‖ψ_ν(t) − ĝ_σ(t)‖` is even: `ψ_ν(−t) = conj(ψ_ν(t))` (`charFun_neg`, the
   characteristic function of a real-valued random variable) and `ĝ_σ` is real and even
   (`ĝ_σ(−t) = ĝ_σ(t)`), so `‖conj(ψ_ν(t)) − ĝ_σ(t)‖ = ‖conj(ψ_ν(t) − ĝ_σ(t))‖ = ‖ψ_ν(t) − ĝ_σ(t)‖`
   via `RingHom.map_sub` + `Complex.norm_conj`.
2. **Symmetric integral** — evenness gives `∫_{−π}^{π} ‖ψ_ν − ĝ_σ‖ = 2∫_{0}^{π} ‖ψ_ν − ĝ_σ‖`
   (split at 0 via `integral_add_adjacent_intervals`, fold the left half via `integral_comp_neg`
   + `integral_congr`).
3. **Composition** — the M5e base endpoint `latticeMass_sub_gaussianDensity_le_explicit_sigma`
   (itself assembled from `latticeInversion` (M5d) + `gaussianCharFun_inversion` in
   `BerryEsseen.lean`) gives `|Pr_ν(X=m) − φ_σ(m)| ≤ (1/2π)·∫_{−π}^{π} ‖ψ_ν − ĝ_σ‖ + Gaussian
   tail`; substituting `∫_{−π}^{π} = 2∫_{0}^{π} ≤ 2B` collapses the factor `1/(2π)·2 = 1/π`.

Combined with `leeYang_sharp_halfline_integral_le_charFun` and `leeYang_sharp_rate_bound`
(`sg = σ²/2 ≥ (2/π²)W`), this yields the sharp `sup_m |Pr(X=m) − φ_σ(m)| ≤ (1/π)·O(1/W)
= O(1/Var) = O(|F|⁻¹)` rate of LPRS Theorem 3.7, conditional on the Lee–Yang hypothesis
(Layer C). -/
theorem leeYang_lclt_pointwise_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : IsLatticeMeasure ν) (σ : ℝ) (hσ : 0 < σ) (B : ℝ) (_hB : 0 ≤ B)
    (hhalf : ∫ t in Set.Ioc (0 : ℝ) Real.pi,
        ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ ≤ B)
    (m : ℤ) :
    |ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2))|
      ≤ (1 / Real.pi) * B
        + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
  -- The M5e base endpoint: |μ{m} − φ_σ(m)| ≤ (1/2π)∫_{-π}^π ‖ψ_ν − ĝ_σ‖ + Gaussian tail.
  have hM5e := latticeMass_sub_gaussianDensity_le_explicit_sigma ν hν hσ m
  -- Evenness: g t := ‖ψ_ν(t) − ĝ_σ(t)‖ is even (ψ_ν(−t) = conj(ψ_ν(t)); ĝ_σ real-even).
  have heven : ∀ t : ℝ,
      ‖charFun ν (-t) - Complex.exp (-((σ : ℂ) ^ 2 * ((-t : ℝ) : ℂ) ^ 2 / 2))‖
        = ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ := by
    intro t
    have hgauss : Complex.exp (-((σ : ℂ) ^ 2 * ((-t : ℝ) : ℂ) ^ 2 / 2))
        = Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) := by congr 1; push_cast; ring
    have hĝreal : conj (Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))
        = Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) := by
      rw [show Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
            = ((Real.exp (-(σ ^ 2 / 2 * t ^ 2)) : ℂ)) by
          push_cast; ring, Complex.conj_ofReal]
    rw [charFun_neg, hgauss]
    have hsub : conj (charFun ν t) - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
        = conj (charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))) := by
      rw [RingHom.map_sub (starRingEnd ℂ) _ _, hĝreal]
    rw [hsub, Complex.norm_conj]
  set g := fun t : ℝ => ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ with hg
  have hcont : Continuous g := by rw [hg]; fun_prop
  have hII0 : IntervalIntegrable g volume (-Real.pi) 0 := hcont.intervalIntegrable _ _
  have hIIπ : IntervalIntegrable g volume 0 Real.pi := hcont.intervalIntegrable _ _
  -- Fold the left half: ∫_{-π}^0 g = ∫_0^π g  (substitution u = -t + evenness).
  -- `integral_comp_neg` rewrites `∫ x in -b..-a, f x` to `∫ x in a..b, f (-x)`; the
  -- upper bound `0` is not syntactically `-?a`, so rewrite it to `-0` on the LHS only.
  have hneghalf : ∫ t in (-Real.pi)..0, g t = ∫ t in 0..Real.pi, g t := by
    conv_lhs => rw [show (0 : ℝ) = -(0 : ℝ) from by ring]
    rw [← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr (fun t _ => heven t)
  -- Symmetric integral: ∫_{-π}^π g = 2 · ∫_0^π g.
  have hsymm : ∫ t in (-Real.pi)..Real.pi, g t = 2 * ∫ t in 0..Real.pi, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hII0 hIIπ, hneghalf]; ring
  -- Interval integral ∫_0^π g = set integral over Ioc 0 π.
  have hπpos : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hhalfII : ∫ t in 0..Real.pi, g t = ∫ t in Set.Ioc (0 : ℝ) Real.pi, g t :=
    intervalIntegral.integral_of_le hπpos
  calc
    |ν.real {(m : ℝ)}
        - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2))|
        ≤ (1 / (2 * Real.pi)) * (∫ t in (-Real.pi)..Real.pi, g t)
          + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := hM5e
    _ = (1 / (2 * Real.pi)) * (2 * ∫ t in 0..Real.pi, g t)
          + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
        rw [hsymm]
    _ = (1 / Real.pi) * (∫ t in Set.Ioc (0 : ℝ) Real.pi, g t)
          + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
        rw [hhalfII]; ring
    _ ≤ (1 / Real.pi) * B
          + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
        have hπ : 0 ≤ 1 / Real.pi := by positivity
        linarith [mul_le_mul_of_nonneg_left hhalf hπ]

end SteinGate
