/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Gaussian quadratic concentration for the Galerkin residual (item 12.23)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.23.

## What this file proves

This file provides a **strictly sharper** Gaussian concentration bound
(Laurent–Massart type) for the Galerkin residual, replacing the Markov
`τ_K / s` bound with an exponential tail:

```
P(Σᵢ θᵢ Zᵢ² > tr(θ) + 2√(tr(θ²) · t) + 2 · ‖θ‖_op · t) ≤ exp(−t),
```

## Roadmap

- `singleWeightedChiSq_mgf_le` ✔ (MGF of one weighted χ² component)
- `log_one_sub_le` ✔ (logarithmic inequality for MGF linearization)
- `weightedChiSq_mgf_le` ✔ (product MGF bound via Fubini)
- `weightedChiSq_tail_le` ✔ (Laurent–Massart tail bound, proved in CvMTestIntegrable)
- `galerkinResidual_tail_le_of_cert` ✔ (generic certificate version, proved in CvMTestIntegrable)
- `galerkinResidual_tail_le_full` ✗ (final instantiation, blocked on 12.22c3)

## Dependencies

- `Mathlib` (Probability, Linear Algebra)
- `SteinGate.CvM.CvMGalerkinHeadTail`
-/

import Mathlib
import SteinGate.CvM.CvMGalerkinHeadTail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

variable {r : ℕ}

/-! ## Weighted chi-square: definition and basic properties -/

/-- The weighted chi-square `Q_θ = Σᵢ θᵢ Zᵢ²`. -/
noncomputable def weightedChiSq (θ : Fin r → ℝ) : (Fin r → ℝ) → ℝ :=
  fun Z => ∑ i, θ i * (Z i) ^ 2

/-- **Nonnegativity.** `Q_θ(Z) ≥ 0` when `θ ≥ 0`. -/
theorem weightedChiSq_nonneg {θ : Fin r → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (Z : Fin r → ℝ) : 0 ≤ weightedChiSq θ Z := by
  unfold weightedChiSq
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hθ i) (sq_nonneg (Z i))

/-- The trace: `tr(θ) = Σᵢ θᵢ`. -/
noncomputable def weightTrace (θ : Fin r → ℝ) : ℝ := ∑ i, θ i

/-- The squared trace: `tr(θ²) = Σᵢ θᵢ²`. -/
noncomputable def weightTraceSq (θ : Fin r → ℝ) : ℝ := ∑ i, (θ i) ^ 2

/-- The operator norm: `‖θ‖_op = max(0, maxᵢ θᵢ)`.
Uses `Finset.sup'` which avoids `Std.Commutative` resolution issues with `Finset.fold`. -/
noncomputable def weightOpNorm (θ : Fin r → ℝ) : ℝ :=
  if h : 0 < r then
    Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin r)).Nonempty) θ
  else 0

@[simp] theorem weightTrace_def {θ : Fin r → ℝ} :
    weightTrace θ = ∑ i, θ i := rfl

@[simp] theorem weightTraceSq_def {θ : Fin r → ℝ} :
    weightTraceSq θ = ∑ i, (θ i) ^ 2 := rfl

/-! ## Residual weight certificate -/

/-- A certificate packaging the residual weight data together with
precomputed statistics, decoupled from the concrete eigenvalue computation. -/
structure ResidualWeightCertificate (r : ℕ) where
  weight : Fin r → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  trace : ℝ
  sqNorm : ℝ
  opNorm : ℝ
  nonneg_trace : 0 ≤ trace
  nonneg_sqNorm : 0 ≤ sqNorm
  nonneg_opNorm : 0 ≤ opNorm
  sum_eq : ∑ i, weight i = trace
  sum_sq_le : ∑ i, weight i ^ 2 ≤ sqNorm
  weight_le : ∀ i, weight i ≤ opNorm

/-! ## Helper: Gaussian integral simplification for N(0,1) density -/

/-- Simplified form of `gaussianPDFReal 0 1`. -/
private theorem gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  unfold gaussianPDFReal
  simp [sub_zero, mul_one]

/-! ## MGF bound for weighted chi-square components -/

/-- **MGF of a single weighted chi-square component.** For `θ_i ≥ 0` and
`lam < 1/(2·θ_i)`, `E[exp(lam·θ_i·Z²)] ≤ (1 − 2·lam·θ_i)^(−1/2)`.

**Proof.** Unfold `gaussianReal` via `integral_gaussianReal_eq_integral_smul`,
expand `gaussianPDFReal 0 1 z = (2π)^(−1/2) · exp(−z²/2)`, combine exponentials
to get `(2π)^(−1/2) · exp(−a · z²)` with `a = (1−2lamθ)/2 > 0`, apply
`integral_gaussian` to obtain `(2π)^(−1/2) · √(π/a) = (2a)^(−1/2) = (1−2lamθ)^(−1/2)`. -/
theorem singleWeightedChiSq_mgf_le {θ_i : ℝ} (hθ : 0 ≤ θ_i)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / (2 * θ_i)) :
    (gaussianReal 0 1)[fun z => Real.exp (lam * θ_i * z ^ 2)]
      ≤ (1 - 2 * lam * θ_i) ^ (-(1 : ℝ) / 2) := by
  rcases hθ.eq_or_lt with (rfl | hθpos)
  · exfalso; linarith
  have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [gaussianPDFReal_def, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
  have h2θ : 0 < 2 * θ_i := by linarith
  have hlam_mul : lam * (2 * θ_i) < 1 := by
    have h := mul_lt_mul_of_pos_left hlam h2θ
    rw [mul_div_cancel₀] at h; linarith; linarith
  have h1m : 0 < 1 - 2 * lam * θ_i := by linarith
  have hb : 0 < (1 - 2 * lam * θ_i) / 2 := by linarith
  have h_integrand :
      (fun x : ℝ => (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * rexp (lam * θ_i * x ^ 2))
      = (fun x : ℝ => (√(2 * π))⁻¹ * rexp (-((1 - 2 * lam * θ_i) / 2) * x ^ 2)) := by
    funext x; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h_integrand]
  rw [integral_const_mul, integral_gaussian ((1 - 2 * lam * θ_i) / 2)]
  have hsqrtpi_pos : 0 < √(2 * π) := Real.sqrt_pos_of_pos (by positivity)
  have heq : (√(2 * π))⁻¹ * √(π / ((1 - 2 * lam * θ_i) / 2))
      = (1 - 2 * lam * θ_i) ^ (-(1 : ℝ) / 2) := by
    have h1 : √(π / ((1 - 2 * lam * θ_i) / 2)) = √(2 * π / (1 - 2 * lam * θ_i)) := by
      congr 1; field_simp
    rw [h1]
    have h2 : √(2 * π / (1 - 2 * lam * θ_i)) = √(2 * π) / √(1 - 2 * lam * θ_i) :=
      Real.sqrt_div (by positivity : 0 ≤ 2 * π) (1 - 2 * lam * θ_i)
    rw [h2]
    have h3 : (√(2 * π))⁻¹ * (√(2 * π) / √(1 - 2 * lam * θ_i))
        = 1 / √(1 - 2 * lam * θ_i) := by
      field_simp [hsqrtpi_pos.ne']
    rw [h3]
    have h4 : (1 - 2 * lam * θ_i) ^ (-(1 : ℝ) / 2) = 1 / √(1 - 2 * lam * θ_i) := by
      rw [show (-(1:ℝ) / 2 : ℝ) = -(1/2 : ℝ) from by ring,
          Real.rpow_neg h1m.le, Real.sqrt_eq_rpow]
      field_simp
    rw [h4]
  rw [heq]

-- Chain rule for log(1-s)
private theorem hasDerivAt_log_one_sub (t : ℝ) (ht : 1 - t ≠ 0) :
    HasDerivAt (fun s => Real.log (1 - s)) (-(1 - t)⁻¹) t := by
  have h_inner : HasDerivAt (fun s => (1:ℝ) - s) (-1) t :=
    (hasDerivAt_id t).const_sub 1
  have h_log : HasDerivAt Real.log (1 - t)⁻¹ (1 - t) :=
    Real.hasDerivAt_log ht
  have h3 := h_log.scomp t h_inner
  simp only [smul_eq_mul] at h3
  have h4 : HasDerivAt (fun s => Real.log (1 - s)) (-1 * (1 - t)⁻¹) t := by
    show HasDerivAt _ (-1 * (1 - t)⁻¹) t
    rw [show HSub.hSub (1:ℝ) = (fun s => (1:ℝ) - s) from rfl] at h3
    exact h3
  have h_deriv : -1 * (1 - t)⁻¹ = -(1 - t)⁻¹ := by ring
  rw [h_deriv] at h4
  exact h4

-- Continuity of log(1-s)
private theorem continuousAt_log_one_sub (t : ℝ) (ht : 1 - t ≠ 0) :
    ContinuousAt (fun s => Real.log (1 - s)) t := by
  have : (fun s => Real.log (1 - s)) = (Real.log ∘ fun s => (1:ℝ) - s) := by
    ext s; rfl
  rw [this]
  apply ContinuousAt.comp
  · exact Real.continuousAt_log ht
  · exact (continuousAt_const.sub continuousAt_id)

-- Continuity of t * (1 - 2t) / (1 - t)
private theorem continuousAt_integrand (t : ℝ) (ht : t < 1) :
    ContinuousAt (fun s => s * (1 - 2 * s) / (1 - s)) t := by
  apply ContinuousAt.div
  · apply ContinuousAt.mul continuousAt_id
    apply ContinuousAt.sub continuousAt_const
    exact continuousAt_const.mul continuousAt_id
  · exact continuousAt_const.sub continuousAt_id
  · exact sub_ne_zero.mpr (ne_of_gt ht)

/-- **Logarithmic bound.** For `x ∈ [0, 1/2]`, `−log(1 − x) ≤ x + x²`.

**Proof.** Define `F(t) = t + t² + log(1-t)`. Show `F(0) = 0` and
`F'(t) = t(1-2t)/(1-t) ≥ 0` on `[0,x]`. Apply the FTC to conclude
`F(x) ≥ 0`, which is `-log(1-x) ≤ x + x²`. -/
theorem log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + x ^ 2 := by
  have hx1 : 0 < 1 - x := by linarith
  have hF0 : (0 : ℝ) + 0 ^ 2 + Real.log (1 - 0) = 0 := by norm_num
  have h_deriv_F :
      ∀ t ∈ Set.Ioo (0:ℝ) x,
        HasDerivAt (fun s => s + s ^ 2 + Real.log (1 - s))
          (t * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht_x : t < x := ht.2
    have h_log := hasDerivAt_log_one_sub t (by linarith : 1 - t ≠ 0)
    have h_sum : HasDerivAt (fun s => s + s ^ 2) (1 + 2 * t) t := by
      have h_id : HasDerivAt (fun s => s) 1 t := hasDerivAt_id t
      have h_sq : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
        have h := (hasDerivAt_id t).pow 2
        norm_num [pow_two] at h ⊢
        exact h
      exact h_id.add h_sq
    have h_all : HasDerivAt (fun s => s + s ^ 2 + Real.log (1 - s))
        (1 + 2 * t + (-(1 - t)⁻¹)) t := h_sum.add h_log
    have h_eq : 1 + 2 * t + (-(1 - t)⁻¹) = t * (1 - 2 * t) / (1 - t) := by
      have hne : 1 - t ≠ 0 := by linarith
      rw [show (-(1 - t)⁻¹) = -((1 - t)⁻¹) from rfl]
      field_simp
      ring
    rwa [h_eq] at h_all
  have h_cont :
      ContinuousOn (fun s => s + s ^ 2 + Real.log (1 - s)) (Set.Icc (0:ℝ) x) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have h_sum_cont : ContinuousAt (fun s => s + s ^ 2) t :=
      continuousAt_id.add (continuousAt_id.pow 2)
    obtain ⟨_, htx⟩ := ht
    have h_log_cont := continuousAt_log_one_sub t (by linarith : 1 - t ≠ 0)
    exact h_sum_cont.add h_log_cont
  have h_integrable :
      IntervalIntegrable (fun t => t * (1 - 2 * t) / (1 - t))
        MeasureTheory.volume (0:ℝ) x := by
    have hcont_deriv :
        ContinuousOn (fun t => t * (1 - 2 * t) / (1 - t)) (Set.Icc (0:ℝ) x) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_integrand
      obtain ⟨_, htx⟩ := ht
      linarith [hx, htx]
    exact hcont_deriv.intervalIntegrable_of_Icc hx0
  have hftc :
      ∫ t in (0:ℝ)..x, (t * (1 - 2 * t) / (1 - t)) =
      (x + x ^ 2 + Real.log (1 - x)) -
      ((0:ℝ) + 0 ^ 2 + Real.log (1 - 0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 h_cont h_deriv_F h_integrable
  have hintegrand : ∀ t ∈ Set.Icc (0:ℝ) x, t * (1 - 2 * t) / (1 - t) ≥ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht2 : t ≤ 1 / 2 := by linarith [ht.2]
    have ht1 : 0 < 1 - t := by linarith
    apply div_nonneg (mul_nonneg ht0 (by linarith)) (le_of_lt ht1)
  have hintegral : 0 ≤ ∫ t in (0:ℝ)..x, t * (1 - 2 * t) / (1 - t) :=
    intervalIntegral.integral_nonneg hx0 hintegrand
  have hFx : x + x ^ 2 + Real.log (1 - x) ≥ 0 := by
    have := hftc ▸ hintegral
    linarith [hF0]
  linarith

private theorem continuousAt_sq_over_two_one_sub (t : ℝ) (ht : 1 - t ≠ 0) :
    ContinuousAt (fun s => s ^ 2 / (2 * (1 - s)) : ℝ → ℝ) t := by
  apply ContinuousAt.div
  · exact (continuousAt_id.pow 2 : ContinuousAt (fun s => s ^ 2) t)
  · show ContinuousAt (fun s => (2:ℝ) * (1 - s)) t
    exact continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  · show (2:ℝ) * (1 - t) ≠ 0
    exact mul_ne_zero (by norm_num) ht

private theorem continuousAt_F'_sharp (t : ℝ) (ht : 1 - t ≠ 0) :
    ContinuousAt (fun s => s ^ 2 / (2 * (1 - s) ^ 2) : ℝ → ℝ) t := by
  apply ContinuousAt.div
  · exact (continuousAt_id.pow 2 : ContinuousAt (fun s => s ^ 2) t)
  · show ContinuousAt (fun s => (2:ℝ) * (1 - s) ^ 2) t
    exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)
  · show (2:ℝ) * (1 - t) ^ 2 ≠ 0
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)

/-- **Sharper logarithmic bound.** For `x ∈ [0, 1)`,
`−log(1 − x) − x ≤ x² / (2(1−x))`.

**Proof.** Define `G(t) = t²/(2(1−t)) + log(1−t) + t`.
Show `G(0) = 0` and `G'(t) = t²/(2(1−t)²) ≥ 0` on `[0,x]`.
Apply the FTC to conclude `G(x) ≥ 0`. -/
theorem log_one_sub_le_sharp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) - x ≤ x ^ 2 / (2 * (1 - x)) := by
  have hx_ne : 1 - x ≠ 0 := by linarith
  have hF0 : (0:ℝ) ^ 2 / (2 * (1 - 0)) + Real.log (1 - 0) + 0 = 0 := by norm_num
  have h_cont :
      ContinuousOn (fun s => s ^ 2 / (2 * (1 - s)) + Real.log (1 - s) + s)
        (Set.Icc (0:ℝ) x) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have h_sq := continuousAt_sq_over_two_one_sub t (by linarith [hx1, ht.2])
    have h_log := continuousAt_log_one_sub t (by linarith [hx1, ht.2])
    exact (h_sq.add h_log).add continuousAt_id
  have h_deriv :
      ∀ t ∈ Set.Ioo (0:ℝ) x,
        HasDerivAt (fun s => s ^ 2 / (2 * (1 - s)) + Real.log (1 - s) + s)
          (t ^ 2 / (2 * (1 - t) ^ 2)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [hx1, ht.2]
    have h1 : HasDerivAt (fun s => s ^ 2 / (2 * (1 - s)))
        ((2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2) t := by
      have h_num : HasDerivAt (fun s => s ^ 2 : ℝ → ℝ) (2 * t) t :=
        (hasDerivAt_pow 2 t).congr_deriv (by ring)
      have h_den : HasDerivAt (fun s => 2 * (1 - s) : ℝ → ℝ) (-2) t := by
        have hd1 : HasDerivAt (fun _ : ℝ => (2:ℝ)) 0 t := hasDerivAt_const t 2
        have hd2 : HasDerivAt (fun s => (1:ℝ) - s) (-1) t := (hasDerivAt_id t).const_sub 1
        exact (hd1.mul hd2).congr_deriv (by ring)
      exact HasDerivAt.fun_div h_num h_den (mul_ne_zero (by norm_num) ht1)
    have h2 := hasDerivAt_log_one_sub t ht1
    have h3 : HasDerivAt (fun s => s) (1 : ℝ) t := hasDerivAt_id t
    have h_add : HasDerivAt (fun s => s ^ 2 / (2 * (1 - s)) + Real.log (1 - s) + s)
        ((2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2 + -(1 - t)⁻¹ + 1) t :=
      (h1.add h2).add h3
    have h_norm :
        ((2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2 + -(1 - t)⁻¹ + 1 :
          ℝ) = t ^ 2 / (2 * (1 - t) ^ 2) := by
      rw [show (2 * (1 - t)) ^ 2 = (4 : ℝ) * (1 - t) ^ 2 from by ring]
      rw [show (-(1 - t)⁻¹ : ℝ) = -1 / (1 - t) from by field_simp]
      field_simp [ht1]
      ring
    exact h_add.congr_deriv h_norm
  have h_int :
      IntervalIntegrable (fun t => t ^ 2 / (2 * (1 - t) ^ 2))
        MeasureTheory.volume (0:ℝ) x := by
    have hcont_deriv :
        ContinuousOn (fun t => t ^ 2 / (2 * (1 - t) ^ 2)) (Set.Icc (0:ℝ) x) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      exact continuousAt_F'_sharp t (by linarith [hx1, ht.2])
    exact hcont_deriv.intervalIntegrable_of_Icc hx0
  have hftc :
      ∫ t in (0:ℝ)..x, t ^ 2 / (2 * (1 - t) ^ 2) =
      (x ^ 2 / (2 * (1 - x)) + Real.log (1 - x) + x) -
      ((0:ℝ) ^ 2 / (2 * (1 - 0)) + Real.log (1 - 0) + 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 h_cont h_deriv h_int
  have hintegrand : ∀ t ∈ Set.Icc (0:ℝ) x, t ^ 2 / (2 * (1 - t) ^ 2) ≥ 0 := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [hx1, ht.2]
    have h_sq : t ^ 2 ≥ 0 := sq_nonneg t
    have h_den_pos : 0 < 2 * (1 - t) ^ 2 := by
      have h1 : 0 < (1 - t) ^ 2 := sq_pos_of_ne_zero ht1
      exact mul_pos (by norm_num) h1
    exact div_nonneg h_sq (le_of_lt h_den_pos)
  have hintegral : 0 ≤ ∫ t in (0:ℝ)..x, t ^ 2 / (2 * (1 - t) ^ 2) :=
    intervalIntegral.integral_nonneg hx0 hintegrand
  have hFx : x ^ 2 / (2 * (1 - x)) + Real.log (1 - x) + x ≥ 0 := by
    have := hftc ▸ hintegral
    norm_num at this ⊢
    linarith
  linarith

/-- **Individual weight bounded by operator norm.** `θ_i ≤ ‖θ‖_op`. -/
theorem le_weightOpNorm {r : ℕ} (θ : Fin r → ℝ) (i : Fin r) :
    θ i ≤ weightOpNorm θ := by
  unfold weightOpNorm
  split_ifs with h
  · exact Finset.le_sup' θ (Finset.mem_univ i)
  · have hr0 : r = 0 := by omega
    subst hr0; exact Fin.elim0 i

/-- **Product MGF bound.** For nonnegative weights `θ` and
`lam ∈ (0, 1/(2·‖θ‖_op))`:
`E[exp(lam · Q_θ)] ≤ Πᵢ (1 − 2·lam·θ_i)^(−1/2)`.

The product structure follows from independence of the `Z_i` via
`integral_fintype_prod_eq_prod` (Fubini for product measures). -/
theorem weightedChiSq_mgf_le {θ : Fin r → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / (2 * weightOpNorm θ)) :
    (Measure.pi fun _ : Fin r => gaussianReal 0 1)[fun Z =>
        Real.exp (lam * weightedChiSq θ Z)]
      ≤ ∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2) := by
  -- Step 1: exp(lam * ∑ θ_i Z_i²) = ∏ exp(lam * θ_i Z_i²)
  unfold weightedChiSq
  have hexp : ∀ Z : Fin r → ℝ,
      Real.exp (lam * ∑ i, θ i * (Z i) ^ 2) = ∏ i, Real.exp (lam * θ i * (Z i) ^ 2) := by
    intro Z
    rw [Finset.mul_sum, exp_sum]
    exact Finset.prod_congr rfl (fun i _ => by ring_nf)
  simp only [hexp]
  -- Step 2: Fubini factorization
  rw [integral_fintype_prod_eq_prod (fun i z => Real.exp (lam * θ i * z ^ 2))]
  -- Step 3: Per-factor bound via singleWeightedChiSq_mgf_le
  apply Finset.prod_le_prod₀
  · intro i _; positivity
  · intro i _
    by_cases hθi0 : θ i = 0
    · -- When θ_i = 0, MGF = E[exp(0)] = 1 ≤ (1 - 0)^(-1/2) = 1
      simp only [hθi0, mul_zero, Real.exp_zero, sub_zero]
      -- Goal: (gaussianReal 0 1)[fun _ => 1] ≤ 1 ^ (-(1:ℝ)/2)
      rw [one_rpow]
      -- Goal: (gaussianReal 0 1)[fun _ => 1] ≤ 1
      simp [integral_const]
    · apply singleWeightedChiSq_mgf_le (hθ i) hlam0
      -- Need: lam < 1/(2*θ_i). From hlam and θ_i ≤ weightOpNorm θ
      have hθle : θ i ≤ weightOpNorm θ :=
        le_weightOpNorm θ i
      have hθpos : 0 < θ i := lt_of_le_of_ne (hθ i) (Ne.symm hθi0)
      calc lam < 1 / (2 * weightOpNorm θ) := hlam
      _ ≤ 1 / (2 * θ i) := by
        apply div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity)
        nlinarith

end SteinGate
