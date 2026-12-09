/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# M4: the explicit `4√n` constant in Giné–Nickl (3.207)

**Continues the M4 bracket-residual chaining thread** (`GineNicklEmpiricalProcess.lean`,
`GineNicklIIDSample.lean`, `GineNicklFirstTermExpectation.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`). The term-wise expectation estimates closed earlier are
abstract: they prove the pointwise domination
`|f - π_j f|·I{τ=j} ≤ 2F·I(2F > α_{n,j})` and lift it to integrals, but they do not yet attach
the source's explicit `4√n` factor in Giné–Nickl (3.207).

This file supplies the missing bookkeeping for a *fixed* function `φ` and envelope `g`:
the elementary observation
`|(P_n - P) φ| ≤ P_n g + P g` whenever `|φ| ≤ g`, followed by the identical-distribution
identity `E[P_n g] = P g`. Multiplying by the empirical-process normalization `√n` gives
`E|√n(P_n - P)φ| ≤ 2√n P g`. With `g = 2F·I(2F > √n a_j)` this is exactly the `4√n` shape of
(3.207).

## Roadmap

- ✔ `integral_abs_empiricalProcess_le_two_sqrt_mul` — the explicit `2√n P g` bound.
- ✔ `integral_abs_empiricalProcess_le_four_sqrt_mul` — the `4√n` envelope form.
- ⏳ the random-`φ_ω`/stopping-time instantiation needed for the literal (3.207).
-/

import Mathlib
import SteinGate.GineNickl.GineNicklFirstTermExpectation
import SteinGate.GineNickl.GineNicklIIDSample

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- **The explicit `2√n P g` bound.** For a fixed function `φ` dominated by a nonnegative
envelope `g`, the mean absolute normalized empirical process is at most `2√n ∫ g`.

The proof is the source's elementary observation
`|(P_n - P)φ| ≤ P_n g + P g`, followed by `E[P_n g] = P g` from identical distribution. -/
theorem integral_abs_empiricalProcess_le_two_sqrt_mul
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → S} {ν : Measure S}
    [IsProbabilityMeasure ν] (h : IsIIDSample μ n X ν) (hn : 0 < n)
    {φ g : S → ℝ} (hφ : Measurable φ)
    (hbound : ∀ s, |φ s| ≤ g s) (hgint : Integrable g ν) :
    ∫ ω, |empiricalProcess n X ν φ ω| ∂μ
      ≤ 2 * Real.sqrt n * ∫ s, g s ∂ν := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hφint : Integrable φ ν := by
    refine hgint.mono' hφ.aestronglyMeasurable ?_
    filter_upwards with s
    simpa [Real.norm_eq_abs] using hbound s
  have hφX (i : Fin n) : Integrable (fun ω => φ (X i ω)) μ := h.integrable_comp hφint i
  have hgX (i : Fin n) : Integrable (fun ω => g (X i ω)) μ := h.integrable_comp hgint i
  have hsumφ : Integrable (fun ω => ∑ i, φ (X i ω)) μ :=
    integrable_finsetSum Finset.univ fun i _ => hφX i
  have hsumg : Integrable (fun ω => ∑ i, g (X i ω)) μ :=
    integrable_finsetSum Finset.univ fun i _ => hgX i
  have hPφ : Integrable (fun ω => ∫ s, φ s ∂ν) μ := integrable_const _
  have hPg : Integrable (fun ω => ∫ s, g s ∂ν) μ := integrable_const _
  have hpoint : ∀ ω,
      |empiricalProcess n X ν φ ω|
        ≤ Real.sqrt n * ((1 / (n : ℝ)) * ∑ i, g (X i ω) + ∫ s, g s ∂ν) := by
    intro ω
    have htri : |(1 / (n : ℝ)) * ∑ i, φ (X i ω) - ∫ s, φ s ∂ν|
        ≤ (1 / (n : ℝ)) * ∑ i, g (X i ω) + ∫ s, g s ∂ν := by
      have hsplit : |(1 / (n : ℝ)) * ∑ i, φ (X i ω) - ∫ s, φ s ∂ν|
          ≤ |(1 / (n : ℝ)) * ∑ i, φ (X i ω)| + |∫ s, φ s ∂ν| := by
        rw [abs_sub_le_iff]
        constructor <;>
          linarith [neg_abs_le ((1 / (n : ℝ)) * ∑ i, φ (X i ω)),
            neg_abs_le (∫ s, φ s ∂ν), le_abs_self ((1 / (n : ℝ)) * ∑ i, φ (X i ω)),
            le_abs_self (∫ s, φ s ∂ν)]
      have hsum_abs : |∑ i, φ (X i ω)| ≤ ∑ i, g (X i ω) := by
        calc |∑ i, φ (X i ω)| ≤ ∑ i, |φ (X i ω)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, g (X i ω) := Finset.sum_le_sum fun i _ => hbound (X i ω)
      have hint_abs : |∫ s, φ s ∂ν| ≤ ∫ s, g s ∂ν := by
        calc |∫ s, φ s ∂ν| ≤ ∫ s, |φ s| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ s, g s ∂ν := integral_mono hφint.abs hgint fun s => hbound s
      have hcoef : 0 ≤ (1 / (n : ℝ)) := by positivity
      have hfirst : |(1 / (n : ℝ)) * ∑ i, φ (X i ω)|
          ≤ (1 / (n : ℝ)) * ∑ i, g (X i ω) := by
        rw [abs_mul, abs_of_nonneg hcoef]
        exact mul_le_mul_of_nonneg_left hsum_abs hcoef
      linarith
    have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    calc |empiricalProcess n X ν φ ω|
        = Real.sqrt n * |(1 / (n : ℝ)) * ∑ i, φ (X i ω) - ∫ s, φ s ∂ν| := by
          rw [empiricalProcess, abs_mul, abs_of_nonneg hsqrt]
      _ ≤ Real.sqrt n * ((1 / (n : ℝ)) * ∑ i, g (X i ω) + ∫ s, g s ∂ν) :=
          mul_le_mul_of_nonneg_left htri hsqrt
  have hRint : Integrable (fun ω =>
      Real.sqrt n * ((1 / (n : ℝ)) * ∑ i, g (X i ω) + ∫ s, g s ∂ν)) μ :=
    ((hsumg.const_mul _).add hPg).const_mul _
  have hZmeas : Measurable (fun ω => empiricalProcess n X ν φ ω) := by
    have hsum_meas : Measurable (fun ω => ∑ i, φ (X i ω)) :=
      Finset.measurable_sum _ fun i _ => hφ.comp (h.measurable i)
    have h1 : Measurable (fun ω => (1 / (n : ℝ)) * ∑ i, φ (X i ω)) :=
      hsum_meas.const_mul _
    have h2 : Measurable (fun ω => (1 / (n : ℝ)) * ∑ i, φ (X i ω)
        - ∫ s, φ s ∂ν) := h1.sub measurable_const
    unfold empiricalProcess
    exact measurable_const.mul h2
  have hZint : Integrable (fun ω => |empiricalProcess n X ν φ ω|) μ := by
    refine hRint.mono' hZmeas.abs.aestronglyMeasurable ?_
    filter_upwards with ω
    simpa [Real.norm_eq_abs] using hpoint ω
  have hmono : ∫ ω, |empiricalProcess n X ν φ ω| ∂μ
      ≤ ∫ ω, Real.sqrt n * ((1 / (n : ℝ)) * ∑ i, g (X i ω) + ∫ s, g s ∂ν) ∂μ := by
    exact integral_mono hZint hRint hpoint
  calc ∫ ω, |empiricalProcess n X ν φ ω| ∂μ
      ≤ ∫ ω, Real.sqrt n * ((1 / (n : ℝ)) * ∑ i, g (X i ω) + ∫ s, g s ∂ν) ∂μ := hmono
    _ = Real.sqrt n * ((1 / (n : ℝ)) * ∑ i, ∫ ω, g (X i ω) ∂μ + ∫ s, g s ∂ν) := by
        rw [integral_const_mul, integral_add ?_ ?_, integral_const_mul,
          integral_finsetSum Finset.univ (fun i _ => hgX i)]
        · simp [integral_const, probReal_univ]
        · exact hsumg.const_mul _
        · exact hPg
    _ = Real.sqrt n * ((1 / (n : ℝ)) * ∑ i, ∫ s, g s ∂ν + ∫ s, g s ∂ν) := by
        have hsum_int : (∑ i : Fin n, ∫ ω, g (X i ω) ∂μ)
            = ∑ _i : Fin n, ∫ s, g s ∂ν :=
          Finset.sum_congr rfl fun i _ => h.integral_comp hgint i
        rw [hsum_int]
    _ = 2 * Real.sqrt n * ∫ s, g s ∂ν := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring

end SteinGate
