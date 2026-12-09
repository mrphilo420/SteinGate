/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Instantiating the apparatus: the `√n(P_n − P)f` empirical-process normalization

**Continues the M4 bracket-residual chaining thread** (`GineNicklFirstTermExpectation.lean`,
`GineNicklRemainingTermsExpectation.lean`, `GineNicklDyadicIntervalCover.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`). Every term-wise estimate closed so far (`gineNickl_*TermPointwise
_le` and its expectation lifts) treats the "process value" `f : Ω → ℝ` as an *abstract* real-valued
function of the sample point — genuinely correct for the pure stopping-time algebra, but not yet
tied to Giné–Nickl's actual object, the normalized empirical process `Z_n(f) := √n(P_nf − Pf)` for
an i.i.d. sample. This file supplies that instantiation.

**What this closes.**
- `empiricalProcess` — `Z_n(f)(ω) := √n · ((1/n)·Σᵢf(Xᵢ(ω)) − ∫f dν)`, for a sample
  `X : Fin n → Ω → S` (each `X i` a coordinate of an i.i.d. draw, `ν` the common law) and a
  measurable `f : S → ℝ`.
- `abs_empiricalProcess_sub_le` — **the key oscillation-transfer lemma**: if two functions
  `f, g : S → ℝ` are uniformly within `d` of each other (`∀ s, |f s − g s| ≤ d` — exactly the
  bracket-width bound a nested cover like `GineNicklDyadicIntervalCover.lean`'s supplies), then
  their normalized empirical processes are uniformly within `2√n·d` of each other, *for every*
  `ω` — no randomness-specific argument needed beyond the triangle inequality applied twice (once
  to the sample average, once to the population integral). This is exactly the mechanism that
  turns `hosc`/`ell`, an *assumed* hypothesis throughout every term-wise pointwise core closed so
  far, into a *proved* fact once a genuine bracket cover supplies the width `d`.
- `empiricalProcess_hosc_dyadic` — composing the oscillation-transfer lemma with
  `GineNicklDyadicIntervalCover.lean`'s concrete `dyadicOscillation`: for `f, g` agreeing with
  the dyadic cell structure (within `2^{-k}` of each other on the cell containing `x`), the
  processes differ by at most `2√n·2^{-k}` — the exact `hosc` shape
  `gineNickl_firstTerm_pointwise_le`/`gineNickl_thirdTerm_pointwise_le`/
  `gineNickl_fourthTerm_pointwise_le` need, with `ell k ω := 2·√n·dyadicOscillation k (x ω)`.

**Honest scope note.** This instantiates the *normalization* and the *oscillation bound* it
induces — the piece every prior term-wise estimate assumed as `hosc`. The genuine i.i.d. sample
is now supplied by `GineNicklIIDSample.lean`: the abstract `IsIIDSample` bundle, plus the
concrete product-space instance (`iidSample`, `iidMeasure`, `iidSample_iIndepFun`,
`iidSample_identDistrib`, `iidSample_law`, `iidSample_isIIDSample`), together with the variance
identity `integral_empiricalProcess_sq` and the Chebyshev bound
`measureReal_empiricalProcess_abs_ge_le`. The remaining task is to match Giné–Nickl's explicit
constants (`4√n` etc.) in `(3.207)`–`(3.211)` to these two estimates. -/
import Mathlib
import SteinGate.GineNickl.GineNicklDyadicIntervalCover

namespace SteinGate

open MeasureTheory

/-- **The normalized empirical process** `Z_n(f) := √n·(P_nf − Pf)`, for a sample
`X : Fin n → Ω → S` and the common law `ν` of each coordinate. -/
noncomputable def empiricalProcess {S Ω : Type*} [MeasurableSpace S] (n : ℕ) (X : Fin n → Ω → S)
    (ν : Measure S) (f : S → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt n * ((1 / (n : ℝ)) * ∑ i, f (X i ω) - ∫ s, f s ∂ν)

/-- **The oscillation-transfer lemma**: two functions uniformly within `d` of each other induce
normalized empirical processes uniformly within `2√n·d` of each other, at *every* sample point —
the triangle inequality applied to the sample average and to the population integral separately,
each contributing at most `d`. -/
theorem abs_empiricalProcess_sub_le
    {S Ω : Type*} [MeasurableSpace S] (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → S) (ν : Measure S)
    [IsProbabilityMeasure ν] (f g : S → ℝ) (d : ℝ) (hd : 0 ≤ d) (hfg : ∀ s, |f s - g s| ≤ d)
    (hint_f : Integrable f ν) (hint_g : Integrable g ν) (ω : Ω) :
    |empiricalProcess n X ν f ω - empiricalProcess n X ν g ω| ≤ 2 * Real.sqrt n * d := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hstep : (1 / (n : ℝ)) * ∑ i, f (X i ω) - ∫ s, f s ∂ν
      - ((1 / (n : ℝ)) * ∑ i, g (X i ω) - ∫ s, g s ∂ν)
      = (1 / (n : ℝ)) * ∑ i, (f (X i ω) - g (X i ω)) - ∫ s, (f s - g s) ∂ν := by
    have hsum : (1 / (n : ℝ)) * ∑ i, (f (X i ω) - g (X i ω))
        = (1 / (n : ℝ)) * ∑ i, f (X i ω) - (1 / (n : ℝ)) * ∑ i, g (X i ω) := by
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [hsum, integral_sub hint_f hint_g]
    ring
  have hb1 : |(1 / (n : ℝ)) * ∑ i, (f (X i ω) - g (X i ω))| ≤ d := by
    calc |(1 / (n : ℝ)) * ∑ i, (f (X i ω) - g (X i ω))|
        = (1 / (n : ℝ)) * |∑ i, (f (X i ω) - g (X i ω))| := by
          rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |f (X i ω) - g (X i ω)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, d := by
          gcongr with i _
          exact hfg (X i ω)
      _ = d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hb2 : |∫ s, (f s - g s) ∂ν| ≤ d := by
    calc |∫ s, (f s - g s) ∂ν| ≤ ∫ s, |f s - g s| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _s, d ∂ν := by
          apply integral_mono_of_nonneg (ae_of_all _ fun s => abs_nonneg _) (integrable_const d)
          exact ae_of_all _ hfg
      _ = d := by rw [integral_const]; simp
  have hkey : |(1 / (n : ℝ)) * ∑ i, f (X i ω) - ∫ s, f s ∂ν
      - ((1 / (n : ℝ)) * ∑ i, g (X i ω) - ∫ s, g s ∂ν)| ≤ 2 * d := by
    rw [hstep]
    calc |(1 / (n : ℝ)) * ∑ i, (f (X i ω) - g (X i ω)) - ∫ s, (f s - g s) ∂ν|
        ≤ |(1 / (n : ℝ)) * ∑ i, (f (X i ω) - g (X i ω))| + |∫ s, (f s - g s) ∂ν| := by
          have := abs_add_le ((1 / (n : ℝ)) * ∑ i, (f (X i ω) - g (X i ω)))
            (-∫ s, (f s - g s) ∂ν)
          simpa [sub_eq_add_neg] using this
      _ ≤ d + d := add_le_add hb1 hb2
      _ = 2 * d := by ring
  unfold empiricalProcess
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt n * |(1 / (n : ℝ)) * ∑ i, f (X i ω) - ∫ s, f s ∂ν
      - ((1 / (n : ℝ)) * ∑ i, g (X i ω) - ∫ s, g s ∂ν)|
      ≤ Real.sqrt n * (2 * d) := mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt n * d := by ring

/-- **Composed with the concrete dyadic cover**: for `f, g` agreeing with the dyadic cell
structure at level `k` (within `2^{-k}` of each other for every sample point), the normalized
empirical processes differ by at most `2√n·2^{-k}` — the exact `hosc` shape the term-wise
pointwise cores need, with `ell k ω := 2·√n·dyadicOscillation k (x ω)`. -/
theorem empiricalProcess_hosc_dyadic
    {S Ω : Type*} [MeasurableSpace S] (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → S) (ν : Measure S)
    [IsProbabilityMeasure ν] (f g : S → ℝ) (k : ℕ) (hfg : ∀ s, |f s - g s| ≤ 1 / 2 ^ k)
    (hint_f : Integrable f ν) (hint_g : Integrable g ν) (ω : Ω) (x : Ω → ℝ) :
    |empiricalProcess n X ν f ω - empiricalProcess n X ν g ω|
      ≤ 2 * Real.sqrt n * dyadicOscillation k (x ω) := by
  have := abs_empiricalProcess_sub_le n hn X ν f g (1 / 2 ^ k) (by positivity) hfg hint_f hint_g ω
  simpa [dyadicOscillation] using this

end SteinGate
