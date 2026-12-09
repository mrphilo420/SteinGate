/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Uniform-in-j residual sup → 0 in probability

Closes the ✘ item from `SpatialAsymptotics/Chaining/Tightness.lean`'s honest scope:
the **uniform-in-`j` residual-sup → 0 in probability** complement to
`CvMChainingResidual.lean`'s per-`j` L²-residual.

With `m(n) := n²`, `cvmResidual_uniform_tail` (from `CvMResidualCount.lean`) gives:

  P(∃ q, threshold(n) < |cvmProcessRel l0 n q − cvmProcessRel l0 n (fixedRound n² q)|)
    ≤ ENNReal.ofReal (tail(n)),

where:
- threshold(n) = (2d)/√n + √n·(d/n²) → 0 as n → ∞
  (two summands each vanish: 2d/√n → 0 by constant-over-sqrt, and √n·d/n² ≤ d/n → 0);
- tail(n) = d·(n²+1)·n³/n⁶ → 0 as n → ∞
  (bounded by 2d/n for n ≥ 1, since n²+1 ≤ 2n²).

Since threshold(n) < ε eventually (for any ε > 0), the event {∃q, ε < |...|} is
a subset of {∃q, threshold < |...|}, so the probability bound applies.

## Roadmap
* `fixedRound_sq_threshold_tendsto` — threshold with m = n² tends to 0 as n → ∞. ✔
* `fixedRound_sq_tail_tendsto`      — tail d·(n²+1)·n³/n⁶ tends to 0 as n → ∞. ✔
* `cvmUniformResidual_tendsto`      — ∀ε η > 0, ∀ᶠ n, P(∃q, ε < |Δ(q)|) ≤ η. ✔
-/
import Mathlib
import SteinGate.CvM.CvMResidualCount

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

/-- The residual threshold `(2·(d:ℝ))/√n + √n·((d:ℝ)/n²)` tends to `0` as `n → ∞`.

**Part A:** `2d/√n → 0` (constant divided by √n which diverges).
**Part B:** `√n·(d/n²) ≤ d/n → 0`; the bound uses `√n ≤ n` for `n ≥ 1` (which holds
because `n ≤ n²` so `√n ≤ √(n²) = n`). -/
theorem fixedRound_sq_threshold_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => (2 * (d:ℝ)) / Real.sqrt n + Real.sqrt n * ((d:ℝ) / (n:ℝ)^2))
      atTop (𝓝 0) := by
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  -- Part A: (2·d)/√n → 0
  have hA : Tendsto (fun n : ℕ => (2 * (d:ℝ)) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  -- Part B: √n · (d/n²) → 0; squeeze between 0 and d/n
  have hB : Tendsto (fun n : ℕ => Real.sqrt n * ((d:ℝ) / (n:ℝ)^2)) atTop (𝓝 0) := by
    apply squeeze_zero'
    · -- nonnegativity
      filter_upwards with n; positivity
    · -- √n · (d/n²) ≤ d/n for n ≥ 1
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
      -- √n ≤ n: since n ≤ n², have √n ≤ √(n²) = n
      have hsqlen : Real.sqrt n ≤ (n:ℝ) := by
        have h : Real.sqrt (n:ℝ) ≤ Real.sqrt ((n:ℝ)^2) :=
          Real.sqrt_le_sqrt (by nlinarith [show (1:ℝ) ≤ n from by exact_mod_cast hn])
        rwa [Real.sqrt_sq hn'.le] at h
      -- √n · (d/n²) ≤ n · (d/n²) = d/n
      calc Real.sqrt n * ((d:ℝ) / (n:ℝ)^2)
          ≤ (n:ℝ) * ((d:ℝ) / (n:ℝ)^2) :=
              mul_le_mul_of_nonneg_right hsqlen (by positivity)
        _ = (d:ℝ) / (n:ℝ) := by field_simp
    · -- d/n → 0
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  -- Combine: A + B → 0 + 0 = 0
  have := hA.add hB
  simpa using this

/-- The tail bound `(d:ℝ)·((n:ℝ)²+1)·(n:ℝ)³/((n:ℝ)²)³` tends to `0` as `n → ∞`.

The expression equals `(d:ℝ)·((n:ℝ)²+1)/(n:ℝ)³`; for `n ≥ 1`,
`(n:ℝ)²+1 ≤ 2·(n:ℝ)²`, so the whole thing is at most `2d/n → 0`. -/
theorem fixedRound_sq_tail_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => (d:ℝ) * ((n:ℝ)^2 + 1) * (n:ℝ)^3 / ((n:ℝ)^2)^3)
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with n; positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    -- (n:ℝ)² + 1 ≤ 2·(n:ℝ)² for n ≥ 1
    have hbnd : (n:ℝ)^2 + 1 ≤ 2 * (n:ℝ)^2 := by nlinarith
    have h6pos : (0:ℝ) < ((n:ℝ)^2)^3 := by positivity
    calc (d:ℝ) * ((n:ℝ)^2 + 1) * (n:ℝ)^3 / ((n:ℝ)^2)^3
        ≤ (d:ℝ) * (2 * (n:ℝ)^2) * (n:ℝ)^3 / ((n:ℝ)^2)^3 := by
            apply div_le_div_of_nonneg_right _ h6pos.le
            have hd0 : (0:ℝ) ≤ (d:ℝ) := by positivity
            have hn2m1 : (0:ℝ) ≤ (n:ℝ)^2 - 1 := by nlinarith
            nlinarith [mul_nonneg (mul_nonneg hd0 hn2m1)
              (show (0:ℝ) ≤ (n:ℝ)^3 from by positivity)]
      _ = 2 * (d:ℝ) / (n:ℝ) := by field_simp
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- **Uniform-in-`j` residual sup → 0 in probability.**

For any `ε η > 0` and base-point `l0 : CvMIndex d`, eventually in `n` the sample measure of

  `{ω | ∃ q, ε < |cvmProcessRel l0 n q ω − cvmProcessRel l0 n (fixedRound (n²) q) ω|}`

is at most `ENNReal.ofReal η`.

**Proof route.** Fix `m(n) := n²`. Apply `cvmResidual_uniform_tail` to get
  `P(∃ q, threshold(n) < |Δ(q)|) ≤ ENNReal.ofReal (tail(n))`.
`fixedRound_sq_threshold_tendsto` gives `threshold(n) < ε` eventually;
`fixedRound_sq_tail_tendsto` gives `tail(n) ≤ η` eventually.
For such `n`: `{ε < |Δ(q)|} ⊆ {threshold < |Δ(q)|}` (since threshold < ε ≤ |Δ|),
so by `measure_mono` and `ENNReal.ofReal_le_ofReal` the bound holds. -/
theorem cvmUniformResidual_tendsto {d : ℕ} (_hd : 1 ≤ d) (l0 : CvMIndex d)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (cvmSampleMeasure d n) {ω | ∃ q : CvMIndex d,
          ε < |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound (n^2) q) ω|}
        ≤ ENNReal.ofReal η := by
  -- (1) Eventually threshold(n) < ε
  have hthresh_ev : ∀ᶠ n : ℕ in atTop,
      (2 * (d:ℝ)) / Real.sqrt n + Real.sqrt n * ((d:ℝ) / (n:ℝ)^2) < ε :=
    (fixedRound_sq_threshold_tendsto d).eventually (Iio_mem_nhds hε)
  -- (2) Eventually tail(n) ≤ η
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      (d:ℝ) * ((n:ℝ)^2 + 1) * (n:ℝ)^3 / ((n:ℝ)^2)^3 ≤ η := by
    filter_upwards [(fixedRound_sq_tail_tendsto d).eventually (Iio_mem_nhds hη)] with n hn
    linarith
  -- (3) Filter combination: pick n satisfying all three conditions
  filter_upwards [hthresh_ev, htail_ev, eventually_ge_atTop 1] with n hthresh htail hn1
  -- m = n^2 is positive since n ≥ 1
  have hm_pos : 0 < n^2 := Nat.pow_pos (by omega)
  -- Apply the uniform tail bound with m = n^2
  have hraw := cvmResidual_uniform_tail (d := d) (m := n^2) (n := n) hm_pos hn1 l0
  -- Key cast: ((n^2 : ℕ) : ℝ) = (n : ℝ)^2
  have hcast_sq : ((n^2:ℕ):ℝ) = (n:ℝ)^2 := by push_cast; ring
  -- Assemble: measure_mono + hraw + ofReal bound
  refine le_trans (measure_mono ?_) (hraw.trans ?_)
  · -- Set inclusion: {ε < |Δ|} ⊆ {threshold_raw < |Δ|}
    -- where threshold_raw = (2*d)/√n + √n*(d/((n^2:ℕ):ℝ))
    intro ω ⟨q, hq⟩
    refine ⟨q, ?_⟩
    -- Rewrite ((n^2:ℕ):ℝ) as (n:ℝ)^2 to match hthresh
    have hthresh_raw : (2 * (d:ℝ)) / Real.sqrt n + Real.sqrt n * ((d:ℝ) / ((n^2:ℕ):ℝ)) < ε := by
      rw [hcast_sq]; exact hthresh
    linarith
  · -- ENNReal.ofReal (raw_tail) ≤ ENNReal.ofReal η
    apply ENNReal.ofReal_le_ofReal
    -- Rewrite raw_tail using hcast_sq and apply htail
    calc (d:ℝ) * (((n^2:ℕ):ℝ) + 1) * (n:ℝ)^3 / ((n^2:ℕ):ℝ)^3
        = (d:ℝ) * ((n:ℝ)^2 + 1) * (n:ℝ)^3 / ((n:ℝ)^2)^3 := by push_cast; ring
      _ ≤ η := htail

end SteinGate
