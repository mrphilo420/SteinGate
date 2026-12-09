/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12: the per-corner concentration tail for the bivariate independence CvM grid

This module instantiates the a.e. McDiarmid bound (`Chaining/BoundedDifferenceConcentration`)
for the rank-restricted rectangle count `efronC`: the sample has `2n` coordinates, and
resampling one coordinate changes `efronC` by at most one almost surely
(`efronC_boundedDiff_ae`), so

`P(|efronC - k l / n| >= t) <= 2 exp (-t^2 / (2 * (2n)))`.

Combined with the corner bridge (`jointEdf = efronC / n` on the full-measure good set), this is
the per-corner budget consumed by the finite maximal inequality
(`CvM/BivariateIndependenceCvMGridMaximal.lean`).

## Roadmap

- ✔ `efronC_abs_sub_integral_ge_le` — the tail around the integral form of the mean.
- ✔ `efronC_tail` — the tail around the exact mean `k l / n`.
- ⏳ the corner wiring and the `(n+1)^2` union bound (`hD`).
-/
import SteinGate.Chaining.BoundedDifferenceConcentration
import SteinGate.CvM.BivariateIndependenceCvMMean

namespace SteinGate
open MeasureTheory ProbabilityTheory Finset Real
open scoped Real NNReal ENNReal

/-- **Per-corner McDiarmid tail for `efronC`.** The rank-restricted rectangle count deviates
from its mean by `t` with probability at most `2 exp(-t²/(2·(2n)))`: the sample has `2n`
coordinates and each coordinate changes `efronC` by at most one almost surely. -/
theorem efronC_abs_sub_integral_ge_le (n k l : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (efronMeasure n).real {ω | t ≤ |(efronC n k l hk1 hl1 hkn hln ω : ℝ)
        - ∫ ω, (efronC n k l hk1 hl1 hkn hln ω : ℝ) ∂(efronMeasure n)|}
      ≤ 2 * exp (-(t ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) := by
  have hn : 0 < n := lt_of_lt_of_le (by omega) hkn
  have hN : 0 < n + n := by omega
  have hfC : ∀ ω : EfronOmega n, |(efronC n k l hk1 hl1 hkn hln ω : ℝ)| ≤ (n : ℝ) := by
    intro ω
    have h0 : (efronC n k l hk1 hl1 hkn hln ω : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast efronC_le_n n k l hk1 hl1 hkn hln ω
    rw [abs_of_nonneg (by positivity)]
    exact h0
  exact measureReal_abs_sub_integral_ge_le_ae uniformOnUnitInterval (n + n) hN
    (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ))
    (efronC_measurable n k l hk1 hl1 hkn hln) (n : ℝ) (by positivity) hfC 1 one_pos
    (efronC_boundedDiff_ae n k l hk1 hl1 hkn hln) ht

/-- **Per-corner tail around the exact mean `k l / n`.** -/
theorem efronC_tail (n k l : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hl1 : 1 ≤ l) (hln : l ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    (efronMeasure n).real {ω | t ≤ |(efronC n k l hk1 hl1 hkn hln ω : ℝ)
        - (k : ℝ) * (l : ℝ) / (n : ℝ)|}
      ≤ 2 * exp (-(t ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) := by
  rw [← integral_efronC n k l hk1 hl1 hkn hln]
  exact efronC_abs_sub_integral_ge_le n k l hk1 hkn hl1 hln ht

end SteinGate
