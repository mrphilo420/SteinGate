/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `cvmLimitHat`'s `l0`-relativized version

Packaging step for the Gaussian-chaining route
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7.2), needed for Step 8's assembly: `cvmProcessRel`/`cvmPath` (the pre-limit quantities
Step 5 controls) are `l0`-relativized (`cvmProcessRel l0 n j ω = Z_j(ω) - Z_{l0}(ω)`), so
the limit-side quantity Step 8 needs to compare against must be relativized the same way.

`cvmLimitHatRel_outerExpectation_h_diff_le` reuses
`cvmLimitHat_outerExpectation_h_diff_le` (Step 7) directly, applied to the composed test
functional `h' f := h (fun j => f j - f l0)` — `h'` inherits `h`'s boundedness exactly and
`h`'s uniform continuity at twice the scale (`ρ/2` in, `ρ` out, via the triangle
inequality on the two independent differences), so no new mathematical content is needed —
purely a change-of-test-function application.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatOuterExpectation

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- **`cvmLimitHat`'s `l0`-relativized version**, matching `cvmProcessRel`/`cvmPath`'s own
`l0`-relativized convention. -/
noncomputable def cvmLimitHatRel {d : ℕ} (l0 : CvMIndex d) (G : CvMIndex d → ℝ)
    (j : CvMIndex d) : ℝ :=
  cvmLimitHat G j - cvmLimitHat G l0

/-- **The relativized analogue of `cvmLimitHat_outerExpectation_h_diff_le`.** -/
theorem cvmLimitHatRel_outerExpectation_h_diff_le {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (l0 : CvMIndex d)
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (_hC : 0 ≤ C) (hh_bdd : ∀ f, |h f| ≤ C)
    {ρ ε_h : ℝ} (_hε_h : 0 ≤ ε_h)
    (hh_uc : ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h)
    {k0 : ℕ} (hktail : (∑' m : ℕ, cvmLimitChainThreshold d (m + k0)) ≤ ρ / 2) :
    outerExpectation (cvmLimitProcess d)
        (fun G => ENNReal.ofReal |h (cvmLimitHatRel l0 G)
          - h (fun j => G (fixedRound (4 ^ k0) j) - G (fixedRound (4 ^ k0) l0))|)
      ≤ ENNReal.ofReal ε_h + ENNReal.ofReal (2 * C) * (cvmLimitProcess d) (cvmLimitGoodEvent d k0)ᶜ := by
  set h' : (CvMIndex d → ℝ) → ℝ := fun f => h (fun j => f j - f l0) with hh'def
  have hh'_bdd : ∀ f, |h' f| ≤ C := fun f => hh_bdd _
  have hh'_uc : ∀ f g, (∀ j, |f j - g j| ≤ ρ / 2) → |h' f - h' g| ≤ ε_h := by
    intro f g hfg
    apply hh_uc
    intro j
    have h1 := hfg j
    have h2 := hfg l0
    calc |(f j - f l0) - (g j - g l0)| = |(f j - g j) - (f l0 - g l0)| := by congr 1; ring
      _ ≤ |f j - g j| + |f l0 - g l0| := abs_sub _ _
      _ ≤ ρ / 2 + ρ / 2 := add_le_add h1 h2
      _ = ρ := by ring
  have hbase := cvmLimitHat_outerExpectation_h_diff_le hd h' C _hC hh'_bdd _hε_h hh'_uc hktail
  have heq1 : ∀ G : CvMIndex d → ℝ, h' (cvmLimitHat G) = h (cvmLimitHatRel l0 G) :=
    fun _ => rfl
  have heq2 : ∀ G : CvMIndex d → ℝ, h' (fun j : CvMIndex d => G (fixedRound (4 ^ k0) j))
      = h (fun j : CvMIndex d => G (fixedRound (4 ^ k0) j) - G (fixedRound (4 ^ k0) l0)) :=
    fun _ => rfl
  simpa [heq1, heq2] using hbase

end SteinGate
