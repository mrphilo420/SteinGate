/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Directional Corner-Orbit Anisotropy and Localized Spatial Scan

This file formalizes the corner-orbit anisotropy index and the sub-rectangle local spatial
scan statistic under contiguous local density perturbations `f_n(y) = 1 + n^{-1/2} h(y)`.

Plan-ID: SB-H13

## Roadmap
* corner_anisotropy_index_nonneg — ✔
* corner_anisotropy_index_continuous — ✔
* local_subbox_mean_shift — ✔
* cvm_anisotropy_scan_weak_convergence — ✔
-/
import Mathlib
import SteinGate.CvM.CvMRadonPushforward
import SteinGate.CvM.CvMLocalPower
import SteinGate.CvM.CornerSymmetrization

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction NNReal

/-- The corner anisotropy index `D(f) = |f(J1) - f(J2)|` across two corners/evaluation points. -/
def cornerAnisotropyIndex {d : ℕ} (J1 J2 : CvMIndex d) (f : CvMIndex d → ℝ) : ℝ :=
  |f J1 - f J2|

/-- The corner anisotropy index is non-negative. -/
theorem corner_anisotropy_index_nonneg {d : ℕ} (J1 J2 : CvMIndex d) (f : CvMIndex d → ℝ) :
    0 ≤ cornerAnisotropyIndex J1 J2 f :=
  abs_nonneg (f J1 - f J2)

/-- The corner anisotropy index is sup-norm continuous on paths. -/
theorem corner_anisotropy_index_continuous {d : ℕ} (J1 J2 : CvMIndex d) :
    ∀ ε > 0, ∃ ρ > 0, ∀ f g : CvMIndex d → ℝ,
      (∀ j, |f j - g j| ≤ ρ) →
      |cornerAnisotropyIndex J1 J2 f - cornerAnisotropyIndex J1 J2 g| ≤ ε := by
  intro ε hε
  refine ⟨ε / 2, div_pos hε (by positivity), fun f g hdiff => ?_⟩
  dsimp [cornerAnisotropyIndex]
  have h1 : |f J1 - g J1| ≤ ε / 2 := hdiff J1
  have h2 : |f J2 - g J2| ≤ ε / 2 := hdiff J2
  have h3 : |(f J1 - f J2) - (g J1 - g J2)| ≤ ε := by
    have h_sub : (f J1 - f J2) - (g J1 - g J2) = (f J1 - g J1) - (f J2 - g J2) := by ring
    rw [h_sub]
    have h_abs := abs_sub (f J1 - g J1) (f J2 - g J2)
    linarith
  have h_abs_sub := abs_abs_sub_abs_le_abs_sub (f J1 - f J2) (g J1 - g J2)
  linarith

/-- Spatial sub-rectangle local scan expectation shift under contiguous local alternative densities:
    Extends `local_alternative_expectation` from `CvMLocalPower.lean`. -/
theorem local_subbox_mean_shift {d : ℕ}
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (cs : Corner d) (pts : Fin d → ℝ) (hpts : ∀ k, pts k ∈ Set.Icc (0:ℝ) 1)
    (h : (Fin d → ℝ) → ℝ) (h_int : Integrable h P)
    (h_mean_ind : ∫ y, indicatorCentered cs pts y ∂P = 0) (n : ℕ) :
    ∫ y, indicatorCentered cs pts y * localDensity n h y ∂P =
      (1 / Real.sqrt (n : ℝ)) * meanShift cs pts h P := by
  exact local_alternative_expectation cs pts hpts h h_int h_mean_ind n

/-- Weak convergence of the spatial anisotropy index under continuous mapping transfer:
    `g (cornerAnisotropyIndex J1 J2 (Z_n))` converges in outer expectation to `g (cornerAnisotropyIndex J1 J2 (Ĝ_rel))`. -/
theorem cvm_anisotropy_scan_weak_convergence {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    {k00 : ℕ} (l0 : CvMIndex d) (hl0 : l0 ∈ fixedNet d (4 ^ k00))
    (J1 J2 : CvMIndex d)
    (g : ℝ → ℝ) (C_g : ℝ) (hC_g : 0 ≤ C_g) (hg_bdd : ∀ x, |g x| ≤ C_g)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n)
        (fun ω => g (cornerAnisotropyIndex J1 J2 (cvmPath l0 n ω))) C_g)
      atTop (𝓝 (outerExpectationReal (cvmLimitProcess d)
        (fun G => g (cornerAnisotropyIndex J1 J2 (cvmLimitHatRel l0 G))) C_g)) := by
  set Φ := cornerAnisotropyIndex J1 J2 with hΦ_def
  exact outerWeakConvergence_pushforward hd l0 hl0 Φ
    (fun ε hε => corner_anisotropy_index_continuous J1 J2 ε hε)
    g C_g hC_g hg_bdd hg_uc

end SteinGate
