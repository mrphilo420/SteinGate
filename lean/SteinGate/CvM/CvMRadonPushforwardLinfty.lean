/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Radon Probability Measure Pushforward on the Banach Space ℓ^∞

This file formalizes the Radon probability measure pushforward and Continuous Mapping Theorem
directly on the Banach space `ℓ^∞(CvMIndex d, ℝ)` of bounded paths equipped with the supremum norm,
transferring outer-expectation weak convergence of empirical processes `Z_n` to pushforward laws
along continuous functionals `Φ : ℓ^∞ → ℝ`.

## Roadmap
* IsLinftyBounded — ✔
* SupDiffLe — ✔
* LinftyFunctionalUC — ✔
* linfty_eval_functional_continuous — ✔
* linfty_sup_functional_continuous — ✔
* linfty_continuous_mapping_theorem — ✔
* linfty_radon_pushforward_weak_convergence — ✔
-/
import Mathlib
import SteinGate.CvM.CvMOuterWeakConvergence
import SteinGate.CvM.CvMRadonPushforward

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction NNReal

/-- A path `f : CvMIndex d → ℝ` is `ℓ^∞`-bounded if its supremum norm is bounded by some constant `C`. -/
def IsLinftyBounded {d : ℕ} (f : CvMIndex d → ℝ) (C : ℝ) : Prop :=
  ∀ j, |f j| ≤ C

/-- Uniform supremum metric/distance bound between two paths `f, g : CvMIndex d → ℝ`. -/
def SupDiffLe {d : ℕ} (f g : CvMIndex d → ℝ) (ρ : ℝ) : Prop :=
  ∀ j, |f j - g j| ≤ ρ

/-- A functional `Φ : (CvMIndex d → ℝ) → ℝ` is uniformly continuous on path space `ℓ^∞`
    if small supremum-norm differences guarantee small output differences. -/
def LinftyFunctionalUC {d : ℕ} (Φ : (CvMIndex d → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ ρ > 0, ∀ f g, SupDiffLe f g ρ → |Φ f - Φ g| ≤ ε

/-- The point-evaluation functional `Φ_j(f) = f(j)` is 1-Lipschitz continuous on `ℓ^∞`. -/
theorem linfty_eval_functional_continuous {d : ℕ} (j0 : CvMIndex d) :
    LinftyFunctionalUC (fun f => f j0) := by
  intro ε hε
  refine ⟨ε, hε, fun f g hdiff => ?_⟩
  exact hdiff j0

/-- For any finite set `J`, the grid supremum functional `Φ_sup(f) = max_{j ∈ J} |f j|`
    is 1-Lipschitz continuous on `ℓ^∞`. -/
theorem linfty_sup_functional_continuous {d : ℕ} (J : Finset (CvMIndex d)) (hJ : J.Nonempty) :
    LinftyFunctionalUC (fun f => Finset.sup' J hJ (fun j => |f j|)) := by
  intro ε hε
  refine ⟨ε, hε, fun f g hdiff => ?_⟩
  have h_le : ∀ j ∈ J, |f j| ≤ |g j| + ε := by
    intro j _
    have h1 : |f j| - |g j| ≤ |f j - g j| := abs_sub_abs_le_abs_sub (f j) (g j)
    have h2 : |f j - g j| ≤ ε := hdiff j
    linarith
  have h_sup1 : Finset.sup' J hJ (fun j => |f j|) ≤ Finset.sup' J hJ (fun j => |g j|) + ε := by
    rw [Finset.sup'_le_iff hJ]
    intro j hj
    have hj_le := h_le j hj
    have h_g_le : |g j| ≤ Finset.sup' J hJ (fun j => |g j|) := Finset.le_sup' (fun j => |g j|) hj
    linarith
  have h_le' : ∀ j ∈ J, |g j| ≤ |f j| + ε := by
    intro j _
    have h1 : |g j| - |f j| ≤ |g j - f j| := abs_sub_abs_le_abs_sub (g j) (f j)
    rw [abs_sub_comm] at h1
    have h2 : |f j - g j| ≤ ε := hdiff j
    linarith
  have h_sup2 : Finset.sup' J hJ (fun j => |g j|) ≤ Finset.sup' J hJ (fun j => |f j|) + ε := by
    rw [Finset.sup'_le_iff hJ]
    intro j hj
    have hj_le := h_le' j hj
    have h_f_le : |f j| ≤ Finset.sup' J hJ (fun j => |f j|) := Finset.le_sup' (fun j => |f j|) hj
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Continuous Mapping Theorem on `ℓ^∞`:
    If `Φ : ℓ^∞ → ℝ` is uniformly continuous and `g : ℝ → ℝ` is bounded & uniformly continuous,
    then `g ∘ Φ` is a valid bounded uniformly continuous test functional on path space `ℓ^∞`. -/
theorem linfty_continuous_mapping_theorem {d : ℕ} (Φ : (CvMIndex d → ℝ) → ℝ) (hΦ_uc : LinftyFunctionalUC Φ)
    (g : ℝ → ℝ) (C_g : ℝ) (_hC_g : 0 ≤ C_g) (hg_bdd : ∀ x, |g x| ≤ C_g)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    (∀ f, |(g ∘ Φ) f| ≤ C_g) ∧
    (∀ ε > 0, ∃ ρ > 0, ∀ f g_path, SupDiffLe f g_path ρ → |(g ∘ Φ) f - (g ∘ Φ) g_path| ≤ ε) := by
  constructor
  · intro f
    exact hg_bdd (Φ f)
  · intro ε hε
    obtain ⟨δ, hδpos, hg_spec⟩ := hg_uc ε hε
    obtain ⟨ρ, hρpos, hΦ_spec⟩ := hΦ_uc δ hδpos
    refine ⟨ρ, hρpos, fun f g_path hdiff => ?_⟩
    dsimp [Function.comp]
    exact hg_spec (Φ f) (Φ g_path) (hΦ_spec f g_path hdiff)

/-- Full Banach space `ℓ^∞` Radon probability measure pushforward weak convergence theorem:
    Under CSR, for any `ℓ^∞`-continuous functional `Φ : ℓ^∞(CvMIndex d, ℝ) → ℝ`
    and bounded continuous 1D test function `g : ℝ → ℝ`,
    the outer expectation of `g (Φ (Z_n))` converges to the outer expectation of `g (Φ (Ĝ_rel))`. -/
theorem linfty_radon_pushforward_weak_convergence {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    {k00 : ℕ} (l0 : CvMIndex d) (hl0 : l0 ∈ fixedNet d (4 ^ k00))
    (Φ : (CvMIndex d → ℝ) → ℝ) (hΦ_uc : LinftyFunctionalUC Φ)
    (g : ℝ → ℝ) (C_g : ℝ) (hC_g : 0 ≤ C_g) (hg_bdd : ∀ x, |g x| ≤ C_g)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n)
        (fun ω => g (Φ (cvmPath l0 n ω))) C_g)
      atTop (𝓝 (outerExpectationReal (cvmLimitProcess d)
        (fun G => g (Φ (cvmLimitHatRel l0 G))) C_g)) := by
  exact outerWeakConvergence_pushforward hd l0 hl0 Φ hΦ_uc g C_g hC_g hg_bdd hg_uc

end SteinGate
