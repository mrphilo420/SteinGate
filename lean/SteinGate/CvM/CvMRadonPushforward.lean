/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Radon Probability Measure Pushforward and Continuous Functional Transfer

This file formalizes the Radon probability measure pushforward transfer upgrading van der
Vaart--Wellner (§1.9) outer-expectation weak convergence to tight Borel probability measure
convergence along continuous functionals on `CvMIndex d → ℝ`.

## Roadmap
* compFunctional — ✔
* outerWeakConvergence_pushforward — ✔ (the substantive result; genuinely used by
  `CvMAnisotropyScan.lean` and `CvMPostHocKL.lean`)
* cvm_quadratic_functional_continuous — ✔ but a dead end on its own: it establishes
  continuity of the finite-grid quadratic functional `Q_J` only on a bounded domain
  (`|f j| ≤ C_f`, `|g j| ≤ C_f`), which is strictly weaker than the global,
  unbounded-domain uniform continuity `outerWeakConvergence_pushforward` demands of
  `Φ` via `hΦ_uc`. `Q_J` is *not* globally uniformly continuous (fix `ρ`, let
  `f j → ∞`: `|f j² - (f j - ρ)²| = ρ(2 f j - ρ) → ∞`), so this lemma cannot be
  discharged into `hΦ_uc` as stated.
* clipTo, clippedQuadraticFunctional, clippedQuadraticFunctional_uc,
  cvm_clipped_quadratic_pushforward_weak_convergence — ✔ closes the mismatch above:
  clipping each coordinate to `[-M, M]` before squaring makes the quadratic functional
  globally, unconditionally uniformly continuous (no boundedness hypothesis on the
  paths needed), so it instantiates directly into `outerWeakConvergence_pushforward`.
  This is the specific corollary the packaging-gap discussion called for — proved for
  every finite grid `J`, weight `w`, and clip radius `M`. What remains open is only the
  grid/clip-refinement limit (`J ↑ CvMIndex d`, `M → ∞`) recovering the untruncated
  integral `Q(f) = ∫ f² dν_d` from this family.

(A `cvm_radon_pushforward_weak_convergence` declaration formerly lived here as a
literal, unused alias of `outerWeakConvergence_pushforward` — same hypotheses, same
proof term calling the other verbatim. Removed as dead weight;
`preprints/13_dependence_robust_cvm/lean_support_index.md` has been updated to cite
`outerWeakConvergence_pushforward` directly instead.)
-/
import Mathlib
import SteinGate.CvM.CvMOuterWeakConvergence
import SteinGate.CvM.CvMLimitSpectral
import SteinGate.CvM.CvMEigenvalueBounds
import SteinGate.CvM.CvMLocalPower

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction NNReal

/-- A test function `g : ℝ → ℝ` composed with a functional `Φ`
    produces a test function on paths `f ↦ g (Φ f)`. -/
def compFunctional {d : ℕ} (g : ℝ → ℝ) (Φ : (CvMIndex d → ℝ) → ℝ) : (CvMIndex d → ℝ) → ℝ :=
  fun f => g (Φ f)

/-- Outer expectation weak convergence pushforward along continuous functionals:
    If `g : ℝ → ℝ` is bounded and uniformly continuous, and `Φ` is continuous/UC on paths,
    then `outerExpectationReal` of `g (Φ (Z_n))` converges to `outerExpectationReal` of `g (Φ (Ĝ_rel))`. -/
theorem outerWeakConvergence_pushforward {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    {k00 : ℕ} (l0 : CvMIndex d) (hl0 : l0 ∈ fixedNet d (4 ^ k00))
    (Φ : (CvMIndex d → ℝ) → ℝ)
    (hΦ_uc : ∀ ε > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |Φ f - Φ g| ≤ ε)
    (g : ℝ → ℝ) (C_g : ℝ) (hC_g : 0 ≤ C_g) (hg_bdd : ∀ x, |g x| ≤ C_g)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n)
        (fun ω => g (Φ (cvmPath l0 n ω))) C_g)
      atTop (𝓝 (outerExpectationReal (cvmLimitProcess d)
        (fun G => g (Φ (cvmLimitHatRel l0 G))) C_g)) := by
  have h_comp_bdd : ∀ f, |(g ∘ Φ) f| ≤ C_g := fun f => hg_bdd (Φ f)
  have h_comp_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g_path, (∀ j, |f j - g_path j| ≤ ρ) → |(g ∘ Φ) f - (g ∘ Φ) g_path| ≤ ε_h := by
    intro ε hε
    obtain ⟨δ, hδpos, hg_spec⟩ := hg_uc ε hε
    obtain ⟨ρ, hρpos, hΦ_spec⟩ := hΦ_uc δ hδpos
    refine ⟨ρ, hρpos, fun f g_path hdiff => ?_⟩
    dsimp [Function.comp]
    exact hg_spec (Φ f) (Φ g_path) (hΦ_spec f g_path hdiff)
  exact cvmOuterWeakConvergence hd l0 hl0 (g ∘ Φ) C_g hC_g h_comp_bdd h_comp_uc

/-- The discrete finite-grid quadratic Cramér--von Mises functional `Q_net(f) = ∑_{j ∈ J} w_j f(j)^2`
    is bounded and sup-norm uniformly continuous on bounded function spaces. -/
theorem cvm_quadratic_functional_continuous {d : ℕ} (J : Finset (CvMIndex d)) (w : CvMIndex d → ℝ)
    (hw : ∀ j, 0 ≤ w j) (C_f : ℝ) (_hC_f : 0 ≤ C_f) :
    ∀ ε > 0, ∃ ρ > 0, ∀ f g : CvMIndex d → ℝ,
      (∀ j, |f j| ≤ C_f) → (∀ j, |g j| ≤ C_f) →
      (∀ j, |f j - g j| ≤ ρ) →
      |∑ j ∈ J, w j * (f j)^2 - ∑ j ∈ J, w j * (g j)^2| ≤ ε := by
  intro ε hε
  have h_sum_w : 0 ≤ ∑ j ∈ J, w j := Finset.sum_nonneg (fun j _ => hw j)
  set M : ℝ := 2 * C_f * (∑ j ∈ J, w j) + 1 with hMdef
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ 2 * C_f * (∑ j ∈ J, w j) := by positivity
    linarith
  refine ⟨ε / M, div_pos hε hM_pos, fun f g hf_bdd hg_bdd hdiff => ?_⟩
  rw [← Finset.sum_sub_distrib]
  have h_diff_term : ∀ j ∈ J, |w j * (f j)^2 - w j * (g j)^2| ≤ w j * (2 * C_f) * (ε / M) := by
    intro j _
    have h_rw : w j * (f j)^2 - w j * (g j)^2 = w j * (f j - g j) * (f j + g j) := by ring
    rw [h_rw, abs_mul, abs_mul, abs_of_nonneg (hw j)]
    have h_add : |f j + g j| ≤ 2 * C_f := by
      have h1 : -C_f ≤ f j ∧ f j ≤ C_f := abs_le.mp (hf_bdd j)
      have h2 : -C_f ≤ g j ∧ g j ≤ C_f := abs_le.mp (hg_bdd j)
      rw [abs_le]
      constructor <;> linarith
    have h_sub : |f j - g j| ≤ ε / M := hdiff j
    have h_prod : |f j - g j| * |f j + g j| ≤ (ε / M) * (2 * C_f) := by
      have h_nonneg1 : 0 ≤ |f j - g j| := abs_nonneg _
      have h_nonneg2 : 0 ≤ |f j + g j| := abs_nonneg _
      have h_div_nonneg : 0 ≤ ε / M := div_nonneg hε.le hM_pos.le
      have h_cf_nonneg : 0 ≤ 2 * C_f := by linarith [abs_nonneg (f j)]
      exact mul_le_mul h_sub h_add h_nonneg2 h_div_nonneg
    have h_final : w j * (|f j - g j| * |f j + g j|) ≤ w j * ((ε / M) * (2 * C_f)) := by
      exact mul_le_mul_of_nonneg_left h_prod (hw j)
    linarith
  calc |∑ j ∈ J, (w j * (f j)^2 - w j * (g j)^2)|
      ≤ ∑ j ∈ J, |w j * (f j)^2 - w j * (g j)^2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, (w j * (2 * C_f) * (ε / M)) := Finset.sum_le_sum h_diff_term
    _ = (∑ j ∈ J, w j) * (2 * C_f) * (ε / M) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ ε := by
      have hM_ge : (∑ j ∈ J, w j) * (2 * C_f) ≤ M := by dsimp [M]; linarith
      have h1 : (∑ j ∈ J, w j) * (2 * C_f) * (ε / M) = ((∑ j ∈ J, w j) * (2 * C_f) / M) * ε := by ring
      rw [h1]
      have h2 : (∑ j ∈ J, w j) * (2 * C_f) / M ≤ 1 := (div_le_one hM_pos).mpr hM_ge
      have h3 : 0 ≤ ε := hε.le
      have h4 : ((∑ j ∈ J, w j) * (2 * C_f) / M) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right h2 h3
      linarith

/-! ## Closing the type mismatch: clip before squaring

`cvm_quadratic_functional_continuous` cannot discharge `outerWeakConvergence_pushforward`'s
`hΦ_uc` because that hypothesis demands uniform continuity of `Φ` on *all* of
`CvMIndex d → ℝ`, while the unclipped quadratic form `Q_J(f) = Σ_{j∈J} w_j f(j)^2` is not
globally uniformly continuous. Clipping each coordinate to `[-M, M]` before squaring fixes
this outright: `clipTo M` is globally 1-Lipschitz and bounded by `M` *unconditionally*
(no hypothesis on the input needed), so `f ↦ Σ_{j∈J} w_j (clipTo M (f j))^2` is globally
Lipschitz on the *entire* unbounded domain, and instantiates directly into
`outerWeakConvergence_pushforward` with no boundedness-relativized restatement of that
theorem and no separate boundedness lemma for `cvmPath`/`cvmLimitHatRel` required. -/

/-- Clip `x` into `[-M, M]`. -/
noncomputable def clipTo (M x : ℝ) : ℝ := max (-M) (min x M)

lemma abs_clipTo_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clipTo M x| ≤ M := by
  unfold clipTo
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- `clipTo M` is 1-Lipschitz on all of `ℝ`, unconditionally. -/
lemma clipTo_lipschitz (M x y : ℝ) : |clipTo M x - clipTo M y| ≤ |x - y| := by
  unfold clipTo
  rw [max_comm (-M) (min x M), max_comm (-M) (min y M)]
  calc |max (min x M) (-M) - max (min y M) (-M)|
      ≤ |min x M - min y M| := abs_max_sub_max_le_abs (min x M) (min y M) (-M)
    _ ≤ |x - y| := by
        have h := abs_min_sub_min_le_max x M y M
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg (x - y))] at h
        exact h

/-- The clipped finite-grid quadratic functional: clip each coordinate to `[-M, M]` before
    squaring and weighting. Unlike the raw `Q_J`, this is uniformly continuous on *all* of
    `CvMIndex d → ℝ`. -/
noncomputable def clippedQuadraticFunctional {d : ℕ} (J : Finset (CvMIndex d)) (w : CvMIndex d → ℝ)
    (M : ℝ) (f : CvMIndex d → ℝ) : ℝ :=
  ∑ j ∈ J, w j * (clipTo M (f j)) ^ 2

/-- `clippedQuadraticFunctional` is uniformly continuous on the *entire, unbounded* function
    space `CvMIndex d → ℝ` — no boundedness hypothesis on the paths is required, unlike
    `cvm_quadratic_functional_continuous`. -/
theorem clippedQuadraticFunctional_uc {d : ℕ} (J : Finset (CvMIndex d)) (w : CvMIndex d → ℝ)
    (hw : ∀ j, 0 ≤ w j) (M : ℝ) (hM : 0 ≤ M) :
    ∀ ε > 0, ∃ ρ > 0, ∀ f g : CvMIndex d → ℝ,
      (∀ j, |f j - g j| ≤ ρ) →
      |clippedQuadraticFunctional J w M f - clippedQuadraticFunctional J w M g| ≤ ε := by
  intro ε hε
  have h_sum_w : 0 ≤ ∑ j ∈ J, w j := Finset.sum_nonneg (fun j _ => hw j)
  set K : ℝ := 2 * M * (∑ j ∈ J, w j) + 1 with hKdef
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ 2 * M * (∑ j ∈ J, w j) := by positivity
    linarith
  refine ⟨ε / K, div_pos hε hK_pos, fun f g hdiff => ?_⟩
  unfold clippedQuadraticFunctional
  rw [← Finset.sum_sub_distrib]
  have h_diff_term : ∀ j ∈ J,
      |w j * (clipTo M (f j)) ^ 2 - w j * (clipTo M (g j)) ^ 2| ≤ w j * (2 * M) * (ε / K) := by
    intro j _
    have h_rw : w j * (clipTo M (f j)) ^ 2 - w j * (clipTo M (g j)) ^ 2
        = w j * (clipTo M (f j) - clipTo M (g j)) * (clipTo M (f j) + clipTo M (g j)) := by ring
    rw [h_rw, abs_mul, abs_mul, abs_of_nonneg (hw j)]
    have h_add : |clipTo M (f j) + clipTo M (g j)| ≤ 2 * M := by
      calc |clipTo M (f j) + clipTo M (g j)|
          ≤ |clipTo M (f j)| + |clipTo M (g j)| := abs_add_le _ _
        _ ≤ M + M := add_le_add (abs_clipTo_le hM (f j)) (abs_clipTo_le hM (g j))
        _ = 2 * M := by ring
    have h_sub : |clipTo M (f j) - clipTo M (g j)| ≤ ε / K :=
      (clipTo_lipschitz M (f j) (g j)).trans (hdiff j)
    have h_prod : |clipTo M (f j) - clipTo M (g j)| * |clipTo M (f j) + clipTo M (g j)|
        ≤ (ε / K) * (2 * M) := by
      have h_nonneg1 : 0 ≤ |clipTo M (f j) - clipTo M (g j)| := abs_nonneg _
      have h_nonneg2 : 0 ≤ |clipTo M (f j) + clipTo M (g j)| := abs_nonneg _
      have h_div_nonneg : 0 ≤ ε / K := div_nonneg hε.le hK_pos.le
      exact mul_le_mul h_sub h_add h_nonneg2 h_div_nonneg
    have h_final : w j * (|clipTo M (f j) - clipTo M (g j)| * |clipTo M (f j) + clipTo M (g j)|)
        ≤ w j * ((ε / K) * (2 * M)) := mul_le_mul_of_nonneg_left h_prod (hw j)
    linarith
  calc |∑ j ∈ J, (w j * (clipTo M (f j)) ^ 2 - w j * (clipTo M (g j)) ^ 2)|
      ≤ ∑ j ∈ J, |w j * (clipTo M (f j)) ^ 2 - w j * (clipTo M (g j)) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, (w j * (2 * M) * (ε / K)) := Finset.sum_le_sum h_diff_term
    _ = (∑ j ∈ J, w j) * (2 * M) * (ε / K) := by rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ ε := by
        have hK_ge : (∑ j ∈ J, w j) * (2 * M) ≤ K := by dsimp [K]; linarith
        have h1 : (∑ j ∈ J, w j) * (2 * M) * (ε / K)
            = ((∑ j ∈ J, w j) * (2 * M) / K) * ε := by ring
        rw [h1]
        have h2 : (∑ j ∈ J, w j) * (2 * M) / K ≤ 1 := (div_le_one hK_pos).mpr hK_ge
        have h3 : 0 ≤ ε := hε.le
        have h4 : ((∑ j ∈ J, w j) * (2 * M) / K) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right h2 h3
        linarith

/-- The specific corollary that instantiates the abstract pushforward machinery at a genuine
    quadratic Karhunen--Loève-type functional: since `clippedQuadraticFunctional J w M` is
    globally uniformly continuous (`clippedQuadraticFunctional_uc`, no boundedness hypothesis
    on the paths needed), it instantiates directly into `outerWeakConvergence_pushforward`.
    This closes the process-transfer chain from `cvmOuterWeakConvergence` for every finite
    grid `J`, weight `w`, and clip radius `M` — i.e. for the *truncated* quadratic KL
    functional. What remains open is only the grid/clip-refinement limit
    (`J ↑ CvMIndex d`, `M → ∞`) recovering the untruncated integral `Q(f) = ∫ f² dν_d`
    (equivalently `Σ_k λ_k Z_k²`) from this family; that refinement, not the pushforward
    instantiation itself, is the residual packaging gap. -/
theorem cvm_clipped_quadratic_pushforward_weak_convergence {d : ℕ} (hd : 1 ≤ d)
    [Nonempty (CvMIndex d)] {k00 : ℕ} (l0 : CvMIndex d) (hl0 : l0 ∈ fixedNet d (4 ^ k00))
    (J : Finset (CvMIndex d)) (w : CvMIndex d → ℝ) (hw : ∀ j, 0 ≤ w j) (M : ℝ) (hM : 0 ≤ M)
    (g : ℝ → ℝ) (C_g : ℝ) (hC_g : 0 ≤ C_g) (hg_bdd : ∀ x, |g x| ≤ C_g)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n)
        (fun ω => g (clippedQuadraticFunctional J w M (cvmPath l0 n ω))) C_g)
      atTop (𝓝 (outerExpectationReal (cvmLimitProcess d)
        (fun G => g (clippedQuadraticFunctional J w M (cvmLimitHatRel l0 G))) C_g)) :=
  outerWeakConvergence_pushforward hd l0 hl0 (clippedQuadraticFunctional J w M)
    (clippedQuadraticFunctional_uc J w hw M hM) g C_g hC_g hg_bdd hg_uc

/-! ## Remaining packaging gap

`cvm_clipped_quadratic_pushforward_weak_convergence` closes the pushforward instantiation
itself: for any finite grid `J`, nonnegative weights `w`, and clip radius `M`, the truncated
quadratic functional's weak convergence in outer expectation is fully formalized. What is
*not* yet formalized is the grid/clip-refinement limit recovering the full integral
`Q(f) = ∫ f² dν_d(f)` from `clippedQuadraticFunctional J w M` as `J ↑ CvMIndex d` and
`M → ∞` — this requires summability control of the *candidate* tensor eigenvalue family
(`tensorEigenval_summable` in `CvMKLSummability.lean` — a candidate-family bound, **not**
yet the trace-class property of `T_d` itself, since even/mixed-index completeness and
multiplicities are not yet connected to the operator) to control the tail/clip error
uniformly, and is the sole remaining step connecting Theorem `cvmOuterWeakConvergence`
to the spectral null law `Q(Ĝ_rel) = Σ_k λ_k Z_k²`. -/

end SteinGate
