/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The limit-side clip-refinement limit: `Q_M(Ĝ) → ‖Ĝ‖²_{L²(ν_d)}`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, WP4's grid/clip-refinement
limit — the limit-side prerequisites for `CvMQuadraticLimit.lean`'s final assembly. Two
pieces of this prerequisite work (`cvmLimitHat_lStar_eq_zero_ae`,
`cvmLimitHatRel_lStar_eq_cvmLimitHatMeas_ae`) were already closed in
`CvMRawOuterWeakConvergence.lean` and are simply imported/reused here, not re-proved. This
file supplies the remaining three:

* **`cvmLimitClippedIntegral`, `measurable_cvmLimitClippedIntegral`** — the clipped-integral
  functional `Q_M(G) := ∫ clip_M(cvmLimitHatMeas G)² dν_d` and its measurability in `G`
  (parameter integration, mirroring `CvMLimitHatJointMeasurable.lean`'s own
  `measurable_cvmLimitQ`).
* **`cvmLimitClippedIntegral_tendsto_norm_sq_ae`** — `Q_M(Ĝ) → ‖Ĝ‖²_{L²(ν_d)}` a.e., as
  `M → ∞` along `ℕ`: dominated convergence (`clip_M(x)² ≤ x²` unconditionally, so `x²`
  itself dominates; `clip_M(x) = x` exactly once `M ≥ |x|`), transported to
  `‖cvmLimitHatLp G‖²` via the a.e. coefficient identity `cvmLimitHatLp_coeFn_ae`.
* **`cvmLimitClippedIntegral_comp_g_tendsto_ae`, `tendsto_integral_g_cvmLimitClippedIntegral`**
  — bounded convergence after composing with a bounded continuous test function `g`: pointwise
  a.e. convergence of `g ∘ Q_M` (from continuity of `g`), then a second dominated-convergence
  pass (dominated by the constant `C` bounding `g`) upgrades this to convergence of the outer
  integral itself.
-/
import Mathlib
import SteinGate.CvM.CvMRawOuterWeakConvergence
import SteinGate.CvM.CvMLimitHatLp
import SteinGate.CvM.CvMGridQuadrature

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {d : ℕ}

/-- **The clipped-integral functional**: `Q_M(G) := ∫ clip_M(cvmLimitHatMeas G)² dν_d`. -/
noncomputable def cvmLimitClippedIntegral (M : ℝ) (G : CvMIndex d → ℝ) : ℝ :=
  ∫ j, (clipTo M (cvmLimitHatMeas G j)) ^ 2 ∂(cvmIndexMeasure d)

/-- **`Q_M` is measurable in `G`** — parameter integration, mirroring
`measurable_cvmLimitQ`. -/
theorem measurable_cvmLimitClippedIntegral (M : ℝ) :
    Measurable (cvmLimitClippedIntegral (d := d) M) := by
  unfold cvmLimitClippedIntegral
  have hclip : Measurable (fun x : ℝ => clipTo M x) := by unfold clipTo; fun_prop
  have hf : Measurable (fun p : (CvMIndex d → ℝ) × CvMIndex d =>
      (clipTo M (cvmLimitHatMeas p.1 p.2)) ^ 2) :=
    (hclip.comp measurable_cvmLimitHatMeas_uncurry).pow_const 2
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- **`clipTo M x ^ 2 ≤ x ^ 2` unconditionally**, for `M ≥ 0`. -/
theorem clipTo_sq_le_sq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : (clipTo M x) ^ 2 ≤ x ^ 2 := by
  unfold clipTo
  rcases le_total 0 x with hx | hx
  · have h1 : min x M ≤ x := min_le_left x M
    have h2 : 0 ≤ min x M := le_min hx hM
    rw [max_eq_right (by linarith : -M ≤ min x M)]
    nlinarith [mul_le_mul h1 h1 h2 (h2.trans h1)]
  · have hxM : x ≤ M := hx.trans hM
    rw [min_eq_left hxM]
    rcases le_total (-M) x with hcase | hcase
    · rw [max_eq_right hcase]
    · rw [max_eq_left hcase]
      have hcase' : M ≤ -x := by linarith
      nlinarith [mul_le_mul hcase' hcase' hM (hM.trans hcase')]

/-- **`clipTo M x = x` exactly once `M ≥ |x|`.** -/
theorem clipTo_eq_self_of_le (M x : ℝ) (hMx : |x| ≤ M) : clipTo M x = x := by
  unfold clipTo
  have h1 : x ≤ M := (abs_le.mp hMx).2
  have h2 : -M ≤ x := (abs_le.mp hMx).1
  rw [min_eq_left h1, max_eq_right h2]

/-- **`clipTo (k:ℝ) x → x` as `k → ∞` along `ℕ`.** -/
theorem tendsto_clipTo_nat_id (x : ℝ) :
    Tendsto (fun k : ℕ => clipTo (k : ℝ) x) atTop (𝓝 x) := by
  apply tendsto_atTop_of_eventually_const (i₀ := ⌈|x|⌉₊)
  intro k hk
  exact clipTo_eq_self_of_le k x (Nat.le_ceil |x| |>.trans (by exact_mod_cast hk))

/-- **`‖G‖²_{L²(ν_d)} = ∫ (Lp coercion)² dν_d`**, universally (no a.e. hypothesis). -/
theorem cvmLimitHatLp_norm_sq_eq_integral_coeFn_sq (G : CvMIndex d → ℝ) :
    ‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2
      = ∫ j, ((cvmLimitHatLp (cvmIndexMeasure d) G : CvMIndex d → ℝ) j) ^ 2
          ∂(cvmIndexMeasure d) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun j => ?_)
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

/-- **`Q_M(Ĝ) → cvmLimitQ(ν_d, Ĝ)` a.e., as `M → ∞` along `ℕ`.** The primary convergence
target: `cvmLimitQ` (`CvMLimitHatJointMeasurable.lean`) is *already* known measurable in
`G` (`measurable_cvmLimitQ`), unlike `‖cvmLimitHatLp G‖²` (Hilbert-valued measurability of
`cvmLimitHatLp` is a documented open gap) — so this is the unconditional convergence fact,
with the norm identification (`cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae` below) kept as a
separate a.e.-only corollary. -/
theorem cvmLimitClippedIntegral_tendsto_cvmLimitQ_ae (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d),
      Tendsto (fun k : ℕ => cvmLimitClippedIntegral (d := d) (k : ℝ) G) atTop
        (𝓝 (cvmLimitQ (cvmIndexMeasure d) G)) := by
  filter_upwards [cvmLimitHatMeas_memLp_two (cvmIndexMeasure d) (hd := hd)] with G hMemLp
  unfold cvmLimitClippedIntegral cvmLimitQ
  apply tendsto_integral_of_dominated_convergence (fun j => (cvmLimitHatMeas G j) ^ 2)
  · intro k
    have hclip : Measurable (fun x : ℝ => clipTo (k : ℝ) x) := by unfold clipTo; fun_prop
    exact ((hclip.comp (cvmLimitHatMeas_measurable_eval G)).pow_const 2).aestronglyMeasurable
  · exact hMemLp.integrable_sq
  · intro k
    filter_upwards with j
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact clipTo_sq_le_sq (by positivity) (cvmLimitHatMeas G j)
  · filter_upwards with j
    exact ((tendsto_clipTo_nat_id (cvmLimitHatMeas G j)).pow 2)

/-- **The identification corollary**: `cvmLimitQ(ν_d, Ĝ) = ‖Ĝ‖²_{L²(ν_d)}` a.e. — an a.e.
equality, sufficient for equality of laws and expectations without requiring
`‖cvmLimitHatLp G‖²` to be literally measurable in `G`. -/
theorem cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d),
      cvmLimitQ (cvmIndexMeasure d) G = ‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2 := by
  filter_upwards [cvmLimitHatLp_coeFn_ae (cvmIndexMeasure d) (hd := hd)] with G hcoeFn
  rw [cvmLimitHatLp_norm_sq_eq_integral_coeFn_sq]
  unfold cvmLimitQ
  refine integral_congr_ae ?_
  filter_upwards [hcoeFn] with j hj
  rw [hj]

/-- **`Q_M(Ĝ) → ‖Ĝ‖²_{L²(ν_d)}` a.e., as `M → ∞` along `ℕ`.** -/
theorem cvmLimitClippedIntegral_tendsto_norm_sq_ae (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d),
      Tendsto (fun k : ℕ => cvmLimitClippedIntegral (d := d) (k : ℝ) G) atTop
        (𝓝 (‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2)) := by
  filter_upwards [cvmLimitClippedIntegral_tendsto_cvmLimitQ_ae hd,
    cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae hd] with G htendsto heq
  rwa [heq] at htendsto

/-- **Bounded convergence after composing with a continuous test function `g`**: pointwise
a.e. convergence of `g ∘ Q_M` to `g ∘ cvmLimitQ`, immediate from continuity of `g`. -/
theorem cvmLimitClippedIntegral_comp_g_tendsto_cvmLimitQ_ae (hd : 1 ≤ d)
    [Nonempty (CvMIndex d)] (g : ℝ → ℝ) (hg_cont : Continuous g) :
    ∀ᵐ G ∂(cvmLimitProcess d),
      Tendsto (fun k : ℕ => g (cvmLimitClippedIntegral (d := d) (k : ℝ) G)) atTop
        (𝓝 (g (cvmLimitQ (cvmIndexMeasure d) G))) := by
  filter_upwards [cvmLimitClippedIntegral_tendsto_cvmLimitQ_ae hd] with G hG
  exact (hg_cont.tendsto _).comp hG

/-- **The outer-integral convergence to `cvmLimitQ`**: a second dominated-convergence pass
(dominated by the constant `C` bounding `g`) upgrades the pointwise a.e. convergence of
`g ∘ Q_M` to convergence of `∫ g ∘ Q_M dν` itself, targeting the (already measurable)
`cvmLimitQ`. -/
theorem tendsto_integral_g_cvmLimitClippedIntegral_to_cvmLimitQ (hd : 1 ≤ d)
    [Nonempty (CvMIndex d)] (g : ℝ → ℝ) (hg_cont : Continuous g) (C : ℝ)
    (hg_bdd : ∀ x, |g x| ≤ C) :
    Tendsto (fun k : ℕ =>
        ∫ G, g (cvmLimitClippedIntegral (d := d) (k : ℝ) G) ∂(cvmLimitProcess d)) atTop
      (𝓝 (∫ G, g (cvmLimitQ (cvmIndexMeasure d) G) ∂(cvmLimitProcess d))) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro k
    exact (hg_cont.measurable.comp (measurable_cvmLimitClippedIntegral (k : ℝ))).aestronglyMeasurable
  · exact integrable_const C
  · intro k
    filter_upwards with G
    rw [Real.norm_eq_abs]
    exact hg_bdd _
  · exact cvmLimitClippedIntegral_comp_g_tendsto_cvmLimitQ_ae hd g hg_cont

/-- **The `‖·‖²`-representative version**, via `cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae`. -/
theorem tendsto_integral_g_cvmLimitClippedIntegral (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (g : ℝ → ℝ) (hg_cont : Continuous g) (C : ℝ) (hg_bdd : ∀ x, |g x| ≤ C) :
    Tendsto (fun k : ℕ =>
        ∫ G, g (cvmLimitClippedIntegral (d := d) (k : ℝ) G) ∂(cvmLimitProcess d)) atTop
      (𝓝 (∫ G, g (‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2) ∂(cvmLimitProcess d))) := by
  have hbase := tendsto_integral_g_cvmLimitClippedIntegral_to_cvmLimitQ hd g hg_cont C hg_bdd
  have heq : (∫ G, g (cvmLimitQ (cvmIndexMeasure d) G) ∂(cvmLimitProcess d))
      = ∫ G, g (‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2) ∂(cvmLimitProcess d) := by
    refine integral_congr_ae ?_
    filter_upwards [cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae hd] with G hG
    rw [hG]
  rwa [heq] at hbase

/-- Pointwise clip error: outside the clip range the difference is at most `x²`. -/
theorem abs_clipTo_sq_sub_le_indicator {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |clipTo M x ^ 2 - x ^ 2| ≤ x ^ 2 * (if M < |x| then (1 : ℝ) else 0) := by
  by_cases hx : |x| ≤ M
  · rw [clipTo_eq_self_of_le M x hx, sub_self, abs_zero]
    rw [if_neg (not_lt.mpr hx), mul_zero]
  · have hx' : M < |x| := lt_of_not_ge hx
    rw [if_pos hx', mul_one]
    have hclip : |clipTo M x| ≤ M := abs_clipTo_le hM x
    have hsq : clipTo M x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hclip 2
    have hx2 : M ^ 2 < x ^ 2 := by
      conv_rhs => rw [← sq_abs]
      exact pow_lt_pow_left₀ hx' hM (by norm_num : (2 : ℕ) ≠ 0)
    have hnonpos : clipTo M x ^ 2 - x ^ 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    have hnn : (0 : ℝ) ≤ clipTo M x ^ 2 := sq_nonneg _
    linarith

/-- **The clip-removal error bound**: the clipped squared integral differs from the full one
by at most the mass of `f²` outside the clip range. -/
theorem abs_integral_clip_sq_sub_le {f : CvMIndex d → ℝ} (hf : Measurable f)
    (hint : Integrable (fun j => (f j) ^ 2) (cvmIndexMeasure d)) {M : ℝ} (hM : 0 ≤ M) :
    |∫ j, (clipTo M (f j)) ^ 2 ∂(cvmIndexMeasure d)
        - ∫ j, (f j) ^ 2 ∂(cvmIndexMeasure d)|
      ≤ ∫ j in {j : CvMIndex d | M < |f j|}, (f j) ^ 2 ∂(cvmIndexMeasure d) := by
  have hclip_cont : Continuous (clipTo M) := by unfold clipTo; fun_prop
  have hclip_meas : Measurable (fun j : CvMIndex d => (clipTo M (f j)) ^ 2) := by
    exact (hclip_cont.measurable.comp hf).pow_const 2
  have hclip_int : Integrable (fun j : CvMIndex d => (clipTo M (f j)) ^ 2)
      (cvmIndexMeasure d) := by
    apply Integrable.of_bound (C := M ^ 2) hclip_meas.aestronglyMeasurable
    filter_upwards with j
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_clipTo_le hM (f j)) 2
  have hmeas_set : MeasurableSet {j : CvMIndex d | M < |f j|} :=
    measurableSet_lt measurable_const hf.abs
  rw [← integral_sub hclip_int hint]
  calc |∫ j, ((clipTo M (f j)) ^ 2 - (f j) ^ 2) ∂(cvmIndexMeasure d)|
      ≤ ∫ j, |(clipTo M (f j)) ^ 2 - (f j) ^ 2| ∂(cvmIndexMeasure d) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ j, (f j) ^ 2 * (if M < |f j| then (1 : ℝ) else 0) ∂(cvmIndexMeasure d) := by
        apply integral_mono
        · exact (hclip_int.sub hint).abs
        · have hrew : (fun j : CvMIndex d => (f j) ^ 2 * (if M < |f j| then (1 : ℝ) else 0))
              = {j : CvMIndex d | M < |f j|}.indicator (fun j => (f j) ^ 2) := by
            funext j
            by_cases h : M < |f j| <;> simp [h]
          rw [hrew]
          exact hint.indicator hmeas_set
        · intro j
          exact abs_clipTo_sq_sub_le_indicator hM (f j)
    _ = ∫ j in {j : CvMIndex d | M < |f j|}, (f j) ^ 2 ∂(cvmIndexMeasure d) := by
        rw [show (fun j : CvMIndex d => (f j) ^ 2 * (if M < |f j| then (1 : ℝ) else 0))
              = {j : CvMIndex d | M < |f j|}.indicator (fun j => (f j) ^ 2) from by
            funext j
            by_cases h : M < |f j| <;> simp [h]]
        rw [integral_indicator hmeas_set]

end SteinGate
