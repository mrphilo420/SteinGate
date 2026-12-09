/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Tail convergence from the BUC theorem

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, stage 3/4 ("tail
convergence"). Converts `CvMSpectralIdentification.lean`'s bounded-uniformly-continuous
test-expectation convergence (`cvm_normStat_tendsto_weightedChiSquare`) into convergence of
the rejection-tail probability at the critical value from `CvMCriticalValue.lean`.

**Route.** A generic outer-probability lemma, `outerProbability_Ioi_tendsto_of_buc`: given
BUC test-expectation convergence to a limit law `ν` and `ν{q} = 0`, the outer probability
`P*{q < T_n}` converges to `ν(q, ∞)`. The proof sandwiches the (possibly non-measurable)
event indicator between two Lipschitz "ramp" functions around `q` — `cvmRampLower`
(`0` at `q`, rising to `1` by `q+w`) and `cvmRampUpper` (`0` at `q-w`, reaching `1` by `q`) —
whose outer expectations bound the outer probability via `outerExpectationReal_mono` and
`outerExpectationReal_indicator`, and whose `ν`-integrals converge to `ν(q,∞)` as the ramp
width `w → 0` via dominated convergence (using `ν{q}=0` only for the upper ramp, since its
pointwise limit is the indicator of `[q,∞)`, not `(q,∞)`). Specializing to the CvM setting
(`cvm_normStat_tendsto_weightedChiSquare` as the BUC hypothesis, `cvmNullLaw`/
`cvmCriticalValue` as `ν`/`q`) gives `cvm_null_rejection_probability_tendsto`. The rejection
event's genuine measurability (`measurable_omegaBarSqD`, `CvMOmegaBarMeasurable.lean`)
upgrades this from an outer probability to an ordinary one.
-/
import Mathlib
import SteinGate.CvM.CvMOuterExpectation
import SteinGate.CvM.CvMCriticalValue
import SteinGate.CvM.CvMSpectralIdentification
import SteinGate.CvM.CvMOmegaBarMeasurable

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Outer-expectation helper lemmas -/

/-- Outer expectation absorbs an added finite constant. -/
theorem outerExpectation_add_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    outerExpectation μ (fun ω => f ω + c) = outerExpectation μ f + c := by
  apply le_antisymm
  · have hle := outerExpectation_add_le μ f (fun _ => c)
    have hconst : outerExpectation μ (fun _ : Ω => c) = c := by
      rw [outerExpectation_eq_lintegral_of_measurable μ measurable_const, lintegral_const,
        measure_univ, mul_one]
    rwa [hconst] at hle
  · rw [le_outerExpectation_iff]
    intro H hHmeas hfcH
    have hHc : ∀ ω, c ≤ H ω := fun ω =>
      le_trans (CanonicallyOrderedAdd.le_add_self c (f ω)) (show f ω + c ≤ H ω from hfcH ω)
    have hHsub : Measurable (fun ω => H ω - c) := hHmeas.sub measurable_const
    have hfHsub : f ≤ (fun ω => H ω - c) := fun ω =>
      (ENNReal.le_sub_iff_add_le_right hc (hHc ω)).mpr (show f ω + c ≤ H ω from hfcH ω)
    have hle2 : outerExpectation μ f ≤ ∫⁻ ω, (H ω - c) ∂μ :=
      outerExpectation_le_lintegral_of_measurable_ge μ hHsub hfHsub
    have hHeq : (fun ω => (H ω - c) + c) = H :=
      funext (fun ω => tsub_add_cancel_of_le (hHc ω))
    have hlintH : ∫⁻ ω, (H ω - c) ∂μ + c = ∫⁻ ω, H ω ∂μ := by
      calc ∫⁻ ω, (H ω - c) ∂μ + c
          = ∫⁻ ω, (H ω - c) ∂μ + ∫⁻ _ω : Ω, c ∂μ := by
            rw [lintegral_const, measure_univ, mul_one]
        _ = ∫⁻ ω, ((H ω - c) + c) ∂μ := (lintegral_add_left hHsub (fun _ => c)).symm
        _ = ∫⁻ ω, H ω ∂μ := by rw [hHeq]
    calc outerExpectation μ f + c ≤ (∫⁻ ω, (H ω - c) ∂μ) + c := by gcongr
      _ = ∫⁻ ω, H ω ∂μ := hlintH

/-- `outerExpectationReal` of a set's indicator (shift `C = 1`) equals the ordinary measure
of the set, exactly — valid for an arbitrary (possibly non-measurable) `s`. -/
theorem outerExpectationReal_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) :
    outerExpectationReal μ (s.indicator (fun _ => (1 : ℝ))) 1 = (μ s).toReal := by
  unfold outerExpectationReal
  have heq : (fun ω => ENNReal.ofReal (s.indicator (fun _ => (1 : ℝ)) ω + 1))
      = (fun ω => s.indicator (fun _ => (1 : ℝ≥0∞)) ω + 1) := by
    funext ω
    by_cases h : ω ∈ s
    · simp [Set.indicator_of_mem h, ENNReal.ofReal_add]
    · simp [Set.indicator_of_notMem h]
  rw [heq, outerExpectation_add_const μ _ (by norm_num : (1 : ℝ≥0∞) ≠ ⊤),
    outerExpectation_indicator, ENNReal.toReal_add (measure_ne_top μ s) (by norm_num)]
  norm_num

/-- `outerExpectationReal` is monotone in the function, for a common bound `C`. -/
theorem outerExpectationReal_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ ω, |f ω| ≤ C) (hg : ∀ ω, |g ω| ≤ C) (hfg : ∀ ω, f ω ≤ g ω) :
    outerExpectationReal μ f C ≤ outerExpectationReal μ g C := by
  unfold outerExpectationReal
  have hmono : outerExpectation μ (fun ω => ENNReal.ofReal (f ω + C))
      ≤ outerExpectation μ (fun ω => ENNReal.ofReal (g ω + C)) :=
    outerExpectation_mono μ (fun ω => ENNReal.ofReal_le_ofReal (by linarith [hfg ω]))
  have hfin_g : outerExpectation μ (fun ω => ENNReal.ofReal (g ω + C)) ≤ ENNReal.ofReal (2 * C) :=
    outerExpectation_le_of_bound μ (fun ω =>
      ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hg ω)).2]))
  have htoreal := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin_g) hmono
  linarith [htoreal]

/-! ### Lipschitz ramp functions around a threshold -/

/-- The lower ramp: `0` at and below `q`, rising linearly to `1` by `q + w`. -/
noncomputable def cvmRampLower (q w x : ℝ) : ℝ := max 0 (min 1 ((x - q) / w))

/-- The upper ramp: `0` at and below `q - w`, rising linearly to `1` by `q`. -/
noncomputable def cvmRampUpper (q w x : ℝ) : ℝ := max 0 (min 1 ((x - (q - w)) / w))

theorem cvmRampLower_nonneg (q w x : ℝ) : 0 ≤ cvmRampLower q w x := le_max_left _ _
theorem cvmRampLower_le_one (q w x : ℝ) : cvmRampLower q w x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)
theorem cvmRampUpper_nonneg (q w x : ℝ) : 0 ≤ cvmRampUpper q w x := le_max_left _ _
theorem cvmRampUpper_le_one (q w x : ℝ) : cvmRampUpper q w x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem cvmRampLower_lipschitz (q w : ℝ) (hw : 0 < w) (x y : ℝ) :
    |cvmRampLower q w x - cvmRampLower q w y| ≤ |x - y| / w := by
  unfold cvmRampLower
  have h1 : |max 0 (min 1 ((x - q) / w)) - max 0 (min 1 ((y - q) / w))|
      ≤ max |(0 : ℝ) - 0| |min 1 ((x - q) / w) - min 1 ((y - q) / w)| :=
    abs_max_sub_max_le_max 0 (min 1 ((x - q) / w)) 0 (min 1 ((y - q) / w))
  have h2 : |min 1 ((x - q) / w) - min 1 ((y - q) / w)|
      ≤ max |(1 : ℝ) - 1| |(x - q) / w - (y - q) / w| :=
    abs_min_sub_min_le_max 1 ((x - q) / w) 1 ((y - q) / w)
  have e1 : max |(0 : ℝ) - 0| |min 1 ((x - q) / w) - min 1 ((y - q) / w)|
      = |min 1 ((x - q) / w) - min 1 ((y - q) / w)| := by
    rw [sub_self, abs_zero]; exact max_eq_right (abs_nonneg _)
  have e2 : max |(1 : ℝ) - 1| |(x - q) / w - (y - q) / w| = |(x - q) / w - (y - q) / w| := by
    rw [sub_self, abs_zero]; exact max_eq_right (abs_nonneg _)
  have h3 : (x - q) / w - (y - q) / w = (x - y) / w := by
    rw [div_sub_div_same]; congr 1; ring
  calc |max 0 (min 1 ((x - q) / w)) - max 0 (min 1 ((y - q) / w))|
      ≤ max |(0 : ℝ) - 0| |min 1 ((x - q) / w) - min 1 ((y - q) / w)| := h1
    _ = |min 1 ((x - q) / w) - min 1 ((y - q) / w)| := e1
    _ ≤ max |(1 : ℝ) - 1| |(x - q) / w - (y - q) / w| := h2
    _ = |(x - q) / w - (y - q) / w| := e2
    _ = |x - y| / w := by rw [h3, abs_div, abs_of_pos hw]

theorem cvmRampUpper_lipschitz (q w : ℝ) (hw : 0 < w) (x y : ℝ) :
    |cvmRampUpper q w x - cvmRampUpper q w y| ≤ |x - y| / w := by
  unfold cvmRampUpper
  have h1 : |max 0 (min 1 ((x - (q - w)) / w)) - max 0 (min 1 ((y - (q - w)) / w))|
      ≤ max |(0 : ℝ) - 0| |min 1 ((x - (q - w)) / w) - min 1 ((y - (q - w)) / w)| :=
    abs_max_sub_max_le_max 0 (min 1 ((x - (q - w)) / w)) 0 (min 1 ((y - (q - w)) / w))
  have h2 : |min 1 ((x - (q - w)) / w) - min 1 ((y - (q - w)) / w)|
      ≤ max |(1 : ℝ) - 1| |(x - (q - w)) / w - (y - (q - w)) / w| :=
    abs_min_sub_min_le_max 1 ((x - (q - w)) / w) 1 ((y - (q - w)) / w)
  have e1 : max |(0 : ℝ) - 0| |min 1 ((x - (q - w)) / w) - min 1 ((y - (q - w)) / w)|
      = |min 1 ((x - (q - w)) / w) - min 1 ((y - (q - w)) / w)| := by
    rw [sub_self, abs_zero]; exact max_eq_right (abs_nonneg _)
  have e2 : max |(1 : ℝ) - 1| |(x - (q - w)) / w - (y - (q - w)) / w|
      = |(x - (q - w)) / w - (y - (q - w)) / w| := by
    rw [sub_self, abs_zero]; exact max_eq_right (abs_nonneg _)
  have h3 : (x - (q - w)) / w - (y - (q - w)) / w = (x - y) / w := by
    rw [div_sub_div_same]; congr 1; ring
  calc |max 0 (min 1 ((x - (q - w)) / w)) - max 0 (min 1 ((y - (q - w)) / w))|
      ≤ max |(0 : ℝ) - 0| |min 1 ((x - (q - w)) / w) - min 1 ((y - (q - w)) / w)| := h1
    _ = |min 1 ((x - (q - w)) / w) - min 1 ((y - (q - w)) / w)| := e1
    _ ≤ max |(1 : ℝ) - 1| |(x - (q - w)) / w - (y - (q - w)) / w| := h2
    _ = |(x - (q - w)) / w - (y - (q - w)) / w| := e2
    _ = |x - y| / w := by rw [h3, abs_div, abs_of_pos hw]

theorem cvmRampLower_uc (q w : ℝ) (hw : 0 < w) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x - y| ≤ δ → |cvmRampLower q w x - cvmRampLower q w y| ≤ ε := by
  intro ε hε
  refine ⟨w * ε, by positivity, fun x y hxy => ?_⟩
  have hlip := cvmRampLower_lipschitz q w hw x y
  have hle : |x - y| / w ≤ ε := by
    rw [div_le_iff₀ hw, mul_comm]; exact hxy
  linarith [hlip, hle]

theorem cvmRampUpper_uc (q w : ℝ) (hw : 0 < w) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x - y| ≤ δ → |cvmRampUpper q w x - cvmRampUpper q w y| ≤ ε := by
  intro ε hε
  refine ⟨w * ε, by positivity, fun x y hxy => ?_⟩
  have hlip := cvmRampUpper_lipschitz q w hw x y
  have hle : |x - y| / w ≤ ε := by
    rw [div_le_iff₀ hw, mul_comm]; exact hxy
  linarith [hlip, hle]

theorem cvmRampLower_le_indicator_Ioi (q w : ℝ) (hw : 0 < w) (x : ℝ) :
    cvmRampLower q w x ≤ (Set.Ioi q).indicator (fun _ => (1 : ℝ)) x := by
  unfold cvmRampLower
  rcases le_or_gt x q with hx | hx
  · rw [Set.indicator_of_notMem (by simp [hx])]
    have : (x - q) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    have hmin : min 1 ((x - q) / w) ≤ 0 := le_trans (min_le_right _ _) this
    exact max_le (le_refl 0) hmin
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    exact max_le (by norm_num) (min_le_left _ _)

theorem indicator_Ioi_le_cvmRampUpper (q w : ℝ) (hw : 0 < w) (x : ℝ) :
    (Set.Ioi q).indicator (fun _ => (1 : ℝ)) x ≤ cvmRampUpper q w x := by
  unfold cvmRampUpper
  rcases le_or_gt x q with hx | hx
  · rw [Set.indicator_of_notMem (by simp [hx])]
    exact le_max_left 0 (min 1 ((x - (q - w)) / w))
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    have hge1 : 1 ≤ (x - (q - w)) / w := by
      rw [le_div_iff₀ hw]; linarith
    have hmin : min 1 ((x - (q - w)) / w) = 1 := min_eq_left hge1
    rw [hmin]
    exact le_max_right _ _

/-- Pointwise convergence of the lower ramp to `(Ioi q).indicator 1` as the width `→ 0`. -/
theorem cvmRampLower_tendsto (q : ℝ) (x : ℝ) :
    Tendsto (fun k : ℕ => cvmRampLower q (1 / (k + 1 : ℝ)) x) atTop
      (𝓝 ((Set.Ioi q).indicator (fun _ => (1 : ℝ)) x)) := by
  rcases le_or_gt x q with hx | hx
  · have heq : ∀ k : ℕ, cvmRampLower q (1 / (k + 1 : ℝ)) x = 0 := by
      intro k
      have hwpos : (0:ℝ) < 1 / (k + 1 : ℝ) := by positivity
      unfold cvmRampLower
      have hnp : (x - q) / (1 / (k + 1 : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hwpos.le
      have hmin : min 1 ((x - q) / (1 / (k + 1 : ℝ))) ≤ 0 := le_trans (min_le_right _ _) hnp
      exact le_antisymm (max_le (le_refl 0) hmin) (le_max_left _ _)
    rw [Set.indicator_of_notMem (by simp [hx])]
    have heqfun : (fun k : ℕ => cvmRampLower q (1 / (k + 1 : ℝ)) x) = fun _ => (0 : ℝ) :=
      funext heq
    rw [heqfun]
    exact tendsto_const_nhds
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    have hxq : 0 < x - q := by linarith
    have hev : ∀ᶠ k : ℕ in atTop, cvmRampLower q (1 / (k + 1 : ℝ)) x = 1 := by
      have hten : Tendsto (fun k : ℕ => (x - q) * (k + 1 : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop hxq (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      filter_upwards [hten.eventually_ge_atTop 1] with k hk
      unfold cvmRampLower
      have hwpos : (0:ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have heqw : (x - q) / (1 / (k + 1 : ℝ)) = (x - q) * (k + 1 : ℝ) := by
        field_simp
      have hge1 : 1 ≤ (x - q) / (1 / (k + 1 : ℝ)) := by rw [heqw]; linarith [hk]
      rw [min_eq_left hge1, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    exact (tendsto_congr' hev).mpr tendsto_const_nhds

/-- Pointwise convergence of the upper ramp to `(Ici q).indicator 1` as the width `→ 0`. -/
theorem cvmRampUpper_tendsto (q : ℝ) (x : ℝ) :
    Tendsto (fun k : ℕ => cvmRampUpper q (1 / (k + 1 : ℝ)) x) atTop
      (𝓝 ((Set.Ici q).indicator (fun _ => (1 : ℝ)) x)) := by
  rcases le_or_gt q x with hx | hx
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx)]
    have heq : ∀ k : ℕ, cvmRampUpper q (1 / (k + 1 : ℝ)) x = 1 := by
      intro k
      have hwpos : (0:ℝ) < 1 / (k + 1 : ℝ) := by positivity
      unfold cvmRampUpper
      have hge1 : 1 ≤ (x - (q - 1 / (k + 1 : ℝ))) / (1 / (k + 1 : ℝ)) := by
        rw [le_div_iff₀ hwpos]; linarith
      rw [min_eq_left hge1, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    have heqfun : (fun k : ℕ => cvmRampUpper q (1 / (k + 1 : ℝ)) x) = fun _ => (1 : ℝ) :=
      funext heq
    rw [heqfun]
    exact tendsto_const_nhds
  · rw [Set.indicator_of_notMem (by simp [not_le.mpr hx])]
    have hqx : 0 < q - x := by linarith
    have hev : ∀ᶠ k : ℕ in atTop, cvmRampUpper q (1 / (k + 1 : ℝ)) x = 0 := by
      have hten : Tendsto (fun k : ℕ => (q - x) * (k + 1 : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop hqx (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      filter_upwards [hten.eventually_ge_atTop 1] with k hk
      unfold cvmRampUpper
      have hwpos : (0:ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hstep : 1 / (k + 1 : ℝ) ≤ q - x :=
        (div_le_iff₀ (by positivity : (0:ℝ) < (k + 1 : ℝ))).mpr hk
      have hnp : (x - (q - 1 / (k + 1 : ℝ))) / (1 / (k + 1 : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hstep]) hwpos.le
      have hmin : min 1 ((x - (q - 1 / (k + 1 : ℝ))) / (1 / (k + 1 : ℝ))) ≤ 0 :=
        le_trans (min_le_right _ _) hnp
      exact le_antisymm (max_le (le_refl 0) hmin) (le_max_left _ _)
    exact (tendsto_congr' hev).mpr tendsto_const_nhds

theorem cvmRampLower_integral_tendsto (q : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Tendsto (fun k : ℕ => ∫ x, cvmRampLower q (1 / (k + 1 : ℝ)) x ∂ν) atTop
      (𝓝 (ν.real (Set.Ioi q))) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun k x => cvmRampLower q (1 / (k + 1 : ℝ)) x)
    (f := (Set.Ioi q).indicator (fun _ => (1 : ℝ))) (fun _ => (1 : ℝ))
    (fun k => (Continuous.aestronglyMeasurable (by unfold cvmRampLower; fun_prop)))
    (integrable_const 1)
    (fun k => Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cvmRampLower_nonneg q _ x)]
      exact cvmRampLower_le_one q _ x))
    (Filter.Eventually.of_forall (fun x => cvmRampLower_tendsto q x))
  have hind : ∫ x, (Set.Ioi q).indicator (fun _ => (1:ℝ)) x ∂ν = ν.real (Set.Ioi q) :=
    integral_indicator_one measurableSet_Ioi
  rwa [hind] at hlim

theorem cvmRampUpper_integral_tendsto (q : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hq : ν {q} = 0) :
    Tendsto (fun k : ℕ => ∫ x, cvmRampUpper q (1 / (k + 1 : ℝ)) x ∂ν) atTop
      (𝓝 (ν.real (Set.Ioi q))) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun k x => cvmRampUpper q (1 / (k + 1 : ℝ)) x)
    (f := (Set.Ici q).indicator (fun _ => (1 : ℝ))) (fun _ => (1 : ℝ))
    (fun k => (Continuous.aestronglyMeasurable (by unfold cvmRampUpper; fun_prop)))
    (integrable_const 1)
    (fun k => Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cvmRampUpper_nonneg q _ x)]
      exact cvmRampUpper_le_one q _ x))
    (Filter.Eventually.of_forall (fun x => cvmRampUpper_tendsto q x))
  have hind : ∫ x, (Set.Ici q).indicator (fun _ => (1:ℝ)) x ∂ν = ν.real (Set.Ici q) :=
    integral_indicator_one measurableSet_Ici
  rw [hind] at hlim
  have hatomless : ν.real (Set.Ici q) = ν.real (Set.Ioi q) := by
    have hsplit : Set.Ici q = ({q} : Set ℝ) ∪ Set.Ioi q := by
      ext y; simp [Set.mem_Ici, Set.mem_Ioi, le_iff_lt_or_eq, eq_comm, or_comm]
    have hdisj : Disjoint ({q} : Set ℝ) (Set.Ioi q) := by
      rw [Set.disjoint_singleton_left]; simp
    rw [hsplit, measureReal_union hdisj measurableSet_Ioi]
    simp [Measure.real, hq]
  rwa [hatomless] at hlim

/-! ### The generic BUC tail-convergence lemma -/

/-- **Outer-probability tail convergence from BUC test-expectation convergence.** If bounded
uniformly continuous test expectations of `T_n` under `μ_n` converge to the corresponding
`ν`-expectation, and `ν` gives zero mass to `{q}`, then the (possibly outer) probability of
`{q < T_n}` converges to `ν(q, ∞)`. -/
theorem outerProbability_Ioi_tendsto_of_buc {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (μn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (μn n)]
    (Tn : ∀ n, Ωn n → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (q : ℝ)
    (hconv : ∀ (g : ℝ → ℝ) (C : ℝ), 0 ≤ C → (∀ x, |g x| ≤ C) →
      (∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) →
      Tendsto (fun n => outerExpectationReal (μn n) (fun ω => g (Tn n ω)) C) atTop
        (𝓝 (∫ x, g x ∂ν)))
    (hq : ν {q} = 0) :
    Tendsto (fun n => (μn n).real {ω | q < Tn n ω}) atTop (𝓝 (ν.real (Set.Ioi q))) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlowerk := cvmRampLower_integral_tendsto q ν
  have hupperk := cvmRampUpper_integral_tendsto q ν hq
  rw [Metric.tendsto_atTop] at hlowerk hupperk
  obtain ⟨K1, hK1⟩ := hlowerk (η / 3) (by linarith)
  obtain ⟨K2, hK2⟩ := hupperk (η / 3) (by linarith)
  set K := max K1 K2 with hKdef
  set w : ℝ := 1 / (K + 1 : ℝ) with hwdef
  have hwpos : 0 < w := by rw [hwdef]; positivity
  have hL1 := hK1 K (le_max_left _ _)
  have hL2 := hK2 K (le_max_right _ _)
  rw [← hwdef] at hL1 hL2
  rw [Real.dist_eq] at hL1 hL2
  have hconvL := hconv (cvmRampLower q w) 1 (by norm_num)
    (fun x => by rw [abs_of_nonneg (cvmRampLower_nonneg q w x)]; exact cvmRampLower_le_one q w x)
    (cvmRampLower_uc q w hwpos)
  have hconvU := hconv (cvmRampUpper q w) 1 (by norm_num)
    (fun x => by rw [abs_of_nonneg (cvmRampUpper_nonneg q w x)]; exact cvmRampUpper_le_one q w x)
    (cvmRampUpper_uc q w hwpos)
  rw [Metric.tendsto_atTop] at hconvL hconvU
  obtain ⟨N1, hN1⟩ := hconvL (η / 3) (by linarith)
  obtain ⟨N2, hN2⟩ := hconvU (η / 3) (by linarith)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have hd1 := hN1 n hn1
  have hd2 := hN2 n hn2
  rw [Real.dist_eq] at hd1 hd2
  set A : Set (Ωn n) := {ω | q < Tn n ω} with hAdef
  have hsqueezeL : outerExpectationReal (μn n) (fun ω => cvmRampLower q w (Tn n ω)) 1
      ≤ (μn n A).toReal := by
    have hpt : ∀ ω, cvmRampLower q w (Tn n ω) ≤ A.indicator (fun _ => (1:ℝ)) ω := by
      intro ω
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem h]
        exact cvmRampLower_le_one q w (Tn n ω)
      · rw [Set.indicator_of_notMem h]
        have hxq : Tn n ω ≤ q := not_lt.mp h
        unfold cvmRampLower
        have hnp : (Tn n ω - q) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hwpos.le
        exact max_le (le_refl 0) (le_trans (min_le_right _ _) hnp)
    have hboundL : ∀ ω, |cvmRampLower q w (Tn n ω)| ≤ 1 := fun ω => by
      rw [abs_of_nonneg (cvmRampLower_nonneg q w (Tn n ω))]
      exact cvmRampLower_le_one q w (Tn n ω)
    have hboundA : ∀ ω, |A.indicator (fun _ => (1:ℝ)) ω| ≤ 1 := fun ω => by
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem h]; norm_num
      · rw [Set.indicator_of_notMem h]; norm_num
    have hmono := outerExpectationReal_mono (μn n) (by norm_num : (0:ℝ) ≤ 1) hboundL hboundA hpt
    rwa [outerExpectationReal_indicator (μn n) A] at hmono
  have hsqueezeU : (μn n A).toReal
      ≤ outerExpectationReal (μn n) (fun ω => cvmRampUpper q w (Tn n ω)) 1 := by
    have hpt : ∀ ω, A.indicator (fun _ => (1:ℝ)) ω ≤ cvmRampUpper q w (Tn n ω) := by
      intro ω
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem h]
        have hxq : q < Tn n ω := h
        unfold cvmRampUpper
        have hge1 : 1 ≤ (Tn n ω - (q - w)) / w := by rw [le_div_iff₀ hwpos]; linarith
        rw [min_eq_left hge1]
        exact le_max_right _ _
      · rw [Set.indicator_of_notMem h]
        exact cvmRampUpper_nonneg q w (Tn n ω)
    have hboundA : ∀ ω, |A.indicator (fun _ => (1:ℝ)) ω| ≤ 1 := fun ω => by
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem h]; norm_num
      · rw [Set.indicator_of_notMem h]; norm_num
    have hboundU : ∀ ω, |cvmRampUpper q w (Tn n ω)| ≤ 1 := fun ω => by
      rw [abs_of_nonneg (cvmRampUpper_nonneg q w (Tn n ω))]
      exact cvmRampUpper_le_one q w (Tn n ω)
    have hmono := outerExpectationReal_mono (μn n) (by norm_num : (0:ℝ) ≤ 1) hboundA hboundU hpt
    rwa [outerExpectationReal_indicator (μn n) A] at hmono
  obtain ⟨hd1lo, hd1hi⟩ := abs_lt.mp hd1
  obtain ⟨hd2lo, hd2hi⟩ := abs_lt.mp hd2
  obtain ⟨hL1lo, hL1hi⟩ := abs_lt.mp hL1
  obtain ⟨hL2lo, hL2hi⟩ := abs_lt.mp hL2
  have hreal : (μn n).real A = ((μn n) A).toReal := rfl
  rw [Real.dist_eq, abs_lt, hreal]
  constructor
  · linarith [hsqueezeL]
  · linarith [hsqueezeU]

/-! ### Specialization: the general-`d` CvM rejection-tail probability -/

/-- **The finite-sample CvM rejection-tail probability converges to the nominal level.**
`P{q_{d,α} < n·ω̄²_{n,d}} → α` for `0 < α < 1`, obtained by specializing
`outerProbability_Ioi_tendsto_of_buc` to `cvm_normStat_tendsto_weightedChiSquare` (the BUC
hypothesis), `cvmNullLaw`/`cvmCriticalValue` as the limit law/threshold, and
`cvmNullLaw_nullSingletonClass`/`cvmNullLaw_Ioi_criticalValue` for the two side facts
(`ν{q}=0`, exact null size). -/
theorem cvm_null_rejection_probability_tendsto (hd : 1 ≤ d) [Nonempty (CvMIndex d)] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => (cvmSampleMeasure d n).real
        {X | cvmCriticalValue d hd α < (n : ℝ) * omegaBarSqD X}) atTop (𝓝 α) := by
  have hq0 : (cvmNullLaw d hd) {cvmCriticalValue d hd α} = 0 := by
    haveI := cvmNullLaw_nullSingletonClass hd
    exact measure_singleton _
  have hconv : ∀ (g : ℝ → ℝ) (C : ℝ), 0 ≤ C → (∀ x, |g x| ≤ C) →
      (∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) →
      Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n)
          (fun X => g ((n : ℝ) * omegaBarSqD X)) C) atTop
        (𝓝 (∫ x, g x ∂(cvmNullLaw d hd))) := by
    intro g C hC hg_bdd hg_uc
    have hgcont : Continuous g := by
      rw [Metric.continuous_iff]
      intro x ε hε
      obtain ⟨δ, hδpos, hδprop⟩ := hg_uc (ε / 2) (by linarith)
      refine ⟨δ, hδpos, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      rw [abs_sub_comm] at hy
      have hb := hδprop x y hy.le
      rw [abs_sub_comm]
      linarith [hb]
    have heqint : (∫ x, g x ∂(cvmNullLaw d hd))
        = ∫ G, g (∑' p : CvMKLIndex (cvmIndexMeasure d),
            eigVal (cvmIndexMeasure d) p
              * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
          ∂(cvmLimitProcess d) := by
      unfold cvmNullLaw
      rw [integral_map (measurable_cvmWeightedChiSquare hd).aemeasurable
        hgcont.aestronglyMeasurable]
      rfl
    have hbase := cvm_normStat_tendsto_weightedChiSquare hd g C hC hg_bdd hg_uc
    rwa [← heqint] at hbase
  have htend := outerProbability_Ioi_tendsto_of_buc
    (Ωn := fun n => Fin n → Fin d → ℝ) (μn := cvmSampleMeasure d)
    (Tn := fun n X => (n : ℝ) * omegaBarSqD X) (cvmNullLaw d hd) (cvmCriticalValue d hd α)
    hconv hq0
  rwa [cvmNullLaw_Ioi_criticalValue hd hα0 hα1] at htend

end SteinGate
