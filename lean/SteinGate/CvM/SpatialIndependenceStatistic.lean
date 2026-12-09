/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The spatial independence CvM statistic: definition, range, measurability

`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md` (Gap A) names the pieces between the raw
lag-`t` window discrepancy and a genuine test. `GapAWindowSum.lean` produced the exact
window-summed linearization

$$D_{n,t}(x,y)(\omega)
  = \frac{1}{n}\sum_{a\in s}\psi_{a,x,y}(\omega)
    - \bigl(\widehat F_n(x)(\omega)-F(x)\bigr)\bigl(\widehat G_n(y)(\omega)-F(y)\bigr),$$

`GapALinearization.lean` produced the bounded, centered per-site functional
`linearizedTerm` (`ψ`), and `SpatialIndependenceCvMSandwich.lean` transferred paper 12's
grid sandwich to this discrepancy. **This module supplies the statistic itself**, the
missing piece 1 of the spatial test: the integrated squared discrepancy over the
threshold square, together with everything a test needs from it at the level of the
definition — range, measurability in the sample, the exact linearization link, and the
measurability of the rejection region.

## The carrier measure

`windowIndependenceCvMStat` integrates over the subtype
`thresholdSquare = Set.Icc (0:ℝ) 1 × Set.Icc (0:ℝ) 1` with the canonical `volume` of
Mathlib's subtype measure space (`unitInterval`, `Measure.Subtype.volume_def`). That
measure is exactly `(volume on [0,1]) × (volume on [0,1])` (`volume` on a product type is
`volume.prod volume` by definition), hence the product of the *comapped* Lebesgue measure
on each unit interval, and it is a probability measure:
`volume_thresholdSquare_univ : volume univ = 1`. So the statistic is the ordinary
$L^2([0,1]^2)$ norm of the discrepancy, not a corner average: the `CvMIndex 2` carrier of
paper 12 (`cvmIndexMeasure 2 = cornerMeasure 2 × volume`) carries a redundant corner
coordinate that this discrepancy does not depend on, and integrating it against
`cvmIndexMeasure 2` would give the same number only after proving that independence; the
bare square avoids that detour and matches the classical statistic
$\int_{[0,1]^2} D_{n,t}(x,y)^2\,dx\,dy$ verbatim.

## Roadmap

- ✔ `windowIndependenceCvMIntegrand`, `windowIndependenceCvMStat` — the squared discrepancy
  at a threshold pair and its integral over the threshold square; the definitional
  unfolding `windowIndependenceCvMStat_eq_integral` states the literal formula.
- ✔ `volume_thresholdSquare_univ` — the square carries total mass `1` (probability);
  `windowIndependenceCvMStat_eq_iterated` — its `volume` is the product of the two interval
  measures, so the statistic is a genuine double integral (the Fubini shape).
- ✔ `windowIndicatorMean_mem_Icc`, `windowJointIndicatorMean_mem_Icc`,
  `abs_windowDiscrepancy_le_one` — both empirical CDFs take values in `[0,1]`, so the
  discrepancy is bounded by `1` at *every* threshold, with no hypothesis on `X`, `s`, `t`.
- ✔ `windowIndependenceCvMStat_nonneg`, `windowIndependenceCvMStat_le_one` — the statistic
  lies in `[0,1]` for every sample path; `windowIndependenceCvMStat_empty` — the statistic
  vanishes on the empty window.
- ✔ `windowIndependenceCvMStat_le_sq_of_injOn` — the sandwich-level range
  `≤ (1/4 + 2/|s|)²`, and `windowIndependenceCvMStat_le_one_of_card_ge_three` — the
  resulting `≤ 1` for windows of at least three sites.
- ✔ `windowDiscrepancy_eq_sqrt_scaled_linearized_sub_remainder` — the exact pointwise
  decomposition with the `(√|s|)⁻¹`-scaled `linearizedTerm` sum and the explicit
  remainder `(F̂_n(x)-F(x))(Ĝ_n(y)-F(y))`;
  `windowIndependenceCvMIntegrand_eq_sq_scaled_linearized_sub_remainder` — the same
  decomposition for the squared integrand;
  `sqrt_card_mul_windowDiscrepancy_eq_linearizedTerm_sub` — its `√|s|`-multiplied form,
  i.e. the classical "`√n · D_n` = linearized process `− √n ·` remainder" identity;
  `windowIndependenceCvMStat_eq_integral_linearized` — the same decomposition *inside the
  statistic's integral*.
- ✔ `windowIndependenceCvMRejects` — the rejection region of the level-`c` test as a set,
  with `measurableSet_windowIndependenceCvMRejects` (and the acceptance region
  `measurableSet_windowIndependenceCvMAccepts`), plus monotonicity in the critical value
  (`windowIndependenceCvMRejects_mono`).
- ✗ Deliberately not formalized here: the *law* of the statistic under the null (Gap C),
  any concentration of the window sum (Gap B), and the calibration of `c` from a critical
  value. Those consume this definition; they are not part of it.
- ⏳ The identification of `windowIndependenceCvMStat` with the `cvmIndexMeasure 2`
  integral of the same integrand (needs only "the integrand does not depend on the corner
  coordinate"); it is a bridge to paper 12's carrier, not needed for the test's definition.
-/

import Mathlib
import SteinGate.CvM.SpatialIndependenceCvMSandwich

namespace SteinGate

open MeasureTheory Set Finset

/-- The threshold square `[0,1] × [0,1]` of the CvM independence statistic, as a subtype
of `ℝ × ℝ` carrying Mathlib's canonical subtype `volume` (a probability measure). -/
abbrev thresholdSquare : Type := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

section Statistic

variable {Ω : Type*}

/-! ## 1. The statistic and its integrand -/

/-- **The squared discrepancy integrand at a threshold pair.** For a field
`X : (ℤ × ℤ) → Ω → ℝ`, a window `s`, a lag `t` and an outcome `ω`,
`p ↦ (Ĥ_{n,t}(x,y)(ω) - F̂_n(x)(ω) Ĝ_n(y)(ω))²` at `x = p.1`, `y = p.2` — the
integrand of the spatial independence CvM statistic. -/
noncomputable def windowIndependenceCvMIntegrand (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω) (p : thresholdSquare) : ℝ :=
  (windowJointIndicatorMean X s t p.1.1 p.2.1 ω
    - windowIndicatorMean X s 0 p.1.1 ω * windowIndicatorMean X s t p.2.1 ω) ^ 2

/-- **The spatial independence Cramér–von Mises statistic.**
$$\mathrm{CvM}_{n,t}(\omega)
  = \int_{[0,1]^2}\bigl(\widehat H_{n,t}(x,y)(\omega)
      - \widehat F_n(x)(\omega)\widehat G_n(y)(\omega)\bigr)^2\,dx\,dy,$$
the integrated squared discrepancy of `GapAWindowSum.lean` over the threshold square.
The measure is the canonical `volume` on `thresholdSquare = Set.Icc 0 1 × Set.Icc 0 1`,
i.e. the product of the two interval (subtype) Lebesgue measures; it is a probability
measure (`volume_thresholdSquare_univ`). No hypothesis on `X`, `s` or `t` is needed for
the definition, and `s = ∅` gives the zero statistic. -/
noncomputable def windowIndependenceCvMStat (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (ω : Ω) : ℝ :=
  ∫ p : thresholdSquare, windowIndependenceCvMIntegrand X s t ω p

/-- **The definitional unfolding**: the statistic written out as the integral of the
literal squared discrepancy. -/
theorem windowIndependenceCvMStat_eq_integral (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω) :
    windowIndependenceCvMStat X s t ω
      = ∫ p : thresholdSquare,
          (windowJointIndicatorMean X s t p.1.1 p.2.1 ω
            - windowIndicatorMean X s 0 p.1.1 ω
              * windowIndicatorMean X s t p.2.1 ω) ^ 2 := rfl

/-- **The threshold square carries total mass `1`**: `volume` on
`Set.Icc (0:ℝ) 1 × Set.Icc (0:ℝ) 1` is the product of two probability measures
(`unitInterval` volume on each factor) and hence a probability measure itself. -/
theorem volume_thresholdSquare_univ : (volume : Measure thresholdSquare) univ = 1 :=
  measure_univ

/-! ## 2. The two window EDFs as ite-sums, and their range -/

/-- `windowIndicatorMean` in `if`-form: the indicator of `{X_{a+shift} ≤ z}` at `ω` is
`if X (a+shift) ω ≤ z then 1 else 0`. -/
theorem windowIndicatorMean_eq_sum_ite (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (z : ℝ) (ω : Ω) :
    windowIndicatorMean X s shift z ω
      = (s.card : ℝ)⁻¹ * ∑ a ∈ s, (if X (a + shift) ω ≤ z then (1 : ℝ) else 0) := by
  unfold windowIndicatorMean
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]

/-- `windowJointIndicatorMean` in `if`-form. -/
theorem windowJointIndicatorMean_eq_sum_ite (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (x y : ℝ) (ω : Ω) :
    windowJointIndicatorMean X s t x y ω
      = (s.card : ℝ)⁻¹ * ∑ a ∈ s,
          (if X a ω ≤ x then (1 : ℝ) else 0)
            * (if X (a + t) ω ≤ y then (1 : ℝ) else 0) := by
  unfold windowJointIndicatorMean
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]

/-- **A normalized sum of `[0,1]`-valued terms lies in `[0,1]`** (for `s = ∅` the
normalizing factor is `0` and so is the sum). -/
private lemma inv_card_mul_sum_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) :
    (s.card : ℝ)⁻¹ * ∑ a ∈ s, f a ∈ Set.Icc (0 : ℝ) 1 := by
  have hinv : (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  constructor
  · exact mul_nonneg hinv (Finset.sum_nonneg h0)
  · have hSle : ∑ a ∈ s, f a ≤ (s.card : ℝ) := by
      calc ∑ a ∈ s, f a ≤ ∑ _a ∈ s, (1 : ℝ) := Finset.sum_le_sum h1
        _ = (s.card : ℝ) := by simp
    have hmul := mul_le_mul_of_nonneg_left hSle hinv
    have hcancel : (s.card : ℝ)⁻¹ * (s.card : ℝ) ≤ 1 := by
      rcases eq_or_ne s.card 0 with h | h
      · simp [h]
      · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h)]
    linarith

/-- **The window EDF takes values in `[0,1]`** — unconditionally: every summand is an
indicator, and the normalization is by the window size. -/
theorem windowIndicatorMean_mem_Icc (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (z : ℝ) (ω : Ω) :
    windowIndicatorMean X s shift z ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [windowIndicatorMean_eq_sum_ite]
  refine inv_card_mul_sum_mem_Icc s _ (fun a _ => ?_) (fun a _ => ?_)
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

/-- **The window joint EDF takes values in `[0,1]`** — unconditionally. -/
theorem windowJointIndicatorMean_mem_Icc (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (x y : ℝ) (ω : Ω) :
    windowJointIndicatorMean X s t x y ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [windowJointIndicatorMean_eq_sum_ite]
  refine inv_card_mul_sum_mem_Icc s _ (fun a _ => ?_) (fun a _ => ?_)
  · exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  · have h1 : (if X a ω ≤ x then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ (if X (a + t) ω ≤ y then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have h3 : (if X (a + t) ω ≤ y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    calc (if X a ω ≤ x then (1 : ℝ) else 0) * (if X (a + t) ω ≤ y then (1 : ℝ) else 0)
        ≤ 1 * 1 := mul_le_mul h1 h3 h2 (by norm_num)
      _ = 1 := by norm_num

/-- **The discrepancy is bounded by `1` at every threshold pair** — the difference of two
numbers of `[0,1]`; no independence, mixing or CDF hypothesis is involved. -/
theorem abs_windowDiscrepancy_le_one (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (x y : ℝ) (ω : Ω) :
    |windowJointIndicatorMean X s t x y ω
      - windowIndicatorMean X s 0 x ω * windowIndicatorMean X s t y ω| ≤ 1 := by
  have hH := windowJointIndicatorMean_mem_Icc X s t x y ω
  have hF := windowIndicatorMean_mem_Icc X s 0 x ω
  have hG := windowIndicatorMean_mem_Icc X s t y ω
  have hFG : windowIndicatorMean X s 0 x ω * windowIndicatorMean X s t y ω
      ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hF.1 hG.1, by
      have h := mul_le_mul hF.2 hG.2 hG.1 (by norm_num : (0 : ℝ) ≤ 1)
      simpa using h⟩
  rw [abs_le]
  exact ⟨by linarith [hH.1, hFG.2], by linarith [hH.2, hFG.1]⟩

/-- **The integrand lies in `[0,1]`** — a square of a `[-1,1]` quantity. -/
theorem windowIndependenceCvMIntegrand_mem_Icc (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω) (p : thresholdSquare) :
    windowIndependenceCvMIntegrand X s t ω p ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact sq_nonneg _
  · have h := abs_windowDiscrepancy_le_one X s t p.1.1 p.2.1 ω
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    show (windowJointIndicatorMean X s t p.1.1 p.2.1 ω
      - windowIndicatorMean X s 0 p.1.1 ω * windowIndicatorMean X s t p.2.1 ω) ^ 2 ≤ 1
    simpa [sq_abs] using h2

/-- The integrand is nonnegative, pointwise. -/
theorem windowIndependenceCvMIntegrand_nonneg (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω) (p : thresholdSquare) :
    0 ≤ windowIndependenceCvMIntegrand X s t ω p :=
  sq_nonneg _

/-- The integrand is pointwise at most `1`. -/
theorem windowIndependenceCvMIntegrand_le_one (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω) (p : thresholdSquare) :
    windowIndependenceCvMIntegrand X s t ω p ≤ 1 :=
  (windowIndependenceCvMIntegrand_mem_Icc X s t ω p).2

/-! ## 3. Measurability of the integrand in the threshold, and of the statistic -/

/-- **Measurability in the threshold `z`, for a fixed outcome.** `z ↦ F̂_n(z)(ω)` is a
normalized sum of indicators of the rays `{X_{a+shift}(ω) ≤ z}`; no measurability of `X`
in `ω` is needed. -/
theorem measurable_windowIndicatorMean_threshold (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (shift : ℤ × ℤ) (ω : Ω) :
    Measurable (fun z : ℝ => windowIndicatorMean X s shift z ω) := by
  have hsum : Measurable (fun z : ℝ =>
      ∑ a ∈ s, (if X (a + shift) ω ≤ z then (1 : ℝ) else 0)) :=
    Finset.measurable_sum s (fun a _ =>
      Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const)
  simpa only [windowIndicatorMean_eq_sum_ite] using hsum.const_mul ((s.card : ℝ)⁻¹)

/-- **Measurability in the first threshold, at a point of the square.** -/
theorem measurable_windowIndicatorMean_fst (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (shift : ℤ × ℤ) (ω : Ω) :
    Measurable (fun p : thresholdSquare => windowIndicatorMean X s shift p.1.1 ω) := by
  have hsum : Measurable (fun p : thresholdSquare =>
      ∑ a ∈ s, (if X (a + shift) ω ≤ p.1.1 then (1 : ℝ) else 0)) :=
    Finset.measurable_sum s (fun a _ =>
      Measurable.ite
        (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst))
        measurable_const measurable_const)
  simpa only [windowIndicatorMean_eq_sum_ite] using hsum.const_mul ((s.card : ℝ)⁻¹)

/-- **Measurability in the second threshold, at a point of the square.** -/
theorem measurable_windowIndicatorMean_snd (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (shift : ℤ × ℤ) (ω : Ω) :
    Measurable (fun p : thresholdSquare => windowIndicatorMean X s shift p.2.1 ω) := by
  have hsum : Measurable (fun p : thresholdSquare =>
      ∑ a ∈ s, (if X (a + shift) ω ≤ p.2.1 then (1 : ℝ) else 0)) :=
    Finset.measurable_sum s (fun a _ =>
      Measurable.ite
        (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd))
        measurable_const measurable_const)
  simpa only [windowIndicatorMean_eq_sum_ite] using hsum.const_mul ((s.card : ℝ)⁻¹)

/-- **Measurability of the joint EDF at a point of the square**, for a fixed outcome. -/
theorem measurable_windowJointIndicatorMean_thresholds (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω) :
    Measurable (fun p : thresholdSquare =>
      windowJointIndicatorMean X s t p.1.1 p.2.1 ω) := by
  have hterm : ∀ a ∈ s, Measurable (fun p : thresholdSquare =>
      (if X a ω ≤ p.1.1 then (1 : ℝ) else 0)
        * (if X (a + t) ω ≤ p.2.1 then (1 : ℝ) else 0)) := by
    intro a _
    refine Measurable.mul ?_ ?_
    · exact Measurable.ite
        (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst))
        measurable_const measurable_const
    · exact Measurable.ite
        (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd))
        measurable_const measurable_const
  have hsum : Measurable (fun p : thresholdSquare =>
      ∑ a ∈ s, (if X a ω ≤ p.1.1 then (1 : ℝ) else 0)
        * (if X (a + t) ω ≤ p.2.1 then (1 : ℝ) else 0)) :=
    Finset.measurable_sum s hterm
  simpa only [windowJointIndicatorMean_eq_sum_ite] using hsum.const_mul ((s.card : ℝ)⁻¹)

/-- **Measurability of the integrand in the threshold pair**, for a fixed outcome. -/
theorem measurable_windowIndependenceCvMIntegrand (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω) :
    Measurable (fun p : thresholdSquare => windowIndependenceCvMIntegrand X s t ω p) := by
  have hjoint := measurable_windowJointIndicatorMean_thresholds X s t ω
  have hleft := measurable_windowIndicatorMean_fst X s 0 ω
  have hright := measurable_windowIndicatorMean_snd X s t ω
  have hbase : Measurable (fun p : thresholdSquare =>
      windowJointIndicatorMean X s t p.1.1 p.2.1 ω
        - windowIndicatorMean X s 0 p.1.1 ω * windowIndicatorMean X s t p.2.1 ω) :=
    hjoint.sub (hleft.mul hright)
  simpa only [windowIndependenceCvMIntegrand, Pi.pow_apply] using hbase.pow_const 2

section OutcomeMeasurability

variable [MeasurableSpace Ω]

/-- **Joint measurability of the ite-sum entering an EDF**, in the threshold (read through a
measurable coordinate `φ` of the square) and the outcome jointly, for a family `Y`
measurable in the outcome. -/
private lemma measurable_sum_ite_indicator_uncurry {ι : Type*} (Y : ι → Ω → ℝ)
    (s : Finset ι) (φ : thresholdSquare → ℝ) (hφ : Measurable φ)
    (hY : ∀ a ∈ s, Measurable (Y a)) :
    Measurable (fun q : thresholdSquare × Ω =>
      ∑ a ∈ s, (if Y a q.2 ≤ φ q.1 then (1 : ℝ) else 0)) := by
  refine Finset.measurable_sum s (fun a ha => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le ((hY a ha).comp measurable_snd) (hφ.comp measurable_fst)

/-- **Joint measurability of a window EDF**, in the threshold and the outcome jointly. -/
private lemma measurable_windowMean_uncurry {ι : Type*} (Y : ι → Ω → ℝ) (s : Finset ι)
    (φ : thresholdSquare → ℝ) (hφ : Measurable φ) (hY : ∀ a ∈ s, Measurable (Y a)) :
    Measurable (fun q : thresholdSquare × Ω =>
      (s.card : ℝ)⁻¹ * ∑ a ∈ s, (if Y a q.2 ≤ φ q.1 then (1 : ℝ) else 0)) :=
  (measurable_sum_ite_indicator_uncurry Y s φ hφ hY).const_mul _

/-- **Joint measurability of the left window marginal** `(p, ω) ↦ F̂_n(p.1)(ω)`. -/
theorem measurable_windowIndicatorMean_zero_uncurry (X : (ℤ × ℤ) → Ω → ℝ)
    {s : Finset (ℤ × ℤ)} (hX : ∀ a ∈ s, Measurable (X a)) :
    Measurable (fun q : thresholdSquare × Ω => windowIndicatorMean X s 0 (q.1.1 : ℝ) q.2) := by
  have hY : ∀ a ∈ s, Measurable (fun ω => X (a + (0 : ℤ × ℤ)) ω) := by
    intro a ha
    simpa using hX a ha
  have h := measurable_windowMean_uncurry (Y := fun a => X (a + (0 : ℤ × ℤ))) s
    (fun p : thresholdSquare => p.1.1) (measurable_subtype_coe.comp measurable_fst) hY
  simpa only [windowIndicatorMean_eq_sum_ite] using h

/-- **Joint measurability of the right window marginal** `(p, ω) ↦ Ĝ_n(p.2)(ω)`. -/
theorem measurable_windowIndicatorMean_lag_uncurry (X : (ℤ × ℤ) → Ω → ℝ)
    {s : Finset (ℤ × ℤ)} {t : ℤ × ℤ} (hXt : ∀ a ∈ s, Measurable (X (a + t))) :
    Measurable (fun q : thresholdSquare × Ω => windowIndicatorMean X s t (q.1.2 : ℝ) q.2) := by
  have h := measurable_windowMean_uncurry (Y := fun a => X (a + t)) s
    (fun p : thresholdSquare => p.2.1) (measurable_subtype_coe.comp measurable_snd) hXt
  simpa only [windowIndicatorMean_eq_sum_ite] using h

/-- **Joint measurability of the window joint EDF** `(p, ω) ↦ Ĥ_{n,t}(p.1, p.2)(ω)`. -/
theorem measurable_windowJointIndicatorMean_uncurry (X : (ℤ × ℤ) → Ω → ℝ)
    {s : Finset (ℤ × ℤ)} {t : ℤ × ℤ} (hX : ∀ a ∈ s, Measurable (X a))
    (hXt : ∀ a ∈ s, Measurable (X (a + t))) :
    Measurable (fun q : thresholdSquare × Ω =>
      windowJointIndicatorMean X s t (q.1.1 : ℝ) (q.1.2 : ℝ) q.2) := by
  have hterm : ∀ a ∈ s, Measurable (fun q : thresholdSquare × Ω =>
      (if X a q.2 ≤ (q.1.1 : ℝ) then (1 : ℝ) else 0)
        * (if X (a + t) q.2 ≤ (q.1.2 : ℝ) then (1 : ℝ) else 0)) := by
    intro a ha
    refine Measurable.mul ?_ ?_
    · exact Measurable.ite (measurableSet_le ((hX a ha).comp measurable_snd)
        (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le ((hXt a ha).comp measurable_snd)
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))
        measurable_const measurable_const
  have hsum : Measurable (fun q : thresholdSquare × Ω =>
      ∑ a ∈ s, (if X a q.2 ≤ (q.1.1 : ℝ) then (1 : ℝ) else 0)
        * (if X (a + t) q.2 ≤ (q.1.2 : ℝ) then (1 : ℝ) else 0)) :=
    Finset.measurable_sum s hterm
  simpa only [windowJointIndicatorMean_eq_sum_ite] using hsum.const_mul ((s.card : ℝ)⁻¹)

/-- **Joint measurability of the integrand** in the threshold pair and the outcome. -/
theorem measurable_windowIndependenceCvMIntegrand_uncurry (X : (ℤ × ℤ) → Ω → ℝ)
    {s : Finset (ℤ × ℤ)} {t : ℤ × ℤ} (hX : ∀ a ∈ s, Measurable (X a))
    (hXt : ∀ a ∈ s, Measurable (X (a + t))) :
    Measurable (fun q : thresholdSquare × Ω =>
      windowIndependenceCvMIntegrand X s t q.2 q.1) := by
  have hjoint := measurable_windowJointIndicatorMean_uncurry (X := X) (s := s) (t := t) hX hXt
  have hleft := measurable_windowIndicatorMean_zero_uncurry (X := X) (s := s) hX
  have hright := measurable_windowIndicatorMean_lag_uncurry (X := X) (s := s) (t := t) hXt
  have hbase : Measurable (fun q : thresholdSquare × Ω =>
      windowJointIndicatorMean X s t q.1.1 q.1.2 q.2
        - windowIndicatorMean X s 0 q.1.1 q.2 * windowIndicatorMean X s t q.1.2 q.2) :=
    hjoint.sub (hleft.mul hright)
  simpa only [windowIndependenceCvMIntegrand, Pi.pow_apply] using hbase.pow_const 2

/-- **The statistic is measurable in the sample.** The integrand is jointly measurable in
`(p, ω)` and bounded by `1`, and the threshold integral is over a probability measure, so
the Bochner integral is measurable in `ω` by
`StronglyMeasurable.integral_prod_left'`. The only inputs are measurability of the field
at the window sites `a` and at the lagged sites `a + t`. -/
theorem measurable_windowIndependenceCvMStat (X : (ℤ × ℤ) → Ω → ℝ)
    {s : Finset (ℤ × ℤ)} {t : ℤ × ℤ} (hX : ∀ a ∈ s, Measurable (X a))
    (hXt : ∀ a ∈ s, Measurable (X (a + t))) :
    Measurable (windowIndependenceCvMStat X s t) := by
  have hjoint : StronglyMeasurable (fun q : thresholdSquare × Ω =>
      windowIndependenceCvMIntegrand X s t q.2 q.1) :=
    (measurable_windowIndependenceCvMIntegrand_uncurry (X := X) (s := s) (t := t)
      hX hXt).stronglyMeasurable
  have h := hjoint.integral_prod_left' (μ := (volume : Measure thresholdSquare))
  convert h.measurable using 1
  funext ω
  rfl

end OutcomeMeasurability

/-! ## 4. Range of the statistic -/

/-- **The statistic is nonnegative** — the integral of a square. -/
theorem windowIndependenceCvMStat_nonneg (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (ω : Ω) : 0 ≤ windowIndependenceCvMStat X s t ω :=
  integral_nonneg (fun p => windowIndependenceCvMIntegrand_nonneg X s t ω p)

/-- The integrand is integrable against the (probability) threshold measure. -/
theorem integrable_windowIndependenceCvMIntegrand (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω) :
    Integrable (windowIndependenceCvMIntegrand X s t ω) (volume : Measure thresholdSquare) :=
  Integrable.of_bound
    (measurable_windowIndependenceCvMIntegrand X s t ω).aestronglyMeasurable 1
    (ae_of_all _ (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (windowIndependenceCvMIntegrand_nonneg X s t ω p)]
      exact windowIndependenceCvMIntegrand_le_one X s t ω p))

/-- **The statistic as an iterated integral over the two unit intervals.** `volume` on the
threshold square is, by definition of the product measure space, the product of the two
interval (subtype) measures, so the statistic is the double integral of the squared
discrepancy — the form in which Fubini is applied to it. -/
theorem windowIndependenceCvMStat_eq_iterated (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (ω : Ω) :
    windowIndependenceCvMStat X s t ω
      = ∫ x : Set.Icc (0 : ℝ) 1, ∫ y : Set.Icc (0 : ℝ) 1,
          (windowJointIndicatorMean X s t x.1 y.1 ω
            - windowIndicatorMean X s 0 x.1 ω * windowIndicatorMean X s t y.1 ω) ^ 2 := by
  rw [windowIndependenceCvMStat_eq_integral]
  have hvol : (volume : Measure thresholdSquare)
      = (volume : Measure (Set.Icc (0 : ℝ) 1)).prod volume := rfl
  rw [hvol]
  exact integral_prod (fun p : thresholdSquare => windowIndependenceCvMIntegrand X s t ω p)
    (integrable_windowIndependenceCvMIntegrand X s t ω)

/-- **The statistic lies in `[0,1]`**, unconditionally: the integrand is in `[0,1]` and the
threshold square has total mass `1`. -/
theorem windowIndependenceCvMStat_le_one (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (ω : Ω) : windowIndependenceCvMStat X s t ω ≤ 1 := by
  have hint := integrable_windowIndependenceCvMIntegrand X s t ω
  calc ∫ p : thresholdSquare, windowIndependenceCvMIntegrand X s t ω p
      ≤ ∫ _p : thresholdSquare, (1 : ℝ) :=
        integral_mono hint (integrable_const 1)
          (fun p => windowIndependenceCvMIntegrand_le_one X s t ω p)
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

/-- **The statistic vanishes on the empty window**: all three window EDFs are `0`, hence so
is the discrepancy and its integral. -/
theorem windowIndependenceCvMStat_empty (X : (ℤ × ℤ) → Ω → ℝ) (t : ℤ × ℤ) (ω : Ω) :
    windowIndependenceCvMStat X ∅ t ω = 0 := by
  simp [windowIndependenceCvMStat, windowIndependenceCvMIntegrand, windowJointIndicatorMean,
    windowIndicatorMean]

/-! ## 5. The sandwich-level range: `≤ (1/4 + 2/|s|)²` -/

/-- **The statistic is at most `(1/4 + 2/|s|)²`** whenever the two coordinate samples are
injective and the window is nonempty: the unconditional weak sandwich
`windowIndependenceCvM_sandwich_quarter` bounds the discrepancy at *every* threshold pair,
and the threshold square has total mass `1`. -/
theorem windowIndependenceCvMStat_le_sq_of_injOn (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω)
    (hXinj : Set.InjOn (fun a => X a ω) s)
    (hYinj : Set.InjOn (fun a => X (a + t) ω) s) (hs : s.Nonempty) :
    windowIndependenceCvMStat X s t ω ≤ (1 / 4 + 2 * (s.card : ℝ)⁻¹) ^ 2 := by
  have hpoint : ∀ p : thresholdSquare,
      windowIndependenceCvMIntegrand X s t ω p ≤ (1 / 4 + 2 * (s.card : ℝ)⁻¹) ^ 2 := by
    intro p
    have h := windowIndependenceCvM_sandwich_quarter X s t ω hXinj hYinj hs p.1.1 p.2.1
    have h' : |windowJointIndicatorMean X s t p.1.1 p.2.1 ω
        - windowIndicatorMean X s 0 p.1.1 ω
          * windowIndicatorMean X s t p.2.1 ω| ≤ 1 / 4 + 2 * (s.card : ℝ)⁻¹ := by
      rw [abs_sub_comm]
      exact h
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
    simpa only [windowIndependenceCvMIntegrand, sq_abs] using h2
  calc ∫ p : thresholdSquare, windowIndependenceCvMIntegrand X s t ω p
      ≤ ∫ _p : thresholdSquare, (1 / 4 + 2 * (s.card : ℝ)⁻¹) ^ 2 :=
        integral_mono (integrable_windowIndependenceCvMIntegrand X s t ω)
          (integrable_const _) hpoint
    _ = (1 / 4 + 2 * (s.card : ℝ)⁻¹) ^ 2 := by
        rw [integral_const, probReal_univ, one_smul]

/-- **The statistic is at most `1` on windows of at least three sites**, using the
sandwich: `1/4 + 2/|s| ≤ 1` there. -/
theorem windowIndependenceCvMStat_le_one_of_card_ge_three (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω)
    (hXinj : Set.InjOn (fun a => X a ω) s)
    (hYinj : Set.InjOn (fun a => X (a + t) ω) s) (hs : s.Nonempty)
    (h3 : 3 ≤ s.card) :
    windowIndependenceCvMStat X s t ω ≤ 1 := by
  have hmain := windowIndependenceCvMStat_le_sq_of_injOn X s t ω hXinj hYinj hs
  have hcard : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have h3' : (3 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast h3
  have hinv : (s.card : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3'
  have hC0 : (0 : ℝ) ≤ 1 / 4 + 2 * (s.card : ℝ)⁻¹ := by
    have := inv_nonneg.mpr hcard.le
    linarith
  have hC1 : 1 / 4 + 2 * (s.card : ℝ)⁻¹ ≤ 1 := by
    have h3inv : (3 : ℝ)⁻¹ = 1 / 3 := by norm_num
    linarith
  calc windowIndependenceCvMStat X s t ω ≤ (1 / 4 + 2 * (s.card : ℝ)⁻¹) ^ 2 := hmain
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ hC0 hC1 2
    _ = 1 := by norm_num

end Statistic

/-! ## 6. The exact linearization link -/

section Linearization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The exact pointwise decomposition at a threshold pair**, with the *`(√|s|)⁻¹`-scaled*
window sum: under stationarity of the two marginals across the window,
$$D_{n,t}(x,y)(\omega)
  = \frac{1}{\sqrt n}\Bigl(\frac{1}{\sqrt n}\sum_{a\in s}\psi_{a,x,y}(\omega)\Bigr)
    - \bigl(\widehat F_n(x)(\omega)-F(x)\bigr)\bigl(\widehat G_n(y)(\omega)-F(y)\bigr),$$
i.e. `GapAWindowSum.lean`'s `n⁻¹ Σψ` recentered term rewritten as `(√n)⁻¹ · Λ_n` with
the linearized process `Λ_n = (√n)⁻¹ Σψ`. -/
theorem windowDiscrepancy_eq_sqrt_scaled_linearized_sub_remainder
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ)
    (x y Fx Fy : ℝ)
    (hFx : ∀ a ∈ s, μ.real {ω' | X a ω' ≤ x} = Fx)
    (hFy : ∀ a ∈ s, μ.real {ω' | X (a + t) ω' ≤ y} = Fy) (ω : Ω) :
    windowJointIndicatorMean X s t x y ω
        - windowIndicatorMean X s 0 x ω * windowIndicatorMean X s t y ω
      = (Real.sqrt (s.card : ℝ))⁻¹
          * ((Real.sqrt (s.card : ℝ))⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω)
        - (windowIndicatorMean X s 0 x ω - Fx) * (windowIndicatorMean X s t y ω - Fy) := by
  have hn : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsqrt_sq : Real.sqrt (s.card : ℝ) * Real.sqrt (s.card : ℝ) = (s.card : ℝ) :=
    Real.mul_self_sqrt hn.le
  have hinv : (s.card : ℝ)⁻¹
      = (Real.sqrt (s.card : ℝ))⁻¹ * (Real.sqrt (s.card : ℝ))⁻¹ := by
    have h : (Real.sqrt (s.card : ℝ))⁻¹ * (Real.sqrt (s.card : ℝ))⁻¹
        = (Real.sqrt (s.card : ℝ) * Real.sqrt (s.card : ℝ))⁻¹ := (mul_inv _ _).symm
    rw [h, hsqrt_sq]
  rw [windowSum_discrepancy_eq_linearizedTerm_sum (μ := μ) X s hs t x y Fx Fy hFx hFy ω,
    hinv, mul_assoc]

/-- **The pointwise linearization link for the integrand itself**: at each point of the
threshold square, the squared discrepancy is the square of the `(√|s|)⁻¹`-scaled
`linearizedTerm` window sum minus the explicit remainder
`(F̂_n(x)-F_x)(Ĝ_n(y)-F_y)`. This is
`windowDiscrepancy_eq_sqrt_scaled_linearized_sub_remainder` under the square. -/
theorem windowIndependenceCvMIntegrand_eq_sq_scaled_linearized_sub_remainder
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ)
    (p : thresholdSquare) (Fx Fy : ℝ)
    (hFx : ∀ a ∈ s, μ.real {ω' | X a ω' ≤ p.1.1} = Fx)
    (hFy : ∀ a ∈ s, μ.real {ω' | X (a + t) ω' ≤ p.2.1} = Fy) (ω : Ω) :
    windowIndependenceCvMIntegrand X s t ω p
      = ((Real.sqrt (s.card : ℝ))⁻¹
            * ((Real.sqrt (s.card : ℝ))⁻¹
              * ∑ a ∈ s, linearizedTerm μ X a t p.1.1 p.2.1 ω)
          - (windowIndicatorMean X s 0 p.1.1 ω - Fx)
            * (windowIndicatorMean X s t p.2.1 ω - Fy)) ^ 2 := by
  unfold windowIndependenceCvMIntegrand
  rw [windowDiscrepancy_eq_sqrt_scaled_linearized_sub_remainder (μ := μ) X s hs t
    p.1.1 p.2.1 Fx Fy hFx hFy ω]

/-- **The `√|s|`-multiplied form of the decomposition**: multiplying by `√n` turns
`D_{n,t}` into the linearized process `Λ_n = (√n)⁻¹ Σψ` minus `√n` times the exact
remainder `(F̂_n(x)-F(x))(Ĝ_n(y)-F(y))`. -/
theorem sqrt_card_mul_windowDiscrepancy_eq_linearizedTerm_sub
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ)
    (x y Fx Fy : ℝ)
    (hFx : ∀ a ∈ s, μ.real {ω' | X a ω' ≤ x} = Fx)
    (hFy : ∀ a ∈ s, μ.real {ω' | X (a + t) ω' ≤ y} = Fy) (ω : Ω) :
    Real.sqrt (s.card : ℝ)
        * (windowJointIndicatorMean X s t x y ω
          - windowIndicatorMean X s 0 x ω * windowIndicatorMean X s t y ω)
      = (Real.sqrt (s.card : ℝ))⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω
        - Real.sqrt (s.card : ℝ)
            * ((windowIndicatorMean X s 0 x ω - Fx)
              * (windowIndicatorMean X s t y ω - Fy)) := by
  have hn : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsqrt_ne : Real.sqrt (s.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hstep : Real.sqrt (s.card : ℝ)
      * ((Real.sqrt (s.card : ℝ))⁻¹
        * ((Real.sqrt (s.card : ℝ))⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω))
      = (Real.sqrt (s.card : ℝ))⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω := by
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  rw [windowDiscrepancy_eq_sqrt_scaled_linearized_sub_remainder (μ := μ) X s hs t x y Fx Fy
    hFx hFy ω, mul_sub, hstep]

/-- **The linearization link inside the statistic's integral**: under stationarity of the
two marginals *at every threshold*, the statistic is the integral of the square of the
`(√|s|)⁻¹`-scaled `linearizedTerm` window sum minus the explicit remainder. No
asymptotics: this is `GapAWindowSum.lean`'s exact identity substituted under the integral
sign. -/
theorem windowIndependenceCvMStat_eq_integral_linearized (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ) (F G : ℝ → ℝ)
    (hF : ∀ a ∈ s, ∀ x : ℝ, μ.real {ω' | X a ω' ≤ x} = F x)
    (hG : ∀ a ∈ s, ∀ y : ℝ, μ.real {ω' | X (a + t) ω' ≤ y} = G y) (ω : Ω) :
    windowIndependenceCvMStat X s t ω
      = ∫ p : thresholdSquare,
          ((Real.sqrt (s.card : ℝ))⁻¹
              * ((Real.sqrt (s.card : ℝ))⁻¹
                * ∑ a ∈ s, linearizedTerm μ X a t p.1.1 p.2.1 ω)
            - (windowIndicatorMean X s 0 p.1.1 ω - F p.1.1)
              * (windowIndicatorMean X s t p.2.1 ω - G p.2.1)) ^ 2 := by
  rw [windowIndependenceCvMStat]
  refine integral_congr_ae (ae_of_all _ (fun p => ?_))
  simp only [windowIndependenceCvMIntegrand]
  rw [windowDiscrepancy_eq_sqrt_scaled_linearized_sub_remainder (μ := μ) X s hs t
    (p.1.1 : ℝ) (p.2.1 : ℝ) (F p.1.1) (G p.2.1)
    (fun a ha => hF a ha (p.1.1 : ℝ)) (fun a ha => hG a ha (p.2.1 : ℝ)) ω]

end Linearization

/-! ## 7. The rejection region of the test -/

section RejectionRegion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The rejection region of the level-`c` spatial independence CvM test**: the set of
outcomes at which the statistic reaches the critical value `c`. -/
noncomputable def windowIndependenceCvMRejects (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (c : ℝ) : Set Ω :=
  {ω | c ≤ windowIndependenceCvMStat X s t ω}

omit [MeasurableSpace Ω] in
/-- Membership in the rejection region is the defining inequality. -/
theorem mem_windowIndependenceCvMRejects_iff (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (c : ℝ) (ω : Ω) :
    ω ∈ windowIndependenceCvMRejects X s t c ↔ c ≤ windowIndependenceCvMStat X s t ω :=
  Iff.rfl

omit [MeasurableSpace Ω] in
/-- **The rejection region shrinks as the critical value grows** — monotonicity in `c` of
the sublevel set of the statistic. -/
theorem windowIndependenceCvMRejects_mono (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) {c c' : ℝ} (h : c ≤ c') :
    windowIndependenceCvMRejects X s t c' ⊆ windowIndependenceCvMRejects X s t c := by
  intro ω hω
  exact le_trans h hω

/-- **The rejection region is measurable** whenever the field is measurable at the window
sites and at the lagged sites — the statistic is then measurable in the sample and the
region is the sublevel set of a measurable function at a constant. -/
theorem measurableSet_windowIndependenceCvMRejects (X : (ℤ × ℤ) → Ω → ℝ)
    {s : Finset (ℤ × ℤ)} {t : ℤ × ℤ} (hX : ∀ a ∈ s, Measurable (X a))
    (hXt : ∀ a ∈ s, Measurable (X (a + t))) (c : ℝ) :
    MeasurableSet (windowIndependenceCvMRejects X s t c) :=
  measurableSet_le measurable_const
    (measurable_windowIndependenceCvMStat (X := X) (s := s) (t := t) hX hXt)

/-- **The acceptance region is measurable**: the strict sublevel set
`{ω | CvM_{n,t}(ω) < c}`. -/
theorem measurableSet_windowIndependenceCvMAccepts (X : (ℤ × ℤ) → Ω → ℝ)
    {s : Finset (ℤ × ℤ)} {t : ℤ × ℤ} (hX : ∀ a ∈ s, Measurable (X a))
    (hXt : ∀ a ∈ s, Measurable (X (a + t))) (c : ℝ) :
    MeasurableSet {ω | windowIndependenceCvMStat X s t ω < c} :=
  measurableSet_lt
    (measurable_windowIndependenceCvMStat (X := X) (s := s) (t := t) hX hXt) measurable_const

end RejectionRegion

end SteinGate
