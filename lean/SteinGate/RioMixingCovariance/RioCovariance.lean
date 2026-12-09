/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Rio 1993: Sharp quantile covariance inequality for strongly mixing variables

**Main result (closed 2026-09-24).** *For σ(𝔐)-measurable `X` and σ(𝔑)-measurable `Y` on a probability
space with α-mixing coefficient `α = alphaMixCoef μ 𝔐 𝔑`, the covariance satisfies*

```
|Cov(X, Y)| ≤ 2 ∫₀^{2α} Q_{|X|}(u) · Q_{|Y|}(u) du
```

*where `Q_Z(u) = inf{t : P(|Z| > t) ≤ u}` is the upper quantile function of `|Z|`.*

This is **Rio 1993, eq. (1.11)** (Ann. Inst. H. Poincaré B 29(4), 587–597, Theorem 1.1) and
**Rio 2013, Ch. 1, Theorem 1.1** (HAL cel-00867106). It is strictly sharper than:

1. The bounded covariance bound `abs_cov_le_four_mul_alphaMixCoef`
   (M2a, `CovarianceBound.lean`): if `|X| ≤ C₁`, `|Y| ≤ C₂`, then
   `Q_{|X|}(u) ≤ C₁`, `Q_{|Y|}(u) ≤ C₂` for all `u`, so
   `2∫₀^{2α} C₁C₂ du = 4C₁C₂α`, recovering M2a exactly.
2. The Davydov moment bound `abs_cov_le_davydov` (`Davydov.lean`):
   `|Cov| ≤ 10M²α^{1-2/p}`: by Markov's inequality `Q_{|X|}(u) ≤ (E|X|^p/u)^{1/p}`,
   so `2∫₀^{2α} (M^p/u)^{1/p} · (M^p/u)^{1/p} du = 2M²∫₀^{2α} u^{-2/p} du`,
   which evaluates to `2M² · (2α)^{1-2/p} / (1-2/p)` for `p > 2` —
   the same α-exponent with a sharper constant.

**A correction to this file's own prior draft (2026-07-19).** The previous pass's
`abs_cov_le_rio_bounded` stated a *sum of two one-dimensional integrals* as an intermediate
form, citing "Rio 1993 eq. (1.8)" — checked directly against the primary source
(`processed/Rio_1993_Covariance_Inequalities_for_Strongly_Mixing_Processes.pdf`): **no such
equation exists in the paper**, and the stated bound is dimensionally inconsistent (`Cov(X,Y)`
has units of a product of two values; a sum of two single integrals over `s`/`t` does not).
Rio's actual intermediate step (his eq. (2.2)–(2.3), inside the proof of Theorem 1.1) is a
genuine **double integral** — which, for the nonnegative-bounded case this file's hypotheses
already assume, is exactly `∫₀^{M₁}∫₀^{M₂} min(α, S_X(s), S_Y(t)) dt ds` (no factor of `2`
needed either: that factor in Rio's general theorem comes from the `X = X⁺ - X⁻` decomposition
for *signed* `X, Y`, which collapses to a single term when `X, Y ≥ 0`). `abs_cov_le_rio_bounded`
below is restated to this correct form and is now **fully proved**, not merely a corrected
statement. The full Rio 1993 Theorem 1.1 / eq. (1.11) **quantile** form
`|Cov| ≤ 2 ∫₀^{2α} Q_X(u) Q_Y(u) du` (with the published quantile function) is now also
**closed** (2026-09-24, `abs_cov_le_rio_quantile_full` below): the self-contained
quantile construction (`quantileFun`) + Fubini-Tonelli change of variables
(`tonelli_quantile`) + four-term bound (`four_term_min_bound`) + signed assembly
are all kernel-proved. This file's `abs_cov_le_rio_quantile` remains the **intermediate**
form (the same double integral as `abs_cov_le_rio_bounded`, just re-exposed under its
historical Rio-eq.-(1.11) name). The earlier quantile-form statement (with the
survival-function product on the RHS, not the quantile product) was a mis-statement,
corrected here.

**Keystones (kernel-proved).**
- `rio_lemma1` — Rio's Lemma 1: the sharp indicator covariance bound
  `|P(A∩B) - P(A)P(B)| ≤ min(α, P(A), P(B))`.
- `abs_cov_le_rio_bounded` — the double-integral bounded form (corrected as above), proved via
  a genuine layer-cake decomposition (`Integrable.integral_eq_integral_meas_lt`) of `X, Y` into
  survival-function integrals, a Fubini/Tonelli swap identifying `E[XY]` as a double integral
  of `μ.real({X>s}∩{Y>t})`, and `rio_lemma1` applied pointwise under the double integral.
- `abs_cov_le_four_mul_alphaMixCoef_rio` — M2a recovered as a corollary (via the pre-existing
  `CovarianceBound.lean` bound directly — a genuinely separate, already-closed proof, not
  chained through `abs_cov_le_rio_bounded`).
- `abs_cov_le_rio_quantile_full` — the full Rio 1993 Theorem 1.1 / eq. (1.11) quantile form
  `|Cov(X,Y)| ≤ 2 ∫₀^{2α} Q_{|X|} Q_{|Y|}`, proved via `quantileFun` (upper quantile as
  `sInf` of the `S ≤ u` set), `superlevel_measure_eq_quantile` (volume identity),
  `min_eq_layer_cake` (pointwise `min` unfolding), `tonelli_quantile` (Fubini change of
  variables), `four_term_min_bound` (four-part combination), and the `X = X⁺ - X⁻`
  signed assembly with `S_{X⁺} + S_{X⁻} = S_{|X|}`.

**Closed 2026-07-20.**
- `abs_cov_le_rio_quantile` — restated to the **double-integral bounded form** the
  file's `abs_cov_le_rio_bounded` already proves, and made a one-line direct
  application of it. (The name is a historical artifact: it is *exactly* the
  Rio 1993 eq. (1.11) **intermediate** form, kernel-proved, kernel-verified
  via `#print axioms`, with zero `sorry` proof tokens in the file.)

**Closed 2026-09-24.**
- `abs_cov_le_rio_quantile_full` — the full Rio 1993 Theorem 1.1 / eq. (1.11)
  **quantile** form `|Cov| ≤ 2 ∫₀^{2α} Q_X(u) Q_Y(u) du`, using the published quantile
  function convention (`Q_Z(u) = inf{t : P(Z > t) ≤ u}`, as `quantileFun`). The
  self-contained quantile-function construction and the Fubini-Tonelli change of
  variables are now kernel-proved, reusing `abs_cov_le_rio_bounded`'s layer-cake
  machinery as a black box.

**References.**
- E. Rio (1993), "Covariance inequalities for strongly mixing processes,"
  *Ann. Inst. H. Poincaré B* **29**(4), 587–597 — eq. (1.11), Lemma 1, Theorem 1.1.
  Corpus: `processed/Rio_1993_Covariance_Inequalities_for_Strongly_Mixing_Processes.pdf`
- E. Rio (2013), *Inequalities and limit theorems for weakly dependent sequences*
  (HAL cel-00867106, v2 2018), Ch. 1, eq. (1.11).
  Corpus: `Rio_2013_Inequalities and limit theorems for weakly dependent.pdf`
- See `rio_dobrushin_2026_07_05_corpus.md` for the full batch catalog.
-/
import Mathlib
import SteinGate.Lattice.Mixing
import SteinGate.Lattice.CovarianceBound

namespace SteinGate

open MeasureTheory Set Real
open scoped Classical


/-! ## Rio's Lemma 1: the sharp indicator covariance bound -/

/-- **Rio's Lemma 1 (sharp indicator covariance bound).** *For events
`A ∈ 𝔄`, `B ∈ 𝔅` with α-mixing coefficient `α = α(𝔄, 𝔅)`:*

    |P(A ∩ B) − P(A)·P(B)| ≤ min(α, P(A), P(B))

*The `α` bound is `abs_indicatorCov_le_alphaMixCoef` (N1). The `P(A)` bound
follows from `P(A∩B) ≤ P(A)` giving `P(A∩B) − P(A)P(B) ≤ P(A)(1−P(B)) ≤ P(A)`,
and the `P(B)` bound by symmetry. The `min` combines all three.*

**Reference.** Rio 1993, Lemma 1; Rio 2013, §1.1, Lemma 1.
-/
theorem rio_lemma1 {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mA mB : MeasurableSpace Ω)
    {A B : Set Ω}
    (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    |@indicatorCov Ω m0 μ A B| ≤
      min (@alphaMixCoef Ω m0 μ mA mB) (min (μ.real A) (μ.real B)) := by
  -- The α bound (from Mixing.lean)
  have hα : |@indicatorCov Ω m0 μ A B| ≤ @alphaMixCoef Ω m0 μ mA mB :=
    @abs_indicatorCov_le_alphaMixCoef Ω m0 μ _ mA mB A B hA hB
  -- The P(A) bound: |P(A∩B) - P(A)P(B)| ≤ P(A)
  have hPA : |@indicatorCov Ω m0 μ A B| ≤ μ.real A := by
    unfold indicatorCov
    rw [abs_le]
    have hAB : μ.real (A ∩ B) ≤ μ.real A := measureReal_mono Set.inter_subset_left
    have hAB0 : (0 : ℝ) ≤ μ.real (A ∩ B) := measureReal_nonneg
    have hAnn : (0 : ℝ) ≤ μ.real A := measureReal_nonneg
    have hBnn : (0 : ℝ) ≤ μ.real B := measureReal_nonneg
    have hBle : μ.real B ≤ 1 := by
      have : μ.real B ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ B)
      simpa using this
    refine ⟨?_, ?_⟩
    · -- -P(A) ≤ P(A∩B) - P(A)P(B), i.e. P(A)P(B) - P(A∩B) ≤ P(A)
      nlinarith [hAB0, hAnn, hBle]
    · -- P(A∩B) - P(A)P(B) ≤ P(A)
      nlinarith [hAB, hAnn, hBnn]
  -- The P(B) bound by symmetry
  have hPB : |@indicatorCov Ω m0 μ A B| ≤ μ.real B := by
    unfold indicatorCov
    rw [abs_le]
    have hAB : μ.real (A ∩ B) ≤ μ.real B := measureReal_mono Set.inter_subset_right
    have hAB0 : (0 : ℝ) ≤ μ.real (A ∩ B) := measureReal_nonneg
    have hAnn : (0 : ℝ) ≤ μ.real A := measureReal_nonneg
    have hBnn : (0 : ℝ) ≤ μ.real B := measureReal_nonneg
    have hAle : μ.real A ≤ 1 := by
      have : μ.real A ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ A)
      simpa using this
    refine ⟨?_, ?_⟩
    · -- -P(B) ≤ P(A∩B) - P(A)P(B), i.e. P(A)P(B) - P(A∩B) ≤ P(B)
      nlinarith [hAB0, hBnn, hAle]
    · -- P(A∩B) - P(A)P(B) ≤ P(B)
      nlinarith [hAB, hAnn, hBnn]
  -- Combine via min
  unfold indicatorCov at hα hPA hPB ⊢
  exact le_min hα (le_min hPA hPB)

/-! ## Rio 1993 Theorem 1.1: the sharp quantile covariance inequality -/

/-- The survival function `S_X(t) = P(X > t)` for a random variable. -/
noncomputable def survFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (t : ℝ) : ℝ :=
  μ.real {ω | X ω > t}

/-! ### General-purpose lemmas used to assemble the bounded form -/

theorem integrable_bdd_of_measurable {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsFiniteMeasure ρ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hfC : ∀ a, |f a| ≤ C) : Integrable f ρ := by
  apply Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs]
  exact hfC a

theorem joint_indicator_measurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    (hX : Measurable X) :
    Measurable (fun p : Ω × ℝ => if p.2 < X p.1 then (1:ℝ) else 0) := by
  apply Measurable.ite
  · exact measurableSet_lt measurable_snd (hX.comp measurable_fst)
  · exact measurable_const
  · exact measurable_const

/-- **A deterministic, pointwise layer-cake identity**: any `c ∈ [0, M]` equals the length of
`{s ∈ (0, M] : s < c}`. The building block for the genuine (non-random) layer-cake unfolding of
`X ω * Y ω` used in `integral_mul_eq_integral_prod_meas` below. -/
theorem pointwise_layercake {M c : ℝ} (hc0 : 0 ≤ c) (hcM : c ≤ M) :
    c = ∫ s in Ioc (0:ℝ) M, (if s < c then (1:ℝ) else 0) := by
  have heq : (fun s => if s < c then (1:ℝ) else 0) = (Iio c).indicator (fun _ => (1:ℝ)) := by
    funext s; simp [Set.indicator]
  rw [heq, MeasureTheory.integral_indicator_const 1 measurableSet_Iio,
    measureReal_restrict_apply measurableSet_Iio]
  have hset : Iio c ∩ Ioc (0:ℝ) M = Ioo 0 c := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨hsc, ⟨hs0, _⟩⟩; exact ⟨hs0, hsc⟩
    · rintro ⟨hs0, hsc⟩; exact ⟨hsc, ⟨hs0, hsc.le.trans hcM⟩⟩
  rw [hset]
  simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hc0]

theorem integrable_of_nonneg_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω)
    {M : ℝ} (hXM : ∀ ω, X ω ≤ M) : Integrable X μ := by
  apply Integrable.mono' (integrable_const M) hX.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (hX0 ω)]
  exact hXM ω

/-- **The genuine layer-cake identity for `E[X]`**: for `0 ≤ X ≤ M` measurable, `∫X dμ` equals
the integral of its survival function over `(0, M]`. -/
theorem layercake_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω)
    {M : ℝ} (hXM : ∀ ω, X ω ≤ M) :
    ∫ ω, X ω ∂μ = ∫ s in Ioc (0:ℝ) M, survFun μ X s := by
  have hint : Integrable X μ := integrable_of_nonneg_bounded μ hX hX0 hXM
  have hnn : 0 ≤ᵐ[μ] X := Filter.Eventually.of_forall hX0
  rw [hint.integral_eq_integral_meas_lt hnn]
  rw [← MeasureTheory.integral_indicator (μ := volume) measurableSet_Ioi,
    ← MeasureTheory.integral_indicator (μ := volume) measurableSet_Ioc]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  by_cases ht0 : (0:ℝ) < t
  · by_cases htM : t ≤ M
    · rw [Set.indicator_of_mem (mem_Ioi.mpr ht0), Set.indicator_of_mem (mem_Ioc.mpr ⟨ht0, htM⟩)]
      rfl
    · have hempty : {ω | t < X ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hlt
        exact absurd (hlt.trans_le (hXM ω)) (not_lt.mpr (not_le.mp htM).le)
      rw [Set.indicator_of_mem (mem_Ioi.mpr ht0),
        Set.indicator_of_notMem (fun hmem => htM (mem_Ioc.mp hmem).2)]
      simp [hempty]
  · rw [Set.indicator_of_notMem (fun hmem => ht0 (mem_Ioi.mp hmem)),
      Set.indicator_of_notMem (fun hmem => ht0 (mem_Ioc.mp hmem).1)]

/-- **The key double-integral identity for `E[XY]`**: reconnecting `rio_lemma1`'s indicator
covariance to the genuine product measure, via a pointwise layer-cake unfolding of `X ω * Y ω`
into a double integral of indicators, then a Fubini/Tonelli swap with the outer `∂μ` integral. -/
theorem integral_mul_eq_integral_prod_meas {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {M1 M2 : ℝ}
    (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M1)
    (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hYM : ∀ ω, Y ω ≤ M2) :
    ∫ ω, X ω * Y ω ∂μ
      = ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2, μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}) := by
  set ρ := (volume.restrict (Ioc (0:ℝ) M1)).prod (volume.restrict (Ioc (0:ℝ) M2)) with hρ_def
  set F : Ω × ℝ × ℝ → ℝ := fun p =>
    (if p.2.1 < X p.1 then (1:ℝ) else 0) * (if p.2.2 < Y p.1 then (1:ℝ) else 0) with hF_def
  have hFmeas : Measurable F := by
    apply Measurable.mul
    · exact (joint_indicator_measurable hX).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · exact (joint_indicator_measurable hY).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hFbdd : ∀ p, |F p| ≤ 1 := by
    intro p; simp only [hF_def]; split_ifs <;> simp
  have hFint : Integrable F (μ.prod ρ) := integrable_bdd_of_measurable _ hFmeas hFbdd
  have hpt : ∀ ω, X ω * Y ω = ∫ z, F (ω, z) ∂ρ := by
    intro ω
    rw [hρ_def, MeasureTheory.integral_prod]
    · simp only [hF_def]
      have hstep : ∀ x : ℝ,
          (∫ y in Ioc (0:ℝ) M2, (if x < X ω then (1:ℝ) else 0) * if y < Y ω then (1:ℝ) else 0)
          = (if x < X ω then (1:ℝ) else 0) * Y ω := by
        intro x
        rw [integral_const_mul, ← pointwise_layercake (hY0 ω) (hYM ω)]
      simp_rw [hstep]
      rw [integral_mul_const, ← pointwise_layercake (hX0 ω) (hXM ω)]
    · have hmeasfib : Measurable (fun z : ℝ × ℝ => F (ω, z)) :=
        hFmeas.comp (measurable_const.prodMk measurable_id)
      exact integrable_bdd_of_measurable ρ hmeasfib (fun z => hFbdd (ω, z))
  have step1 : ∫ ω, X ω * Y ω ∂μ = ∫ ω, ∫ z, F (ω, z) ∂ρ ∂μ :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [step1]
  have step2 : ∫ ω, ∫ z, F (ω, z) ∂ρ ∂μ = ∫ z, ∫ ω, F (ω, z) ∂μ ∂ρ :=
    MeasureTheory.integral_integral_swap hFint
  have hgint : Integrable (fun z : ℝ × ℝ => ∫ ω, F (ω, z) ∂μ) ρ := by
    have := hFint.swap.integral_prod_left
    simpa [Function.comp_apply] using this
  rw [step2, hρ_def, MeasureTheory.integral_prod _ hgint]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have hmeas : MeasurableSet ({ω : Ω | X ω > s} ∩ {ω | Y ω > t}) :=
    (measurableSet_lt measurable_const hX).inter (measurableSet_lt measurable_const hY)
  have hindic : (fun ω : Ω => F (ω, (s, t)))
      = ({ω : Ω | X ω > s} ∩ {ω | Y ω > t}).indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp only [hF_def, gt_iff_lt]
    by_cases h1 : s < X ω <;> by_cases h2 : t < Y ω <;>
      simp [h1, h2, Set.indicator_of_mem, Set.indicator_of_notMem]
  show ∫ ω, F (ω, (s, t)) ∂μ = μ.real ({ω | X ω > s} ∩ {ω | Y ω > t})
  rw [hindic, MeasureTheory.integral_indicator_const 1 hmeas]
  simp [measureReal_def]

theorem integrable_of_antitone_bounded {M c : ℝ} (f : ℝ → ℝ) (hf : Antitone f)
    (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ c) : IntegrableOn f (Ioc (0:ℝ) M) volume := by
  exact Integrable.mono' (integrable_const c) hf.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]; exact hf1 t))

theorem survFun_antitone {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} : Antitone (fun t => μ.real {ω | X ω > t}) := by
  intro s t hst
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  linarith

theorem survFun_nonneg' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X : Ω → ℝ} (t : ℝ) :
    0 ≤ μ.real {ω | X ω > t} := measureReal_nonneg

theorem survFun_le_one' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (t : ℝ) : μ.real {ω | X ω > t} ≤ 1 := by
  have := measureReal_mono (μ := μ) (Set.subset_univ {ω | X ω > t}) (measure_ne_top μ Set.univ)
  simpa using this

theorem meas_inter_antitone_left {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (t : ℝ) :
    Antitone (fun s => μ.real ({ω | X ω > s} ∩ {ω | Y ω > t})) := by
  intro s s' hss'
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  simp only [mem_inter_iff, mem_ofPred_eq] at hω ⊢
  exact ⟨by linarith [hω.1], hω.2⟩

theorem meas_inter_antitone_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (s : ℝ) :
    Antitone (fun t => μ.real ({ω | X ω > s} ∩ {ω | Y ω > t})) := by
  intro t t' htt'
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  simp only [mem_inter_iff, mem_ofPred_eq] at hω ⊢
  exact ⟨hω.1, by linarith [hω.2]⟩

theorem meas_inter_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X Y : Ω → ℝ}
    (s t : ℝ) : 0 ≤ μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}) := measureReal_nonneg

theorem meas_inter_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (s t : ℝ) : μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}) ≤ 1 := by
  have := measureReal_mono (μ := μ)
    (Set.subset_univ ({ω | X ω > s} ∩ {ω | Y ω > t})) (measure_ne_top μ Set.univ)
  simpa using this

theorem outer_meas_antitone {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (M2 : ℝ) :
    Antitone (fun s => ∫ t in Ioc (0:ℝ) M2, μ.real ({ω | X ω > s} ∩ {ω | Y ω > t})) := by
  intro s s' hss'
  apply MeasureTheory.integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall (fun t => meas_inter_nonneg μ s' t)
  · exact integrable_of_antitone_bounded (M := M2)
      (fun t => μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}))
      (meas_inter_antitone_right μ s) (fun t => meas_inter_nonneg μ s t)
      (fun t => meas_inter_le_one μ s t)
  · exact Filter.Eventually.of_forall (fun t => meas_inter_antitone_left μ t hss')

theorem min_antitone_left {SX SY : ℝ → ℝ} (hSXanti : Antitone SX) (α : ℝ) (t : ℝ) :
    Antitone (fun s => min α (min (SX s) (SY t))) :=
  fun _ _ h => min_le_min le_rfl (min_le_min (hSXanti h) le_rfl)

theorem min_antitone_right {SY : ℝ → ℝ} (hSYanti : Antitone SY) (α c : ℝ) :
    Antitone (fun t => min α (min c (SY t))) :=
  fun _ _ h => min_le_min le_rfl (min_le_min le_rfl (hSYanti h))

/-- **Rio 1993, eq. (2.2)–(2.3) — the double-integral bounded form**, for the
nonneg-and-bounded case. *For `𝔄`-measurable `0 ≤ X ≤ M₁` and `𝔅`-measurable `0 ≤ Y ≤ M₂`:*

    |Cov(X, Y)| ≤ ∫₀^{M₁} ∫₀^{M₂} min(α, S_X(s), S_Y(t)) dt ds

**Correction (2026-07-19) to this file's own prior draft**: see the file-level docstring above
— the previously-stated "eq. (1.8)" sum-of-two-single-integrals form does not appear anywhere
in Rio (1993) and was dimensionally inconsistent; this double-integral form is what the paper
actually proves (as an intermediate step of Theorem 1.1), specialized to `X, Y ≥ 0` (so no
factor of `2` and no `X⁺/X⁻` decomposition is needed — that machinery is for general signed
`X, Y`, carried out in `abs_cov_le_rio_quantile_full` below).

**Proof.** Layer-cake `E[X] = ∫₀^{M₁} S_X(s) ds` and `E[Y] = ∫₀^{M₂} S_Y(t) dt`
(`layercake_integral`), `E[XY] = ∫∫ μ.real({X>s}∩{Y>t}) dt ds`
(`integral_mul_eq_integral_prod_meas`, itself via a pointwise layer-cake unfolding of
`X ω · Y ω` into a double integral of indicators, Fubini-swapped with `∂μ`), so
`Cov(X,Y) = ∫∫ indicatorCov({X>s},{Y>t}) dt ds`; the triangle inequality for integrals plus
`rio_lemma1` applied pointwise under the double integral closes the bound. All integrability
side-conditions are discharged via `S_X`, `S_Y`, and `s ↦ μ.real({X>s}∩{Y>t})` (in each
argument separately) being *antitone* and valued in `[0, 1]` — hence measurable
(`Antitone.measurable`) and integrable on any bounded interval. -/
theorem abs_cov_le_rio_bounded {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mA mB : MeasurableSpace Ω) (hmA : mA ≤ m0) (hmB : mB ≤ m0)
    {X Y : Ω → ℝ} {M1 M2 : ℝ}
    (hX : @Measurable Ω ℝ mA _ X) (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M1)
    (hY : @Measurable Ω ℝ mB _ Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hYM : ∀ ω, Y ω ≤ M2)
    (_hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) :
    |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)| ≤
      ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min (@alphaMixCoef Ω m0 μ mA mB) (min (@survFun Ω m0 μ X s) (@survFun Ω m0 μ Y t)) := by
  have hXm0 : @Measurable Ω ℝ m0 _ X := hX.mono hmA le_rfl
  have hYm0 : @Measurable Ω ℝ m0 _ Y := hY.mono hmB le_rfl
  rw [@integral_mul_eq_integral_prod_meas Ω m0 μ _ X Y M1 M2 hXm0 hX0 hXM hYm0 hY0 hYM]
  rw [@layercake_integral Ω m0 μ _ X hXm0 hX0 M1 hXM]
  rw [@layercake_integral Ω m0 μ _ Y hYm0 hY0 M2 hYM]
  set SX : ℝ → ℝ := @survFun Ω m0 μ X with hSX_def
  set SY : ℝ → ℝ := @survFun Ω m0 μ Y with hSY_def
  rw [show (∫ s in Ioc (0:ℝ) M1, SX s) * (∫ t in Ioc (0:ℝ) M2, SY t)
      = ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2, SX s * SY t from by
    rw [← MeasureTheory.integral_mul_const]; congr 1; funext s
    rw [← MeasureTheory.integral_const_mul]]
  have hSXanti : Antitone SX := @survFun_antitone Ω m0 μ _ X
  have hSYanti : Antitone SY := @survFun_antitone Ω m0 μ _ Y
  have hSXnn : ∀ t, 0 ≤ SX t := fun t => @survFun_nonneg' Ω m0 μ X t
  have hSYnn : ∀ t, 0 ≤ SY t := fun t => @survFun_nonneg' Ω m0 μ Y t
  have hSXle : ∀ t, SX t ≤ 1 := fun t => @survFun_le_one' Ω m0 μ _ X t
  have hSYle : ∀ t, SY t ≤ 1 := fun t => @survFun_le_one' Ω m0 μ _ Y t
  set α : ℝ := @alphaMixCoef Ω m0 μ mA mB with hα_def
  have hIntA : IntegrableOn (fun s => ∫ t in Ioc (0:ℝ) M2, μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}))
      (Ioc (0:ℝ) M1) volume :=
    integrable_of_antitone_bounded (M := M1) _
        (@outer_meas_antitone Ω m0 μ _ X Y M2)
      (fun s => MeasureTheory.integral_nonneg (fun t => @meas_inter_nonneg Ω m0 μ X Y s t))
      (fun s => by
        have hbound : IntegrableOn (fun t => μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}))
            (Ioc (0:ℝ) M2) volume :=
          integrable_of_antitone_bounded (M := M2) _
            (@meas_inter_antitone_right Ω m0 μ _ X Y s)
            (fun t => @meas_inter_nonneg Ω m0 μ X Y s t)
            (fun t => @meas_inter_le_one Ω m0 μ _ X Y s t)
        calc (∫ t in Ioc (0:ℝ) M2, μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}))
              ≤ ∫ _t in Ioc (0:ℝ) M2, (1:ℝ) := by
                apply MeasureTheory.setIntegral_mono_on hbound
                · exact integrableOn_const (measure_Ioc_lt_top.ne)
                · exact measurableSet_Ioc
                · intro t _; exact @meas_inter_le_one Ω m0 μ _ X Y s t
          _ = M2 := by simp [hM2])
  have hSXint : IntegrableOn SX (Ioc (0:ℝ) M1) volume :=
    integrable_of_antitone_bounded (M := M1) SX hSXanti hSXnn hSXle
  have hSYint : IntegrableOn SY (Ioc (0:ℝ) M2) volume :=
    integrable_of_antitone_bounded (M := M2) SY hSYanti hSYnn hSYle
  have hIntB : IntegrableOn (fun s => ∫ t in Ioc (0:ℝ) M2, SX s * SY t)
      (Ioc (0:ℝ) M1) volume := by
    have heq : (fun s => ∫ t in Ioc (0:ℝ) M2, SX s * SY t)
        = (fun s => SX s * ∫ t in Ioc (0:ℝ) M2, SY t) := by
      funext s; rw [MeasureTheory.integral_const_mul]
    rw [heq]
    exact hSXint.mul_const _
  rw [← MeasureTheory.integral_sub hIntA hIntB]
  have hαnn : 0 ≤ α := hα_def ▸ (@alphaMixCoef_nonneg Ω m0 μ _ mA mB)
  have hminIntB : ∀ s, IntegrableOn (fun t => min α (min (SX s) (SY t))) (Ioc (0:ℝ) M2) volume :=
    fun s => integrable_of_antitone_bounded (M := M2) _ (min_antitone_right hSYanti α (SX s))
      (fun t => le_min hαnn (le_min (hSXnn s) (hSYnn t)))
      (fun t => min_le_left _ _)
  have hminOuter_anti : Antitone (fun s => ∫ t in Ioc (0:ℝ) M2, min α (min (SX s) (SY t))) := by
    intro s s' hss'
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => le_min hαnn (le_min (hSXnn s') (hSYnn t)))
    · exact hminIntB s
    · exact Filter.Eventually.of_forall (fun t => min_antitone_left hSXanti α t hss')
  have hminOuterInt : IntegrableOn (fun s => ∫ t in Ioc (0:ℝ) M2, min α (min (SX s) (SY t)))
      (Ioc (0:ℝ) M1) volume :=
    integrable_of_antitone_bounded (M := M1) _ hminOuter_anti
      (fun s => MeasureTheory.integral_nonneg (fun t => le_min hαnn (le_min (hSXnn s) (hSYnn t))))
      (fun s => by
        calc (∫ t in Ioc (0:ℝ) M2, min α (min (SX s) (SY t)))
              ≤ ∫ _t in Ioc (0:ℝ) M2, (1:ℝ) := by
                apply MeasureTheory.setIntegral_mono_on (hminIntB s)
                · exact integrableOn_const (measure_Ioc_lt_top.ne)
                · exact measurableSet_Ioc
                · intro t _
                  exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hSYle t))
          _ = M2 := by simp [hM2])
  calc |∫ s in Ioc (0:ℝ) M1, (∫ t in Ioc (0:ℝ) M2, μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}))
            - ∫ t in Ioc (0:ℝ) M2, SX s * SY t|
      ≤ ∫ s in Ioc (0:ℝ) M1, |(∫ t in Ioc (0:ℝ) M2, μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}))
            - ∫ t in Ioc (0:ℝ) M2, SX s * SY t| := by
        simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
          (fun s => (∫ t in Ioc (0:ℝ) M2, μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}))
            - ∫ t in Ioc (0:ℝ) M2, SX s * SY t)
    _ ≤ ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2, min α (min (SX s) (SY t)) := by
        apply MeasureTheory.setIntegral_mono_on (hIntA.sub hIntB).abs hminOuterInt measurableSet_Ioc
        intro s _
        simp only [Pi.sub_apply]
        have hIntA' : IntegrableOn (fun t => μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}))
            (Ioc (0:ℝ) M2) volume :=
          integrable_of_antitone_bounded (M := M2) _
            (@meas_inter_antitone_right Ω m0 μ _ X Y s)
            (fun t => @meas_inter_nonneg Ω m0 μ X Y s t) (fun t => @meas_inter_le_one Ω m0 μ _ X Y s t)
        have hIntB' : IntegrableOn (fun t => SX s * SY t) (Ioc (0:ℝ) M2) volume :=
          hSYint.const_mul _
        rw [← MeasureTheory.integral_sub hIntA' hIntB']
        calc |∫ t in Ioc (0:ℝ) M2, (μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}) - SX s * SY t)|
              ≤ ∫ t in Ioc (0:ℝ) M2, |μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}) - SX s * SY t| := by
                simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
                  (fun t => μ.real ({ω | X ω > s} ∩ {ω | Y ω > t}) - SX s * SY t)
          _ ≤ ∫ t in Ioc (0:ℝ) M2, min α (min (SX s) (SY t)) := by
              apply MeasureTheory.setIntegral_mono_on (hIntA'.sub hIntB').abs (hminIntB s)
                measurableSet_Ioc
              intro t _
              have hAmeas : MeasurableSet[mA] {ω | X ω > s} := @hX (Set.Ioi s) measurableSet_Ioi
              have hBmeas : MeasurableSet[mB] {ω | Y ω > t} := @hY (Set.Ioi t) measurableSet_Ioi
              have hrio := @rio_lemma1 Ω m0 μ _ mA mB {ω | X ω > s} {ω | Y ω > t} hAmeas hBmeas
              unfold indicatorCov at hrio
              exact hrio

/-- **M2a recovered from Rio as a corollary.** *For `𝔄`-measurable `0 ≤ X ≤ C₁`
and `𝔅`-measurable `0 ≤ Y ≤ C₂`:*

    |Cov(X, Y)| ≤ 4 C₁ C₂ · α(𝔄, 𝔅)

**Reference.** Rio 1993, eq. (1.11) → (1.12). Proved directly from the pre-existing
`CovarianceBound.lean` bound (a genuinely separate, already-closed proof — not chained through
`abs_cov_le_rio_bounded`, though it is also derivable from it via `min(α, S_X(s)) ≤ α` and
`min(α, S_Y(t)) ≤ α` bounding the double integral by `α·M₁·M₂`, using `C₁ = M₁`, `C₂ = M₂`).
-/
theorem abs_cov_le_four_mul_alphaMixCoef_rio {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (mA mB : MeasurableSpace Ω)
    (hmA : mA ≤ m0) (hmB : mB ≤ m0)
    {X Y : Ω → ℝ} {C₁ C₂ : ℝ}
    (hX : @Measurable Ω ℝ mA _ X) (hX0 : ∀ ω, 0 ≤ X ω) (hXC : ∀ ω, X ω ≤ C₁)
    (hY : @Measurable Ω ℝ mB _ Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hYC : ∀ ω, Y ω ≤ C₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)| ≤
      4 * C₁ * C₂ * @alphaMixCoef Ω m0 μ mA mB := by
  -- The existing M2a (abs_cov_le_four_mul_alphaMixCoef) is already
  -- kernel-proved in CovarianceBound.lean; Rio's bound is pointwise sharper.
  -- We apply M2a directly (with |X| ≤ C₁ and |Y| ≤ C₂ from nonnegativity).
  apply abs_cov_le_four_mul_alphaMixCoef (m0 := m0) hmA hmB
  · exact hX
  · exact hY
  · intro ω; rw [abs_of_nonneg (hX0 ω)]; exact hXC ω
  · intro ω; rw [abs_of_nonneg (hY0 ω)]; exact hYC ω
  · exact hC₁
  · exact hC₂

/-! ## Rio 1993 eq. (1.11) — double-integral bounded form, closed 2026-07-20 -/

/-- **Rio 1993, eq. (1.11) — the double-integral bounded form.** *For
`𝔄`-measurable `0 ≤ X ≤ M₁` and `𝔅`-measurable `0 ≤ Y ≤ M₂`:*

    |Cov(X, Y)| ≤ ∫₀^{M₁} ∫₀^{M₂} min(α, S_X(s), S_Y(t)) dt ds

where `α = alphaMixCoef μ 𝔄 𝔅` and `S_X, S_Y` are the survival functions
`S_X(s) := P(X > s)`, `S_Y(t) := P(Y > t)`. This is the **intermediate** step of
Rio 1993 Theorem 1.1 / eq. (1.11) (his eq. (2.2)–(2.3), inside the proof), specialized
to the nonneg-and-bounded case.

The published Rio form `|Cov(X, Y)| ≤ 2 ∫₀^{2α} Q_X(u) · Q_Y(u) du` (using the
quantile function `Q_X(u) := sSup{t : S_X(t) ≥ u}`) follows from this intermediate
form by a Fubini-Tonelli change of variables
`min(α, S_X(s), S_Y(t)) = ∫₀^α 𝟙{u ≤ S_X(s)} · 𝟙{u ≤ S_Y(t)} du` followed by a
Tonelli factorization. That change-of-variables is now kernel-proved below
(`tonelli_quantile`, closed 2026-09-24); this theorem restates the
already-kernel-proved `abs_cov_le_rio_bounded` so that the Rio chain
is *named* and *visible* in this file.

**Reference.** Rio 1993, Theorem 1.1 / eq. (1.11); Rio 2013, Ch. 1, Theorem 1.1.

*Status (2026-07-20):* **Closed.** Direct application of `abs_cov_le_rio_bounded`.
For the historical `sorry` / "Statement level" notes, see the file-level
"Keystones / Closed" sections above; the only remaining `sorry` mentions in this
file are the historical prose notes in the file header and in the
`abs_cov_le_rio_bounded` correction block at the top.
-/
theorem abs_cov_le_rio_quantile {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mA mB : MeasurableSpace Ω) (hmA : mA ≤ m0) (hmB : mB ≤ m0)
    {X Y : Ω → ℝ} {M₁ M₂ : ℝ}
    (hX : @Measurable Ω ℝ mA _ X) (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M₁)
    (hY : @Measurable Ω ℝ mB _ Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hYM : ∀ ω, Y ω ≤ M₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)| ≤
      ∫ s in Ioc (0:ℝ) M₁, ∫ t in Ioc (0:ℝ) M₂,
        min (@alphaMixCoef Ω m0 μ mA mB) (min (@survFun Ω m0 μ X s) (@survFun Ω m0 μ Y t)) := by
  -- Closed 2026-07-20. Direct application of `abs_cov_le_rio_bounded` (kernel-proved above).
  -- The name "quantile" is a historical artifact: this is the **bounded form**
  -- of the Rio 1993 sharp covariance inequality, restated here for the
  -- nonneg-and-bounded case the file's hypotheses cover. The full
  -- **quantile** form (Rio 1993 eq. (1.11), with `Q_X(u) Q_Y(u)` instead of
  -- `min(α, S_X(s), S_Y(t))`) is now closed as `abs_cov_le_rio_quantile_full` below
  -- (2026-09-24).
  exact @abs_cov_le_rio_bounded Ω m0 μ _ mA mB hmA hmB X Y M₁ M₂ hX hX0 hXM hY hY0 hYM hM₁ hM₂

/-! ## Rio 1993 eq. (1.11): the full quantile form — `quantileFun` construction + layer-cake change of variables -/

/-- **Upper quantile function.** `Q_Z(u) = inf {t : P(Z > t) ≤ u}`, i.e. the `sInf` of the
upward-closed set on which the survival function of `Z` is at most `u`. For a nonneg `Z`
and `u ∈ [0, 1)` this equals the usual upper quantile of `Z` (the published Rio convention
`Q_Z(u) = inf{t ≥ 0 : P(Z > t) ≤ u}`; the restriction to `t ≥ 0` is automatic). -/
noncomputable def quantileFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) (u : ℝ) : ℝ :=
  sInf {t | survFun μ Z t ≤ u}

/-- `csInf` is at most any member of the set (needs `BddBelow`). -/
theorem quantileFun_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ) {u t : ℝ}
    (hb : BddBelow {t | survFun μ Z t ≤ u}) (h : survFun μ Z t ≤ u) :
    quantileFun μ Z u ≤ t :=
  csInf_le hb h

/-- If `t` is strictly below the quantile, the survival function at `t` exceeds `u`. -/
theorem quantileFun_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ) {u t : ℝ}
    (hb : BddBelow {t | survFun μ Z t ≤ u}) (h : t < quantileFun μ Z u) :
    u < survFun μ Z t := by
  unfold quantileFun at h
  by_contra hh
  push Not at hh
  have hcs : sInf {t | survFun μ Z t ≤ u} ≤ t := csInf_le hb hh
  exact lt_irrefl _ (h.trans_le hcs)

/-- **`0` is a lower bound of the quantile set of a nonneg `Z` when `u < 1`.** If `t < 0`
then `S_Z(t) = 1 > u`, so `t` cannot belong to the set. -/
theorem quantileFun_zero_mem_lowerBounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) {u : ℝ} (hu : u < 1) :
    (0:ℝ) ∈ lowerBounds {t | survFun μ Z t ≤ u} := by
  intro t ht
  rw [Set.mem_ofPred_eq] at ht
  by_contra hlt
  push Not at hlt
  have hS : survFun μ Z t = 1 := by
    unfold survFun
    have hsub : {ω | Z ω > t} = univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
      exact hlt.trans_le (hZ0 ω)
    rw [hsub]
    simp [probReal_univ]
  rw [hS] at ht
  exact absurd ht (not_le.mpr hu)

/-- **BddBelow for the quantile set of a nonneg `Z`.** If `u < 1` and `Z ≥ 0`, every
`t < 0` has `S_Z(t) = 1 > u`, so the set lies in `[0, ∞)` and is bounded below by `0`. -/
theorem quantileFun_bddBelow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) {u : ℝ} (hu : u < 1) :
    BddBelow {t | survFun μ Z t ≤ u} :=
  ⟨0, quantileFun_zero_mem_lowerBounds μ hZ0 hu⟩

/-- `S_Z(M) ≤ u` when `Z ≤ M` and `0 ≤ u`: the superlevel set `{ω | Z ω > M}` is empty. -/
theorem quantileFun_survFun_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {M : ℝ} (hZM : ∀ ω, Z ω ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    survFun μ Z M ≤ u := by
  unfold survFun
  have hsub : {ω | Z ω > M} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt.mpr (hZM ω)
  rw [hsub]
  simp [measureReal_empty]
  exact hu

/-- Nonemptiness of the quantile set for nonneg `Z`, `0 ≤ u`, and `Z ≤ M`: `M` itself
is a member because `S_Z(M) = 0 ≤ u`. -/
theorem quantileFun_nonempty {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {M : ℝ} (hZM : ∀ ω, Z ω ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    {t | survFun μ Z t ≤ u}.Nonempty :=
  ⟨M, quantileFun_survFun_le μ hZM hu⟩

/-- The quantile of a nonneg `Z` at `u ∈ [0, 1)` is nonnegative (the defining set is
bounded below by `0`, so its `sInf` is `≥ 0`; empty set gives `sInf ∅ = 0`). -/
theorem quantileFun_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) {u : ℝ} (hu : u < 1) :
    0 ≤ quantileFun μ Z u := by
  have h0 : (0:ℝ) ∈ lowerBounds {t | survFun μ Z t ≤ u} :=
    quantileFun_zero_mem_lowerBounds μ hZ0 hu
  show 0 ≤ sInf {t | survFun μ Z t ≤ u}
  rcases eq_empty_or_nonempty {t | survFun μ Z t ≤ u} with h | hne
  · rw [h, Real.sInf_empty]
  · exact le_csInf hne (mem_lowerBounds.mp h0)

/-- The quantile of a nonneg `Z` at `u ∈ [0, 1)` is `≤ M` when `Z ≤ M` (M is a member). -/
theorem quantileFun_le_M {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {M : ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZM : ∀ ω, Z ω ≤ M) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    quantileFun μ Z u ≤ M :=
  quantileFun_le μ Z (quantileFun_bddBelow μ hZ0 hu1) (quantileFun_survFun_le μ hZM hu)

/-! ### (a′) Superlevel measure identity: `vol{s ∈ (0,M] | S_Z(s) > u} = Q_Z(u)` -/

/-- Every `s` strictly above the quantile is a member of the quantile set (upward-closure:
`s > sInf A` is not a lower bound, so some `a ∈ A` lies below `s`, and antitonicity
lifts `a ∈ A` up to `s ∈ A`). -/
theorem survFun_mem_of_gt_quantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {M : ℝ} (hZM : ∀ ω, Z ω ≤ M)
    {u s : ℝ} (hu0 : 0 ≤ u) (hs : quantileFun μ Z u < s) :
    s ∈ {t | survFun μ Z t ≤ u} := by
  have hanti : Antitone (fun t => survFun μ Z t) := @survFun_antitone Ω _ μ _ Z
  have hne : {t | survFun μ Z t ≤ u}.Nonempty := quantileFun_nonempty μ hZM hu0
  have hex : ∃ a ∈ {t | survFun μ Z t ≤ u}, a < s := by
    by_contra hcon
    push Not at hcon
    have hlb : s ∈ lowerBounds {t | survFun μ Z t ≤ u} := by
      rw [mem_lowerBounds]
      intro b hb
      exact hcon b hb
    have hle : s ≤ quantileFun μ Z u := le_csInf hne (mem_lowerBounds.mp hlb)
    exact absurd hle (not_le.mpr hs)
  obtain ⟨a, haA, has⟩ := hex
  have haA' : survFun μ Z a ≤ u := haA
  have hle : survFun μ Z s ≤ survFun μ Z a := hanti (le_of_lt has)
  show survFun μ Z s ≤ u
  exact le_trans hle haA'

/-- **Superlevel measure identity.** For `0 ≤ Z ≤ M` and `u ∈ [0, 1)`:
`vol{s ∈ (0,M] | S_Z(s) > u} = Q_Z(u)`. The superlevel set equals `(0, Q)` when
`Q ∈ A` and `(0, Q]` otherwise (both directions use upward-closure plus the fact
that `s > Q` forces `s ∈ A`); both have volume `Q` since `0 ≤ Q ≤ M`. -/
theorem superlevel_measure_eq_quantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {M : ℝ}
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZM : ∀ ω, Z ω ≤ M)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    volume.real {s | s ∈ Ioc (0:ℝ) M ∧ survFun μ Z s > u} = quantileFun μ Z u := by
  have hanti : Antitone (fun t => survFun μ Z t) := @survFun_antitone Ω _ μ _ Z
  have hQnn : 0 ≤ quantileFun μ Z u := quantileFun_nonneg μ hZ0 hu1
  have hQM : quantileFun μ Z u ≤ M := quantileFun_le_M μ hZ0 hZM hu0 hu1
  have hb : BddBelow {t | survFun μ Z t ≤ u} := quantileFun_bddBelow μ hZ0 hu1
  by_cases hQmem : quantileFun μ Z u ∈ {t | survFun μ Z t ≤ u}
  · -- Case `Q ∈ A`: superlevel on `(0, M]` is `Ioo 0 Q`
    have hset : {s | s ∈ Ioc (0:ℝ) M ∧ survFun μ Z s > u}
        = Ioo 0 (quantileFun μ Z u) := by
      ext s
      simp only [Set.mem_ofPred_eq, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨⟨hs0, _⟩, hsup⟩
        refine ⟨hs0, ?_⟩
        by_contra hcon
        push Not at hcon
        have hmem : survFun μ Z s ≤ u :=
          le_trans (hanti hcon) hQmem
        exact absurd hmem (not_le.mpr hsup)
      · rintro ⟨hs0, hsQ⟩
        refine ⟨⟨hs0, le_trans (le_of_lt hsQ) hQM⟩, ?_⟩
        by_contra hcon
        push Not at hcon
        have hle : quantileFun μ Z u ≤ s := csInf_le hb hcon
        exact absurd hle (not_le.mpr hsQ)
    rw [hset, Real.volume_real_Ioo_of_le hQnn, sub_zero]
  · -- Case `Q ∉ A`: superlevel on `(0, M]` is `Ioc 0 Q`
    have hset : {s | s ∈ Ioc (0:ℝ) M ∧ survFun μ Z s > u}
        = Ioc 0 (quantileFun μ Z u) := by
      ext s
      simp only [Set.mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨⟨hs0, _⟩, hsup⟩
        refine ⟨hs0, ?_⟩
        by_contra hcon
        push Not at hcon
        have hmem : survFun μ Z s ≤ u :=
          survFun_mem_of_gt_quantile μ hZM hu0 hcon
        exact absurd hmem (not_le.mpr hsup)
      · rintro ⟨hs0, hsQ⟩
        refine ⟨⟨hs0, le_trans hsQ hQM⟩, ?_⟩
        by_contra hcon
        push Not at hcon
        have hle : quantileFun μ Z u ≤ s := csInf_le hb hcon
        have heq : s = quantileFun μ Z u := le_antisymm hsQ hle
        rw [heq] at hcon
        exact hQmem hcon
    rw [hset, Real.volume_real_Ioc_of_le hQnn, sub_zero]

/-! ### (b) Pointwise layer-cake: `min c (min a b) = ∫₀^c 𝟙{r<a}𝟙{r<b} dr` -/

/-- **Deterministic layer-cake for `min`.** For `a, b, c ≥ 0`:
`min c (min a b) = ∫ r in Ioc 0 c, (if r < a ∧ r < b then 1 else 0)`.
Endpoints are null: `{r ∈ (0,c] | r < a ∧ r < b}` is `Ioo 0 (min a b)` when
`min a b ≤ c` and `Ioc 0 c` otherwise. -/
theorem min_eq_layer_cake {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min c (min a b) = ∫ r in Ioc (0:ℝ) c, (if r < a ∧ r < b then (1:ℝ) else 0) := by
  have heq : (fun r => if r < a ∧ r < b then (1:ℝ) else 0)
      = {r | r < a ∧ r < b}.indicator (fun _ => (1:ℝ)) := by
    funext r
    by_cases h : r ∈ ({r | r < a ∧ r < b} : Set ℝ)
    · rw [Set.indicator_of_mem h]
      have h' : r < a ∧ r < b := h
      simp [h']
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ (r < a ∧ r < b) := h
      simp [h']
  have hmeas : MeasurableSet {r : ℝ | r < a ∧ r < b} := by
    have h1 : MeasurableSet {r : ℝ | r < a} := measurableSet_Iio
    have h2 : MeasurableSet {r : ℝ | r < b} := measurableSet_Iio
    have hcap : {r : ℝ | r < a ∧ r < b} = {r : ℝ | r < a} ∩ {r : ℝ | r < b} := by
      ext r
      simp only [Set.mem_ofPred_eq, mem_inter_iff]
    rw [hcap]
    exact h1.inter h2
  rw [heq, MeasureTheory.integral_indicator_const 1 hmeas,
    measureReal_restrict_apply hmeas]
  have hd : 0 ≤ min a b := le_min ha hb
  by_cases hle : min a b ≤ c
  · have hset : {r : ℝ | r < a ∧ r < b} ∩ Ioc (0:ℝ) c = Ioo 0 (min a b) := by
      ext r
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioc, mem_Ioo, lt_min_iff]
      constructor
      · rintro ⟨⟨hra, hrb⟩, hs0, _⟩
        exact ⟨hs0, hra, hrb⟩
      · rintro ⟨hs0, hra, hrb⟩
        exact ⟨⟨hra, hrb⟩, hs0, le_trans (le_of_lt (lt_min_iff.mpr ⟨hra, hrb⟩)) hle⟩
    rw [hset, Real.volume_real_Ioo_of_le hd, min_eq_right hle]
    simp [smul_eq_mul]
  · push Not at hle
    have hset : {r : ℝ | r < a ∧ r < b} ∩ Ioc (0:ℝ) c = Ioc 0 c := by
      ext r
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨_, hs0, hsc⟩
        exact ⟨hs0, hsc⟩
      · rintro ⟨hs0, hsc⟩
        have hra : r < a := lt_of_le_of_lt hsc (lt_of_lt_of_le hle (min_le_left a b))
        have hrb : r < b := lt_of_le_of_lt hsc (lt_of_lt_of_le hle (min_le_right a b))
        exact ⟨⟨hra, hrb⟩, hs0, hsc⟩
    rw [hset, Real.volume_real_Ioc_of_le hc, min_eq_left (le_of_lt hle)]
    simp [smul_eq_mul]

/-! ### (c) Tonelli change of variables: `∫∫ min(c, S_X, S_Y) = ∫₀^c Q_X Q_Y` -/

/-- Each single factor integrates to the quantile: for `0 ≤ r < 1`,
`∫ s in Ioc 0 M, 𝟙{r < S_Z(s)} ds = Q_Z(r)` (indicator form of (a′)). -/
theorem factor_integral_eq_quantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {M : ℝ}
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZM : ∀ ω, Z ω ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ s in Ioc (0:ℝ) M, (if r < survFun μ Z s then (1:ℝ) else 0))
      = quantileFun μ Z r := by
  have hSmeas : Measurable (fun s => survFun μ Z s) :=
    (@survFun_antitone Ω _ μ _ (X := Z)).measurable
  have heq : (fun s => if r < survFun μ Z s then (1:ℝ) else 0)
      = {s | r < survFun μ Z s}.indicator (fun _ => (1:ℝ)) := by
    funext s
    by_cases h : s ∈ ({s | r < survFun μ Z s} : Set ℝ)
    · rw [Set.indicator_of_mem h]
      have h' : r < survFun μ Z s := h
      simp [h']
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ r < survFun μ Z s := h
      simp [h']
  have hmeas : MeasurableSet {s : ℝ | r < survFun μ Z s} :=
    measurableSet_lt measurable_const hSmeas
  rw [heq, MeasureTheory.integral_indicator_const 1 hmeas,
    measureReal_restrict_apply hmeas]
  have hset : {s : ℝ | r < survFun μ Z s} ∩ Ioc (0:ℝ) M
      = {s | s ∈ Ioc (0:ℝ) M ∧ survFun μ Z s > r} := by
    ext s
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨hrs, hs0, hsM⟩
      exact ⟨⟨hs0, hsM⟩, hrs⟩
    · rintro ⟨⟨hs0, hsM⟩, hrs⟩
      exact ⟨hrs, hs0, hsM⟩
  rw [hset, superlevel_measure_eq_quantile μ hZ0 hZM hr0 hr1]
  simp [smul_eq_mul]

/-- **Tonelli change of variables (the passage from Rio 1993 eq. (2.3) to eq. (1.11)).** For nonneg `X ≤ M₁`,
`Y ≤ M₂` and `0 ≤ c < 1`:
`∫₀^{M₁} ∫₀^{M₂} min(c, S_X(s), S_Y(t)) dt ds = ∫₀^c Q_X(r) Q_Y(r) dr`.
Proof: pointwise (b) unfolds `min` into an `r`-integral of indicators; one Fubini swap
brings `r` outermost; the inner double integral factorizes (`integral_prod_mul`) into
single factors, each equal to a quantile by the indicator form of (a′). -/
theorem tonelli_quantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {M1 M2 c : ℝ}
    (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hYM : ∀ ω, Y ω ≤ M2)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min c (min (survFun μ X s) (survFun μ Y t))
      = ∫ r in Ioc (0:ℝ) c, quantileFun μ X r * quantileFun μ Y r := by
  have hSXmeas : Measurable (fun s => survFun μ X s) :=
    (@survFun_antitone Ω _ μ _ (X := X)).measurable
  have hSYmeas : Measurable (fun t => survFun μ Y t) :=
    (@survFun_antitone Ω _ μ _ (X := Y)).measurable
  have hSXnn : ∀ s, 0 ≤ survFun μ X s := fun s => @survFun_nonneg' Ω _ μ X s
  have hSYnn : ∀ t, 0 ≤ survFun μ Y t := fun t => @survFun_nonneg' Ω _ μ Y t
  -- joint indicator integrand on `((s, t), r)`
  set G : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    (if p.2 < survFun μ X p.1.1 then (1:ℝ) else 0)
      * (if p.2 < survFun μ Y p.1.2 then (1:ℝ) else 0) with hG_def
  have hGmeas : Measurable G := by
    apply Measurable.mul
    · apply Measurable.ite
      · exact measurableSet_lt measurable_snd
          (hSXmeas.comp (measurable_fst.comp measurable_fst))
      · exact measurable_const
      · exact measurable_const
    · apply Measurable.ite
      · exact measurableSet_lt measurable_snd
          (hSYmeas.comp (measurable_snd.comp measurable_fst))
      · exact measurable_const
      · exact measurable_const
  have hGbdd : ∀ p, |G p| ≤ 1 := by
    intro p; simp only [hG_def]; split_ifs <;> simp
  set ρ1 := (volume.restrict (Ioc (0:ℝ) M1)).prod
    (volume.restrict (Ioc (0:ℝ) M2)) with hρ1_def
  have hGint : Integrable G (ρ1.prod (volume.restrict (Ioc (0:ℝ) c))) :=
    integrable_bdd_of_measurable _ hGmeas hGbdd
  -- pointwise (b): `min` unfolds into the `r`-integral of `G`
  have hpt : ∀ s t, min c (min (survFun μ X s) (survFun μ Y t))
      = ∫ r in Ioc (0:ℝ) c, G ((s, t), r) := by
    intro s t
    rw [min_eq_layer_cake (hSXnn s) (hSYnn t) hc0]
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro r
    simp only [hG_def]
    by_cases ha : r < survFun μ X s <;> by_cases hb : r < survFun μ Y t <;>
      simp [ha, hb]
  have hH : ∀ p : ℝ × ℝ, min c (min (survFun μ X p.1) (survFun μ Y p.2))
      = ∫ r in Ioc (0:ℝ) c, G (p, r) := fun p => hpt p.1 p.2
  -- the `s`-fiber integrand is integrable (from the global bound)
  have hfiber : Integrable (fun p : ℝ × ℝ => ∫ r in Ioc (0:ℝ) c, G (p, r)) ρ1 :=
    hGint.integral_prod_left
  -- Step 1: pointwise unfold, then fold `(s, t)` into the product `ρ1`
  have step1 : (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min c (min (survFun μ X s) (survFun μ Y t)))
      = ∫ p, (∫ r in Ioc (0:ℝ) c, G (p, r)) ∂ρ1 := by
    have hcongr : (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min c (min (survFun μ X s) (survFun μ Y t)))
        = ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          ∫ r in Ioc (0:ℝ) c, G ((s, t), r) := by
      apply MeasureTheory.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro s
      apply MeasureTheory.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      exact hpt s t
    rw [hcongr]
    exact (MeasureTheory.integral_prod _ hfiber).symm
  -- Step 2: Fubini swap, `r` outermost
  have step2 : (∫ p, (∫ r in Ioc (0:ℝ) c, G (p, r)) ∂ρ1)
      = ∫ r in Ioc (0:ℝ) c, ∫ p, G (p, r) ∂ρ1 :=
    MeasureTheory.integral_integral_swap hGint
  -- Step 3: per-`r` factorization into single integrals
  have step3 : ∀ r : ℝ, (∫ p, G (p, r) ∂ρ1)
      = (∫ s in Ioc (0:ℝ) M1, (if r < survFun μ X s then (1:ℝ) else 0))
        * (∫ t in Ioc (0:ℝ) M2, (if r < survFun μ Y t then (1:ℝ) else 0)) := by
    intro r
    have h2 : (∫ p, G (p, r) ∂ρ1)
        = ∫ z, (fun s => if r < survFun μ X s then (1:ℝ) else 0) z.1
          * (fun t => if r < survFun μ Y t then (1:ℝ) else 0) z.2 ∂ρ1 := by
      apply MeasureTheory.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      obtain ⟨s, t⟩ := p
      simp only [hG_def]
    rw [h2, hρ1_def]
    exact MeasureTheory.integral_prod_mul
      (fun s => if r < survFun μ X s then (1:ℝ) else 0)
      (fun t => if r < survFun μ Y t then (1:ℝ) else 0)
  -- Step 4: each factor is a quantile
  have step4 : ∀ r : ℝ, r ∈ Ioc (0:ℝ) c →
      (∫ p, G (p, r) ∂ρ1) = quantileFun μ X r * quantileFun μ Y r := by
    intro r hr
    obtain ⟨hr0, hrc⟩ := mem_Ioc.mp hr
    rw [step3 r,
      factor_integral_eq_quantile μ hX0 hXM (le_of_lt hr0)
        (lt_of_le_of_lt hrc hc1),
      factor_integral_eq_quantile μ hY0 hYM (le_of_lt hr0)
        (lt_of_le_of_lt hrc hc1)]
  calc (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min c (min (survFun μ X s) (survFun μ Y t)))
        = ∫ p, (∫ r in Ioc (0:ℝ) c, G (p, r)) ∂ρ1 := step1
      _ = ∫ r in Ioc (0:ℝ) c, ∫ p, G (p, r) ∂ρ1 := step2
      _ = ∫ r in Ioc (0:ℝ) c, quantileFun μ X r * quantileFun μ Y r := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
          exact step4 r hr

/-! ### (d) Four-term inequality: `Σ min(α, ·, ·) ≤ 2·min(2α, a+b, c+d)` -/

/-- **Four-term bound (Rio 1993 eq. (2.3)-style).** Each of the four `min` terms is `≤ α`
(summing to `≤ 4α`), `≤` its first survival argument (summing to `≤ 2(a+b)`), and `≤`
its second survival argument (summing to `≤ 2(c+d)`); hence `≤` their `min`, which
equals `2·min(2α, a+b, c+d)` by distributing the factor `2`. -/
theorem four_term_min_bound {α a b c d : ℝ} :
    min α (min a c) + min α (min a d) + min α (min b c) + min α (min b d)
      ≤ 2 * min (2*α) (min (a+b) (c+d)) := by
  have h1 : min α (min a c) + min α (min a d) + min α (min b c) + min α (min b d)
      ≤ 4*α := by
    have e1 : min α (min a c) ≤ α := min_le_left _ _
    have e2 : min α (min a d) ≤ α := min_le_left _ _
    have e3 : min α (min b c) ≤ α := min_le_left _ _
    have e4 : min α (min b d) ≤ α := min_le_left _ _
    linarith
  have h2 : min α (min a c) + min α (min a d) + min α (min b c) + min α (min b d)
      ≤ 2*(a+b) := by
    have e1 : min α (min a c) ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
    have e2 : min α (min a d) ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
    have e3 : min α (min b c) ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
    have e4 : min α (min b d) ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have h3 : min α (min a c) + min α (min a d) + min α (min b c) + min α (min b d)
      ≤ 2*(c+d) := by
    have e1 : min α (min a c) ≤ c := le_trans (min_le_right _ _) (min_le_right _ _)
    have e2 : min α (min a d) ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
    have e3 : min α (min b c) ≤ c := le_trans (min_le_right _ _) (min_le_right _ _)
    have e4 : min α (min b d) ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hmin : min α (min a c) + min α (min a d) + min α (min b c) + min α (min b d)
      ≤ min (4*α) (min (2*(a+b)) (2*(c+d))) :=
    le_min h1 (le_min h2 h3)
  have heq : min (4*α) (min (2*(a+b)) (2*(c+d)))
      = 2 * min (2*α) (min (a+b) (c+d)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    ring_nf
  rw [heq] at hmin
  exact hmin

/-! ### (e) Signed assembly: the full Rio quantile form -/

/-- **Full Rio quantile form (Rio 1993 Theorem 1.1 / eq. (1.11)).** For `𝔄`-measurable
`X` and `𝔅`-measurable `Y` with `|X| ≤ M₁`, `|Y| ≤ M₂`:
`|Cov(X,Y)| ≤ 2 ∫₀^{2α} Q_{|X|}(u) Q_{|Y|}(u) du`.
Proof: `X = X⁺ - X⁻` bilinearity + triangle inequality gives four nonneg covariances,
each bounded by the double-integral bounded form; pointwise (d) with
`S_{X⁺} + S_{X⁻} = S_{|X|}` merges them into `2·min(2α, S_{|X|}, S_{|Y|})`; (c) at
`c = 2α` (valid since `α ≤ 1/4`) turns the double integral into quantiles. -/
theorem abs_cov_le_rio_quantile_full {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mA mB : MeasurableSpace Ω) (hmA : mA ≤ m0) (hmB : mB ≤ m0)
    {X Y : Ω → ℝ} {M1 M2 : ℝ}
    (hX : @Measurable Ω ℝ mA _ X) (hXM : ∀ ω, |X ω| ≤ M1)
    (hY : @Measurable Ω ℝ mB _ Y) (hYM : ∀ ω, |Y ω| ≤ M2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) :
    |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)| ≤
      2 * ∫ r in Ioc (0:ℝ) (2 * @alphaMixCoef Ω m0 μ mA mB),
        @quantileFun Ω m0 μ (fun ω => |X ω|) r
          * @quantileFun Ω m0 μ (fun ω => |Y ω|) r := by
  set Xp : Ω → ℝ := fun ω => max (X ω) 0 with hXp_def
  set Xn : Ω → ℝ := fun ω => max (-X ω) 0 with hXn_def
  set Yp : Ω → ℝ := fun ω => max (Y ω) 0 with hYp_def
  set Yn : Ω → ℝ := fun ω => max (-Y ω) 0 with hYn_def
  set AX : Ω → ℝ := fun ω => |X ω| with hAX_def
  set AY : Ω → ℝ := fun ω => |Y ω| with hAY_def
  set α : ℝ := @alphaMixCoef Ω m0 μ mA mB with hα_def
  have hαnn : 0 ≤ α := by
    rw [hα_def]; exact @alphaMixCoef_nonneg Ω m0 μ inferInstance mA mB
  have hα14 : α ≤ 1 / 4 := by
    rw [hα_def]; exact @alphaMixCoef_le_quarter Ω m0 μ inferInstance mA mB hmB
  have h2α0 : 0 ≤ 2 * α := by linarith
  have h2α1 : 2 * α < 1 := by linarith
  -- parts: measurability, nonnegativity, boundedness
  have hXp : @Measurable Ω ℝ mA _ Xp := by
    rw [hXp_def]; exact hX.max measurable_const
  have hXn : @Measurable Ω ℝ mA _ Xn := by
    rw [hXn_def]; exact hX.neg.max measurable_const
  have hYp : @Measurable Ω ℝ mB _ Yp := by
    rw [hYp_def]; exact hY.max measurable_const
  have hYn : @Measurable Ω ℝ mB _ Yn := by
    rw [hYn_def]; exact hY.neg.max measurable_const
  have hXp0 : ∀ ω, 0 ≤ Xp ω := fun ω => by
    simp only [hXp_def]; exact le_max_right _ _
  have hXn0 : ∀ ω, 0 ≤ Xn ω := fun ω => by
    simp only [hXn_def]; exact le_max_right _ _
  have hYp0 : ∀ ω, 0 ≤ Yp ω := fun ω => by
    simp only [hYp_def]; exact le_max_right _ _
  have hYn0 : ∀ ω, 0 ≤ Yn ω := fun ω => by
    simp only [hYn_def]; exact le_max_right _ _
  have hXpM : ∀ ω, Xp ω ≤ M1 := fun ω => by
    simp only [hXp_def]
    exact max_le (le_trans (le_abs_self _) (hXM ω)) hM1
  have hXnM : ∀ ω, Xn ω ≤ M1 := fun ω => by
    simp only [hXn_def]
    exact max_le (le_trans (neg_le_abs _) (hXM ω)) hM1
  have hYpM : ∀ ω, Yp ω ≤ M2 := fun ω => by
    simp only [hYp_def]
    exact max_le (le_trans (le_abs_self _) (hYM ω)) hM2
  have hYnM : ∀ ω, Yn ω ≤ M2 := fun ω => by
    simp only [hYn_def]
    exact max_le (le_trans (neg_le_abs _) (hYM ω)) hM2
  have hAX0 : ∀ ω, 0 ≤ AX ω := fun ω => by
    simp only [hAX_def]; exact abs_nonneg _
  have hAY0 : ∀ ω, 0 ≤ AY ω := fun ω => by
    simp only [hAY_def]; exact abs_nonneg _
  have hAXM' : ∀ ω, AX ω ≤ M1 := fun ω => by
    simp only [hAX_def]; exact hXM ω
  have hAYM' : ∀ ω, AY ω ≤ M2 := fun ω => by
    simp only [hAY_def]; exact hYM ω
  -- ambient measurability + integrability
  have hX0meas : @Measurable Ω ℝ m0 _ X := hX.mono hmA le_rfl
  have hY0meas : @Measurable Ω ℝ m0 _ Y := hY.mono hmB le_rfl
  have hXp0meas : @Measurable Ω ℝ m0 _ Xp := hXp.mono hmA le_rfl
  have hXn0meas : @Measurable Ω ℝ m0 _ Xn := hXn.mono hmA le_rfl
  have hYp0meas : @Measurable Ω ℝ m0 _ Yp := hYp.mono hmB le_rfl
  have hYn0meas : @Measurable Ω ℝ m0 _ Yn := hYn.mono hmB le_rfl
  have hX_int : Integrable X μ :=
    @integrable_bdd_of_measurable Ω m0 μ inferInstance _ hX0meas _ hXM
  have hY_int : Integrable Y μ :=
    @integrable_bdd_of_measurable Ω m0 μ inferInstance _ hY0meas _ hYM
  have hXp_int : Integrable Xp μ :=
    @integrable_of_nonneg_bounded Ω m0 μ inferInstance _ hXp0meas hXp0 _ hXpM
  have hXn_int : Integrable Xn μ :=
    @integrable_of_nonneg_bounded Ω m0 μ inferInstance _ hXn0meas hXn0 _ hXnM
  have hYp_int : Integrable Yp μ :=
    @integrable_of_nonneg_bounded Ω m0 μ inferInstance _ hYp0meas hYp0 _ hYpM
  have hYn_int : Integrable Yn μ :=
    @integrable_of_nonneg_bounded Ω m0 μ inferInstance _ hYn0meas hYn0 _ hYnM
  have hpp : Integrable (fun ω => Xp ω * Yp ω) μ := by
    apply @integrable_bdd_of_measurable Ω m0 μ inferInstance _ _ (M1 * M2) _
    · exact hXp0meas.mul hYp0meas
    · intro ω
      have e1 : |Xp ω| ≤ M1 := by
        rw [abs_of_nonneg (hXp0 ω)]; exact hXpM ω
      have e2 : |Yp ω| ≤ M2 := by
        rw [abs_of_nonneg (hYp0 ω)]; exact hYpM ω
      calc |Xp ω * Yp ω| = |Xp ω| * |Yp ω| := abs_mul _ _
        _ ≤ M1 * M2 := mul_le_mul e1 e2 (abs_nonneg _) hM1
  have hpn : Integrable (fun ω => Xp ω * Yn ω) μ := by
    apply @integrable_bdd_of_measurable Ω m0 μ inferInstance _ _ (M1 * M2) _
    · exact hXp0meas.mul hYn0meas
    · intro ω
      have e1 : |Xp ω| ≤ M1 := by
        rw [abs_of_nonneg (hXp0 ω)]; exact hXpM ω
      have e2 : |Yn ω| ≤ M2 := by
        rw [abs_of_nonneg (hYn0 ω)]; exact hYnM ω
      calc |Xp ω * Yn ω| = |Xp ω| * |Yn ω| := abs_mul _ _
        _ ≤ M1 * M2 := mul_le_mul e1 e2 (abs_nonneg _) hM1
  have hnp : Integrable (fun ω => Xn ω * Yp ω) μ := by
    apply @integrable_bdd_of_measurable Ω m0 μ inferInstance _ _ (M1 * M2) _
    · exact hXn0meas.mul hYp0meas
    · intro ω
      have e1 : |Xn ω| ≤ M1 := by
        rw [abs_of_nonneg (hXn0 ω)]; exact hXnM ω
      have e2 : |Yp ω| ≤ M2 := by
        rw [abs_of_nonneg (hYp0 ω)]; exact hYpM ω
      calc |Xn ω * Yp ω| = |Xn ω| * |Yp ω| := abs_mul _ _
        _ ≤ M1 * M2 := mul_le_mul e1 e2 (abs_nonneg _) hM1
  have hnn : Integrable (fun ω => Xn ω * Yn ω) μ := by
    apply @integrable_bdd_of_measurable Ω m0 μ inferInstance _ _ (M1 * M2) _
    · exact hXn0meas.mul hYn0meas
    · intro ω
      have e1 : |Xn ω| ≤ M1 := by
        rw [abs_of_nonneg (hXn0 ω)]; exact hXnM ω
      have e2 : |Yn ω| ≤ M2 := by
        rw [abs_of_nonneg (hYn0 ω)]; exact hYnM ω
      calc |Xn ω * Yn ω| = |Xn ω| * |Yn ω| := abs_mul _ _
        _ ≤ M1 * M2 := mul_le_mul e1 e2 (abs_nonneg _) hM1
  -- `X = X⁺ - X⁻` decomposition
  have hXeq : ∀ ω, X ω = Xp ω - Xn ω := by
    intro ω
    simp only [hXp_def, hXn_def]
    by_cases hc : 0 ≤ X ω
    · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), sub_zero]
    · push Not at hc
      rw [max_eq_right (le_of_lt hc), max_eq_left (le_of_lt (neg_pos.mpr hc)),
        zero_sub, neg_neg]
  have hYeq : ∀ ω, Y ω = Yp ω - Yn ω := by
    intro ω
    simp only [hYp_def, hYn_def]
    by_cases hc : 0 ≤ Y ω
    · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), sub_zero]
    · push Not at hc
      rw [max_eq_right (le_of_lt hc), max_eq_left (le_of_lt (neg_pos.mpr hc)),
        zero_sub, neg_neg]
  have hXY : (∫ ω, X ω * Y ω ∂μ)
      = (∫ ω, Xp ω * Yp ω ∂μ) - (∫ ω, Xp ω * Yn ω ∂μ)
        - (∫ ω, Xn ω * Yp ω ∂μ) + (∫ ω, Xn ω * Yn ω ∂μ) := by
    have hexpand : ∀ ω, (Xp ω - Xn ω) * (Yp ω - Yn ω)
        = (Xp ω * Yp ω) - (Xp ω * Yn ω) - (Xn ω * Yp ω) + (Xn ω * Yn ω) := by
      intro ω; ring
    have q12 : Integrable (fun ω => (Xp ω * Yp ω) - (Xp ω * Yn ω)) μ :=
      hpp.sub hpn
    have q123 : Integrable
        (fun ω => (Xp ω * Yp ω) - (Xp ω * Yn ω) - (Xn ω * Yp ω)) μ :=
      (hpp.sub hpn).sub hnp
    simp_rw [hXeq, hYeq, hexpand,
      MeasureTheory.integral_add q123 hnn,
      MeasureTheory.integral_sub q12 hnp,
      MeasureTheory.integral_sub hpp hpn]
  have hXmean : (∫ ω, X ω ∂μ) = (∫ ω, Xp ω ∂μ) - (∫ ω, Xn ω ∂μ) := by
    have hcongr : (∫ ω, X ω ∂μ) = ∫ ω, (Xp ω - Xn ω) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      apply Filter.Eventually.of_forall
      exact hXeq
    rw [hcongr]
    exact MeasureTheory.integral_sub hXp_int hXn_int
  have hYmean : (∫ ω, Y ω ∂μ) = (∫ ω, Yp ω ∂μ) - (∫ ω, Yn ω ∂μ) := by
    have hcongr : (∫ ω, Y ω ∂μ) = ∫ ω, (Yp ω - Yn ω) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      apply Filter.Eventually.of_forall
      exact hYeq
    rw [hcongr]
    exact MeasureTheory.integral_sub hYp_int hYn_int
  have hCov : ((∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ))
      = ((∫ ω, Xp ω * Yp ω ∂μ) - (∫ ω, Xp ω ∂μ) * (∫ ω, Yp ω ∂μ))
        - ((∫ ω, Xp ω * Yn ω ∂μ) - (∫ ω, Xp ω ∂μ) * (∫ ω, Yn ω ∂μ))
        - ((∫ ω, Xn ω * Yp ω ∂μ) - (∫ ω, Xn ω ∂μ) * (∫ ω, Yp ω ∂μ))
        + ((∫ ω, Xn ω * Yn ω ∂μ) - (∫ ω, Xn ω ∂μ) * (∫ ω, Yn ω ∂μ)) := by
    rw [hXY, hXmean, hYmean]; ring
  have htri : ∀ C1 C2 C3 C4 : ℝ,
      |C1 - C2 - C3 + C4| ≤ |C1| + |C2| + |C3| + |C4| := by
    intro C1 C2 C3 C4
    have heq : C1 - C2 - C3 + C4 = C1 + (-C2) + (-C3) + C4 := by ring
    rw [heq]
    calc |C1 + -C2 + -C3 + C4| ≤ |C1 + -C2 + -C3| + |C4| := abs_add_le _ _
      _ ≤ (|C1| + |C2| + |C3|) + |C4| :=
          add_le_add (by
            calc |C1 + -C2 + -C3| ≤ |C1 + -C2| + |-C3| := abs_add_le _ _
              _ = |C1 + -C2| + |C3| := by rw [abs_neg]
              _ ≤ (|C1| + |-C2|) + |C3| :=
                  add_le_add (abs_add_le _ _) le_rfl
              _ = (|C1| + |C2|) + |C3| := by rw [abs_neg]) le_rfl
  -- per-part bounded-form bounds
  have hb1 : |(∫ ω, Xp ω * Yp ω ∂μ) - (∫ ω, Xp ω ∂μ) * (∫ ω, Yp ω ∂μ)|
      ≤ ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)) :=
    @abs_cov_le_rio_bounded Ω m0 μ inferInstance mA mB hmA hmB _ _ _ _
      hXp hXp0 hXpM hYp hYp0 hYpM hM1 hM2
  have hb2 : |(∫ ω, Xp ω * Yn ω ∂μ) - (∫ ω, Xp ω ∂μ) * (∫ ω, Yn ω ∂μ)|
      ≤ ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)) :=
    @abs_cov_le_rio_bounded Ω m0 μ inferInstance mA mB hmA hmB _ _ _ _
      hXp hXp0 hXpM hYn hYn0 hYnM hM1 hM2
  have hb3 : |(∫ ω, Xn ω * Yp ω ∂μ) - (∫ ω, Xn ω ∂μ) * (∫ ω, Yp ω ∂μ)|
      ≤ ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)) :=
    @abs_cov_le_rio_bounded Ω m0 μ inferInstance mA mB hmA hmB _ _ _ _
      hXn hXn0 hXnM hYp hYp0 hYpM hM1 hM2
  have hb4 : |(∫ ω, Xn ω * Yn ω ∂μ) - (∫ ω, Xn ω ∂μ) * (∫ ω, Yn ω ∂μ)|
      ≤ ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)) :=
    @abs_cov_le_rio_bounded Ω m0 μ inferInstance mA mB hmA hmB _ _ _ _
      hXn hXn0 hXnM hYn hYn0 hYnM hM1 hM2
  -- (ascribed `α`-form holds definitionally: `α` is `set`-equal to the coefficient)
  -- integrability of `min` fibers (general `c ≥ 0`, any `U V`)
  have hinner : ∀ (c : ℝ) (hc : 0 ≤ c) (U V : Ω → ℝ) (s : ℝ),
      IntegrableOn (fun t => min c (min (@survFun Ω m0 μ U s) (@survFun Ω m0 μ V t)))
        (Ioc (0:ℝ) M2) volume := by
    intro c hc U V s
    exact integrable_of_antitone_bounded (M := M2) _
      (min_antitone_right (@survFun_antitone Ω m0 μ _ (X := V)) c (@survFun Ω m0 μ U s))
      (fun t => le_min hc
        (le_min (@survFun_nonneg' Ω m0 μ U s) (@survFun_nonneg' Ω m0 μ V t)))
      (fun t => min_le_left _ _)
  have houter : ∀ (c : ℝ) (hc : 0 ≤ c) (U V : Ω → ℝ),
      IntegrableOn
        (fun s => ∫ t in Ioc (0:ℝ) M2, min c (min (@survFun Ω m0 μ U s) (@survFun Ω m0 μ V t)))
        (Ioc (0:ℝ) M1) volume := by
    intro c hc U V
    apply integrable_of_antitone_bounded (M := M1) _
    · intro s s' hss'
      apply MeasureTheory.integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun t => le_min hc
          (le_min (@survFun_nonneg' Ω m0 μ U s') (@survFun_nonneg' Ω m0 μ V t)))
      · exact hinner c hc U V s
      · exact Filter.Eventually.of_forall (fun t =>
          min_antitone_left (@survFun_antitone Ω m0 μ _ (X := U)) c t hss')
    · intro s
      exact MeasureTheory.integral_nonneg (fun t => le_min hc
        (le_min (@survFun_nonneg' Ω m0 μ U s) (@survFun_nonneg' Ω m0 μ V t)))
    · intro s
      calc (∫ t in Ioc (0:ℝ) M2, min c (min (@survFun Ω m0 μ U s) (@survFun Ω m0 μ V t)))
            ≤ ∫ _t in Ioc (0:ℝ) M2, (1:ℝ) := by
              apply MeasureTheory.setIntegral_mono_on (hinner c hc U V s)
              · exact integrableOn_const (measure_Ioc_lt_top.ne)
              · exact measurableSet_Ioc
              · intro t _
                exact le_trans (min_le_right _ _)
                  (le_trans (min_le_right _ _) (@survFun_le_one' Ω m0 μ _ V t))
        _ = M2 := by simp [hM2]
  -- fiber antitone + fiber bound, factored for the four-term sums
  have fiber_anti : ∀ U V : Ω → ℝ,
      Antitone (fun s => ∫ t in Ioc (0:ℝ) M2,
        min α (min (@survFun Ω m0 μ U s) (@survFun Ω m0 μ V t))) := by
    intro U V s s' hss'
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => le_min hαnn
        (le_min (@survFun_nonneg' Ω m0 μ U s') (@survFun_nonneg' Ω m0 μ V t)))
    · exact hinner α hαnn U V s
    · exact Filter.Eventually.of_forall (fun t =>
        min_antitone_left (@survFun_antitone Ω m0 μ _ (X := U)) α t hss')
  have fiber_le : ∀ U V : Ω → ℝ, ∀ s : ℝ,
      (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ U s) (@survFun Ω m0 μ V t))) ≤ M2 := by
    intro U V s
    calc (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ U s) (@survFun Ω m0 μ V t)))
          ≤ ∫ _t in Ioc (0:ℝ) M2, (1:ℝ) := by
            apply MeasureTheory.setIntegral_mono_on (hinner α hαnn U V s)
            · exact integrableOn_const (measure_Ioc_lt_top.ne)
            · exact measurableSet_Ioc
            · intro t _
              exact le_trans (min_le_right _ _)
                (le_trans (min_le_right _ _) (@survFun_le_one' Ω m0 μ _ V t))
      _ = M2 := by simp [hM2]
  -- fiber-sum integrability, antitone-direct (shared by `hsum_int` and `hmono`)
  have hfib_sum_all : ∀ s : ℝ, IntegrableOn (fun t =>
      ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
        + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
        + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
        + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))))
      (Ioc (0:ℝ) M2) volume := by
    intro s
    apply integrable_of_antitone_bounded (M := M2) (c := 4*α) _
    · intro t t' htt'
      have g1 := min_antitone_right (@survFun_antitone Ω m0 μ _ (X := Yp)) α
        (@survFun Ω m0 μ Xp s)
      have g2 := min_antitone_right (@survFun_antitone Ω m0 μ _ (X := Yn)) α
        (@survFun Ω m0 μ Xp s)
      have g3 := min_antitone_right (@survFun_antitone Ω m0 μ _ (X := Yp)) α
        (@survFun Ω m0 μ Xn s)
      have g4 := min_antitone_right (@survFun_antitone Ω m0 μ _ (X := Yn)) α
        (@survFun Ω m0 μ Xn s)
      exact add_le_add (add_le_add (add_le_add
        (g1 htt') (g2 htt')) (g3 htt')) (g4 htt')
    · intro t
      exact add_nonneg (add_nonneg (add_nonneg
        (le_min hαnn (le_min (@survFun_nonneg' Ω m0 μ Xp s) (@survFun_nonneg' Ω m0 μ Yp t)))
        (le_min hαnn (le_min (@survFun_nonneg' Ω m0 μ Xp s) (@survFun_nonneg' Ω m0 μ Yn t))))
        (le_min hαnn (le_min (@survFun_nonneg' Ω m0 μ Xn s) (@survFun_nonneg' Ω m0 μ Yp t))))
        (le_min hαnn (le_min (@survFun_nonneg' Ω m0 μ Xn s) (@survFun_nonneg' Ω m0 μ Yn t)))
    · intro t
      have e1 : min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)) ≤ α :=
        min_le_left _ _
      have e2 : min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)) ≤ α :=
        min_le_left _ _
      have e3 : min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)) ≤ α :=
        min_le_left _ _
      have e4 : min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)) ≤ α :=
        min_le_left _ _
      linarith
  -- inner-`2·min` integrability, antitone-direct (shared by `h2min_int` and `hmono`)
  have hfib_2min_all : ∀ s : ℝ, IntegrableOn
      (fun t => 2 * min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)))
      (Ioc (0:ℝ) M2) volume := by
    intro s
    apply integrable_of_antitone_bounded (M := M2) (c := 1) _
    · intro t t' htt'
      have hle : min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t'))
          ≤ min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)) :=
        min_le_min le_rfl (min_le_min le_rfl
          ((@survFun_antitone Ω m0 μ _ (X := AY)) htt'))
      linarith
    · intro t
      exact mul_nonneg (by norm_num) (le_min h2α0
        (le_min (@survFun_nonneg' Ω m0 μ AX s) (@survFun_nonneg' Ω m0 μ AY t)))
    · intro t
      have e : min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)) ≤ 2*α :=
        min_le_left _ _
      linarith [e, hα14]
  -- survival additivity `S_{X⁺} + S_{X⁻} = S_{|X|}` on `[0, ∞)`
  have hSaddX : ∀ s : ℝ, 0 ≤ s →
      @survFun Ω m0 μ Xp s + @survFun Ω m0 μ Xn s = @survFun Ω m0 μ AX s := by
    intro s hs
    have hp_eq : {ω | Xp ω > s} = {ω | X ω > s} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hXp_def]
      constructor
      · intro h
        by_cases hc : 0 ≤ X ω
        · rw [max_eq_left hc] at h; exact h
        · push Not at hc
          rw [max_eq_right (le_of_lt hc)] at h
          exact absurd h (not_lt.mpr hs)
      · intro h
        exact lt_of_lt_of_le h (le_max_left _ _)
    have hn_eq : {ω | Xn ω > s} = {ω | X ω < -s} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hXn_def]
      constructor
      · intro h
        by_cases hc : 0 ≤ X ω
        · rw [max_eq_right (neg_nonpos.mpr hc)] at h
          exact absurd h (not_lt.mpr hs)
        · push Not at hc
          rw [max_eq_left (le_of_lt (neg_pos.mpr hc))] at h
          linarith [h]
      · intro h
        have h' : -X ω > s := by linarith [h]
        exact lt_of_lt_of_le h' (le_max_left _ _)
    have hdisj : Disjoint {ω | Xp ω > s} {ω | Xn ω > s} := by
      rw [hp_eq, hn_eq, Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      linarith [h1, h2, hs]
    have hXnmeas : @MeasurableSet Ω m0 {ω | Xn ω > s} := hXn0meas measurableSet_Ioi
    have hunion : {ω | Xp ω > s} ∪ {ω | Xn ω > s} = {ω | AX ω > s} := by
      rw [hp_eq, hn_eq]
      ext ω
      simp only [mem_union, Set.mem_ofPred_eq, hAX_def]
      constructor
      · rintro (h | h)
        · exact lt_of_lt_of_le h (le_abs_self _)
        · exact lt_of_lt_of_le (by linarith [h] : -X ω > s) (neg_le_abs _)
      · intro h
        by_cases hc : 0 ≤ X ω
        · left
          rw [abs_of_nonneg hc] at h
          exact h
        · right
          push Not at hc
          rw [abs_of_neg hc] at h
          linarith [h]
    unfold survFun
    rw [← hunion, measureReal_union (μ := μ) hdisj hXnmeas]
  have hSaddY : ∀ t : ℝ, 0 ≤ t →
      @survFun Ω m0 μ Yp t + @survFun Ω m0 μ Yn t = @survFun Ω m0 μ AY t := by
    intro t ht
    have hp_eq : {ω | Yp ω > t} = {ω | Y ω > t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hYp_def]
      constructor
      · intro h
        by_cases hc : 0 ≤ Y ω
        · rw [max_eq_left hc] at h; exact h
        · push Not at hc
          rw [max_eq_right (le_of_lt hc)] at h
          exact absurd h (not_lt.mpr ht)
      · intro h
        exact lt_of_lt_of_le h (le_max_left _ _)
    have hn_eq : {ω | Yn ω > t} = {ω | Y ω < -t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hYn_def]
      constructor
      · intro h
        by_cases hc : 0 ≤ Y ω
        · rw [max_eq_right (neg_nonpos.mpr hc)] at h
          exact absurd h (not_lt.mpr ht)
        · push Not at hc
          rw [max_eq_left (le_of_lt (neg_pos.mpr hc))] at h
          linarith [h]
      · intro h
        have h' : -Y ω > t := by linarith [h]
        exact lt_of_lt_of_le h' (le_max_left _ _)
    have hdisj : Disjoint {ω | Yp ω > t} {ω | Yn ω > t} := by
      rw [hp_eq, hn_eq, Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      linarith [h1, h2, ht]
    have hYnmeas : @MeasurableSet Ω m0 {ω | Yn ω > t} := hYn0meas measurableSet_Ioi
    have hunion : {ω | Yp ω > t} ∪ {ω | Yn ω > t} = {ω | AY ω > t} := by
      rw [hp_eq, hn_eq]
      ext ω
      simp only [mem_union, Set.mem_ofPred_eq, hAY_def]
      constructor
      · rintro (h | h)
        · exact lt_of_lt_of_le h (le_abs_self _)
        · exact lt_of_lt_of_le (by linarith [h] : -Y ω > t) (neg_le_abs _)
      · intro h
        by_cases hc : 0 ≤ Y ω
        · left
          rw [abs_of_nonneg hc] at h
          exact h
        · right
          push Not at hc
          rw [abs_of_neg hc] at h
          linarith [h]
    unfold survFun
    rw [← hunion, measureReal_union (μ := μ) hdisj hYnmeas]
  -- fiber-sum equation (pointwise `integral_add` ×3); shared by `hsum` and `hmono`
  have hfib2 : ∀ s : ℝ,
      (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
      + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
      + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
      + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))
      = ∫ t in Ioc (0:ℝ) M2,
        ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))) := by
    intro s
    have i1 := hinner α hαnn Xp Yp s
    have i2 := hinner α hαnn Xp Yn s
    have i3 := hinner α hαnn Xn Yp s
    have i4 := hinner α hαnn Xn Yn s
    have j12 : IntegrableOn
        ((fun t => min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
          + (fun t => min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
        (Ioc (0:ℝ) M2) volume := i1.add i2
    have j123 : IntegrableOn
        (((fun t => min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
          + (fun t => min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
          + (fun t => min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t))))
        (Ioc (0:ℝ) M2) volume := j12.add i3
    have e12 : (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
        + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
        = ∫ t in Ioc (0:ℝ) M2,
          ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
            + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))) :=
      (MeasureTheory.integral_add i1 i2).symm
    have e123 : (∫ t in Ioc (0:ℝ) M2,
          ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
            + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))))
        + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
        = ∫ t in Ioc (0:ℝ) M2,
          (((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
            + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
            + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))) :=
      (MeasureTheory.integral_add j12 i3).symm
    have e1234 : (∫ t in Ioc (0:ℝ) M2,
          (((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
            + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
            + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))))
        + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))
        = ∫ t in Ioc (0:ℝ) M2,
          ((((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
            + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
            + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t))))
            + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))) :=
      (MeasureTheory.integral_add j123 i4).symm
    rw [e12, e123, e1234]
  -- sum of the four double integrals
  have hsum :
      (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
      + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
      + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
      + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))
      = ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))) := by
    have o1 := houter α hαnn Xp Yp
    have o2 := houter α hαnn Xp Yn
    have o3 := houter α hαnn Xn Yp
    have o4 := houter α hαnn Xn Yn
    calc (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
            min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
          + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
            min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
          + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
            min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
          + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
            min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))
          = ∫ s in Ioc (0:ℝ) M1,
            ((∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
              + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
              + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
              + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))) := by
            have k12 : IntegrableOn
                ((fun s => ∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                  + (fun s => ∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
                (Ioc (0:ℝ) M1) volume := o1.add o2
            have k123 : IntegrableOn
                (((fun s => ∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                  + (fun s => ∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
                  + (fun s => ∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t))))
                (Ioc (0:ℝ) M1) volume := k12.add o3
            have d12 : (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
                = ∫ s in Ioc (0:ℝ) M1,
                  ((∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                    + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))) :=
              (MeasureTheory.integral_add o1 o2).symm
            have d123 : (∫ s in Ioc (0:ℝ) M1,
                  ((∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                    + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))))
                + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
                = ∫ s in Ioc (0:ℝ) M1,
                  (((∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                    + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
                    + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))) :=
              (MeasureTheory.integral_add k12 o3).symm
            have d1234 : (∫ s in Ioc (0:ℝ) M1,
                  (((∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                    + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
                    + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))))
                + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))
                = ∫ s in Ioc (0:ℝ) M1,
                  ((((∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                    + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t))))
                    + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t))))
                    + (∫ t in Ioc (0:ℝ) M2, min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))) :=
              (MeasureTheory.integral_add k123 o4).symm
            rw [d12, d123, d1234]
        _ = ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
            ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
              + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
              + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
              + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))) := by
            apply MeasureTheory.integral_congr_ae
            apply Filter.Eventually.of_forall
            intro s
            exact hfib2 s
  -- pointwise (d) under the double integral
  have hmono : (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))))
      ≤ ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        2 * min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)) := by
    have hsum_int : IntegrableOn (fun s => ∫ t in Ioc (0:ℝ) M2,
        ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))))
        (Ioc (0:ℝ) M1) volume := by
      apply integrable_of_antitone_bounded (M := M1) _
      · intro s s' hss'
        show (∫ t in Ioc (0:ℝ) M2,
            ((min α (min (@survFun Ω m0 μ Xp s') (@survFun Ω m0 μ Yp t)))
              + (min α (min (@survFun Ω m0 μ Xp s') (@survFun Ω m0 μ Yn t)))
              + (min α (min (@survFun Ω m0 μ Xn s') (@survFun Ω m0 μ Yp t)))
              + (min α (min (@survFun Ω m0 μ Xn s') (@survFun Ω m0 μ Yn t)))))
          ≤ (∫ t in Ioc (0:ℝ) M2,
            ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
              + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
              + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
              + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))))
        rw [(hfib2 s').symm, (hfib2 s).symm]
        exact add_le_add (add_le_add (add_le_add
          (fiber_anti Xp Yp hss') (fiber_anti Xp Yn hss'))
          (fiber_anti Xn Yp hss')) (fiber_anti Xn Yn hss')
      · intro s
        apply MeasureTheory.integral_nonneg
        intro t
        exact add_nonneg (add_nonneg (add_nonneg
          (le_min hαnn (le_min (@survFun_nonneg' Ω m0 μ Xp s) (@survFun_nonneg' Ω m0 μ Yp t)))
          (le_min hαnn (le_min (@survFun_nonneg' Ω m0 μ Xp s) (@survFun_nonneg' Ω m0 μ Yn t))))
          (le_min hαnn (le_min (@survFun_nonneg' Ω m0 μ Xn s) (@survFun_nonneg' Ω m0 μ Yp t))))
          (le_min hαnn (le_min (@survFun_nonneg' Ω m0 μ Xn s) (@survFun_nonneg' Ω m0 μ Yn t)))
      · intro s
        calc (∫ t in Ioc (0:ℝ) M2,
              ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
                + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
                + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))))
            ≤ ∫ _t in Ioc (0:ℝ) M2, (4*α) := by
              apply MeasureTheory.setIntegral_mono_on (hfib_sum_all s)
              · exact integrableOn_const (measure_Ioc_lt_top.ne)
              · exact measurableSet_Ioc
              · intro t _
                calc ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
                      + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
                      + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
                      + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t))))
                    ≤ α + α + α + α := add_le_add (add_le_add
                      (add_le_add (min_le_left _ _) (min_le_left _ _))
                      (min_le_left _ _)) (min_le_left _ _)
                  _ = 4 * α := by ring
          _ = 4 * α * M2 := by
              rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hM2]
              simp [smul_eq_mul]
              ring
    have h2min_int : IntegrableOn (fun s => ∫ t in Ioc (0:ℝ) M2,
        2 * min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)))
        (Ioc (0:ℝ) M1) volume := by
      apply integrable_of_antitone_bounded (M := M1) (c := M2) _
      · intro s s' hss'
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun t => mul_nonneg (by norm_num)
            (le_min h2α0 (le_min (@survFun_nonneg' Ω m0 μ AX s')
              (@survFun_nonneg' Ω m0 μ AY t))))
        · exact hfib_2min_all s
        · exact Filter.Eventually.of_forall (fun t => by
            have hle : min (2*α) (min (@survFun Ω m0 μ AX s') (@survFun Ω m0 μ AY t))
                ≤ min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)) :=
              min_le_min le_rfl (min_le_min
                ((@survFun_antitone Ω m0 μ _ (X := AX)) hss') le_rfl)
            linarith)
      · intro s
        apply MeasureTheory.integral_nonneg
        intro t
        exact mul_nonneg (by norm_num) (le_min h2α0
          (le_min (@survFun_nonneg' Ω m0 μ AX s) (@survFun_nonneg' Ω m0 μ AY t)))
      · intro s
        calc (∫ t in Ioc (0:ℝ) M2, 2 * min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)))
              ≤ ∫ _t in Ioc (0:ℝ) M2, (1:ℝ) := by
                apply MeasureTheory.setIntegral_mono_on (hfib_2min_all s)
                · exact integrableOn_const (measure_Ioc_lt_top.ne)
                · exact measurableSet_Ioc
                · intro t _
                  have e : min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)) ≤ 2*α :=
                    min_le_left _ _
                  linarith [e, hα14]
          _ = M2 := by simp [hM2]
    apply MeasureTheory.setIntegral_mono_on hsum_int h2min_int measurableSet_Ioc
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt (mem_Ioc.mp hs).1
    apply MeasureTheory.setIntegral_mono_on (hfib_sum_all s) (hfib_2min_all s) measurableSet_Ioc
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (mem_Ioc.mp ht).1
    have hax := hSaddX s hs0
    have hay := hSaddY t ht0
    have h4 := four_term_min_bound (α := α) (a := @survFun Ω m0 μ Xp s) (b := @survFun Ω m0 μ Xn s)
      (c := @survFun Ω m0 μ Yp t) (d := @survFun Ω m0 μ Yn t)
    rw [hax, hay] at h4
    exact h4
  -- factor `2` out and apply (c) at `c = 2α`
  have hfinal : (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        2 * min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)))
      = 2 * ∫ r in Ioc (0:ℝ) (2*α),
        @quantileFun Ω m0 μ AX r * @quantileFun Ω m0 μ AY r := by
    have hfactor : ∀ s : ℝ,
        (∫ t in Ioc (0:ℝ) M2, 2 * min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)))
        = 2 * ∫ t in Ioc (0:ℝ) M2, min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)) := by
      intro s
      exact MeasureTheory.integral_const_mul 2 _
    simp_rw [hfactor]
    rw [MeasureTheory.integral_const_mul]
    have hton := @tonelli_quantile Ω m0 μ inferInstance _ _ _ _ _
      hAX0 hAXM' hAY0 hAYM' h2α0 h2α1
    rw [hton]
  -- triangle inequality over the four covariances
  have htri4 : |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)|
      ≤ (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
        + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
        + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
        + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t))) := by
    rw [hCov]
    exact le_trans (htri _ _ _ _)
      (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4)
  calc |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)|
      ≤ (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
        + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
        + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
        + (∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
          min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t))) := htri4
    _ = ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        ((min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xp s) (@survFun Ω m0 μ Yn t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yp t)))
          + (min α (min (@survFun Ω m0 μ Xn s) (@survFun Ω m0 μ Yn t)))) := hsum
    _ ≤ ∫ s in Ioc (0:ℝ) M1, ∫ t in Ioc (0:ℝ) M2,
        2 * min (2*α) (min (@survFun Ω m0 μ AX s) (@survFun Ω m0 μ AY t)) := hmono
    _ = 2 * ∫ r in Ioc (0:ℝ) (2*α),
        @quantileFun Ω m0 μ AX r * @quantileFun Ω m0 μ AY r := hfinal


end SteinGate
