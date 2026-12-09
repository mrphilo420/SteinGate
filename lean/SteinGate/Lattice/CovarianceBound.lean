/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M2a: the bounded covariance bound `|Cov(X,Y)| ≤ 4C₁C₂·α(𝔐,𝔑)`

Lean 4 artifact for the paper
"A spatial Cramér–von Mises test for independence of random fields";
roadmap item **M2a** (first sub-lemma of Bolthausen's blocking
computation; see `docs/M2_FEASIBILITY_BRIEF.md`).

For `𝔐`-measurable `X` with `|X| ≤ C₁` and `𝔑`-measurable `Y` with
`|Y| ≤ C₂`,

    |Cov(X, Y)| ≤ 4 C₁ C₂ · α(𝔐, 𝔑),

where `α` is the strong mixing coefficient of `SteinGate.Mixing`.
This is the classical bounded-variable covariance inequality
(Ibragimov; Doukhan 1994, §1.2.2), the only covariance primitive
Bolthausen's 1982 CLT needs after his truncation step.

**Proof route — Hoeffding's covariance identity, one variable at a
time.**  The naive simple-function expansion does *not* give the
constant 4 (it blows up with the representation).  Instead we use the
weighted layer-cake formula

    ∫ X·W dμ = ∫₀^M ( ∫ 1_{s < X} · W dμ ) ds      (0 ≤ X ≤ M, W bounded)

twice — first in `X` against the weight `Y − E[Y]`, then, for each
fixed level `s`, in `Y` against the weight `1_{A_s} − P(A_s)` — which
reduces `Cov(X,Y)` to a double level-integral of indicator covariances
`indicatorCov μ A_s B_t`, each bounded by `alphaMixCoef μ 𝔐 𝔑`
(`abs_indicatorCov_le_alphaMixCoef`, N1).  Only one Fubini swap (on
`Ω × (0,M]`) is ever needed, at fixed outer parameter.

* `integral_indicator_level` — `x = ∫₀^M 1_{s<x} ds` for `x ∈ [0,M]`;
* `integral_mul_weight_eq_integral_level` — the weighted layer-cake;
* `abs_cov_le_of_indicatorCov_bound` — the ambient core: a uniform
  indicator-covariance bound on level-set pairs lifts to
  `|Cov| ≤ 4C₁C₂·a`;
* `abs_cov_le_four_mul_alphaMixCoef` — **M2a** (mixing form).
-/
import Mathlib
import SteinGate.Lattice.Mixing

namespace SteinGate

open MeasureTheory Set

section Layercake

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pointwise layer-cake on a bounded range:
`x = ∫ s in (0,M], 1_{s < x} ds` for `0 ≤ x ≤ M`. -/
lemma integral_indicator_level {M x : ℝ} (h0 : 0 ≤ x) (hM : x ≤ M) :
    x = ∫ s in Ioc (0:ℝ) M, (if s < x then (1:ℝ) else 0) := by
  have hfun : (fun s => if s < x then (1:ℝ) else 0)
      = (Iio x).indicator (fun _ => (1:ℝ)) := by
    funext s
    simp [Set.indicator_apply, Set.mem_Iio]
  rw [hfun, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio x ∩ Ioc (0:ℝ) M = Ioo 0 x := by
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans (le_of_lt h2) hM⟩
  rw [hset, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- **The weighted layer-cake formula**: for measurable `0 ≤ X ≤ M` and
bounded measurable `W`,
`∫ X·W dμ = ∫ s in (0,M], (∫ 1_{s<X}·W dμ) ds`. -/
lemma integral_mul_weight_eq_integral_level {X W : Ω → ℝ} {M B : ℝ}
    (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M)
    (hWm : Measurable W) (hWb : ∀ ω, |W ω| ≤ B) :
    ∫ ω, X ω * W ω ∂μ
      = ∫ s in Ioc (0:ℝ) M, (∫ ω, (if s < X ω then W ω else 0) ∂μ) := by
  -- pointwise layer-cake against the weight
  have hpt : ∀ ω, X ω * W ω
      = ∫ s in Ioc (0:ℝ) M, (if s < X ω then W ω else 0) := by
    intro ω
    have h1 : (fun s => if s < X ω then W ω else 0)
        = fun s => (if s < X ω then (1:ℝ) else 0) * W ω := by
      funext s
      split <;> ring
    rw [h1, integral_mul_const, ← integral_indicator_level (hX0 ω) (hXM ω)]
  simp_rw [hpt]
  -- Fubini on Ω × (0, M]
  have hint : Integrable
      (Function.uncurry fun (ω : Ω) (s : ℝ) => if s < X ω then W ω else 0)
      (μ.prod (volume.restrict (Ioc (0:ℝ) M))) := by
    have hmeas : Measurable
        (Function.uncurry fun (ω : Ω) (s : ℝ) => if s < X ω then W ω else 0) := by
      have hset : MeasurableSet {p : Ω × ℝ | p.2 < X p.1} :=
        measurableSet_lt measurable_snd (hXm.comp measurable_fst)
      exact ((hWm.comp measurable_fst).ite hset measurable_const).comp
        (measurable_id)
    apply Integrable.mono' (integrable_const B) hmeas.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs, Function.uncurry]
    split
    · exact hWb p.1
    · simp only [abs_zero]
      exact le_trans (abs_nonneg (W p.1)) (hWb p.1)
  exact integral_integral_swap hint

end Layercake

section CovBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Core form of the bounded covariance bound**: if every pair of
upper-level sets of `X` and `Y` has indicator covariance at most `a`,
then `|Cov(X,Y)| ≤ 4·C₁·C₂·a`.  Stated over the ambient σ-algebra; the
mixing wrapper instantiates `a = alphaMixCoef`. -/
theorem abs_cov_le_of_indicatorCov_bound
    {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y)
    {C₁ C₂ a : ℝ} (hC₁ : ∀ ω, |X ω| ≤ C₁) (hC₂ : ∀ ω, |Y ω| ≤ C₂)
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hbound : ∀ s t : ℝ,
      |indicatorCov μ {ω | s < X ω} {ω | t < Y ω}| ≤ a) :
    |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)|
      ≤ 4 * C₁ * C₂ * a := by
  -- boundedness ⟹ integrability, with the lambda shape we want
  have hbnd : ∀ {f : Ω → ℝ} {K : ℝ}, Measurable f → (∀ ω, |f ω| ≤ K) →
      Integrable f μ := fun {f K} hf hK =>
    Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hK ω)
  have hXi : Integrable X μ := hbnd hXm hC₁
  have hYi : Integrable Y μ := hbnd hYm hC₂
  have hXYi : Integrable (fun ω => X ω * Y ω) μ :=
    hbnd (hXm.mul hYm) (K := C₁ * C₂) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hC₁ ω) (hC₂ ω) (abs_nonneg _) hC₁0
  -- shifted nonnegative versions
  set X' : Ω → ℝ := fun ω => X ω + C₁ with hX'_def
  set Y' : Ω → ℝ := fun ω => Y ω + C₂ with hY'_def
  have hX'0 : ∀ ω, 0 ≤ X' ω := fun ω => by
    have := (abs_le.mp (hC₁ ω)).1; simp only [hX'_def]; linarith
  have hX'M : ∀ ω, X' ω ≤ 2 * C₁ := fun ω => by
    have := (abs_le.mp (hC₁ ω)).2; simp only [hX'_def]; linarith
  have hY'0 : ∀ ω, 0 ≤ Y' ω := fun ω => by
    have := (abs_le.mp (hC₂ ω)).1; simp only [hY'_def]; linarith
  have hY'M : ∀ ω, Y' ω ≤ 2 * C₂ := fun ω => by
    have := (abs_le.mp (hC₂ ω)).2; simp only [hY'_def]; linarith
  have hX'm : Measurable X' := hXm.add_const _
  have hY'm : Measurable Y' := hYm.add_const _
  have hY'i : Integrable Y' μ := hbnd hY'm (K := 2 * C₂) fun ω => by
    rw [abs_le]; exact ⟨by linarith [hY'0 ω], hY'M ω⟩
  -- center of the shifted Y
  set c : ℝ := ∫ ω, Y' ω ∂μ with hc_def
  have hc_bounds : 0 ≤ c ∧ c ≤ 2 * C₂ := by
    constructor
    · exact integral_nonneg hY'0
    · calc c ≤ ∫ _ω, 2 * C₂ ∂μ :=
          integral_mono hY'i (integrable_const _) hY'M
        _ = 2 * C₂ := by simp
  have hWb : ∀ ω, |Y' ω - c| ≤ 2 * C₂ := fun ω => by
    rw [abs_le]
    exact ⟨by linarith [hY'0 ω, hc_bounds.2], by linarith [hY'M ω, hc_bounds.1]⟩
  have hWm : Measurable fun ω => Y' ω - c := hY'm.sub_const c
  -- covariance is shift-invariant: Cov(X,Y) = ∫ X'·(Y'−c)
  have hYc0 : ∫ ω, (Y' ω - c) ∂μ = 0 := by
    rw [integral_sub hY'i (integrable_const c), integral_const]
    simp [hc_def]
  have hcY : c = (∫ ω, Y ω ∂μ) + C₂ := by
    rw [hc_def]
    simp only [hY'_def]
    rw [integral_add hYi (integrable_const _), integral_const]
    simp
  have hshift :
      (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)
        = ∫ ω, X' ω * (Y' ω - c) ∂μ := by
    have hsplit : ∀ ω, X' ω * (Y' ω - c)
        = X ω * Y ω + (C₂ - c) * X ω + C₁ * (Y' ω - c) := by
      intro ω; simp only [hX'_def, hY'_def]; ring
    have hI2 : Integrable (fun ω => (C₂ - c) * X ω) μ := hXi.const_mul _
    have hI3 : Integrable (fun ω => C₁ * (Y' ω - c)) μ := by
      have : Measurable fun ω => C₁ * (Y' ω - c) := (hY'm.sub_const c).const_mul _
      exact hbnd this (K := C₁ * (2 * C₂)) fun ω => by
        rw [abs_mul, abs_of_nonneg hC₁0]
        exact mul_le_mul_of_nonneg_left (hWb ω) hC₁0
    have hI12 : Integrable (fun ω => X ω * Y ω + (C₂ - c) * X ω) μ := by
      have hm : Measurable fun ω => X ω * Y ω + (C₂ - c) * X ω :=
        (hXm.mul hYm).add ((hXm.const_mul _))
      refine hbnd hm (K := C₁ * C₂ + C₂ * C₁) fun ω => ?_
      have h1 : |X ω * Y ω| ≤ C₁ * C₂ := by
        rw [abs_mul]
        exact mul_le_mul (hC₁ ω) (hC₂ ω) (abs_nonneg _) hC₁0
      have h2 : |(C₂ - c) * X ω| ≤ C₂ * C₁ := by
        rw [abs_mul]
        have : |C₂ - c| ≤ C₂ := by
          rw [abs_le]
          exact ⟨by linarith [hc_bounds.2], by linarith [hc_bounds.1]⟩
        exact mul_le_mul this (hC₁ ω) (abs_nonneg _) hC₂0
      calc |X ω * Y ω + (C₂ - c) * X ω|
          ≤ |X ω * Y ω| + |(C₂ - c) * X ω| := abs_add_le _ _
        _ ≤ C₁ * C₂ + C₂ * C₁ := add_le_add h1 h2
    calc (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)
        = (∫ ω, X ω * Y ω ∂μ) + (C₂ - c) * (∫ ω, X ω ∂μ)
            + C₁ * (∫ ω, (Y' ω - c) ∂μ) := by
          rw [hYc0, hcY]; ring
      _ = ∫ ω, (X ω * Y ω + (C₂ - c) * X ω + C₁ * (Y' ω - c)) ∂μ := by
          rw [integral_add hI12 hI3, integral_add hXYi hI2,
            integral_const_mul, integral_const_mul]
      _ = ∫ ω, X' ω * (Y' ω - c) ∂μ := by
          congr 1
          funext ω
          rw [hsplit ω]
  rw [hshift]
  -- first layer-cake: in X', weight Y' − c (bounded by 2C₂)
  rw [integral_mul_weight_eq_integral_level hX'm hX'0 hX'M hWm hWb]
  -- per-level reduction
  have hlevel : ∀ s : ℝ,
      |∫ ω, (if s < X' ω then Y' ω - c else 0) ∂μ| ≤ 2 * C₂ * a := by
    intro s
    set A : Set Ω := {ω | s < X' ω} with hA_def
    have hA : MeasurableSet A := hX'm measurableSet_Ioi
    set p : ℝ := μ.real A with hp_def
    have hp01 : 0 ≤ p ∧ p ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hindm : Measurable fun ω => (if ω ∈ A then (1:ℝ) else 0) :=
      measurable_const.ite hA measurable_const
    have hind : Integrable (fun ω => (if ω ∈ A then (1:ℝ) else 0)) μ :=
      hbnd hindm (K := 1) fun ω => by split <;> simp
    have hindY : Integrable (fun ω => (if ω ∈ A then (1:ℝ) else 0) * Y' ω) μ :=
      hbnd (hindm.mul hY'm) (K := 2 * C₂) fun ω => by
        rw [abs_mul]
        have h1 : |if ω ∈ A then (1:ℝ) else 0| ≤ 1 := by split <;> simp
        have h2 : |Y' ω| ≤ 2 * C₂ := by
          rw [abs_le]; exact ⟨by linarith [hY'0 ω], hY'M ω⟩
        calc |if ω ∈ A then (1:ℝ) else 0| * |Y' ω| ≤ 1 * (2 * C₂) :=
              mul_le_mul h1 h2 (abs_nonneg _) one_pos.le
          _ = 2 * C₂ := one_mul _
    -- rewrite the level integral as ∫ (1_A − p)·Y'
    have hrw : ∫ ω, (if s < X' ω then Y' ω - c else 0) ∂μ
        = ∫ ω, Y' ω * ((if ω ∈ A then (1:ℝ) else 0) - p) ∂μ := by
      have hifA : ∀ ω, (if s < X' ω then Y' ω - c else 0)
          = (if ω ∈ A then (1:ℝ) else 0) * Y' ω
            - c * (if ω ∈ A then (1:ℝ) else 0) := by
        intro ω
        simp only [hA_def, mem_ofPred_eq]
        split <;> ring
      have hifB : ∀ ω, Y' ω * ((if ω ∈ A then (1:ℝ) else 0) - p)
          = (if ω ∈ A then (1:ℝ) else 0) * Y' ω - p * Y' ω := by
        intro ω; ring
      have e3 : ∫ ω, (if ω ∈ A then (1:ℝ) else 0) ∂μ = p := by
        have hfun : (fun ω => (if ω ∈ A then (1:ℝ) else 0))
            = A.indicator (1 : Ω → ℝ) := by
          funext ω; simp [Set.indicator_apply]
        rw [hfun, integral_indicator_one hA]
      simp_rw [hifA, hifB]
      rw [integral_sub hindY (hind.const_mul c),
        integral_sub hindY (hY'i.const_mul p),
        integral_const_mul, integral_const_mul, e3, ← hc_def]
      ring
    rw [hrw]
    -- second layer-cake: in Y', weight 1_A − p (bounded by 1)
    have hVb : ∀ ω, |(if ω ∈ A then (1:ℝ) else 0) - p| ≤ 1 := fun ω => by
      rw [abs_le]
      split <;> constructor <;> linarith [hp01.1, hp01.2]
    have hVm : Measurable fun ω => (if ω ∈ A then (1:ℝ) else 0) - p :=
      hindm.sub_const p
    rw [integral_mul_weight_eq_integral_level hY'm hY'0 hY'M hVm hVb]
    -- the innermost integral is an indicator covariance
    have hinner : ∀ t : ℝ,
        |∫ ω, (if t < Y' ω then (if ω ∈ A then (1:ℝ) else 0) - p else 0) ∂μ|
          ≤ a := by
      intro t
      set B : Set Ω := {ω | t < Y' ω} with hB_def
      have hB : MeasurableSet B := hY'm measurableSet_Ioi
      have hval : ∫ ω, (if t < Y' ω then (if ω ∈ A then (1:ℝ) else 0) - p else 0) ∂μ
          = indicatorCov μ A B := by
        have hsplit : ∀ ω,
            (if t < Y' ω then (if ω ∈ A then (1:ℝ) else 0) - p else 0)
              = (A ∩ B).indicator (1 : Ω → ℝ) ω
                - p * B.indicator (1 : Ω → ℝ) ω := by
          intro ω
          simp only [Set.indicator_apply, mem_inter_iff, hB_def, mem_ofPred_eq,
            Pi.one_apply]
          by_cases hb : t < Y' ω <;> by_cases ha : ω ∈ A <;> simp [ha, hb]
        have hIab : Integrable ((A ∩ B).indicator (1 : Ω → ℝ)) μ :=
          (integrable_const (1:ℝ)).indicator (hA.inter hB)
        have hIb : Integrable (fun ω => p * B.indicator (1 : Ω → ℝ) ω) μ :=
          ((integrable_const (1:ℝ)).indicator hB).const_mul p
        simp_rw [hsplit]
        rw [integral_sub hIab hIb, integral_indicator_one (hA.inter hB),
          integral_const_mul, integral_indicator_one hB,
          indicatorCov, hp_def]
      rw [hval]
      have hAeq : A = {ω | s - C₁ < X ω} := by
        ext ω
        simp only [hA_def, hX'_def, mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      have hBeq : B = {ω | t - C₂ < Y ω} := by
        ext ω
        simp only [hB_def, hY'_def, mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [hAeq, hBeq]
      exact hbound (s - C₁) (t - C₂)
    -- integrate the innermost bound over the Y'-levels
    have ha0 : 0 ≤ a := le_trans (abs_nonneg _) (hbound 0 0)
    calc |∫ t in Ioc (0:ℝ) (2*C₂),
            (∫ ω, (if t < Y' ω then (if ω ∈ A then (1:ℝ) else 0) - p else 0) ∂μ)|
        ≤ ∫ t in Ioc (0:ℝ) (2*C₂),
            ‖∫ ω, (if t < Y' ω then (if ω ∈ A then (1:ℝ) else 0) - p else 0) ∂μ‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Ioc (0:ℝ) (2*C₂), a := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun t => norm_nonneg _)
            (integrable_const _)
          filter_upwards with t
          rw [Real.norm_eq_abs]
          exact hinner t
      _ = 2 * C₂ * a := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def,
            Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
          ring
  -- integrate the per-level bound over the X'-levels
  have ha0 : 0 ≤ a := le_trans (abs_nonneg _) (hbound 0 0)
  calc |∫ s in Ioc (0:ℝ) (2*C₁),
          (∫ ω, (if s < X' ω then Y' ω - c else 0) ∂μ)|
      ≤ ∫ s in Ioc (0:ℝ) (2*C₁),
          ‖∫ ω, (if s < X' ω then Y' ω - c else 0) ∂μ‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ _s in Ioc (0:ℝ) (2*C₁), 2 * C₂ * a := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun s => norm_nonneg _)
          (integrable_const _)
        filter_upwards with s
        rw [Real.norm_eq_abs]
        exact hlevel s
    _ = 4 * C₁ * C₂ * a := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        ring

end CovBound

section MixingWrapper

variable {Ω : Type*}

/-- **M2a — the bounded covariance bound** (Ibragimov; Doukhan 1994,
§1.2.2; the post-truncation covariance primitive of Bolthausen's 1982
CLT): if `X` is `𝔐`-measurable with `|X| ≤ C₁` and `Y` is
`𝔑`-measurable with `|Y| ≤ C₂`, then

    |E[XY] − E[X]E[Y]| ≤ 4·C₁·C₂·α(𝔐, 𝔑). -/
theorem abs_cov_le_four_mul_alphaMixCoef
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mM mN : MeasurableSpace Ω} (hmM : mM ≤ m0) (hmN : mN ≤ m0)
    {X Y : Ω → ℝ}
    (hX : @Measurable Ω ℝ mM _ X) (hY : @Measurable Ω ℝ mN _ Y)
    {C₁ C₂ : ℝ} (hC₁ : ∀ ω, |X ω| ≤ C₁) (hC₂ : ∀ ω, |Y ω| ≤ C₂)
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂) :
    |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)|
      ≤ 4 * C₁ * C₂ * @alphaMixCoef Ω m0 μ mM mN := by
  have hXm : @Measurable Ω ℝ m0 _ X :=
    @Measurable.mono Ω ℝ mM m0 _ _ X hX hmM le_rfl
  have hYm : @Measurable Ω ℝ m0 _ Y :=
    @Measurable.mono Ω ℝ mN m0 _ _ Y hY hmN le_rfl
  refine @abs_cov_le_of_indicatorCov_bound Ω m0 μ inferInstance X Y hXm hYm
    C₁ C₂ _ hC₁ hC₂ hC₁0 hC₂0 ?_
  intro s t
  exact @abs_indicatorCov_le_alphaMixCoef Ω m0 μ inferInstance mM mN _ _
    (hX measurableSet_Ioi) (hY measurableSet_Ioi)

end MixingWrapper

end SteinGate
