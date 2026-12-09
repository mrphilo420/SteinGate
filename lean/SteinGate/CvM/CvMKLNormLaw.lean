/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The Gaussian `L²`-norm law: the pushforward of `Σ_p λ_p Z_p²`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 / P12 Tier 2
item 3 (`docs/P12_TIER2_SCOPE.md`). The independence half is already closed
(`CvMKLIndependence.lean`'s `cvmLimitHatKLStdCoord_iIndepFun`, plus
`cvmLimitHatKLStdCoord_map_eq_gaussianReal`); this module closes the *pushforward* half: the law
of the weighted square series `Σ_p λ_p Z_p²` is the law of the same series under the countable
product of standard Gaussians.

## What this closes

* `prodWeightedSq`, `prodWeightedSqENNReal` — the product-space series and its `ℝ≥0∞` envelope.
* `lintegral_prodWeightedSqENNReal` — the Tonelli computation
  `∫⁻ z, Σ_p ofReal (λ_p z_p²) ∂(Π_p N(0,1)) = ofReal (Σ_p λ_p)`.
* `ae_summable_prodWeightedSq` — `Σ_p λ_p z_p²` is a.e. summable under the product measure.
* `prodWeightedSq_ae_eq_toReal`, `cvmLimitWeightedSq_ae_eq_toReal` — the real series is a.e.
  the `toReal` of the `ℝ≥0∞` envelope, on both sides.
* **`cvmLimit_weighted_sum_map_eq`** — the pushforward identity
  `(cvmLimitProcess d).map (Σ_p λ_p Z_p²) = (Π_p N(0,1)).map (Σ_p λ_p z_p²)`.
* **`cvmLimit_integral_weighted_sum_eq`** — the integral identity for bounded continuous `g`.
* **`cvm_normStat_tendsto_infinitePi`** — the null-law corollary replacing the limit-side
  integral in `cvm_normStat_tendsto_weightedChiSquare` by the product-space integral.

## Route

1. `iIndepFun_iff_map_fun_eq_infinitePi_map` upgrades independence plus the marginal law
   `Z_p ~ N(0,1)` to `(cvmLimitProcess d).map (fun G p => Z_p G) = Measure.infinitePi (N(0,1))`.
2. Tonelli (`lintegral_tsum`, `Measure.infinitePi_map_eval`, `integral_sq_gaussianReal`) gives
   `∫⁻ z, Σ_p ofReal (λ_p z_p²) = ofReal (Σ_p λ_p) < ∞`, hence a.e. summability
   (`ae_lt_top`, `ENNReal.summable_toReal`).
3. The real series is a.e. the `toReal` of the `ℝ≥0∞` envelope
   (`ENNReal.ofReal_tsum_of_nonneg`), which supplies the measurable representative on both
   sides; `Measure.map_congr`, `Measure.map_map` and step 1 assemble the pushforward identity.
4. `integral_map` transports the integral identity along that pushforward.

## Roadmap

- ✔ `prodWeightedSq`, `prodWeightedSqENNReal`, `gaussPi`
- ✔ `measurable_eigVal_mul_sq_eval`, `measurable_prodWeightedSqENNReal`,
  `lintegral_eigVal_mul_sq_eval`, `lintegral_prodWeightedSqENNReal`
- ✔ `ae_summable_prodWeightedSq`, `prodWeightedSq_ae_eq_toReal`,
  `cvmLimitWeightedSq_ae_eq_toReal`
- ✔ `cvmLimitHatKLStdCoord_map_fun_eq_infinitePi`, `cvmLimit_weighted_sum_map_eq`
- ✔ `cvmLimit_integral_weighted_sum_eq`, `continuous_of_forall_abs_sub_le`,
  `cvm_normStat_tendsto_infinitePi`
- ✗ no new probability theory; independence and marginal laws are upstream inputs
-/

import Mathlib
import SteinGate.CvM.CvMKLIndependence
import SteinGate.CvM.CvMKLWeightedChiSquare
import SteinGate.CvM.CvMSpectralIdentification
import SteinGate.Bootstrap.GaussianMoments

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Classical

variable {d : ℕ}

/-! ### The weighted square series on the product space -/

/-- The countable product of standard Gaussians indexed by the KL enumeration. -/
noncomputable abbrev gaussPi (d : ℕ) : Measure (CvMKLIndex (cvmIndexMeasure d) → ℝ) :=
  Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)

/-- The product-space weighted square series `Σ_p λ_p z_p²`. -/
noncomputable def prodWeightedSq (d : ℕ) (z : CvMKLIndex (cvmIndexMeasure d) → ℝ) : ℝ :=
  ∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2

/-- The `ℝ≥0∞`-valued envelope of `prodWeightedSq`; unconditionally well-defined and
measurable, with no summability hypothesis. -/
noncomputable def prodWeightedSqENNReal (d : ℕ)
    (z : CvMKLIndex (cvmIndexMeasure d) → ℝ) : ℝ≥0∞ :=
  ∑' p, ENNReal.ofReal (eigVal (cvmIndexMeasure d) p * (z p) ^ 2)

/-- The per-coordinate measurability of the `ℝ≥0∞` summand. -/
theorem measurable_eigVal_mul_sq_eval (d : ℕ) (p : CvMKLIndex (cvmIndexMeasure d)) :
    Measurable (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
      ENNReal.ofReal (eigVal (cvmIndexMeasure d) p * (z p) ^ 2)) := by
  have h1 : Measurable (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ => z p) :=
    measurable_pi_apply p
  exact ((h1.pow_const 2).const_mul (eigVal (cvmIndexMeasure d) p)).ennreal_ofReal

theorem measurable_prodWeightedSqENNReal (d : ℕ) :
    Measurable (prodWeightedSqENNReal d) := by
  unfold prodWeightedSqENNReal
  exact Measurable.tsum (fun p => measurable_eigVal_mul_sq_eval d p)

/-! ### The Tonelli computation -/

private theorem lintegral_mul_sq_eval_aux (d : ℕ) (p : CvMKLIndex (cvmIndexMeasure d))
    (c : ℝ) (hc0 : 0 ≤ c) :
    ∫⁻ z, ENNReal.ofReal (c * (z p) ^ 2) ∂(gaussPi d) = ENNReal.ofReal c := by
  have hmap : (gaussPi d).map (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ => z p)
      = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1) p
  have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (c * x ^ 2)) :=
    ((measurable_id.pow_const 2).const_mul c).ennreal_ofReal
  have hsq_meas : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) :=
    (measurable_id.pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ z, ENNReal.ofReal (c * (z p) ^ 2) ∂(gaussPi d)
      = ∫⁻ x, ENNReal.ofReal (c * x ^ 2) ∂((gaussPi d).map (fun z => z p)) :=
    (lintegral_map (μ := gaussPi d) hf (measurable_pi_apply p)).symm
  rw [hmap] at h1
  rw [h1]
  have h2 : ∫⁻ x, ENNReal.ofReal (c * x ^ 2) ∂(gaussianReal 0 1)
      = ∫⁻ x, ENNReal.ofReal c * ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1) :=
    lintegral_congr (fun x => ENNReal.ofReal_mul hc0)
  rw [h2, lintegral_const_mul _ hsq_meas]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun x => sq_nonneg x))]
  rw [integral_sq_gaussianReal, ENNReal.ofReal_one, mul_one]

/-- **The per-coordinate `ℝ≥0∞` integral.** Under the product measure, `z p` is a standard
Gaussian, so `∫⁻ z, ofReal (λ_p · z_p²) = ofReal λ_p`. -/
theorem lintegral_eigVal_mul_sq_eval (d : ℕ) (p : CvMKLIndex (cvmIndexMeasure d)) :
    ∫⁻ z, ENNReal.ofReal (eigVal (cvmIndexMeasure d) p * (z p) ^ 2) ∂(gaussPi d)
      = ENNReal.ofReal (eigVal (cvmIndexMeasure d) p) :=
  lintegral_mul_sq_eval_aux d p (eigVal (cvmIndexMeasure d) p) (eigVal_nonneg _ p)

/-- **The Tonelli computation for the whole series.** -/
theorem lintegral_prodWeightedSqENNReal (d : ℕ) :
    ∫⁻ z, prodWeightedSqENNReal d z ∂(gaussPi d)
      = ENNReal.ofReal (∑' p : CvMKLIndex (cvmIndexMeasure d), eigVal (cvmIndexMeasure d) p) := by
  unfold prodWeightedSqENNReal
  rw [lintegral_tsum (fun p => (measurable_eigVal_mul_sq_eval d p).aemeasurable)]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun p => eigVal_nonneg _ p) (eigVal_summable _)]
  exact tsum_congr (fun p => lintegral_eigVal_mul_sq_eval d p)

/-! ### Almost-sure summability -/

/-- **`Σ_p λ_p z_p²` is a.e. summable under the product measure.** -/
theorem ae_summable_prodWeightedSq (d : ℕ) :
    ∀ᵐ z ∂(gaussPi d), Summable (fun p : CvMKLIndex (cvmIndexMeasure d) =>
      eigVal (cvmIndexMeasure d) p * (z p) ^ 2) := by
  have hlt : ∀ᵐ z ∂(gaussPi d), prodWeightedSqENNReal d z < ⊤ := by
    refine ae_lt_top (measurable_prodWeightedSqENNReal d) ?_
    rw [lintegral_prodWeightedSqENNReal]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hlt] with z hz
  have hsum : Summable (fun p : CvMKLIndex (cvmIndexMeasure d) =>
      (ENNReal.ofReal (eigVal (cvmIndexMeasure d) p * (z p) ^ 2)).toReal) :=
    ENNReal.summable_toReal hz.ne
  refine hsum.congr (fun p => ?_)
  exact ENNReal.toReal_ofReal (mul_nonneg (eigVal_nonneg _ p) (sq_nonneg _))

/-- **The real product-space series is a.e. the `toReal` of its `ℝ≥0∞` envelope.** -/
theorem prodWeightedSq_ae_eq_toReal (d : ℕ) :
    (fun z => prodWeightedSq d z) =ᵐ[gaussPi d]
      fun z => (prodWeightedSqENNReal d z).toReal := by
  filter_upwards [ae_summable_prodWeightedSq d] with z hz
  rw [prodWeightedSq, prodWeightedSqENNReal,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun p => mul_nonneg (eigVal_nonneg _ p) (sq_nonneg _)) hz,
    ENNReal.toReal_ofReal
      (tsum_nonneg (fun p => mul_nonneg (eigVal_nonneg _ p) (sq_nonneg _)))]

/-- **The limit-side series is a.e. the `toReal` of `cvmLimitQuadraticENNReal`.** -/
theorem cvmLimitWeightedSq_ae_eq_toReal (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    (fun G : CvMIndex d → ℝ => ∑' p : CvMKLIndex (cvmIndexMeasure d),
        eigVal (cvmIndexMeasure d) p
          * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
      =ᵐ[cvmLimitProcess d]
      fun G => (cvmLimitQuadraticENNReal (cvmIndexMeasure d) (hd := hd) G).toReal := by
  filter_upwards [cvmLimitQuadraticENNReal_eq_ofReal_norm_sq_ae (cvmIndexMeasure d) (hd := hd),
    cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae (cvmIndexMeasure d) (hd := hd)] with G h1 h2
  rw [h1, h2, ENNReal.toReal_ofReal
    (tsum_nonneg (fun p => mul_nonneg (eigVal_nonneg _ p) (sq_nonneg _)))]

/-! ### The pushforward identity -/

/-- **The joint law of the normalized coordinates is the countable product of `N(0,1)`.** -/
theorem cvmLimitHatKLStdCoord_map_fun_eq_infinitePi (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    (cvmLimitProcess d).map
        (fun G : CvMIndex d → ℝ => fun p : CvMKLIndex (cvmIndexMeasure d) =>
          cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)
      = Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1) := by
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (P := cvmLimitProcess d)
    (X := fun p : CvMKLIndex (cvmIndexMeasure d) =>
      cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p)
    (fun p => measurable_cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p)).mp
    (cvmLimitHatKLStdCoord_iIndepFun (cvmIndexMeasure d) (hd := hd))
  simpa only [gaussPi, cvmLimitHatKLStdCoord_map_eq_gaussianReal] using h

/-- **The pushforward law of the weighted square series.** The law of `Σ_p λ_p Z_p²` under
`cvmLimitProcess d` is the law of `Σ_p λ_p z_p²` under the countable product of standard
Gaussians. -/
theorem cvmLimit_weighted_sum_map_eq (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    (cvmLimitProcess d).map
        (fun G : CvMIndex d → ℝ => ∑' p : CvMKLIndex (cvmIndexMeasure d),
          eigVal (cvmIndexMeasure d) p
            * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
      = (Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)).map
          (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
            ∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2) := by
  have hZ : Measurable (fun G : CvMIndex d → ℝ =>
      fun p : CvMKLIndex (cvmIndexMeasure d) =>
        cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G) :=
    Measurable.of_eval
      (fun p => measurable_cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p)
  have hFmeas : Measurable (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
      (prodWeightedSqENNReal d z).toReal) :=
    (measurable_prodWeightedSqENNReal d).ennreal_toReal
  have hleft : (fun G : CvMIndex d → ℝ => ∑' p : CvMKLIndex (cvmIndexMeasure d),
        eigVal (cvmIndexMeasure d) p
          * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
      =ᵐ[cvmLimitProcess d]
      fun G => (prodWeightedSqENNReal d
        (fun p : CvMKLIndex (cvmIndexMeasure d) =>
          cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)).toReal := by
    filter_upwards [cvmLimitWeightedSq_ae_eq_toReal (d := d) hd] with G hG
    simpa only [cvmLimitQuadraticENNReal, prodWeightedSqENNReal] using hG
  calc (cvmLimitProcess d).map
        (fun G : CvMIndex d → ℝ => ∑' p : CvMKLIndex (cvmIndexMeasure d),
          eigVal (cvmIndexMeasure d) p
            * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
      = (cvmLimitProcess d).map (fun G => (prodWeightedSqENNReal d
          (fun p : CvMKLIndex (cvmIndexMeasure d) =>
            cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)).toReal) :=
        Measure.map_congr hleft
    _ = ((cvmLimitProcess d).map
          (fun G : CvMIndex d → ℝ => fun p : CvMKLIndex (cvmIndexMeasure d) =>
            cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)).map
          (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ => (prodWeightedSqENNReal d z).toReal) :=
        (Measure.map_map hFmeas hZ).symm
    _ = (Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)).map
          (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ => (prodWeightedSqENNReal d z).toReal) := by
        rw [cvmLimitHatKLStdCoord_map_fun_eq_infinitePi hd]
    _ = (Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)).map
          (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
            ∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2) :=
        Measure.map_congr (prodWeightedSq_ae_eq_toReal d).symm

/-! ### The integral identity -/

/-- **The integral identity for bounded continuous test functions.** -/
theorem cvmLimit_integral_weighted_sum_eq (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (g : ℝ → ℝ) (C : ℝ) (hg : Continuous g) (hg_bdd : ∀ x, |g x| ≤ C) :
    ∫ G, g (∑' p : CvMKLIndex (cvmIndexMeasure d),
        eigVal (cvmIndexMeasure d) p
          * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
      ∂(cvmLimitProcess d)
      = ∫ z : CvMKLIndex (cvmIndexMeasure d) → ℝ,
          g (∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2)
        ∂(Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)) := by
  have _ := hg_bdd
  have hZ : Measurable (fun G : CvMIndex d → ℝ =>
      fun p : CvMKLIndex (cvmIndexMeasure d) =>
        cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G) :=
    Measurable.of_eval
      (fun p => measurable_cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p)
  have hFmeas : Measurable (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
      (prodWeightedSqENNReal d z).toReal) :=
    (measurable_prodWeightedSqENNReal d).ennreal_toReal
  have hleft : (fun G : CvMIndex d → ℝ => ∑' p : CvMKLIndex (cvmIndexMeasure d),
        eigVal (cvmIndexMeasure d) p
          * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
      =ᵐ[cvmLimitProcess d]
      fun G => (prodWeightedSqENNReal d
        (fun p : CvMKLIndex (cvmIndexMeasure d) =>
          cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)).toReal := by
    filter_upwards [cvmLimitWeightedSq_ae_eq_toReal (d := d) hd] with G hG
    simpa only [cvmLimitQuadraticENNReal, prodWeightedSqENNReal] using hG
  have hright : (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
      (prodWeightedSqENNReal d z).toReal)
      =ᵐ[Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)]
      fun z => ∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2 :=
    (prodWeightedSq_ae_eq_toReal d).symm
  have hcomp : (cvmLimitProcess d).map (fun G : CvMIndex d → ℝ =>
        (prodWeightedSqENNReal d
          (fun p : CvMKLIndex (cvmIndexMeasure d) =>
            cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)).toReal)
      = ((cvmLimitProcess d).map
          (fun G : CvMIndex d → ℝ => fun p : CvMKLIndex (cvmIndexMeasure d) =>
            cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)).map
          (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ => (prodWeightedSqENNReal d z).toReal) :=
    (Measure.map_map hFmeas hZ).symm
  calc ∫ G, g (∑' p : CvMKLIndex (cvmIndexMeasure d),
        eigVal (cvmIndexMeasure d) p
          * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
      ∂(cvmLimitProcess d)
      = ∫ G, g ((prodWeightedSqENNReal d
          (fun p : CvMKLIndex (cvmIndexMeasure d) =>
            cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)).toReal)
        ∂(cvmLimitProcess d) := by
        apply integral_congr_ae
        filter_upwards [hleft] with G hG
        rw [hG]
    _ = ∫ y, g y ∂((cvmLimitProcess d).map (fun G : CvMIndex d → ℝ =>
          (prodWeightedSqENNReal d
            (fun p : CvMKLIndex (cvmIndexMeasure d) =>
              cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)).toReal)) :=
        (integral_map ((hFmeas.comp hZ).aemeasurable) hg.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂(((cvmLimitProcess d).map
          (fun G : CvMIndex d → ℝ => fun p : CvMKLIndex (cvmIndexMeasure d) =>
            cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G)).map
          (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ => (prodWeightedSqENNReal d z).toReal)) := by
        rw [hcomp]
    _ = ∫ y, g y ∂((Measure.infinitePi
          (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)).map
          (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ => (prodWeightedSqENNReal d z).toReal)) := by
        rw [cvmLimitHatKLStdCoord_map_fun_eq_infinitePi hd]
    _ = ∫ z : CvMKLIndex (cvmIndexMeasure d) → ℝ,
          g ((prodWeightedSqENNReal d z).toReal)
        ∂(Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)) :=
        integral_map hFmeas.aemeasurable hg.aestronglyMeasurable
    _ = ∫ z : CvMKLIndex (cvmIndexMeasure d) → ℝ,
          g (∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2)
        ∂(Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)) := by
        apply integral_congr_ae
        filter_upwards [hright] with z hz
        rw [hz]

/-! ### The null-law corollary -/

/-- Uniform continuity in the paper's `≤`-form implies continuity. -/
theorem continuous_of_forall_abs_sub_le {g : ℝ → ℝ}
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, h⟩ := hg (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have hy' : |y - x| ≤ δ := le_of_lt (by simpa [Real.dist_eq] using hy)
  have h2 : |g y - g x| ≤ ε / 2 := h y x hy'
  linarith

/-- **The null-law corollary: the limit is the product-space integral.** Replaces the
limit-side integral in `cvm_normStat_tendsto_weightedChiSquare` by the integral against the
countable product of standard Gaussians. -/
theorem cvm_normStat_tendsto_infinitePi (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg_bdd : ∀ x, |g x| ≤ C)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n)
        (fun X => g ((n : ℝ) * omegaBarSqD X)) C)
      atTop (𝓝 (∫ z : CvMKLIndex (cvmIndexMeasure d) → ℝ,
        g (∑' p : CvMKLIndex (cvmIndexMeasure d),
          eigVal (cvmIndexMeasure d) p * (z p) ^ 2)
        ∂(Measure.infinitePi (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)))) := by
  have hg : Continuous g := continuous_of_forall_abs_sub_le hg_uc
  have h := cvm_normStat_tendsto_weightedChiSquare hd g C hC hg_bdd hg_uc
  rwa [cvmLimit_integral_weighted_sum_eq hd g C hg hg_bdd] at h

end SteinGate
