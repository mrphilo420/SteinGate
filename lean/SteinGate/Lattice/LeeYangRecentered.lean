/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap
-/
import Mathlib
import SteinGate.Lattice.BerryEsseen
import SteinGate.Lattice.LeeYang

/-!
# Obligation #7, Layer B/C — the *recentered* (drifted-Gaussian) lattice LCLT endpoint

The M5e endpoint `Stein.latticeMass_sub_gaussianDensity_le_explicit_sigma` compares an
integer-supported law `ν` against the Gaussian **centered at `0`** (`e^{−m²/2σ²}`, CF
`e^{−σ²t²/2}`). For a law with nonzero mean `μ` — e.g. the iid occupancy count `X = ∑_i 𝟙`,
`μ = ∑_i p_i` — this is the wrong comparison: near `t = 0`,
`charFun ν t − e^{−σ²t²/2} = iμt + O(t²)` is **linear**, so the cubic center envelope `henv`
needed for the sharp `|F|⁻¹` rate cannot hold (observed 2026-07-01, during the Layer B/C
assembly).

This file **recenters** the endpoint to the Gaussian `N(μ, σ²)`: density `e^{−(m−μ)²/2σ²}` at the
integer `m`, characteristic function `ĝ_{μ,σ}(t) = e^{iμt − σ²t²/2}`. The proof mirrors the
centered one; the only changes are:
* the drifted Gaussian inversion `gaussianCharFun_inversion_drift` (linear coefficient
  `(μ − m)·I` in `integral_cexp_quadratic`, giving the value `e^{−(m−μ)²/2σ²}`);
* the period **tail is unchanged**: the drift `e^{iμt}` is unimodular, so
  `‖ĝ_{μ,σ}(t)‖ = e^{−σ²t²/2}` exactly as in the centered case;
* **evenness survives**: `ĝ_{μ,σ}(−t) = conj(ĝ_{μ,σ}(t))`, so `‖charFun ν t − ĝ_{μ,σ}(t)‖` is even
  and `∫_{−π}^{π} = 2∫_0^π`.

Under this recentering the drift cancels and the center envelope `henv` becomes genuinely cubic.
That cubic envelope is now proved for the iid occupancy law in `lean/SteinGate/LeeYangCubic.lean`
(`henv_iidOccupancyFin`, LPRS Lemma 3.11), closing the chain: the unconditional sharp `|F|⁻¹`
capstone is `iidOccupancy_sharp_lclt` there. For general dependent fields the envelope remains open.
-/

namespace SteinGate

open Real MeasureTheory Complex intervalIntegral ProbabilityTheory
open scoped ComplexConjugate

/-- **Drifted Gaussian characteristic function** `ĝ_{μ,σ}(t) = e^{iμt − σ²t²/2}` — the CF of
`N(μ, σ²)`. Written as a single `Complex.exp` so the inversion and norm computations are direct. -/
noncomputable def driftedGaussianCharFun (μ σ : ℝ) (t : ℝ) : ℂ :=
  Complex.exp ((μ : ℂ) * (t : ℂ) * I - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)

/-- **Norm of the drifted Gaussian CF.** `‖ĝ_{μ,σ}(t)‖ = e^{−σ²t²/2}` — the drift `e^{iμt}` is
unimodular, so the modulus is exactly the centered Gaussian's. -/
lemma norm_driftedGaussianCharFun (μ σ t : ℝ) :
    ‖driftedGaussianCharFun μ σ t‖ = Real.exp (-(σ ^ 2 * t ^ 2) / 2) := by
  rw [driftedGaussianCharFun, Complex.norm_exp]
  congr 1
  rw [show (μ : ℂ) * (t : ℂ) * I - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2
      = ((μ * t : ℝ) : ℂ) * I + (((-(σ ^ 2 * t ^ 2) / 2 : ℝ)) : ℂ) by push_cast; ring]
  rw [Complex.add_re, Complex.ofReal_re]
  simp

/-- **Continuity of the drifted Gaussian CF.** -/
lemma continuous_driftedGaussianCharFun (μ σ : ℝ) : Continuous (driftedGaussianCharFun μ σ) := by
  unfold driftedGaussianCharFun; fun_prop

/-- **Conjugate symmetry of the drifted Gaussian CF.** `ĝ_{μ,σ}(−t) = conj(ĝ_{μ,σ}(t))` (the
real-valued `N(μ,σ²)` has a conjugate-symmetric characteristic function); the ingredient that keeps
`‖charFun ν t − ĝ_{μ,σ}(t)‖` even after recentering. -/
lemma driftedGaussianCharFun_neg (μ σ t : ℝ) :
    driftedGaussianCharFun μ σ (-t) = conj (driftedGaussianCharFun μ σ t) := by
  rw [driftedGaussianCharFun, driftedGaussianCharFun, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **Drifted Gaussian Fourier inversion.** *For `σ > 0`, real drift `μ`, integer `m`:*
`σ⁻¹(√2π)⁻¹ e^{−(m−μ)²/2σ²} = (1/2π) ∫_ℝ ĝ_{μ,σ}(t)·e^{−imt} dt`.
Mirrors `gaussianCharFun_inversion`; the combined integrand is `e^{b t² + (μ−m)I·t}`,
`b = −σ²/2`, and `integral_cexp_quadratic` yields `e^{−(m−μ)²/2σ²}` from `−c²/4b` with
`c = (μ−m)I`. -/
lemma gaussianCharFun_inversion_drift {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (m : ℤ) :
    (((σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
        * Real.exp (-((m : ℝ) - μ) ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ)
      = (1 / (2 * (Real.pi : ℂ)))
          * ∫ t : ℝ, driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)) := by
  set b : ℂ := (((-(σ ^ 2) / 2 : ℝ)) : ℂ) with hb_def
  have hbre : b.re < 0 := by rw [hb_def, Complex.ofReal_re]; nlinarith [pow_pos hσ 2]
  set c : ℂ := ((μ : ℂ) - (m : ℂ)) * I with hc_def
  have hquad : (fun t : ℝ => driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
      = fun t : ℝ => Complex.exp (b * (t : ℂ) ^ 2 + c * (t : ℂ) + 0) := by
    funext t
    rw [driftedGaussianCharFun, ← Complex.exp_add]
    congr 1
    rw [hb_def, hc_def]; push_cast; ring
  rw [hquad, integral_cexp_quadratic hbre c 0]
  have hnegb : -b = (((σ ^ 2 / 2 : ℝ)) : ℂ) := by rw [hb_def]; push_cast; ring
  -- the `(π / -b)^{1/2}` factor as a real square root (identical to the centered proof)
  have hrpow : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)
      = ((Real.sqrt (2 * Real.pi / σ ^ 2) : ℝ) : ℂ) := by
    rw [hnegb,
      show (Real.pi : ℂ) / (((σ ^ 2 / 2 : ℝ)) : ℂ) = (((2 * Real.pi / σ ^ 2 : ℝ)) : ℂ) by
        push_cast; ring,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  -- the `e^{-c²/4b}` factor: c = (μ-m)I, c² = -(μ-m)², so the value is e^{-(m-μ)²/2σ²}
  have hexp : Complex.exp (0 - c ^ 2 / (4 * b))
      = ((Real.exp (-((m : ℝ) - μ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
    have harg : (0 : ℂ) - c ^ 2 / (4 * b)
        = (((-((m : ℝ) - μ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
      rw [hb_def, hc_def,
        show (((μ : ℂ) - (m : ℂ)) * I) ^ 2 = -((μ : ℂ) - (m : ℂ)) ^ 2 by
          rw [mul_pow, Complex.I_sq]; ring]
      push_cast
      have hσ2 : (σ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 hσ.ne'
      field_simp
      ring
    rw [harg, ← Complex.ofReal_exp]
  -- square-root quotient + scalar identity (identical to the centered proof)
  have hsqrtdiv : Real.sqrt (2 * Real.pi / σ ^ 2) = Real.sqrt (2 * Real.pi) / σ := by
    rw [show (2 * Real.pi / σ ^ 2) = (2 * Real.pi) * (σ⁻¹) ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ σ⁻¹),
      div_eq_mul_inv]
  have hscalar : σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
      = 1 / (2 * Real.pi) * (Real.sqrt (2 * Real.pi) / σ) := by
    set s := Real.sqrt (2 * Real.pi) with hs
    have hrpos : 0 < s := hs ▸ Real.sqrt_pos.mpr (by positivity)
    have hr2 : s * s = 2 * Real.pi := hs ▸ Real.mul_self_sqrt (by positivity)
    rw [← hr2]; field_simp
  rw [hrpow, hexp,
    show (1 : ℂ) / (2 * (Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ)) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj, hsqrtdiv, hscalar]
  ring

/-- **Recentered (drifted) M5e lattice local-CLT endpoint.** *For integer-supported `ν`, real
drift `μ`, `σ > 0`, integer `m`:*
`|ν{m} − σ⁻¹(√2π)⁻¹e^{−(m−μ)²/2σ²}| ≤ (1/2π)∫_{−π}^{π}‖charFun ν t − ĝ_{μ,σ}(t)‖ dt
  + (σ²π²)⁻¹e^{−σ²π²/2}`.

The drifted counterpart of `latticeMass_sub_gaussianDensity_le_explicit_sigma`: it composes the
lattice inversion `latticeInversion` with the **drifted** Gaussian inversion
`gaussianCharFun_inversion_drift`, splits the Gaussian integral over the period and complement,
and bounds the complement by `gaussian_tail_compl_le` — the tail is identical to the centered case
because `‖ĝ_{μ,σ}(t)‖ = e^{−σ²t²/2}` (`norm_driftedGaussianCharFun`, drift unimodular). -/
theorem latticeMass_sub_driftedGaussian_le (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hμ : IsLatticeMeasure ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (m : ℤ) :
    |ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
        * Real.exp (-((m : ℝ) - μ) ^ 2 / (2 * σ ^ 2))|
      ≤ (1 / (2 * Real.pi))
          * (∫ t in (-Real.pi)..Real.pi, ‖charFun ν t - driftedGaussianCharFun μ σ t‖)
        + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
  have hπ : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hpos : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  set b : ℂ := (((-(σ ^ 2) / 2 : ℝ)) : ℂ) with hb_def
  have hbre : b.re < 0 := by rw [hb_def, Complex.ofReal_re]; nlinarith [pow_pos hσ 2]
  set c : ℂ := ((μ : ℂ) - (m : ℂ)) * I with hc_def
  have hquad :
      (fun t : ℝ => driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
      = fun t : ℝ => Complex.exp (b * (t : ℂ) ^ 2 + c * (t : ℂ) + 0) := by
    funext t
    rw [driftedGaussianCharFun, ← Complex.exp_add]
    congr 1
    rw [hb_def, hc_def]; push_cast; ring
  have hfint : Integrable
      (fun t : ℝ => driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I))) := by
    rw [hquad]; exact integrable_cexp_quadratic' hbre _ _
  have hEnorm : ∀ t : ℝ, ‖Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖ = 1 := by
    intro t
    rw [show Complex.exp (-((m : ℂ) * (t : ℂ) * I))
        = Complex.exp (((-( (m : ℝ) * t) : ℝ)) * I) by push_cast; ring_nf,
      Complex.norm_exp_ofReal_mul_I]
  have hgcont : Continuous
      (fun t : ℝ => driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I))) := by
    rw [hquad]; fun_prop
  have hLat := latticeInversion ν hμ m
  have hGauss := gaussianCharFun_inversion_drift hσ μ m
  have hsplit : (∫ t : ℝ, driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
      = (∫ t in (-Real.pi)..Real.pi,
            driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
        + ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
            driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)) := by
    rw [← MeasureTheory.integral_add_compl (s := Set.Ioc (-Real.pi) Real.pi)
        measurableSet_Ioc hfint, intervalIntegral.integral_of_le hπ]
  have hccont : Continuous (fun t : ℝ => charFun ν t
      * Complex.exp (-((m : ℂ) * (t : ℂ) * I))) := continuous_charFun.mul (by fun_prop)
  have hIsub : (∫ t in (-Real.pi)..Real.pi,
        (charFun ν t - driftedGaussianCharFun μ σ t) * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
      = (∫ t in (-Real.pi)..Real.pi, charFun ν t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
        - ∫ t in (-Real.pi)..Real.pi,
            driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)) := by
    rw [← intervalIntegral.integral_sub (hccont.intervalIntegrable _ _)
        (hgcont.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    ring
  have hdev : ((ν.real {(m : ℝ)}
        - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
          * Real.exp (-((m : ℝ) - μ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)
      = (1 / (2 * (Real.pi : ℂ)))
          * ((∫ t in (-Real.pi)..Real.pi,
                (charFun ν t - driftedGaussianCharFun μ σ t)
                  * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
              - ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
                  driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I))) := by
    rw [Complex.ofReal_sub, hLat, hGauss, hsplit, hIsub]; ring
  have hnorm_main : ‖∫ t in (-Real.pi)..Real.pi,
        (charFun ν t - driftedGaussianCharFun μ σ t) * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖
      ≤ ∫ t in (-Real.pi)..Real.pi, ‖charFun ν t - driftedGaussianCharFun μ σ t‖ := by
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm hπ) (le_of_eq ?_)
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [norm_mul, hEnorm t, mul_one]
  have hnorm_tail : ‖∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
        driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖
      ≤ (2 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    refine le_trans (le_of_eq ?_) (gaussian_tail_compl_le hσ)
    refine setIntegral_congr_fun (by measurability) (fun t _ => ?_)
    rw [norm_mul, hEnorm t, mul_one, norm_driftedGaussianCharFun μ σ t]
  rw [show |ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
        * Real.exp (-((m : ℝ) - μ) ^ 2 / (2 * σ ^ 2))|
      = ‖((ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
        * Real.exp (-((m : ℝ) - μ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs], hdev, norm_mul,
    show ((1 : ℂ) / (2 * (Real.pi : ℂ))) = (((1 / (2 * Real.pi) : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hpos]
  calc (1 / (2 * Real.pi))
        * ‖(∫ t in (-Real.pi)..Real.pi,
              (charFun ν t - driftedGaussianCharFun μ σ t)
                * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
            - ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
                driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖
      ≤ (1 / (2 * Real.pi)) * (‖∫ t in (-Real.pi)..Real.pi,
              (charFun ν t - driftedGaussianCharFun μ σ t)
                * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖
            + ‖∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
                driftedGaussianCharFun μ σ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (1 / (2 * Real.pi)) * ((∫ t in (-Real.pi)..Real.pi,
              ‖charFun ν t - driftedGaussianCharFun μ σ t‖)
            + (2 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2)) := by
        gcongr
    _ = (1 / (2 * Real.pi)) * (∫ t in (-Real.pi)..Real.pi,
            ‖charFun ν t - driftedGaussianCharFun μ σ t‖)
        + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by ring

/-- **Drifted inversion-distance tail.** *Given the Lee–Yang magnitude `hmag`, for `0 ≤ T ≤ π`:*
`∫_{(T,π]}‖charFun ν t − ĝ_{μ,σ}(t)‖ ≤ (π−T)(exp(−(2/π²)T²W) + exp(−σ²T²/2))`.
The drifted counterpart of `leeYang_distance_tail_le_charFun`; the Gaussian term uses
`‖ĝ_{μ,σ}(t)‖ = e^{−σ²t²/2}` (`norm_driftedGaussianCharFun`), identical to the centered case. -/
theorem leeYang_distance_tail_drift_le_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (μ W σ T : ℝ) (hW : 0 ≤ W) (hσ : 0 ≤ σ) (hT0 : 0 ≤ T) (hTpi : T ≤ Real.pi)
    (hmag : ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi,
      ‖charFun ν t‖ ≤ Real.exp (-(2 / Real.pi ^ 2) * t ^ 2 * W)) :
    ∫ t in Set.Ioc T Real.pi, ‖charFun ν t - driftedGaussianCharFun μ σ t‖
      ≤ (Real.pi - T) * (Real.exp (-(2 / Real.pi ^ 2) * T ^ 2 * W)
          + Real.exp (-(σ ^ 2 / 2) * T ^ 2)) := by
  set f := fun t : ℝ => ‖charFun ν t - driftedGaussianCharFun μ σ t‖ with hf
  have hcont : Continuous f := by
    rw [hf]; exact (continuous_charFun.sub (continuous_driftedGaussianCharFun μ σ)).norm
  set C := Real.exp (-(2 / Real.pi ^ 2) * T ^ 2 * W) + Real.exp (-(σ ^ 2 / 2) * T ^ 2) with hC
  have hbound : ∀ t ∈ Set.Ioc T Real.pi, f t ≤ C := by
    intro t ht
    obtain ⟨hTt, htpi⟩ := ht
    have ht2 : T ^ 2 ≤ t ^ 2 := by nlinarith [hTt, hT0]
    have h0 : (0 : ℝ) < t := by linarith
    have hφ : ‖charFun ν t‖ ≤ Real.exp (-(2 / Real.pi ^ 2) * T ^ 2 * W) := by
      refine (hmag t ⟨h0, htpi⟩).trans ?_
      apply Real.exp_le_exp.mpr
      rw [show -(2 / Real.pi ^ 2) * t ^ 2 * W = -(2 * t ^ 2 * W) / Real.pi ^ 2 by ring,
          show -(2 / Real.pi ^ 2) * T ^ 2 * W = -(2 * T ^ 2 * W) / Real.pi ^ 2 by ring]
      gcongr
    have hg : ‖driftedGaussianCharFun μ σ t‖ ≤ Real.exp (-(σ ^ 2 / 2) * T ^ 2) := by
      rw [norm_driftedGaussianCharFun]
      apply Real.exp_le_exp.mpr
      nlinarith [ht2, sq_nonneg σ]
    calc f t ≤ ‖charFun ν t‖ + ‖driftedGaussianCharFun μ σ t‖ := norm_sub_le _ _
      _ ≤ _ := by rw [hC]; exact add_le_add hφ hg
  have hintf : IntegrableOn f (Set.Ioc T Real.pi) := hcont.integrableOn_Ioc
  have hintC : IntegrableOn (fun _ : ℝ => C) (Set.Ioc T Real.pi) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc ∫ t in Set.Ioc T Real.pi, f t
      ≤ ∫ _t in Set.Ioc T Real.pi, C := setIntegral_mono_on hintf hintC measurableSet_Ioc hbound
    _ = (Real.pi - T) * C := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hTpi, smul_eq_mul]

/-- **Drifted sharp half-line assembly.** *Given the magnitude `hmag` and the (now genuinely cubic,
post-recentering) Gaussian-weighted center envelope `henv`, for `0 < c`, `0 < W`, `0 ≤ T ≤ π`:*
`∫_{(0,π]}‖charFun ν t − ĝ_{μ,σ}(t)‖ ≤ κ/(2c²W) + (π−T)(exp(−(2/π²)T²W) + exp(−σ²T²/2))`.
The center `(0,T]` is `O(1/W)` via `leeYang_center_gaussian_integral_le`; the tail via
`leeYang_distance_tail_drift_le_charFun`. This discharges the `hhalf` of
`leeYang_lclt_pointwise_drift_le`. The cubic `henv` against the *drifted* Gaussian is the only
remaining input (LPRS Lemma 3.11; truthful only after recentering, since the drift cancels). -/
theorem leeYang_sharp_halfline_integral_drift_le_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (μ : ℝ) (κ c W σ T : ℝ) (hc : 0 < c) (hW : 0 < W) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ)
    (hT0 : 0 ≤ T) (hTpi : T ≤ Real.pi)
    (hmag : ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi,
      ‖charFun ν t‖ ≤ Real.exp (-(2 / Real.pi ^ 2) * t ^ 2 * W))
    (henv : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖charFun ν t - driftedGaussianCharFun μ σ t‖ ≤ κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)) :
    ∫ t in Set.Ioc (0 : ℝ) Real.pi, ‖charFun ν t - driftedGaussianCharFun μ σ t‖
      ≤ κ / (2 * c ^ 2 * W)
        + (Real.pi - T) * (Real.exp (-(2 / Real.pi ^ 2) * T ^ 2 * W)
            + Real.exp (-(σ ^ 2 / 2) * T ^ 2)) := by
  set g := fun t : ℝ => ‖charFun ν t - driftedGaussianCharFun μ σ t‖ with hg
  have hcont : Continuous g := by
    rw [hg]; exact (continuous_charFun.sub (continuous_driftedGaussianCharFun μ σ)).norm
  have hintC : IntegrableOn g (Set.Ioc 0 T) := hcont.integrableOn_Ioc
  have hintT : IntegrableOn g (Set.Ioc T Real.pi) := hcont.integrableOn_Ioc
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioc T Real.pi) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => (not_lt.mpr hx1.2) hx2.1
  have hcenter : ∫ t in Set.Ioc (0 : ℝ) T, g t ≤ κ / (2 * c ^ 2 * W) := by
    have henvI : IntegrableOn (fun t => κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2))
        (Set.Ioc 0 T) := (by fun_prop : Continuous _).integrableOn_Ioc
    calc ∫ t in Set.Ioc (0 : ℝ) T, g t
        ≤ ∫ t in Set.Ioc (0 : ℝ) T, (κ * W * t ^ 3 * Real.exp (-(c * W) * t ^ 2)) :=
          setIntegral_mono_on hintC henvI measurableSet_Ioc henv
      _ ≤ κ / (2 * c ^ 2 * W) := leeYang_center_gaussian_integral_le κ c W T hc hW hκ hT0
  rw [← Set.Ioc_union_Ioc_eq_Ioc hT0 hTpi, setIntegral_union hdisj measurableSet_Ioc hintC hintT]
  exact add_le_add hcenter
    (leeYang_distance_tail_drift_le_charFun ν μ W σ T hW.le hσ hT0 hTpi hmag)

/-- **Recentered `[−π,π]` pointwise local-CLT endpoint.** *Given the half-line inversion-distance
bound `∫_{(0,π]}‖charFun ν t − ĝ_{μ,σ}(t)‖ ≤ B`, for integer-supported `ν` with drift `μ`:*
`|ν{m} − σ⁻¹(√2π)⁻¹e^{−(m−μ)²/2σ²}| ≤ (1/π)·B + (σ²π²)⁻¹e^{−σ²π²/2}`.

The drifted counterpart of `leeYang_lclt_pointwise_le`. Evenness of `‖charFun ν t − ĝ_{μ,σ}(t)‖`
survives recentering (`charFun_neg` + `driftedGaussianCharFun_neg`, both giving conjugates), so
`∫_{−π}^{π} = 2∫_0^π`; composing with the drifted M5e endpoint
`latticeMass_sub_driftedGaussian_le` collapses the `1/(2π)·2` to `1/π`. -/
theorem leeYang_lclt_pointwise_drift_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : IsLatticeMeasure ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (B : ℝ) (hB : 0 ≤ B)
    (hhalf : ∫ t in Set.Ioc (0 : ℝ) Real.pi, ‖charFun ν t - driftedGaussianCharFun μ σ t‖ ≤ B)
    (m : ℤ) :
    |ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
        * Real.exp (-((m : ℝ) - μ) ^ 2 / (2 * σ ^ 2))|
      ≤ (1 / Real.pi) * B
        + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
  have hM5e := latticeMass_sub_driftedGaussian_le ν hν μ hσ m
  have heven : ∀ t : ℝ,
      ‖charFun ν (-t) - driftedGaussianCharFun μ σ (-t)‖
        = ‖charFun ν t - driftedGaussianCharFun μ σ t‖ := by
    intro t
    rw [charFun_neg, driftedGaussianCharFun_neg,
      show conj (charFun ν t) - conj (driftedGaussianCharFun μ σ t)
        = conj (charFun ν t - driftedGaussianCharFun μ σ t) from
        (RingHom.map_sub (starRingEnd ℂ) _ _).symm, Complex.norm_conj]
  set g := fun t : ℝ => ‖charFun ν t - driftedGaussianCharFun μ σ t‖ with hg
  have hcont : Continuous g := by
    rw [hg]; exact (continuous_charFun.sub (continuous_driftedGaussianCharFun μ σ)).norm
  have hII0 : IntervalIntegrable g volume (-Real.pi) 0 := hcont.intervalIntegrable _ _
  have hIIπ : IntervalIntegrable g volume 0 Real.pi := hcont.intervalIntegrable _ _
  have hneghalf : ∫ t in (-Real.pi)..0, g t = ∫ t in 0..Real.pi, g t := by
    conv_lhs => rw [show (0 : ℝ) = -(0 : ℝ) from by ring]
    rw [← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr (fun t _ => heven t)
  have hsymm : ∫ t in (-Real.pi)..Real.pi, g t = 2 * ∫ t in 0..Real.pi, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hII0 hIIπ, hneghalf]; ring
  have hπpos : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hhalfII : ∫ t in 0..Real.pi, g t = ∫ t in Set.Ioc (0 : ℝ) Real.pi, g t :=
    intervalIntegral.integral_of_le hπpos
  calc
    |ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
        * Real.exp (-((m : ℝ) - μ) ^ 2 / (2 * σ ^ 2))|
        ≤ (1 / (2 * Real.pi)) * (∫ t in (-Real.pi)..Real.pi, g t)
          + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := hM5e
    _ = (1 / (2 * Real.pi)) * (2 * ∫ t in 0..Real.pi, g t)
          + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by rw [hsymm]
    _ = (1 / Real.pi) * (∫ t in Set.Ioc (0 : ℝ) Real.pi, g t)
          + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
        rw [hhalfII]; ring
    _ ≤ (1 / Real.pi) * B
          + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
        have hπ : 0 ≤ 1 / Real.pi := by positivity
        linarith [mul_le_mul_of_nonneg_left hhalf hπ]

end SteinGate
