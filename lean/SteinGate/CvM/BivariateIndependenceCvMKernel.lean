/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12 spectral kernel: the product Brownian-bridge eigenpairs

**Plan-id:** paper 12 (`preprints/12_bivariate_independence_cvm`), "P12 asymptotic null law",
KL / weighted-χ² slice, first step: the product eigenpairs.

## What this closes

The independence discrepancy kernel is the product of two one-dimensional Brownian-bridge
kernels,
`K((x,y),(x',y')) = (min x x' − x x')(min y y' − y y')`.
For `j,k ≥ 1`, the product sine mode
`e_{j,k}(x,y) = sin(jπx) sin(kπy)`
is an eigenfunction with eigenvalue `1/(π⁴ j² k²)`:

`productBridge_eigen`.

The proof is the one-dimensional eigenpair identity `brownianBridge_eigen_eq` in each
coordinate, followed by `integral_prod_mul` over the unit-square product measure.

## What closed (series)

`bridgeKernel_hasSum` proves the one-dimensional kernel series
`min x x' − x x' = Σ_j (2/(π²j²)) sin(jπx) sin(jπx')`, using Mathlib's `B₂` Fourier series
(`hasSum_one_div_nat_pow_mul_cos`) and `Real.two_mul_sin_mul_sin`.
`productBridgeKernel_hasSum` lifts it to the iterated product-kernel series.

## What remains

The Gaussian `L²`-norm law `‖D‖² = Σ_{j,k} λ_{j,k} Z_{j,k}²` and the `bkrStat`
continuous-mapping limit theorem.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMTightness
import SteinGate.Bootstrap.ClassicalSpectrum
import Mathlib.NumberTheory.ZetaValues

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-- The Brownian-bridge covariance kernel on `[0,1]`. -/
def bridgeKernel (s t : ℝ) : ℝ := min s t - s * t

/-- The sine mode `sin(jπ·)`. -/
noncomputable def sineMode (j : ℕ) (t : ℝ) : ℝ :=
  Real.sin ((j : ℝ) * Real.pi * t)

/-- The product Brownian-bridge kernel on `[0,1]²`. -/
def productBridgeKernel (p q : ℝ × ℝ) : ℝ :=
  bridgeKernel p.1 q.1 * bridgeKernel p.2 q.2

/-- The product sine mode. -/
noncomputable def productSineMode (j k : ℕ) (p : ℝ × ℝ) : ℝ :=
  sineMode j p.1 * sineMode k p.2

/-- A restricted interval integral is the corresponding interval integral. -/
lemma integral_Icc_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ s in Set.Icc (0 : ℝ) 1, f s ∂volume = ∫ s in (0 : ℝ)..1, f s := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]

/-- **The product Brownian-bridge eigenpair.** The product sine mode is an eigenfunction
of the product kernel with eigenvalue `1/(π⁴ j² k²)`. -/
theorem productBridge_eigen (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ p : ℝ × ℝ, productBridgeKernel p (x, y) * productSineMode j k p
        ∂unitSquareMeasure
      = (1 / (Real.pi ^ 2 * (j : ℝ) ^ 2)) * (1 / (Real.pi ^ 2 * (k : ℝ) ^ 2))
          * productSineMode j k (x, y) := by
  rw [unitSquareMeasure]
  have h : (fun p : ℝ × ℝ => productBridgeKernel p (x, y) * productSineMode j k p)
      = fun p : ℝ × ℝ =>
          (bridgeKernel p.1 x * sineMode j p.1) * (bridgeKernel p.2 y * sineMode k p.2) := by
    funext p
    simp [productBridgeKernel, productSineMode]
    ring
  rw [h, integral_prod_mul (f := fun u => bridgeKernel u x * sineMode j u)
    (g := fun v => bridgeKernel v y * sineMode k v)]
  rw [integral_Icc_eq_intervalIntegral (f := fun u => bridgeKernel u x * sineMode j u),
    integral_Icc_eq_intervalIntegral (f := fun v => bridgeKernel v y * sineMode k v)]
  simp only [bridgeKernel, sineMode]
  rw [brownianBridge_eigen_eq j hj hx, brownianBridge_eigen_eq k hk hy]
  simp [productSineMode, sineMode]
  ring

/-- The `B₂` cosine series at `k = 1`, in the form used below. -/
theorem hasSum_cos_two_pi_mul {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 * Real.cos (2 * π * n * t))
      (π ^ 2 * (t ^ 2 - t + 6⁻¹)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) (by norm_num) ht
  have hcoef : (2 * π * (2 * π) / 2 / 2 : ℝ) = π ^ 2 := by ring
  have hpoly : (Polynomial.aeval t) (Polynomial.bernoulli 2) = t ^ 2 - t + 6⁻¹ := by
    simp [Polynomial.bernoulli_def, Finset.sum_range_succ]
    ring
  simpa [hcoef, hpoly, pow_two] using h



/-- The same `B₂` series at a possibly negative argument `a`, using `cos |a| = cos a`. -/
theorem hasSum_cos_pi_mul_abs {a : ℝ} (ha : |a| ≤ 1) :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * π * a))
      (π ^ 2 * ((|a| / 2) ^ 2 - |a| / 2 + 6⁻¹)) := by
  have ht : |a| / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · nlinarith [abs_nonneg a, ha]
  have h := hasSum_cos_two_pi_mul ht
  have harg : ∀ n : ℕ,
      Real.cos (2 * π * (n : ℝ) * (|a| / 2)) = Real.cos ((n : ℝ) * π * a) := by
    intro n
    have h1 : 2 * π * (n : ℝ) * (|a| / 2) = (n : ℝ) * π * |a| := by ring
    have h2 : (n : ℝ) * π * |a| = |(n : ℝ) * π * a| := by
      rw [abs_mul]
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt Real.pi_pos))]
    rw [h1, h2, Real.cos_abs]
  simpa [harg] using h


/-- The difference of the two `B₂` series. -/
theorem hasSum_cos_sub {x x' : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hx' : x' ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 *
        (Real.cos ((n : ℝ) * π * (x - x')) - Real.cos ((n : ℝ) * π * (x + x'))))
      (π ^ 2 * (((|x - x'| / 2) ^ 2 - |x - x'| / 2)
        - (((x + x') / 2) ^ 2 - (x + x') / 2))) := by
  have h1 := hasSum_cos_pi_mul_abs (a := x - x') (by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2])
  have ht : (x + x') / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  have h2 := hasSum_cos_two_pi_mul ht
  have h2arg : ∀ n : ℕ,
      Real.cos (2 * π * (n : ℝ) * ((x + x') / 2))
        = Real.cos ((n : ℝ) * π * (x + x')) := by
    intro n
    congr 1
    ring
  have h2' : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 *
        Real.cos ((n : ℝ) * π * (x + x')))
      (π ^ 2 * (((x + x') / 2) ^ 2 - (x + x') / 2 + 6⁻¹)) := by
    simpa [h2arg] using h2
  have hsub := h1.sub h2'
  have hterm : ∀ n : ℕ,
      ((n : ℝ) ^ 2)⁻¹ * Real.cos ((n : ℝ) * π * (x - x'))
        - ((n : ℝ) ^ 2)⁻¹ * Real.cos ((n : ℝ) * π * (x + x'))
      = ((n : ℝ) ^ 2)⁻¹ *
          (Real.cos ((n : ℝ) * π * (x - x')) - Real.cos ((n : ℝ) * π * (x + x'))) := by
    intro n
    ring
  have halg : π ^ 2 * ((|x - x'| / 2) ^ 2 - |x - x'| / 2 + 6⁻¹)
        - π ^ 2 * (((x + x') / 2) ^ 2 - (x + x') / 2 + 6⁻¹)
      = π ^ 2 * (((|x - x'| / 2) ^ 2 - |x - x'| / 2)
        - (((x + x') / 2) ^ 2 - (x + x') / 2)) := by
    ring
  simpa [hterm, halg] using hsub

/-- **The Brownian-bridge kernel series.** -/
theorem bridgeKernel_hasSum {x x' : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hx' : x' ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => 2 / (π ^ 2 * (j : ℝ) ^ 2)
        * Real.sin ((j : ℝ) * π * x) * Real.sin ((j : ℝ) * π * x'))
      (min x x' - x * x') := by
  have h := hasSum_cos_sub hx hx'
  have hcos : ∀ n : ℕ,
      Real.cos ((n : ℝ) * π * (x - x')) - Real.cos ((n : ℝ) * π * (x + x'))
        = 2 * Real.sin ((n : ℝ) * π * x) * Real.sin ((n : ℝ) * π * x') := by
    intro n
    have h1 : (n : ℝ) * π * (x - x') = (n : ℝ) * π * x - (n : ℝ) * π * x' := by ring
    have h2 : (n : ℝ) * π * (x + x') = (n : ℝ) * π * x + (n : ℝ) * π * x' := by ring
    rw [h1, h2, ← Real.two_mul_sin_mul_sin]
  have hterm : ∀ n : ℕ,
      ((n : ℝ) ^ 2)⁻¹ *
          (Real.cos ((n : ℝ) * π * (x - x')) - Real.cos ((n : ℝ) * π * (x + x')))
        = 2 * ((n : ℝ) ^ 2)⁻¹
            * Real.sin ((n : ℝ) * π * x) * Real.sin ((n : ℝ) * π * x') := by
    intro n
    rw [hcos]
    ring
  have h' := h.mul_left (1 / π ^ 2)
  have hterm' : ∀ n : ℕ,
      ((π : ℝ) ^ 2)⁻¹ * (((n : ℝ) ^ 2)⁻¹ *
          (Real.cos ((n : ℝ) * π * (x - x')) - Real.cos ((n : ℝ) * π * (x + x'))))
        = 2 / (π ^ 2 * (n : ℝ) ^ 2)
            * Real.sin ((n : ℝ) * π * x) * Real.sin ((n : ℝ) * π * x') := by
    intro n
    rw [hterm]
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp [Real.pi_ne_zero, hn']
  have halg : ((|x - x'| / 2) ^ 2 - |x - x'| / 2)
        - (((x + x') / 2) ^ 2 - (x + x') / 2)
      = min x x' - x * x' := by
    rcases le_total x x' with hle | hle
    · rw [abs_of_nonpos (by linarith : x - x' ≤ 0), min_eq_left hle]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - x'), min_eq_right hle]
      ring
  simpa [hterm', halg] using h'


/-- **The product Brownian-bridge kernel series**, in iterated form. The product kernel is
the iterated sine series with weights `1/(π⁴ j² k²)`. -/
theorem productBridgeKernel_hasSum {x y x' y' : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => ∑' k : ℕ,
        (2 / (π ^ 2 * (j : ℝ) ^ 2)
            * Real.sin ((j : ℝ) * π * x) * Real.sin ((j : ℝ) * π * x'))
          * (2 / (π ^ 2 * (k : ℝ) ^ 2)
            * Real.sin ((k : ℝ) * π * y) * Real.sin ((k : ℝ) * π * y')))
      (bridgeKernel x x' * bridgeKernel y y') := by
  have h1 := bridgeKernel_hasSum hx hx'
  have h2 := bridgeKernel_hasSum hy hy'
  have hinner : ∀ j : ℕ,
      HasSum (fun k : ℕ =>
        (2 / (π ^ 2 * (j : ℝ) ^ 2)
            * Real.sin ((j : ℝ) * π * x) * Real.sin ((j : ℝ) * π * x'))
          * (2 / (π ^ 2 * (k : ℝ) ^ 2)
            * Real.sin ((k : ℝ) * π * y) * Real.sin ((k : ℝ) * π * y')))
        ((2 / (π ^ 2 * (j : ℝ) ^ 2)
            * Real.sin ((j : ℝ) * π * x) * Real.sin ((j : ℝ) * π * x'))
          * bridgeKernel y y') :=
    fun j => h2.mul_left _
  have houter : HasSum (fun j : ℕ =>
      (2 / (π ^ 2 * (j : ℝ) ^ 2)
          * Real.sin ((j : ℝ) * π * x) * Real.sin ((j : ℝ) * π * x'))
        * bridgeKernel y y')
      (bridgeKernel x x' * bridgeKernel y y') :=
    h1.mul_right _
  have hfun : (fun j : ℕ => ∑' k : ℕ,
        (2 / (π ^ 2 * (j : ℝ) ^ 2)
            * Real.sin ((j : ℝ) * π * x) * Real.sin ((j : ℝ) * π * x'))
          * (2 / (π ^ 2 * (k : ℝ) ^ 2)
            * Real.sin ((k : ℝ) * π * y) * Real.sin ((k : ℝ) * π * y')))
      = fun j : ℕ => (2 / (π ^ 2 * (j : ℝ) ^ 2)
          * Real.sin ((j : ℝ) * π * x) * Real.sin ((j : ℝ) * π * x'))
        * bridgeKernel y y' := by
    funext j
    exact (hinner j).tsum_eq
  rw [hfun]
  exact houter

end SteinGate