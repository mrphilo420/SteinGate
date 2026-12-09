/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Gaussian tail enclosure: computable rational two-sided bounds for `P(r ≤ |Z|)`

Ledger item 12.21c, numerical-quality repair.  The d=2 tail certificate
(`D2CellMassCertificate12`) was vacuous because its per-cell density bounds are
not normalized.  This module supplies the missing ingredient: a certified,
*computable* rational enclosure of the two-sided Gaussian tail

```
gaussTailAbs r = (gaussianReal 0 1).real {x : ℝ | r ≤ |x|}
```

which is tight enough to replace the rectangle-rule cell masses.

## Contents

- §0 `gaussTailAbs`, `gaussTailAbs_eq`: the measure bridge
  `gaussTailAbs r = 2 ∫_{Ici r} gaussianPDFReal 0 1`.
- §1 `expAltRem`: the alternating remainder of `exp(-u)` with the sign and
  absolute-value bounds, proved from the integral recursion
  `E_{N+1} = -∫_0^u E_N` (FTC), not from `Real.exp_bound`.
- §2 `taylorJ`/`taylorE` and `integral_exp_neg_sq_half_bounds`: the Taylor
  bracket `Σ - E ≤ ∫_0^r exp(-t²/2) dt ≤ Σ + E` at order `N`.
- §3 `taylorJQ`/`taylorEQ` (rational, computable) and `gaussTail_bounds_A`:
  the Regime A enclosure for `0 ≤ r` through `gaussTailAbs r = 1 - 2cJ(r)`.
- §4 `tail_IBP`, `tail_upper`, `tail_lower`: the integration-by-parts bounds
  `exp(-r²/2)(1/r - 1/r³) ≤ ∫_r^∞ exp(-t²/2) dt ≤ exp(-r²/2)/r`.

## Roadmap

- ✔ §0 measure bridge.
- ✔ §1 alternating remainder (`expAltRem_sign`, `expAltRem_abs_le`).
- ✔ §2 Taylor bracket for `J(r)`.
- ✔ §3 Regime A enclosure (`gaussTail_bounds_A`).
- ✔ §4 Regime B IBP bounds (`tail_upper`, `tail_lower`).
- ⏳ §5 Bernoulli exponential bounds + piecewise `tailLo`/`tailHi` + cell lemma.
-/
import SteinGate.Numerics.GaussianIntervalMass

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate



/-- The two-sided absolute Gaussian tail `P(r ≤ |Z|)`. -/
noncomputable def gaussTailAbs (r : ℝ) : ℝ :=
  (gaussianReal 0 1).real {x : ℝ | r ≤ |x|}

theorem gaussTailAbs_eq (r : ℝ) (hr : 0 ≤ r) :
    gaussTailAbs r = 2 * ∫ x in Set.Ici r, gaussianPDFReal 0 1 x := by
  haveI : NullSingletonClass (gaussianReal (0:ℝ) 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hset : {x : ℝ | r ≤ |x|} = Set.Ici r ∪ Set.Iic (-r) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic]
    constructor
    · intro h
      rcases le_or_gt 0 x with hx | hx
      · left
        rwa [abs_of_nonneg hx] at h
      · right
        rw [abs_of_neg hx] at h
        linarith
    · intro h
      rcases h with h | h
      · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x)]
        exact h
      · rw [abs_of_nonpos (by linarith : x ≤ 0)]
        linarith
  have hdisj : (gaussianReal (0:ℝ) 1) (Set.Ici r ∩ Set.Iic (-r)) = 0 := by
    have hsub : Set.Ici r ∩ Set.Iic (-r) ⊆ ({0} : Set ℝ) := by
      intro x hx
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_singleton_iff] at hx
      exact le_antisymm (by linarith [hx.2, hr]) (by linarith [hx, hr])
    exact measure_mono_null hsub (measure_singleton 0)
  have hneg : (gaussianReal (0:ℝ) 1).real (Set.Iic (-r))
      = (gaussianReal (0:ℝ) 1).real (Set.Ici r) := by
    have hm : (gaussianReal (0:ℝ) 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := (1:ℝ≥0))
    calc (gaussianReal (0:ℝ) 1).real (Set.Iic (-r))
        = ((gaussianReal (0:ℝ) 1).map (fun x : ℝ => -x)).real (Set.Iic (-r) : Set ℝ) := by
            rw [hm]
      _ = (gaussianReal (0:ℝ) 1).real ((fun x : ℝ => -x) ⁻¹' Set.Iic (-r)) := by
            unfold Measure.real
            rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
      _ = (gaussianReal (0:ℝ) 1).real (Set.Ici r) := by
            rw [show ((fun x : ℝ => -x) ⁻¹' Set.Iic (-r)) = Set.Ici r from by
              ext x
              simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
              constructor <;> intro h <;> linarith]
  have hbridge : (gaussianReal (0:ℝ) 1).real (Set.Ici r)
      = ∫ x in Set.Ici r, gaussianPDFReal 0 1 x := by
    have hnn : 0 ≤ ∫ x in Set.Ici r, gaussianPDFReal 0 1 x :=
      setIntegral_nonneg measurableSet_Ici (fun x _ => gaussianPDFReal_nonneg 0 1 x)
    unfold Measure.real
    rw [gaussianReal_apply_eq_integral 0 (by norm_num) (Set.Ici r), ENNReal.toReal_ofReal hnn]
  calc gaussTailAbs r
      = (gaussianReal (0:ℝ) 1).real (Set.Ici r ∪ Set.Iic (-r)) := by
        rw [gaussTailAbs, hset]
    _ = (gaussianReal (0:ℝ) 1).real (Set.Ici r) + (gaussianReal (0:ℝ) 1).real (Set.Iic (-r)) := by
        rw [measureReal_union₀ (by measurability) hdisj]
    _ = 2 * ∫ x in Set.Ici r, gaussianPDFReal 0 1 x := by
        rw [hneg, hbridge]; ring




/-- The alternating remainder `exp(-u) - Σ_{m<N} (-u)^m / m!`. -/
noncomputable def expAltRem (N : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u) - ∑ m ∈ Finset.range N, (-u)^m / (Nat.factorial m : ℝ)

theorem continuous_expAltRem (N : ℕ) : Continuous (expAltRem N) := by
  unfold expAltRem
  fun_prop

theorem fun_sum_eq (N : ℕ) :
    (∑ m ∈ Finset.range N, fun v : ℝ => (-v)^m / (Nat.factorial m : ℝ))
      = fun v : ℝ => ∑ m ∈ Finset.range N, (-v)^m / (Nat.factorial m : ℝ) := by
  funext v
  simp [Finset.sum_apply]

theorem hasDerivAt_expSum_succ (N : ℕ) (u : ℝ) :
    HasDerivAt (∑ m ∈ Finset.range (N+1), fun v : ℝ => (-v)^m / (Nat.factorial m : ℝ))
      (-(∑ m ∈ Finset.range N, (-u)^m / (Nat.factorial m : ℝ))) u := by
  have h : ∀ m ∈ Finset.range (N+1),
      HasDerivAt (fun v : ℝ => (-v)^m / (Nat.factorial m : ℝ))
        ((m : ℝ) * (-u)^(m-1) * (-1) / (Nat.factorial m : ℝ)) u := by
    intro m hm
    have hfun : ((Neg.neg : ℝ → ℝ) ^ m) = fun v : ℝ => (-v)^m := by
      funext v
      simp [Pi.pow_apply]
    have h1 : HasDerivAt (fun v : ℝ => (-v)^m) ((m : ℝ) * (-u)^(m-1) * (-1)) u := by
      have hh := (hasDerivAt_neg u).pow m
      rw [hfun] at hh
      simpa only [mul_neg, mul_one] using hh
    exact h1.div_const _
  have hsum := HasDerivAt.sum h
  have hderiv : (∑ m ∈ Finset.range (N+1),
        ((m : ℝ) * (-u)^(m-1) * (-1) / (Nat.factorial m : ℝ)))
      = -(∑ m ∈ Finset.range N, (-u)^m / (Nat.factorial m : ℝ)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hfac : (Nat.factorial (m+1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, Nat.add_sub_cancel]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ hm1]
    rw [mul_neg, mul_one, neg_div]
  rw [hderiv] at hsum
  exact hsum

theorem expAltRem_succ (N : ℕ) (u : ℝ) :
    expAltRem (N+1) u = expAltRem N u - (-u)^N / (Nat.factorial N : ℝ) := by
  unfold expAltRem
  rw [Finset.sum_range_succ]
  ring

theorem expAltRem_succ_zero : ∀ N : ℕ, expAltRem (N+1) 0 = 0
  | 0 => by norm_num [expAltRem]
  | N+1 => by
      rw [expAltRem_succ, expAltRem_succ_zero N]
      rw [neg_zero, zero_pow (Nat.succ_ne_zero N), zero_div, sub_zero]

theorem expAltRem_succ_eq_integral (N : ℕ) (u : ℝ) :
    expAltRem (N+1) u = -∫ s in (0:ℝ)..u, expAltRem N s := by
  have hderiv : ∀ x ∈ Set.uIcc 0 u,
      HasDerivAt (expAltRem (N+1)) (-(expAltRem N x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-x)) x := by
      have hh := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      simpa only [Function.comp_def, mul_neg, mul_one] using hh
    have h2 := hasDerivAt_expSum_succ N x
    rw [fun_sum_eq] at h2
    have h3 := h1.sub h2
    have hder : (-Real.exp (-x) - (-(∑ m ∈ Finset.range N, (-x)^m / (Nat.factorial m : ℝ))))
        = -(expAltRem N x) := by
      simp only [expAltRem]
      ring
    rw [hder] at h3
    exact h3
  have hint : IntervalIntegrable (fun x => -(expAltRem N x)) volume 0 u :=
    (continuous_expAltRem N).neg.intervalIntegrable 0 u
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [expAltRem_succ_zero, sub_zero] at h
  rw [← h, intervalIntegral.integral_neg]

theorem expAltRem_sign (N : ℕ) : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ (-1)^N * expAltRem N u := by
  induction N with
  | zero =>
    intro u hu
    simp only [expAltRem, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul]
    exact (Real.exp_pos (-u)).le
  | succ N ih =>
    intro u hu
    rw [expAltRem_succ_eq_integral, pow_succ]
    have h : (-1 : ℝ)^N * (-1) * (-(∫ s in (0:ℝ)..u, expAltRem N s))
        = ∫ s in (0:ℝ)..u, (-1)^N * expAltRem N s := by
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [h]
    exact intervalIntegral.integral_nonneg hu (fun s hs => ih hs.1)

theorem expAltRem_abs_le (N : ℕ) : ∀ {u : ℝ}, 0 ≤ u → |expAltRem N u| ≤ u^N / (Nat.factorial N : ℝ) := by
  induction N with
  | zero =>
    intro u hu
    simp only [expAltRem, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ N ih =>
    intro u hu
    rw [expAltRem_succ_eq_integral, abs_neg]
    calc |∫ s in (0:ℝ)..u, expAltRem N s|
        ≤ ∫ s in (0:ℝ)..u, |expAltRem N s| :=
          intervalIntegral.abs_integral_le_integral_abs hu
      _ ≤ ∫ s in (0:ℝ)..u, s^N / (Nat.factorial N : ℝ) := by
          apply intervalIntegral.integral_mono_on hu
          · exact (continuous_expAltRem N).abs.intervalIntegrable 0 u
          · exact ((continuous_id.pow N).div_const (Nat.factorial N : ℝ)).intervalIntegrable 0 u
          · intro s hs
            exact ih hs.1
      _ = u^(N+1) / (Nat.factorial (N+1) : ℝ) := by
          rw [intervalIntegral.integral_div, integral_pow]
          rw [show ((0:ℝ))^(N+1) = 0 from zero_pow (Nat.succ_ne_zero N), sub_zero]
          rw [Nat.factorial_succ]
          push_cast
          field_simp <;> ring


/-- The Taylor polynomial of `J(r) = ∫_0^r exp(-t²/2) dt`. -/
noncomputable def taylorJ (N : ℕ) (r : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N,
    (-1)^m * r^(2*m+1) / (2^m * (Nat.factorial m : ℝ) * (2*m+1 : ℝ))

/-- The Taylor remainder majorant of `J(r)`. -/
noncomputable def taylorE (N : ℕ) (r : ℝ) : ℝ :=
  r^(2*N+1) / (2^N * (Nat.factorial N : ℝ) * (2*N+1 : ℝ))

theorem integral_term (m : ℕ) (r : ℝ) :
    ∫ t in (0:ℝ)..r, (-(t^2/2))^m / (Nat.factorial m : ℝ)
      = (-1)^m * r^(2*m+1) / (2^m * (Nat.factorial m : ℝ) * (2*m+1 : ℝ)) := by
  have hpt : ∀ t : ℝ, (-(t^2/2))^m / (Nat.factorial m : ℝ)
      = ((-1)^m / (2^m * (Nat.factorial m : ℝ))) * t^(2*m) := by
    intro t
    have h1 : (-(t^2/2) : ℝ) = (-1) * (t^2/2) := by ring
    rw [h1, mul_pow, div_pow]
    rw [show (t^2)^m = t^(2*m) by rw [pow_mul]]
    ring
  rw [show (fun t : ℝ => (-(t^2/2))^m / (Nat.factorial m : ℝ))
      = (fun t : ℝ => ((-1)^m / (2^m * (Nat.factorial m : ℝ))) * t^(2*m)) from funext hpt]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [show ((0:ℝ))^(2*m+1) = 0 from zero_pow (by omega), sub_zero]
  push_cast
  field_simp
  try ring

theorem continuous_taylorTerm (N : ℕ) :
    Continuous (fun t : ℝ => ∑ m ∈ Finset.range N, (-(t^2/2))^m / (Nat.factorial m : ℝ)) := by
  apply continuous_finsetSum
  intro m hm
  fun_prop

theorem integral_exp_neg_sq_half_eq (N : ℕ) (r : ℝ) :
    ∫ t in (0:ℝ)..r, Real.exp (-(t^2)/2)
      = taylorJ N r + ∫ t in (0:ℝ)..r, expAltRem N (t^2/2) := by
  have hsplit : ∀ t : ℝ, Real.exp (-(t^2)/2)
      = (∑ m ∈ Finset.range N, (-(t^2/2))^m / (Nat.factorial m : ℝ)) + expAltRem N (t^2/2) := by
    intro t
    simp only [expAltRem]
    ring
  have hcontS := continuous_taylorTerm N
  have hcontR : Continuous (fun t : ℝ => expAltRem N (t^2/2)) :=
    (continuous_expAltRem N).comp (by fun_prop)
  calc ∫ t in (0:ℝ)..r, Real.exp (-(t^2)/2)
      = ∫ t in (0:ℝ)..r, ((∑ m ∈ Finset.range N, (-(t^2/2))^m / (Nat.factorial m : ℝ))
          + expAltRem N (t^2/2)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hsplit t
    _ = (∫ t in (0:ℝ)..r, ∑ m ∈ Finset.range N, (-(t^2/2))^m / (Nat.factorial m : ℝ))
          + ∫ t in (0:ℝ)..r, expAltRem N (t^2/2) := by
        rw [intervalIntegral.integral_add (hcontS.intervalIntegrable 0 r)
          (hcontR.intervalIntegrable 0 r)]
    _ = taylorJ N r + ∫ t in (0:ℝ)..r, expAltRem N (t^2/2) := by
        congr 1
        rw [intervalIntegral.integral_finsetSum]
        · exact Finset.sum_congr rfl (fun m hm => integral_term m r)
        · intro m hm
          exact (by fun_prop : Continuous (fun t : ℝ => (-(t^2/2))^m / (Nat.factorial m : ℝ))).intervalIntegrable 0 r

theorem integral_expAltRem_le (N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    |∫ t in (0:ℝ)..r, expAltRem N (t^2/2)| ≤ taylorE N r := by
  have hcontR : Continuous (fun t : ℝ => expAltRem N (t^2/2)) :=
    (continuous_expAltRem N).comp (by fun_prop)
  have hcontP : Continuous (fun t : ℝ => (t^2/2)^N / (Nat.factorial N : ℝ)) := by fun_prop
  calc |∫ t in (0:ℝ)..r, expAltRem N (t^2/2)|
      ≤ ∫ t in (0:ℝ)..r, |expAltRem N (t^2/2)| :=
        intervalIntegral.abs_integral_le_integral_abs hr
    _ ≤ ∫ t in (0:ℝ)..r, (t^2/2)^N / (Nat.factorial N : ℝ) := by
        apply intervalIntegral.integral_mono_on hr
        · exact hcontR.abs.intervalIntegrable 0 r
        · exact hcontP.intervalIntegrable 0 r
        · intro t ht
          exact expAltRem_abs_le N (by positivity)
    _ = taylorE N r := by
        have hpt : ∀ t : ℝ, (t^2/2)^N / (Nat.factorial N : ℝ)
            = ((1:ℝ) / (2^N * (Nat.factorial N : ℝ))) * t^(2*N) := by
          intro t
          rw [div_pow]
          rw [show (t^2)^N = t^(2*N) by rw [pow_mul]]
          ring
        rw [show (fun t : ℝ => (t^2/2)^N / (Nat.factorial N : ℝ))
            = (fun t : ℝ => ((1:ℝ) / (2^N * (Nat.factorial N : ℝ))) * t^(2*N)) from funext hpt]
        rw [intervalIntegral.integral_const_mul, integral_pow]
        rw [show ((0:ℝ))^(2*N+1) = 0 from zero_pow (by omega), sub_zero]
        simp only [taylorE]
        push_cast
        field_simp
        try ring

theorem integral_exp_neg_sq_half_bounds (N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    taylorJ N r - taylorE N r ≤ ∫ t in (0:ℝ)..r, Real.exp (-(t^2)/2)
      ∧ ∫ t in (0:ℝ)..r, Real.exp (-(t^2)/2) ≤ taylorJ N r + taylorE N r := by
  have heq := integral_exp_neg_sq_half_eq N r
  have hle := integral_expAltRem_le N r hr
  constructor
  · rw [heq]
    linarith [neg_abs_le (∫ t in (0:ℝ)..r, expAltRem N (t^2/2))]
  · rw [heq]
    linarith [le_abs_self (∫ t in (0:ℝ)..r, expAltRem N (t^2/2))]



/-! ## Regime A: the Taylor bound for `0 ≤ r ≤ 4` -/

/-- Rational Taylor polynomial of `J(r) = ∫_0^r exp(-t²/2) dt`. -/
def taylorJQ (N : ℕ) (r : ℚ) : ℚ :=
  ∑ m ∈ Finset.range N,
    (-1)^m * r^(2*m+1) / (2^m * (Nat.factorial m : ℚ) * (2*m+1 : ℚ))

/-- Rational Taylor remainder majorant. -/
def taylorEQ (N : ℕ) (r : ℚ) : ℚ :=
  r^(2*N+1) / (2^N * (Nat.factorial N : ℚ) * (2*N+1 : ℚ))

theorem taylorJQ_cast (N : ℕ) (r : ℚ) :
    ((taylorJQ N r : ℚ) : ℝ) = taylorJ N (r : ℝ) := by
  unfold taylorJQ taylorJ
  push_cast
  rfl

theorem taylorEQ_cast (N : ℕ) (r : ℚ) :
    ((taylorEQ N r : ℚ) : ℝ) = taylorE N (r : ℝ) := by
  unfold taylorEQ taylorE
  push_cast
  rfl

theorem integral_exp_neg_sq_half_Ioi :
    ∫ x in Set.Ioi (0:ℝ), Real.exp (-(x^2)/2) = Real.sqrt (2*π) / 2 := by
  have h := integral_gaussian_Ioi (1/2 : ℝ)
  rw [show (∫ x in Set.Ioi (0:ℝ), Real.exp (-(x^2)/2))
      = ∫ x in Set.Ioi (0:ℝ), Real.exp (-(1/2 : ℝ) * x^2) from by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact congrArg Real.exp (by ring)]
  rw [h]
  congr 1
  rw [show π / (1/2 : ℝ) = 2*π by ring]

theorem integral_exp_neg_sq_half_Ici :
    ∫ x in Set.Ici (0:ℝ), Real.exp (-(x^2)/2) = Real.sqrt (2*π) / 2 := by
  rw [integral_Ici_eq_integral_Ioi' (by simp : volume ({0} : Set ℝ) = 0)]
  exact integral_exp_neg_sq_half_Ioi

/-- **The tail as `1 - 2 c J(r)`.** -/
theorem gaussTailAbs_eq_sub_J (r : ℝ) (hr : 0 ≤ r) :
    gaussTailAbs r = 1 - 2 * (Real.sqrt (2*π))⁻¹ * ∫ t in (0:ℝ)..r, Real.exp (-(t^2)/2) := by
  rw [gaussTailAbs_eq r hr]
  have hdens : ∀ x : ℝ, gaussianPDFReal 0 1 x = (Real.sqrt (2*π))⁻¹ * Real.exp (-(x^2)/2) := by
    intro x
    rw [gaussianPDFReal_def]
    norm_num
  have h1 : ∫ x in Set.Ici r, gaussianPDFReal 0 1 x
      = (Real.sqrt (2*π))⁻¹ * ∫ x in Set.Ici r, Real.exp (-(x^2)/2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    exact hdens x
  rw [h1]
  have hsplit : ∫ x in Set.Ici r, Real.exp (-(x^2)/2)
      = Real.sqrt (2*π)/2 - ∫ t in (0:ℝ)..r, Real.exp (-(t^2)/2) := by
    have hint : IntegrableOn (fun x : ℝ => Real.exp (-(x^2)/2)) (Set.Ici (0:ℝ)) := by
      have h : Integrable (fun x : ℝ => Real.exp (-(1/2 : ℝ) * x^2)) :=
        integrable_exp_neg_mul_sq (by norm_num)
      exact (h.congr (Filter.Eventually.of_forall (fun x => congrArg Real.exp (by ring)))).integrableOn
    have hsub := intervalIntegral.integral_Ici_sub_Ici'
      (f := fun x : ℝ => Real.exp (-(x^2)/2)) (a := 0) (b := r) hint
      (hint.mono_set (Set.Ici_subset_Ici.mpr hr))
    rw [integral_exp_neg_sq_half_Ici] at hsub
    linarith
  rw [hsplit]
  have hc : (Real.sqrt (2*π))⁻¹ * Real.sqrt (2*π) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc2 : 2 * ((Real.sqrt (2*π))⁻¹ * (Real.sqrt (2*π)/2)) = 1 := by
    rw [show (Real.sqrt (2*π))⁻¹ * (Real.sqrt (2*π)/2)
        = ((Real.sqrt (2*π))⁻¹ * Real.sqrt (2*π))/2 by ring]
    rw [hc]; ring
  calc 2 * ((Real.sqrt (2*π))⁻¹ * (Real.sqrt (2*π)/2 - ∫ t in (0:ℝ)..r, Real.exp (-(t^2)/2)))
      = 2 * ((Real.sqrt (2*π))⁻¹ * (Real.sqrt (2*π)/2))
          - 2 * ((Real.sqrt (2*π))⁻¹ * ∫ t in (0:ℝ)..r, Real.exp (-(t^2)/2)) := by ring
    _ = 1 - 2 * (Real.sqrt (2*π))⁻¹ * ∫ t in (0:ℝ)..r, Real.exp (-(t^2)/2) := by
        rw [hc2]
        ring

/-- **Regime A: the two-sided tail bracket for rational `0 ≤ r`**, Taylor order 48. -/
theorem gaussTail_bounds_A (r : ℚ) (hr0 : 0 ≤ r) :
    ((1 - 2 * invSqrtTwoPiHi * (taylorJQ 48 r + taylorEQ 48 r) : ℚ) : ℝ) ≤ gaussTailAbs (r : ℝ)
      ∧ gaussTailAbs (r : ℝ) ≤
          ((1 - 2 * invSqrtTwoPiLo * (taylorJQ 48 r - taylorEQ 48 r) : ℚ) : ℝ) := by
  have hr0R : (0:ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  obtain ⟨hJlo, hJhi⟩ := integral_exp_neg_sq_half_bounds 48 (r : ℝ) hr0R
  have hJnn : 0 ≤ ∫ t in (0:ℝ)..(r:ℝ), Real.exp (-(t^2)/2) :=
    intervalIntegral.integral_nonneg hr0R (fun t ht => (Real.exp_pos _).le)
  have hcLo := invSqrtTwoPiLo_le
  have hcHi := le_invSqrtTwoPiHi
  have hcLo0 : (0:ℝ) ≤ (invSqrtTwoPiLo : ℝ) := by norm_num [invSqrtTwoPiLo]
  have hcHi0 : (0:ℝ) ≤ (invSqrtTwoPiHi : ℝ) := by norm_num [invSqrtTwoPiHi]
  have hJhi0 : 0 ≤ taylorJ 48 (r : ℝ) + taylorE 48 (r : ℝ) := le_trans hJnn hJhi
  constructor
  · rw [gaussTailAbs_eq_sub_J (r : ℝ) hr0R]
    have h1 : (Real.sqrt (2*π))⁻¹ * ∫ t in (0:ℝ)..(r:ℝ), Real.exp (-(t^2)/2)
        ≤ (invSqrtTwoPiHi : ℝ) * (taylorJ 48 (r : ℝ) + taylorE 48 (r : ℝ)) :=
      (mul_le_mul_of_nonneg_right hcHi hJnn).trans
        (mul_le_mul_of_nonneg_left hJhi hcHi0)
    have hcast : ((1 - 2 * invSqrtTwoPiHi * (taylorJQ 48 r + taylorEQ 48 r) : ℚ) : ℝ)
        = 1 - 2 * (invSqrtTwoPiHi : ℝ) * (taylorJ 48 (r : ℝ) + taylorE 48 (r : ℝ)) := by
      push_cast
      rw [taylorJQ_cast, taylorEQ_cast]
    rw [hcast]
    linarith
  · rw [gaussTailAbs_eq_sub_J (r : ℝ) hr0R]
    have h1 : (invSqrtTwoPiLo : ℝ) * (taylorJ 48 (r : ℝ) - taylorE 48 (r : ℝ))
        ≤ (Real.sqrt (2*π))⁻¹ * ∫ t in (0:ℝ)..(r:ℝ), Real.exp (-(t^2)/2) :=
      (mul_le_mul_of_nonneg_left hJlo hcLo0).trans
        (mul_le_mul_of_nonneg_right hcLo hJnn)
    have hcast : ((1 - 2 * invSqrtTwoPiLo * (taylorJQ 48 r - taylorEQ 48 r) : ℚ) : ℝ)
        = 1 - 2 * (invSqrtTwoPiLo : ℝ) * (taylorJ 48 (r : ℝ) - taylorE 48 (r : ℝ)) := by
      push_cast
      rw [taylorJQ_cast, taylorEQ_cast]
    rw [hcast]
    linarith



/-! ## Regime B: integration by parts and the Bernoulli exponential bounds -/

theorem tail_IBP (r : ℝ) (hr : 0 < r) :
    ∫ t in Set.Ioi r, Real.exp (-(t^2)/2)
      = Real.exp (-(r^2)/2)/r - ∫ t in Set.Ioi r, Real.exp (-(t^2)/2)/t^2 := by
  have hr0 : 0 ≤ r := hr.le
  have h_exp_int : IntegrableOn (fun t : ℝ => Real.exp (-(t^2)/2))
      (Set.Ioi r) volume := by
    have h : Integrable (fun t : ℝ => Real.exp (-(1/2 : ℝ) * t^2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    exact (h.congr (Filter.Eventually.of_forall (fun t => congrArg Real.exp (by ring)))).integrableOn
  have h_u : ∀ x ∈ Set.Ioi r, HasDerivAt (fun t : ℝ => (1:ℝ)/t) (-(1/x^2)) x := by
    intro x hx
    have hx' : r < x := hx
    have hx0 : x ≠ 0 := by linarith
    have h := hasDerivAt_inv hx0
    simpa [one_div] using h
  have h_v : ∀ x ∈ Set.Ioi r,
      HasDerivAt (fun t : ℝ => -Real.exp (-(t^2)/2)) (x * Real.exp (-(x^2)/2)) x := by
    intro x hx
    have hinner : HasDerivAt (fun t : ℝ => -(t^2)/2) (-x) x := by
      have hp : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
        simpa [mul_comm] using hasDerivAt_pow 2 x
      have h2 := hp.const_mul (-(1/2) : ℝ)
      have hfun : (fun t : ℝ => -(t^2)/2) = (fun t : ℝ => (-(1/2) : ℝ) * t^2) := by
        funext y; ring
      rw [hfun]
      have hder : (-(1/2 : ℝ) * (2*x)) = -x := by ring
      rw [hder] at h2
      exact h2
    have hexp := (Real.hasDerivAt_exp (-(x^2)/2)).comp x hinner
    have hneg := hexp.neg
    have hfun : (fun t : ℝ => -Real.exp (-(t^2)/2))
        = -(Real.exp ∘ fun t : ℝ => -(t^2)/2) := by
      funext y; rfl
    rw [hfun]
    have hder : (-(Real.exp (-(x^2)/2) * -x) : ℝ) = x * Real.exp (-(x^2)/2) := by ring
    rw [hder] at hneg
    exact hneg
  have h_int2 : IntegrableOn (fun t : ℝ => Real.exp (-(t^2)/2)/t^2) (Set.Ioi r) volume := by
    have hb : IntegrableOn (fun t : ℝ => (1/r^2) * Real.exp (-(t^2)/2)) (Set.Ioi r) volume :=
      h_exp_int.const_mul _
    refine hb.mono' ?_ ?_
    · exact (by fun_prop : Measurable (fun t : ℝ => Real.exp (-(t^2)/2)/t^2)).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      have hxr : r < x := hx
      have hx' : r < x := hx
      have hx' : r < x := hx
      have hx0 : (0:ℝ) < x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : 1/x^2 ≤ 1/r^2 := by
        apply one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2 : 0 ≤ Real.exp (-(x^2)/2) := (Real.exp_pos _).le
      calc Real.exp (-(x^2)/2)/x^2 = (1/x^2) * Real.exp (-(x^2)/2) := by ring
        _ ≤ (1/r^2) * Real.exp (-(x^2)/2) := by
            exact mul_le_mul_of_nonneg_right h1 h2
  have h_int_u'v : IntegrableOn (fun t : ℝ => (1/t) * (t * Real.exp (-(t^2)/2)))
      (Set.Ioi r) volume := by
    refine h_exp_int.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx' : r < x := hx
    have hx0 : x ≠ 0 := by linarith
    field_simp
  have h_int_uv' : IntegrableOn (fun t : ℝ => (-(1/t^2)) * (-Real.exp (-(t^2)/2)))
      (Set.Ioi r) volume := by
    refine h_int2.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx' : r < x := hx
    have hx0 : x ≠ 0 := by linarith
    field_simp
    try ring
  have h_zero : Tendsto (fun t : ℝ => (1/t) * (-Real.exp (-(t^2)/2))) (nhdsWithin r (Set.Ioi r))
      (𝓝 (-Real.exp (-(r^2)/2)/r)) := by
    have hcont : ContinuousAt (fun t : ℝ => (1/t) * (-Real.exp (-(t^2)/2))) r := by
      apply ContinuousAt.mul
      · exact continuousAt_const.div continuousAt_id (by linarith)
      · exact (Real.continuous_exp.comp (by fun_prop)).continuousAt.neg
    have hlim : Tendsto (fun t : ℝ => (1/t) * (-Real.exp (-(t^2)/2))) (nhdsWithin r (Set.Ioi r))
        (𝓝 ((1/r) * (-Real.exp (-(r^2)/2)))) :=
      hcont.tendsto.mono_left inf_le_left
    convert hlim using 1
    ring
  have h_infty : Tendsto (fun t : ℝ => (1/t) * (-Real.exp (-(t^2)/2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (1/t)) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have h2 : Tendsto (fun t : ℝ => -Real.exp (-(t^2)/2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ => t^2/2) atTop atTop :=
        (tendsto_pow_atTop (n := 2) (by norm_num)).atTop_div_const (by norm_num)
      have hcomp : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero
      have h3 := hcomp.comp hsq
      simpa only [Function.comp_def, neg_div, neg_zero] using h3.neg
    simpa using h1.mul h2
  have hmain := integral_Ioi_mul_deriv_eq_deriv_mul (a := r)
    (u := fun t : ℝ => (1:ℝ)/t) (u' := fun t : ℝ => -(1/t^2))
    (v := fun t : ℝ => -Real.exp (-(t^2)/2)) (v' := fun t : ℝ => t * Real.exp (-(t^2)/2))
    (a' := -Real.exp (-(r^2)/2)/r) (b' := 0)
    h_u h_v h_int_u'v h_int_uv' h_zero h_infty
  -- hmain : ∫ x in Ioi r, (1/x) * (x * exp) = 0 - (-exp/r) - ∫ x in Ioi r, (-(1/x^2)) * (-exp)
  have hleft : ∫ x in Set.Ioi r, (1/x) * (x * Real.exp (-(x^2)/2))
      = ∫ x in Set.Ioi r, Real.exp (-(x^2)/2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : r < x := hx
    have hx0 : x ≠ 0 := by linarith
    field_simp
  have hright : ∫ x in Set.Ioi r, (-(1/x^2)) * (-Real.exp (-(x^2)/2))
      = ∫ x in Set.Ioi r, Real.exp (-(x^2)/2)/x^2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : r < x := hx
    have hx0 : x ≠ 0 := by linarith
    field_simp
    try ring
  rw [hleft, hright] at hmain
  rw [hmain]
  ring

/-- The upper half-tail bound `K(r) ≤ exp(-r²/2)/r`. -/
theorem tail_upper (r : ℝ) (hr : 0 < r) :
    ∫ t in Set.Ioi r, Real.exp (-(t^2)/2) ≤ Real.exp (-(r^2)/2)/r := by
  have hIBP := tail_IBP r hr
  have hnn : 0 ≤ ∫ t in Set.Ioi r, Real.exp (-(t^2)/2)/t^2 :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => by positivity)
  linarith

/-- The lower half-tail bound `K(r) ≥ exp(-r²/2)(1/r - 1/r³)`. -/
theorem tail_lower (r : ℝ) (hr : 0 < r) :
    Real.exp (-(r^2)/2) * (1/r - 1/r^3) ≤ ∫ t in Set.Ioi r, Real.exp (-(t^2)/2) := by
  have hIBP := tail_IBP r hr
  have h_exp_int : IntegrableOn (fun t : ℝ => Real.exp (-(t^2)/2)) (Set.Ioi r) volume := by
    have h : Integrable (fun t : ℝ => Real.exp (-(1/2 : ℝ) * t^2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    exact (h.congr (Filter.Eventually.of_forall (fun t => congrArg Real.exp (by ring)))).integrableOn
  have h_int2 : IntegrableOn (fun t : ℝ => Real.exp (-(t^2)/2)/t^2) (Set.Ioi r) volume := by
    have hb : IntegrableOn (fun t : ℝ => (1/r^2) * Real.exp (-(t^2)/2)) (Set.Ioi r) volume :=
      h_exp_int.const_mul _
    refine hb.mono' ?_ ?_
    · exact (by fun_prop : Measurable (fun t : ℝ => Real.exp (-(t^2)/2)/t^2)).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      have hxr : r < x := hx
      have hx' : r < x := hx
      have hx' : r < x := hx
      have hx0 : (0:ℝ) < x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : 1/x^2 ≤ 1/r^2 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      calc Real.exp (-(x^2)/2)/x^2 = (1/x^2) * Real.exp (-(x^2)/2) := by ring
        _ ≤ (1/r^2) * Real.exp (-(x^2)/2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h_int2' : IntegrableOn (fun t : ℝ => (1/t^2) * Real.exp (-(t^2)/2))
      (Set.Ioi r) volume := by
    refine h_int2.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    ring
  have hbound : ∫ t in Set.Ioi r, Real.exp (-(t^2)/2)/t^2
      ≤ (1/r^2) * ∫ t in Set.Ioi r, Real.exp (-(t^2)/2) := by
    calc ∫ t in Set.Ioi r, Real.exp (-(t^2)/2)/t^2
        = ∫ t in Set.Ioi r, (1/t^2) * Real.exp (-(t^2)/2) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx; ring
      _ ≤ ∫ t in Set.Ioi r, (1/r^2) * Real.exp (-(t^2)/2) := by
          apply setIntegral_mono_on h_int2' (h_exp_int.const_mul _) measurableSet_Ioi
          intro x hx
          have hx' : r < x := hx
          have hx0 : (0:ℝ) < x := by linarith
          exact mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (by positivity) (by nlinarith)) (Real.exp_pos _).le
      _ = (1/r^2) * ∫ t in Set.Ioi r, Real.exp (-(t^2)/2) := by
          rw [integral_const_mul]
  set K := ∫ t in Set.Ioi r, Real.exp (-(t^2)/2) with hKdef
  set X := ∫ t in Set.Ioi r, Real.exp (-(t^2)/2)/t^2 with hXdef
  have hK : K = Real.exp (-(r^2)/2)/r - X := hIBP
  have hXle : X ≤ (1/r^2) * K := hbound
  have hr2 : (0:ℝ) < r^2 := by positivity
  have hX2 : r^2 * X ≤ K := by
    have h1 : r^2 * X ≤ r^2 * ((1/r^2) * K) :=
      mul_le_mul_of_nonneg_left hXle hr2.le
    calc r^2 * X ≤ r^2 * ((1/r^2) * K) := h1
      _ = K := by field_simp
  have hKr : r^2 * K = Real.exp (-(r^2)/2) * r - r^2 * X := by
    rw [hK]
    field_simp
    try ring
  have hmain : Real.exp (-(r^2)/2) * r ≤ (r^2+1) * K := by nlinarith
  have hstep : Real.exp (-(r^2)/2) * (r/(r^2+1)) ≤ K := by
    have hpos : (0:ℝ) < r^2+1 := by positivity
    have heq : Real.exp (-(r^2)/2) * (r/(r^2+1))
        = (Real.exp (-(r^2)/2) * r)/(r^2+1) := by field_simp
    rw [heq, div_le_iff₀ hpos]
    try linarith
  have hfinal : Real.exp (-(r^2)/2) * (1/r - 1/r^3) ≤ Real.exp (-(r^2)/2) * (r/(r^2+1)) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [le_div_iff₀ (by positivity : (0:ℝ) < r^2+1)]
    field_simp
    nlinarith [sq_nonneg r, sq_nonneg (r^2 - 1)]
  rw [hKdef]
  exact hfinal.trans hstep



end SteinGate
