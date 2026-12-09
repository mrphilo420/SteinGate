/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Rouché for polynomials, via the argument principle

**Why this file exists.** Obligation #7's M1 step needs the number of Lee–Yang zeros in the right
half-plane to be locally constant in the coupling. Root closeness alone does not preserve
multiplicities. Rouché's theorem does. Mathlib has the circle integral and Cauchy's formula, but
no Rouché theorem and no argument principle. This module builds the polynomial case from the
factorization `p = ∏ (X - r)` and the circle-integral formula for `1/(z - r)`.

**Route.**
1. ✔ `deriv_prod_sub_div`: the logarithmic derivative of `∏ (z - r)` is `∑ 1/(z - r)`.
2. ✔ `deriv_prod_pow_sub_div`: the multiplicity form `∑ m r / (z - r)`.
3. ✔ `circleIntegral_sum_inv_of_mem_ball`: inside factors contribute `2πi` each;
   `circleIntegral_sub_inv_eq_zero_of_notMem_closedBall`: outside factors contribute `0`.
4. ✔ `derivative_eval_div_eval_eq_sum`: `p'/p = ∑ count(r)/(z - r)`.
5. ✔ `circleIntegral_derivative_div_eval`: `∮ p'/p = 2πi · #(roots inside), with multiplicity`.
6. ✔ `continuousOn_circleIntegral_rouche` (parametric continuity)
7. ✔ `polynomial_rouche` (Rouché for polynomials): if `|g| < |f|` on the circle, then `f` and `f + g` have the same
   number of zeros inside.
8. ⏳ the multiplicity form used by M1: the count of zeros in a small disk around a root is
   stable under a small coefficient perturbation.

**Reference.** Conway, *Functions of One Complex Variable*, Ch. IV, or Ahlfors, Ch. 5.
-/
import Mathlib

open Polynomial MeasureTheory
open Classical

namespace SteinGate

/-- **Logarithmic derivative of a product of linear factors.** For `z` away from every `r ∈ s`,
`d/dz ∏ (z - r) / ∏ (z - r) = ∑ 1/(z - r)`. -/
lemma deriv_prod_sub_div (s : Finset ℂ) (z : ℂ) (hz : ∀ r ∈ s, z ≠ r) :
    deriv (fun w : ℂ => ∏ r ∈ s, (w - r)) z / (∏ r ∈ s, (z - r))
      = ∑ r ∈ s, (z - r)⁻¹ := by
  have hderiv : ∀ r ∈ s, DifferentiableAt ℂ (fun w : ℂ => w - r) z :=
    fun r _ => differentiableAt_id.sub_const r
  have hfun : (fun w : ℂ => ∏ r ∈ s, (w - r)) = (∏ r ∈ s, fun w : ℂ => w - r) := by
    funext w
    rw [Finset.prod_apply]
  rw [hfun, deriv_finsetProd hderiv]
  have hderiv_each : ∀ r ∈ s, deriv (fun w : ℂ => w - r) z = 1 := by
    intro r _
    change deriv (id - fun _ : ℂ => r) z = 1
    rw [deriv_sub differentiableAt_id (differentiableAt_const r)]
    norm_num
  have hsum : (∑ r ∈ s, (∏ r' ∈ s.erase r, (z - r')) • deriv (fun w : ℂ => w - r) z)
      = ∑ r ∈ s, (∏ r' ∈ s.erase r, (z - r')) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [hderiv_each r hr, smul_eq_mul, mul_one]
  rw [hsum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  have hzr : z - r ≠ 0 := sub_ne_zero.mpr (hz r hr)
  have hprod : (∏ r' ∈ s, (z - r')) = (z - r) * ∏ r' ∈ s.erase r, (z - r') := by
    rw [← Finset.prod_erase_mul s (fun r => z - r) hr]
    ring
  have hprodne : (∏ r' ∈ s.erase r, (z - r')) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r' hr'
    exact sub_ne_zero.mpr (hz r' (Finset.mem_of_mem_erase hr'))
  rw [hprod]
  field_simp [hzr, hprodne]

/-- **Logarithmic derivative with multiplicities.** For a finite set of roots `r` with
multiplicities `m r`, the logarithmic derivative of `∏ (z - r) ^ m r` is
`∑ m r / (z - r)`. -/
lemma deriv_prod_pow_sub_div (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ)
    (hz : ∀ r ∈ s, z ≠ r) :
    deriv (fun w : ℂ => ∏ r ∈ s, (w - r) ^ m r) z /
        (∏ r ∈ s, (z - r) ^ m r)
      = ∑ r ∈ s, (m r : ℂ) / (z - r) := by
  have hderiv : ∀ r ∈ s, DifferentiableAt ℂ (fun w : ℂ => (w - r) ^ m r) z :=
    fun r _ => (differentiableAt_id.sub_const r).pow _
  have hfun : (fun w : ℂ => ∏ r ∈ s, (w - r) ^ m r)
      = (∏ r ∈ s, fun w : ℂ => (w - r) ^ m r) := by
    funext w
    rw [Finset.prod_apply]
  rw [hfun, deriv_finsetProd hderiv]
  have heach : ∀ r ∈ s, deriv (fun w : ℂ => (w - r) ^ m r) z
      = (m r : ℂ) * (z - r) ^ (m r - 1) := by
    intro r _
    have h : DifferentiableAt ℂ (fun w : ℂ => w - r) z := differentiableAt_id.sub_const r
    change deriv ((fun w : ℂ => w - r) ^ m r) z = (m r : ℂ) * (z - r) ^ (m r - 1)
    rw [deriv_pow h]
    simp
  have hsum : (∑ r ∈ s, (∏ r' ∈ s.erase r, (z - r') ^ m r') •
        deriv (fun w : ℂ => (w - r) ^ m r) z)
      = ∑ r ∈ s, (∏ r' ∈ s.erase r, (z - r') ^ m r') *
          ((m r : ℂ) * (z - r) ^ (m r - 1)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [heach r hr, smul_eq_mul]
  rw [hsum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  have hzr : z - r ≠ 0 := sub_ne_zero.mpr (hz r hr)
  have hprod : (∏ r' ∈ s, (z - r') ^ m r')
      = (z - r) ^ m r * ∏ r' ∈ s.erase r, (z - r') ^ m r' := by
    rw [← Finset.prod_erase_mul s (fun r => (z - r) ^ m r) hr]
    ring
  have hprodne : (∏ r' ∈ s.erase r, (z - r') ^ m r') ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r' hr'
    exact pow_ne_zero _ (sub_ne_zero.mpr (hz r' (Finset.mem_of_mem_erase hr')))
  rw [hprod]
  by_cases hm : m r = 0
  · simp [hm]
  · have hpow : (z - r) ^ m r = (z - r) * (z - r) ^ (m r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
    rw [hpow]
    field_simp [hzr, hprodne]

/-- **Inside count.** The circle integral of `∑ (z - r)⁻¹` over the roots inside the disk is
`2πi` times the number of roots. -/
lemma circleIntegral_sum_inv_of_mem_ball {c : ℂ} {R : ℝ} {s : Finset ℂ}
    (hR : 0 < R) (hs : ∀ r ∈ s, r ∈ Metric.ball c R) :
    (∮ z in C(c, R), ∑ r ∈ s, (z - r)⁻¹) = 2 * Real.pi * Complex.I * (s.card : ℂ) := by
  rw [circleIntegral.integral_fun_sum]
  · have hsum : (∑ r ∈ s, ∮ z in C(c, R), (z - r)⁻¹)
        = ∑ r ∈ s, (2 * Real.pi * Complex.I) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact circleIntegral.integral_sub_inv_of_mem_ball (hs r hr)
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    ring
  · intro r hr
    rw [circleIntegrable_sub_inv_iff]
    right
    intro hsphere
    have hb := hs r hr
    rw [Metric.mem_ball] at hb
    rw [Metric.mem_sphere] at hsphere
    rw [abs_of_pos hR] at hsphere
    linarith

/-- **Outside zero.** A pole strictly outside the closed disk contributes nothing to the
circle integral. -/
lemma circleIntegral_sub_inv_eq_zero_of_notMem_closedBall {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∉ Metric.closedBall c R) :
    (∮ z in C(c, R), (z - w)⁻¹) = 0 := by
  apply DiffContOnCl.circleIntegral_eq_zero hR.le
  refine ⟨?_, ?_⟩
  · -- differentiability on the open ball
    intro z hz
    have hz' : z ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hz
    have hzw : z - w ≠ 0 := by
      intro h
      have hz_eq : z = w := sub_eq_zero.mp h
      rw [hz_eq] at hz'
      exact hw hz'
    exact ((differentiableAt_inv hzw).comp z (differentiableAt_id.sub_const w)).differentiableWithinAt
  · -- continuity on the closed ball
    apply ContinuousOn.inv₀
    · exact continuousOn_id.sub continuousOn_const
    · intro z hz
      have hz' : z ∈ Metric.closedBall c R := by
        rwa [closure_ball c hR.ne'] at hz
      have hzw : z - w ≠ 0 := by
        intro h
        have hz_eq : z = w := sub_eq_zero.mp h
        rw [hz_eq] at hz'
        exact hw hz'
      exact hzw

/-- **The logarithmic derivative of a polynomial.** Away from the roots,
`p'(z)/p(z) = ∑ count(r) / (z - r)`, the sum over the distinct roots with multiplicity. -/
lemma derivative_eval_div_eval_eq_sum {p : Polynomial ℂ} (hp : p.Monic) {z : ℂ}
    (hz : p.eval z ≠ 0) :
    p.derivative.eval z / p.eval z
      = ∑ r ∈ p.roots.toFinset, (p.roots.count r : ℂ) / (z - r) := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hprod : p.eval z = (p.roots.map (fun r => z - r)).prod :=
    hsplit.eval_eq_prod_roots_of_monic hp z
  have hprod' : p.eval z = ∏ r ∈ p.roots.toFinset, (z - r) ^ p.roots.count r := by
    rw [hprod, Finset.prod_multiset_map_count]
  have hfun : (fun w : ℂ => p.eval w)
      = fun w : ℂ => ∏ r ∈ p.roots.toFinset, (w - r) ^ p.roots.count r := by
    funext w
    rw [hsplit.eval_eq_prod_roots_of_monic hp w, Finset.prod_multiset_map_count]
  have hzr : ∀ r ∈ p.roots.toFinset, z ≠ r := by
    intro r hr hzr
    apply hz
    rw [hprod']
    apply Finset.prod_eq_zero hr
    rw [hzr, sub_self,
      zero_pow (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)).ne']
  have hderiv : deriv (fun w : ℂ => p.eval w) z = p.derivative.eval z :=
    Polynomial.deriv p
  rw [← hderiv, hfun, hprod']
  exact deriv_prod_pow_sub_div p.roots.toFinset (fun r => p.roots.count r) z hzr

/-- **Sum of multiplicities.** The sum of the multiplicities of the elements of a filtered
multiset is its cardinality. -/
lemma sum_count_filter_eq_card (s : Multiset ℂ) (P : ℂ → Prop) [DecidablePred P] :
    (∑ r ∈ s.toFinset.filter P, s.count r) = (s.filter P).card := by
  rw [← Multiset.toFinset_filter]
  rw [← Multiset.toFinset_sum_count_eq (s.filter P)]
  apply Finset.sum_congr rfl
  intro r hr
  have hP : P r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
  rw [Multiset.count_filter_of_pos hP]

/-- **The `p'/p` integral, sum form.** The circle integral of `p'/p` is `2πi` times the
multiplicity sum over the roots inside the disk. -/
lemma circleIntegral_derivative_div_eval_sum {p : Polynomial ℂ} (hp : p.Monic) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hno : ∀ r ∈ p.roots, r ∉ Metric.sphere c R) :
    (∮ z in C(c, R), p.derivative.eval z / p.eval z)
      = 2 * Real.pi * Complex.I *
        (∑ r ∈ (p.roots.toFinset).filter (fun r => r ∈ Metric.ball c R),
          (p.roots.count r : ℂ)) := by
  classical
  set s := p.roots.toFinset with hs
  have hsphere : ∀ z ∈ Metric.sphere c R, p.eval z ≠ 0 := by
    intro z hz hzero
    apply hno z ?_ hz
    rw [Polynomial.mem_roots hp.ne_zero]
    simpa [Polynomial.IsRoot] using hzero
  have hcongr : ∀ z ∈ Metric.sphere c R,
      p.derivative.eval z / p.eval z
        = ∑ r ∈ s, (p.roots.count r : ℂ) / (z - r) := by
    intro z hz
    exact derivative_eval_div_eval_eq_sum hp (hsphere z hz)
  rw [circleIntegral.integral_congr hR.le hcongr]
  have hint : ∀ r ∈ s, CircleIntegrable (fun z : ℂ => (p.roots.count r : ℂ) / (z - r)) c R := by
    intro r hr
    have hnot : r ∉ Metric.sphere c |R| := by
      rw [abs_of_pos hR]
      exact hno r (Multiset.mem_toFinset.mp hr)
    have hbase : CircleIntegrable (fun z : ℂ => (z - r)⁻¹) c R := by
      rw [circleIntegrable_sub_inv_iff]
      right
      exact hnot
    have hsmul : CircleIntegrable ((p.roots.count r : ℂ) • fun z : ℂ => (z - r)⁻¹) c R :=
      hbase.const_smul
    convert hsmul using 2
    simp [div_eq_mul_inv, smul_eq_mul]
  rw [circleIntegral.integral_fun_sum hint]
  rw [← Finset.sum_filter_add_sum_filter_not (s := s)
    (p := fun r => r ∈ Metric.ball c R)
    (f := fun r => ∮ z in C(c, R), (p.roots.count r : ℂ) / (z - r))]
  have hout : ∀ r ∈ s.filter (fun r => ¬ r ∈ Metric.ball c R),
      (∮ z in C(c, R), (p.roots.count r : ℂ) / (z - r)) = 0 := by
    intro r hr
    have hmem := Finset.mem_filter.mp hr
    have hnotball : r ∉ Metric.ball c R := hmem.2
    have hnotsphere : r ∉ Metric.sphere c R := hno r (Multiset.mem_toFinset.mp hmem.1)
    have hnotclosed : r ∉ Metric.closedBall c R := by
      intro hcl
      apply hnotball
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hcl
      rw [Metric.mem_sphere] at hnotsphere
      exact lt_of_le_of_ne hcl hnotsphere
    rw [show (∮ z in C(c, R), (p.roots.count r : ℂ) / (z - r))
        = (p.roots.count r : ℂ) * (∮ z in C(c, R), (z - r)⁻¹) by
      simp only [div_eq_mul_inv]
      rw [circleIntegral.integral_const_mul]]
    rw [circleIntegral_sub_inv_eq_zero_of_notMem_closedBall hR hnotclosed, mul_zero]
  have hin : ∀ r ∈ s.filter (fun r => r ∈ Metric.ball c R),
      (∮ z in C(c, R), (p.roots.count r : ℂ) / (z - r))
        = (p.roots.count r : ℂ) * (2 * Real.pi * Complex.I) := by
    intro r hr
    have hmem := Finset.mem_filter.mp hr
    rw [show (∮ z in C(c, R), (p.roots.count r : ℂ) / (z - r))
        = (p.roots.count r : ℂ) * (∮ z in C(c, R), (z - r)⁻¹) by
      simp only [div_eq_mul_inv]
      rw [circleIntegral.integral_const_mul]]
    rw [circleIntegral.integral_sub_inv_of_mem_ball hmem.2]
  rw [Finset.sum_eq_zero hout, add_zero]
  rw [Finset.sum_congr rfl hin, ← Finset.sum_mul]
  ring

/-- **The polynomial argument-principle count.** The circle integral of `p'/p` is `2πi` times
the number of roots inside the open disk, with multiplicity. -/
lemma circleIntegral_derivative_div_eval {p : Polynomial ℂ} (hp : p.Monic) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hno : ∀ r ∈ p.roots, r ∉ Metric.sphere c R) :
    (∮ z in C(c, R), p.derivative.eval z / p.eval z)
      = 2 * Real.pi * Complex.I *
        ((p.roots.filter (fun r => r ∈ Metric.ball c R)).card : ℂ) := by
  rw [circleIntegral_derivative_div_eval_sum hp hR hno]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  exact sum_count_filter_eq_card p.roots (fun r => r ∈ Metric.ball c R)

/-- **The Rouché denominator is nonzero.** If `‖g(z)‖ < ‖f(z)‖` and `t ∈ [0,1]`, then
`(f + t g)(z) ≠ 0`. -/
lemma eval_add_C_mul_ne_zero {f g : Polynomial ℂ} {t : ℝ} {z : ℂ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hbound : ‖g.eval z‖ < ‖f.eval z‖) :
    (f + Polynomial.C (t : ℂ) * g).eval z ≠ 0 := by
  intro hzero
  have hsum : (f + Polynomial.C (t : ℂ) * g).eval z = f.eval z + t * g.eval z := by
    simp [Polynomial.eval_add, Polynomial.eval_mul]
  rw [hsum] at hzero
  have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hnorm : ‖f.eval z + (t : ℂ) * g.eval z‖ ≥ ‖f.eval z‖ - ‖g.eval z‖ := by
    have h1 : ‖f.eval z‖ - ‖(t : ℂ) * g.eval z‖ ≤ ‖f.eval z + (t : ℂ) * g.eval z‖ := by
      calc ‖f.eval z‖ - ‖(t : ℂ) * g.eval z‖
          ≤ |‖f.eval z‖ - ‖(t : ℂ) * g.eval z‖| := le_abs_self _
        _ = |‖f.eval z‖ - ‖-((t : ℂ) * g.eval z)‖| := by rw [norm_neg]
        _ ≤ ‖f.eval z - (-((t : ℂ) * g.eval z))‖ := abs_norm_sub_norm_le _ _
        _ = ‖f.eval z + (t : ℂ) * g.eval z‖ := by ring_nf
    have h2 : ‖(t : ℂ) * g.eval z‖ ≤ ‖g.eval z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) htabs
    linarith
  rw [hzero, norm_zero] at hnorm
  linarith

/-- **The Rouché integrand** on `[0,1] × ℝ`: `(f + t g)'(circle) / (f + t g)(circle)` times
the circle derivative. -/
noncomputable def roucheIntegrand (f g : Polynomial ℂ) (c : ℂ) (R : ℝ) (p : ℝ × ℝ) : ℂ :=
  deriv (circleMap c R) p.2 *
    ((f.derivative.eval (circleMap c R p.2) + (p.1 : ℂ) * g.derivative.eval (circleMap c R p.2)) /
     (f.eval (circleMap c R p.2) + (p.1 : ℂ) * g.eval (circleMap c R p.2)))

/-- **Continuity of the Rouché integrand.** The denominator is bounded away from zero by the
Rouché hypothesis. -/
lemma continuousOn_roucheIntegrand {f g : Polynomial ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖g.eval z‖ < ‖f.eval z‖) :
    ContinuousOn (roucheIntegrand f g c R) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  unfold roucheIntegrand
  apply ContinuousOn.mul
  · have hcont : Continuous (fun p : ℝ × ℝ => deriv (circleMap c R) p.2) := by
      simp_rw [deriv_circleMap]
      fun_prop
    exact hcont.continuousOn
  · have hnum : ContinuousOn (fun p : ℝ × ℝ =>
        f.derivative.eval (circleMap c R p.2) + (p.1 : ℂ) * g.derivative.eval (circleMap c R p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      ((f.derivative.continuous.comp (continuous_circleMap c R |>.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (g.derivative.continuous.comp (continuous_circleMap c R |>.comp continuous_snd)))).continuousOn
    have hden : ContinuousOn (fun p : ℝ × ℝ =>
        f.eval (circleMap c R p.2) + (p.1 : ℂ) * g.eval (circleMap c R p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      ((f.continuous.comp (continuous_circleMap c R |>.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (g.continuous.comp (continuous_circleMap c R |>.comp continuous_snd)))).continuousOn
    refine hnum.div hden ?_
    · intro p hp
      have ht : p.1 ∈ Set.Icc (0 : ℝ) 1 := hp.1
      have hz : circleMap c R p.2 ∈ Metric.sphere c R := circleMap_mem_sphere c hR.le p.2
      have hne := eval_add_C_mul_ne_zero (f := f) (g := g) ht (hbound _ hz)
      simpa [Polynomial.eval_add, Polynomial.eval_mul] using hne

/-- **Parametric continuity of the Rouché integral.** The circle integral of
`(f + t g)'/(f + t g)` is continuous in `t` on `[0,1]`. -/
lemma continuousOn_circleIntegral_rouche {f g : Polynomial ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖g.eval z‖ < ‖f.eval z‖) :
    ContinuousOn (fun t : ℝ => ∮ z in C(c, R),
      (f + Polynomial.C (t : ℂ) * g).derivative.eval z /
      (f + Polynomial.C (t : ℂ) * g).eval z) (Set.Icc (0 : ℝ) 1) := by
  let X := Set.Icc (0 : ℝ) 1
  let F : X → ℝ → ℂ := fun t θ => roucheIntegrand f g c R (t.1, θ)
  have hmap : Continuous (fun p : X × ℝ => ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hmaps : Set.MapsTo (fun p : X × ℝ => ((p.1 : ℝ), p.2)) Set.univ
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    intro p _
    exact ⟨p.1.2, Set.mem_univ _⟩
  have huncurry : Continuous (Function.uncurry F) := by
    have h := (continuousOn_roucheIntegrand (f := f) (g := g) hR hbound).comp hmap.continuousOn hmaps
    change Continuous (fun x : X × ℝ => roucheIntegrand f g c R ((x.1 : ℝ), x.2))
    exact continuousOn_univ.mp h
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := F) (μ := volume) huncurry 0 (2 * Real.pi)
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : X => ∮ z in C(c, R),
      (f + Polynomial.C ((t : ℝ) : ℂ) * g).derivative.eval z /
      (f + Polynomial.C ((t : ℝ) : ℂ) * g).eval z)
  have hEq : (fun t : X => ∮ z in C(c, R),
      (f + Polynomial.C ((t : ℝ) : ℂ) * g).derivative.eval z /
      (f + Polynomial.C ((t : ℝ) : ℂ) * g).eval z)
      = fun t : X => ∫ θ in (0 : ℝ)..2 * Real.pi, F t θ := by
    funext t
    rw [circleIntegral]
    simp [F, roucheIntegrand, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul]
  rw [hEq]
  exact hcont

/-- **The homotopy stays monic.** If `f` is monic and `deg g < deg f`, then `f + t g` is monic
for every `t`. -/
lemma monic_add_C_mul {f g : Polynomial ℂ} (hf : f.Monic) (hdeg : g.natDegree < f.natDegree)
    (t : ℝ) : (f + Polynomial.C (t : ℂ) * g).Monic := by
  have hqdeg : (Polynomial.C (t : ℂ) * g).natDegree < f.natDegree :=
    (Polynomial.natDegree_C_mul_le (t : ℂ) g).trans_lt hdeg
  have hqdeg' : (Polynomial.C (t : ℂ) * g).degree < f.degree := by
    rcases eq_or_ne (Polynomial.C (t : ℂ) * g) 0 with h0 | h0
    · rw [h0]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hf.ne_zero)
    · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hqdeg
  exact hf.add_of_left hqdeg'

/-- No integer cast is `1/2`. -/
lemma int_cast_ne_half (k : ℤ) : (k : ℝ) ≠ 1 / 2 := by
  intro h
  have h2 : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- No natural cast equals another natural cast plus `1/2`. -/
lemma nat_cast_ne_nat_cast_add_half (n m : ℕ) : (n : ℝ) ≠ (m : ℝ) + 1 / 2 := by
  intro h
  have h2 : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) = 1 / 2 := by
    push_cast
    linarith
  exact int_cast_ne_half ((n : ℤ) - (m : ℤ)) h2

/-- **Integer-valued IVT.** A continuous real function on `[0,1]` whose values are natural
numbers is constant. -/
lemma nat_valued_continuousOn_const {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hint : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℕ, h t = n) :
    h 0 = h 1 := by
  obtain ⟨m0, hm0⟩ := hint 0 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
  obtain ⟨m1, hm1⟩ := hint 1 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  by_contra hne
  have hne' : m0 ≠ m1 := by
    intro h
    apply hne
    rw [hm0, hm1, h]
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hltR : (m0 : ℝ) < (m1 : ℝ) := by exact_mod_cast hlt
    have hcast : (m0 : ℝ) + 1 / 2 ≤ (m1 : ℝ) := by
      have h1 : (m0 : ℝ) + 1 ≤ (m1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    have hy : (m0 : ℝ) + 1 / 2 ∈ Set.Icc (m0 : ℝ) (m1 : ℝ) := ⟨by linarith, hcast⟩
    have hy' : (m0 : ℝ) + 1 / 2 ∈ Set.Icc (h 0) (h 1) := by
      simpa [hm0, hm1] using hy
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hy'
    obtain ⟨n, hn⟩ := hint t ht
    have : (n : ℝ) = (m0 : ℝ) + 1 / 2 := by rw [← hn, hty]
    exact nat_cast_ne_nat_cast_add_half n m0 this
  · have hgtR : (m1 : ℝ) < (m0 : ℝ) := by exact_mod_cast hgt
    have hcast : (m1 : ℝ) + 1 / 2 ≤ (m0 : ℝ) := by
      have h1 : (m1 : ℝ) + 1 ≤ (m0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
    have hy : (m1 : ℝ) + 1 / 2 ∈ Set.Icc (m1 : ℝ) (m0 : ℝ) := ⟨by linarith, hcast⟩
    have hy' : (m1 : ℝ) + 1 / 2 ∈ Set.Icc (h 1) (h 0) := by
      simpa [hm0, hm1] using hy
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hy'
    obtain ⟨n, hn⟩ := hint t ht
    have : (n : ℝ) = (m1 : ℝ) + 1 / 2 := by rw [← hn, hty]
    exact nat_cast_ne_nat_cast_add_half n m1 this

/-- **Rouché's theorem for polynomials.** If `f` is monic, `deg g < deg f`, and
`‖g(z)‖ < ‖f(z)‖` on the circle `C(c,R)`, then `f` and `f + g` have the same number of roots
in the open disk, with multiplicity. -/
theorem polynomial_rouche {f g : Polynomial ℂ} (hf : f.Monic)
    (hdeg : g.natDegree < f.natDegree) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖g.eval z‖ < ‖f.eval z‖) :
    (f.roots.filter (fun r => r ∈ Metric.ball c R)).card
      = ((f + g).roots.filter (fun r => r ∈ Metric.ball c R)).card := by
  set P : ℝ → Polynomial ℂ := fun t => f + Polynomial.C (t : ℂ) * g with hP
  have hmonic : ∀ t, (P t).Monic := fun t => monic_add_C_mul hf hdeg t
  have hno : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ (P t).roots, r ∉ Metric.sphere c R := by
    intro t ht r hr hrs
    have hroot : (P t).eval r = 0 := by
      have := Polynomial.isRoot_of_mem_roots hr
      simpa [Polynomial.IsRoot] using this
    exact (eval_add_C_mul_ne_zero (f := f) (g := g) ht (hbound r hrs))
      (by simpa [P, Polynomial.eval_add, Polynomial.eval_mul] using hroot)
  have hcount : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∮ z in C(c, R), (P t).derivative.eval z / (P t).eval z)
        = 2 * Real.pi * Complex.I *
          (((P t).roots.filter (fun r => r ∈ Metric.ball c R)).card : ℂ) :=
    fun t ht => circleIntegral_derivative_div_eval (hmonic t) hR (hno t ht)
  let N : ℝ → ℕ := fun t => ((P t).roots.filter (fun r => r ∈ Metric.ball c R)).card
  let H : ℝ → ℝ := fun t =>
    ((1 / (2 * Real.pi * Complex.I)) *
      ∮ z in C(c, R), (P t).derivative.eval z / (P t).eval z).re
  have hcont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := by
    have hc : ContinuousOn (fun t : ℝ => (1 / (2 * Real.pi * Complex.I)) *
        ∮ z in C(c, R), (P t).derivative.eval z / (P t).eval z) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (continuousOn_circleIntegral_rouche hR hbound)
    exact Complex.continuous_re.comp_continuousOn hc
  have hHN : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t = (N t : ℝ) := by
    intro t ht
    have h := hcount t ht
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hmain : (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (2 * (Real.pi : ℂ) * Complex.I * (N t : ℂ)) = (N t : ℂ) := by
      field_simp [hpi, hI]
    simp only [H, N]
    rw [h]
    change ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (2 * (Real.pi : ℂ) * Complex.I * ((N t : ℂ)))).re = (N t : ℝ)
    rw [hmain]
    simp
  have hconst := nat_valued_continuousOn_const hcont (fun t ht => ⟨N t, hHN t ht⟩)
  have hN : N 0 = N 1 := by
    have h0 := hHN 0 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    have h1 := hHN 1 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
    have : (N 0 : ℝ) = (N 1 : ℝ) := by rw [← h0, ← h1]; exact hconst
    exact_mod_cast this
  simpa [N, P, Polynomial.C_1, mul_one, zero_mul] using hN

end SteinGate
