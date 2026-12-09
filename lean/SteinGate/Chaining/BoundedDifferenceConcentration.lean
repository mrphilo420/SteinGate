/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Bounded-difference concentration (McDiarmid, induction form)

**Why this file.** The P12 `hD` obligation needs a tail bound for a statistic of `2n` iid
uniform coordinates that changes by at most `1` in each coordinate (`efronC_update_abs_le`).
Chebyshev plus a union bound over the `(n+1)^2` grid corners cannot vanish; a sub-Gaussian
tail can. This module supplies the missing probabilistic core: a self-contained
bounded-difference MGF inequality, proved **without conditional-expectation or martingale
machinery**.

**The proof.** Induct on the number of coordinates `N`. Split off coordinate `0` via
`Fin.cons` (measure-preserving by `measurePreserving_piFinSuccAbove`), write the statistic as
`f = (f - g) + g` with `g` the fibre mean, and use Fubini to pull the fibre Hoeffding bound
(`hasSubgaussianMGF_fiber_sub_mean`) out of the outer integral; the induction hypothesis
applies to `g`. This gives
`mgf (f - ∫ f) lam ≤ exp (lam ^ 2 * N * b ^ 2 / 2)` for `lam ≥ 0`, hence the two-sided tail
`P(|f - ∫ f| ≥ t) ≤ 2 exp (-t ^ 2 / (2 N b ^ 2))`.

**A.e. hypotheses.** Rank statistics have bounded differences only almost surely in each
coordinate (ties are null). `mgf_sub_integral_le_of_boundedDiff_ae` re-runs the induction with
that hypothesis: the only new ingredient is a Fubini shuffle (`ae_swap_left`) that reorders the
a.e. quantifiers, plus the a.e. fibre Hoeffding lemma.

**Constants.** The bound is not sharp by a factor `4` in the exponent (the fibre Hoeffding
lemma is applied on the symmetric interval `[-b, b]` rather than the exact fibre range
`[min, max]`). This is deliberate: the payoff needed by `hD` is a *vanishing* per-corner
budget, and `exp (-n ε ^ 2 / 4)` delivers it while keeping the proof free of conditional
expectations.

## Roadmap

- ✔ `hasSubgaussianMGF_fiber_sub_mean` — fibre Hoeffding with a range hypothesis.
- ✔ `hasSubgaussianMGF_fiber_sub_mean_ae` — fibre Hoeffding with an a.e. range hypothesis.
- ✔ `mgf_sub_integral_le_of_boundedDiff` — the bounded-difference MGF inequality.
- ✔ `measure_ge_le_of_boundedDiff` — the one-sided Chernoff bound.
- ✔ `measureReal_abs_sub_integral_ge_le` — the two-sided tail bound.
- ✔ `mgf_sub_integral_le_of_boundedDiff_ae` — the same MGF inequality under the a.e.
  bounded-difference hypothesis (`∀ᵐ x, ∀ i, ∀ᵐ y`), which is the form that rank statistics
  satisfy.
- ✔ `measure_ge_le_of_boundedDiff_ae`, `measureReal_abs_sub_integral_ge_le_ae` — the a.e. tail
  bounds.
- ⏳ the grid wiring (`CvM` thread).
-/
import Mathlib

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped Real NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Fiberwise Hoeffding step.** A real random variable whose range is at most `b`
(and which is a.e. measurable) satisfies Hoeffding's MGF bound with parameter `b ^ 2`
after centring. -/
theorem hasSubgaussianMGF_fiber_sub_mean
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) {b : ℝ} (hb : 0 ≤ b) (y₀ : Ω)
    (hrange : ∀ y y', |X y - X y'| ≤ b) :
    HasSubgaussianMGF (fun y => X y - ∫ y, X y ∂μ) (Real.toNNReal (b ^ 2)) μ := by
  have hbdd : ∀ y, |X y| ≤ |X y₀| + b := by
    intro y
    calc |X y| = |X y₀ + (X y - X y₀)| := by
          congr 1; ring
      _ ≤ |X y₀| + |X y - X y₀| := abs_add_le _ _
      _ ≤ |X y₀| + b := by linarith [hrange y y₀]
  have hInt : Integrable X μ := by
    refine Integrable.of_bound hX.aestronglyMeasurable (|X y₀| + b) ?_
    filter_upwards with y
    simpa [Real.norm_eq_abs] using hbdd y
  have hcent : ∀ y, X y - ∫ y, X y ∂μ = ∫ z, (X y - X z) ∂μ := by
    intro y
    rw [integral_sub (integrable_const (X y)) hInt]
    simp [integral_const, probReal_univ]
  have hbound : ∀ y, |X y - ∫ y, X y ∂μ| ≤ b := by
    intro y
    rw [hcent y]
    calc |∫ z, (X y - X z) ∂μ| ≤ ∫ z, |X y - X z| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _z, b ∂μ := by
          refine integral_mono ?_ (integrable_const b) ?_
          · exact (integrable_const _).sub hInt |>.abs
          · intro z
            exact hrange y z
      _ = b := by simp [integral_const, probReal_univ]
  have hzero : ∫ y, (X y - ∫ y, X y ∂μ) ∂μ = 0 := by
    rw [integral_sub hInt (integrable_const _), integral_const, probReal_univ]
    simp
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := μ) (X := fun y => X y - ∫ y, X y ∂μ)
    (a := -b) (b := b)
    (hX.sub_const _)
    (by
      filter_upwards with y
      exact Set.mem_Icc.2 (abs_le.1 (hbound y)))
    hzero
  have hcR : (((‖b - -b‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = b ^ 2 := by
    rw [NNReal.coe_pow]
    rw [show b - -b = 2 * b by ring]
    rw [NNReal.coe_div, NNReal.coe_ofNat]
    simp
  refine ⟨fun t => h.integrable_exp_mul t, fun t => ?_⟩
  have ht := h.mgf_le t
  rw [hcR] at ht
  rw [Real.coe_toNNReal _ (by positivity)]
  simpa [mul_comm, mul_left_comm, mul_assoc] using ht

/-- **Bounded-difference MGF inequality (McDiarmid, induction form).** For a measurable,
bounded function of `N` coordinates with coordinate-wise differences at most `b`, the
moment-generating function of `f - ∫ f` is at most `exp (lam ^ 2 * N * b ^ 2 / 2)` for
`lam ≥ 0`. The proof is by induction on `N`: split off coordinate `0` via `Fin.cons`,
apply the fibre Hoeffding bound inside the outer integral (Fubini), and the induction
hypothesis to the conditional mean. No conditional-expectation machinery is used. -/
theorem mgf_sub_integral_le_of_boundedDiff (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ (N : ℕ) (f : (Fin N → Ω) → ℝ) (hm : Measurable f) (C : ℝ) (hC0 : 0 ≤ C)
      (hfC : ∀ x, |f x| ≤ C) (b : ℝ) (hb : 0 ≤ b)
      (hbd : ∀ (i : Fin N) (x : Fin N → Ω) (y : Ω),
        |f x - f (Function.update x i y)| ≤ b)
      {lam : ℝ}, 0 ≤ lam →
      mgf (fun x => f x - ∫ x, f x ∂(Measure.pi (fun _ => μ)))
        (Measure.pi (fun _ => μ)) lam ≤ exp (lam ^ 2 * (N * b ^ 2) / 2) := by
  intro N
  induction N with
  | zero =>
    intro f hm C hC0 hfC b hb hbd lam hlam
    have hzero : (fun x : Fin 0 → Ω => f x - ∫ x, f x ∂(Measure.pi (fun _ => μ)))
        = fun _ => 0 := by
      funext x
      have hc : f = fun _ => f x := by
        funext y
        congr 1
        exact Subsingleton.elim y x
      rw [hc]
      simp [integral_const, probReal_univ]
    rw [hzero]
    simp [mgf, probReal_univ]
  | succ N ih =>
    intro f hm C hC0 hfC b hb hbd lam hlam
    classical
    have hOmega : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      haveI : IsEmpty Ω := h
      have h1 : μ Set.univ = 1 := measure_univ
      have h2 : (Set.univ : Set Ω) = ∅ := by
        ext x
        exact isEmptyElim x
      rw [h2] at h1
      simp at h1
    haveI hν : IsProbabilityMeasure (Measure.pi (fun _ : Fin N => μ)) := inferInstance
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Ω) (0 : Fin (N + 1)) with he
    set F : Ω × (Fin N → Ω) → ℝ := fun p => f (e.symm p) with hF
    have hcons : ∀ p : Ω × (Fin N → Ω), e.symm p = Fin.cons p.1 p.2 := by
      rintro ⟨a, x⟩
      ext j
      · cases j using Fin.cases with
        | zero => simp [e]
        | succ j => simp [e]
    have hFmeas : Measurable F := hm.comp e.symm.measurable
    have hFC : ∀ p, |F p| ≤ C := fun p => hfC _
    have hFint : ∀ x, Integrable (fun a => F (a, x)) μ := by
      intro x
      refine Integrable.of_bound
        (hFmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C ?_
      filter_upwards with a
      simpa [Real.norm_eq_abs] using hFC (a, x)
    set g : (Fin N → Ω) → ℝ := fun x => ∫ a, F (a, x) ∂μ with hg
    have hgmeas : Measurable g := by
      have h := hFmeas.stronglyMeasurable.integral_prod_left' (μ := μ)
      simpa [g, hF, Function.uncurry] using h.measurable
    have hgC : ∀ x, |g x| ≤ C := by
      intro x
      calc |g x| = |∫ a, F (a, x) ∂μ| := rfl
        _ ≤ ∫ a, |F (a, x)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _a, C ∂μ := by
            refine integral_mono ?_ (integrable_const C) ?_
            · exact (hFint x).abs
            · intro a; exact hFC (a, x)
        _ = C := by simp [integral_const, probReal_univ]
    have hbdg : ∀ (j : Fin N) (x : Fin N → Ω) (y : Ω),
        |g x - g (Function.update x j y)| ≤ b := by
      intro j x y
      have hsub : g x - g (Function.update x j y)
          = ∫ a, (F (a, x) - F (a, Function.update x j y)) ∂μ := by
        simp only [hg]
        rw [integral_sub (hFint x) (hFint (Function.update x j y))]
      rw [hsub]
      calc |∫ a, (F (a, x) - F (a, Function.update x j y)) ∂μ|
          ≤ ∫ a, |F (a, x) - F (a, Function.update x j y)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _a, b ∂μ := by
            refine integral_mono ?_ (integrable_const b) ?_
            · exact ((hFint x).sub (hFint _)).abs
            · intro a
              change |F (a, x) - F (a, Function.update x j y)| ≤ b
              have h1F : F (a, Function.update x j y) = f (e.symm (a, Function.update x j y)) := rfl
              have hstep : F (a, Function.update x j y)
                  = f (Function.update (e.symm (a, x)) (Fin.succ j) y) := by
                rw [h1F, hcons (a, Function.update x j y), Fin.cons_update, ← hcons (a, x)]
              rw [hstep]
              exact hbd (Fin.succ j) (e.symm (a, x)) y
        _ = b := by simp [integral_const, probReal_univ]
    have hIH := ih g hgmeas C hC0 hgC b hb hbdg hlam
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (N + 1) => μ))
        (μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
      have h := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ) (0 : Fin (N + 1))
      simpa [e] using h
    have hIntf : ∫ x, f x ∂(Measure.pi (fun _ : Fin (N + 1) => μ))
        = ∫ p, F p ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
      have h := hmp.integral_comp' (g := F)
      have hleft : (fun x => F (e x)) = f := by
        funext x; simp [F]
      rw [hleft] at h
      exact h
    have hFInt : Integrable F (μ.prod (Measure.pi (fun _ : Fin N => μ))) :=
      Integrable.of_bound hFmeas.aestronglyMeasurable C (ae_of_all _ hFC)
    have hIntg : ∫ x, g x ∂(Measure.pi (fun _ : Fin N => μ))
        = ∫ p, F p ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
      rw [integral_prod_symm _ hFInt]
    have hmain : mgf (fun x : Fin (N + 1) → Ω => f x - ∫ x, f x ∂(Measure.pi (fun _ => μ)))
        (Measure.pi (fun _ => μ)) lam
        = ∫ p : Ω × (Fin N → Ω),
            exp (lam * (F p - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))))
              ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
      rw [mgf, hIntf]
      have h1 := hmp.integral_comp'
        (g := fun p : Ω × (Fin N → Ω) =>
          exp (lam * (F p - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))))
      have hleft : (fun x => exp (lam * (F (e x) - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))))
          = fun x => exp (lam * (f x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) := by
        funext x; simp [F]
      rw [hleft] at h1
      rw [h1.symm]
    -- integrability of the product integrand
    have hIbound : |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| ≤ C := by
      calc |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))|
          ≤ ∫ q, |F q| ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _q, C ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
            refine integral_mono ?_ (integrable_const C) ?_
            · exact (hFInt.abs)
            · intro q; exact hFC q
        _ = C := by simp [integral_const, probReal_univ]
    have hprodmeas : Measurable (fun p : Ω × (Fin N → Ω) =>
        exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam * (F p - g p.2))) := by
      apply Measurable.mul
      · exact (Measurable.exp (((hgmeas.comp measurable_snd).sub measurable_const).const_mul lam))
      · exact Measurable.exp (((hFmeas.sub (hgmeas.comp measurable_snd)).const_mul lam))
    have hprodbdd : ∀ p : Ω × (Fin N → Ω),
        ‖exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam * (F p - g p.2))‖ ≤ exp (lam * (2 * C)) * exp (lam * (2 * C)) := by
      intro p
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
      have h2 : g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) ≤ 2 * C := by
        have h1 : |g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| ≤ 2 * C := by
          calc |g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))|
              ≤ |g p.2| + |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| := by
                simpa using abs_sub_le (g p.2) 0 (∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))
            _ ≤ C + C := by linarith [hgC p.2, hIbound]
            _ = 2 * C := by ring
        exact (abs_le.1 h1).2
      have h3 : F p - g p.2 ≤ 2 * C := by
        have h1 : |F p - g p.2| ≤ 2 * C := by
          calc |F p - g p.2| ≤ |F p| + |g p.2| := by
                simpa using abs_sub_le (F p) 0 (g p.2)
            _ ≤ C + C := by linarith [hFC p, hgC p.2]
            _ = 2 * C := by ring
        exact (abs_le.1 h1).2
      apply mul_le_mul
      · exact exp_le_exp.2 (by nlinarith)
      · exact exp_le_exp.2 (by nlinarith)
      · exact (exp_pos _).le
      · exact (exp_pos _).le
    have hprodInt : Integrable (fun p : Ω × (Fin N → Ω) =>
        exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam * (F p - g p.2))) (μ.prod (Measure.pi (fun _ : Fin N => μ))) :=
      Integrable.of_bound hprodmeas.aestronglyMeasurable _
        (ae_of_all _ hprodbdd)
    rw [hmain]
    have hsplit : ∀ p : Ω × (Fin N → Ω),
        exp (lam * (F p - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))))
          = exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
            exp (lam * (F p - g p.2)) := by
      intro p
      rw [← exp_add]
      congr 1
      simp only [hg]
      ring
    simp_rw [hsplit]
    have htonelli : ∫ p : Ω × (Fin N → Ω),
          exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
            exp (lam * (F p - g p.2)) ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))
        = ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
            (∫ a, exp (lam * (F (a, x) - g x)) ∂μ) ∂(Measure.pi (fun _ : Fin N => μ)) := by
      rw [integral_prod_symm _ hprodInt]
      simp only []
      apply integral_congr_ae
      filter_upwards with x
      exact integral_const_mul _ _
    rw [htonelli]

    have hfiber : ∀ x, ∫ a, exp (lam * (F (a, x) - g x)) ∂μ ≤ exp (lam ^ 2 * b ^ 2 / 2) := by
      intro x
      have hX : AEMeasurable (fun a => F (a, x)) μ :=
        (hFmeas.comp (measurable_id.prodMk measurable_const)).aemeasurable
      have hrange : ∀ a a', |F (a, x) - F (a', x)| ≤ b := by
        intro a a'
        have h1F : F (a', x) = f (e.symm (a', x)) := rfl
        have h2 : e.symm (a', x) = Function.update (e.symm (a, x)) (0 : Fin (N + 1)) a' := by
          rw [hcons (a', x), hcons (a, x)]
          simpa using (Fin.update_cons_zero (α := fun _ : Fin (N+1) => Ω) a x a').symm
        have hopen : F (a', x) = f (Function.update (e.symm (a, x)) (0 : Fin (N + 1)) a') := by
          rw [h1F, h2]
        rw [hopen]
        exact hbd 0 (e.symm (a, x)) a'
      have hlib := hasSubgaussianMGF_fiber_sub_mean μ hX hb (Classical.arbitrary Ω) hrange
      calc ∫ a, exp (lam * (F (a, x) - g x)) ∂μ
          = mgf (fun a => F (a, x) - g x) μ lam := rfl
        _ ≤ exp ((Real.toNNReal (b ^ 2)) * lam ^ 2 / 2) := hlib.mgf_le lam
        _ = exp (lam ^ 2 * b ^ 2 / 2) := by
            rw [Real.coe_toNNReal _ (by positivity)]
            congr 1; ring

    -- the truncated grid: bound the iterated integral step by step
    have hmem1 : Integrable (fun x : Fin N → Ω => exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
        (∫ a, exp (lam * (F (a, x) - g x)) ∂μ)) (Measure.pi (fun _ : Fin N => μ)) := by
      refine Integrable.of_bound ?_ (exp (lam * (2 * C)) * exp (lam ^ 2 * b ^ 2 / 2))
        (ae_of_all _ ?_)
      · have hS : StronglyMeasurable (fun p : Ω × (Fin N → Ω) => exp (lam * (F p - g p.2))) :=
          (Measurable.exp (((hFmeas.sub (hgmeas.comp measurable_snd)).const_mul lam))).stronglyMeasurable
        have hinner := hS.integral_prod_left' (μ := μ)
        exact (Measurable.exp (((hgmeas.sub (measurable_const (a := ∫ q, F q
          ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))))).const_mul lam))).mul
          hinner.measurable |>.aestronglyMeasurable
      · intro x
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (exp_pos _), abs_of_nonneg (integral_nonneg (fun a => (exp_pos _).le))]
        apply mul_le_mul
        · apply exp_le_exp.2
          have h1 : |g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| ≤ 2 * C := by
            calc |g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))|
                ≤ |g x| + |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| := by
                  simpa using abs_sub_le (g x) 0
                    (∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))
              _ ≤ C + C := by linarith [hgC x, hIbound]
              _ = 2 * C := by ring
          nlinarith [abs_le.1 h1]
        · exact hfiber x
        · exact integral_nonneg (fun a => (exp_pos _).le)
        · exact (exp_pos _).le
    have hmem2 : Integrable (fun x : Fin N → Ω => exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
        exp (lam ^ 2 * b ^ 2 / 2)) (Measure.pi (fun _ : Fin N => μ)) := by
      refine Integrable.of_bound ?_ (exp (lam * (2 * C)) * exp (lam ^ 2 * b ^ 2 / 2))
        (ae_of_all _ ?_)
      · exact (Measurable.exp (((hgmeas.sub (measurable_const (a := ∫ q, F q
          ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))))).const_mul lam))).mul
          measurable_const |>.aestronglyMeasurable
      · intro x
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
        apply mul_le_mul
        · apply exp_le_exp.2
          have h1 : |g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| ≤ 2 * C := by
            calc |g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))|
                ≤ |g x| + |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| := by
                  simpa using abs_sub_le (g x) 0
                    (∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))
              _ ≤ C + C := by linarith [hgC x, hIbound]
              _ = 2 * C := by ring
          nlinarith [abs_le.1 h1]
        · exact le_rfl
        · exact (exp_pos _).le
        · exact (exp_pos _).le
    have step1 : ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          (∫ a, exp (lam * (F (a, x) - g x)) ∂μ) ∂(Measure.pi (fun _ : Fin N => μ))
        ≤ ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam ^ 2 * b ^ 2 / 2) ∂(Measure.pi (fun _ : Fin N => μ)) := by
      refine integral_mono_ae hmem1 hmem2 ?_
      filter_upwards with x
      exact mul_le_mul_of_nonneg_left (hfiber x) (exp_pos _).le
    have step2 : ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam ^ 2 * b ^ 2 / 2) ∂(Measure.pi (fun _ : Fin N => μ))
        = exp (lam ^ 2 * b ^ 2 / 2) *
          ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) ∂(Measure.pi (fun _ : Fin N => μ)) := by
      rw [integral_mul_const]
      ring
    have step3 : exp (lam ^ 2 * b ^ 2 / 2) *
          ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) ∂(Measure.pi (fun _ : Fin N => μ))
        = exp (lam ^ 2 * b ^ 2 / 2) *
          mgf (fun x => g x - ∫ x, g x ∂(Measure.pi (fun _ : Fin N => μ))) (Measure.pi (fun _ : Fin N => μ)) lam := by
      simp only [mgf, ← hIntg]
    have step4 : exp (lam ^ 2 * b ^ 2 / 2) *
          mgf (fun x => g x - ∫ x, g x ∂(Measure.pi (fun _ : Fin N => μ))) (Measure.pi (fun _ : Fin N => μ)) lam
        ≤ exp (lam ^ 2 * (((N + 1 : ℕ) : ℝ) * b ^ 2) / 2) := by
      rw [show exp (lam ^ 2 * (((N + 1 : ℕ) : ℝ) * b ^ 2) / 2)
            = exp (lam ^ 2 * b ^ 2 / 2) * exp (lam ^ 2 * (N * b ^ 2) / 2) by
        rw [← exp_add]
        congr 1
        push_cast
        ring]
      exact mul_le_mul_of_nonneg_left hIH (exp_pos _).le
    exact step1.trans (le_of_eq (step2.trans step3) |>.trans step4)


/-- **One-sided Chernoff bound for a bounded-difference statistic.** -/
theorem measure_ge_le_of_boundedDiff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (f : (Fin N → Ω) → ℝ) (hm : Measurable f) (C : ℝ) (hC0 : 0 ≤ C)
    (hfC : ∀ x, |f x| ≤ C) (b : ℝ) (hb : 0 < b)
    (hbd : ∀ (i : Fin N) (x : Fin N → Ω) (y : Ω),
      |f x - f (Function.update x i y)| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => μ)).real
        {x | t ≤ f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))}
      ≤ exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
  have hb0 : 0 < N * b ^ 2 := by positivity
  set X : (Fin N → Ω) → ℝ := fun x => f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ)) with hXdef
  have hmX : Measurable X := hm.sub_const _
  by_cases ht0 : t = 0
  · subst ht0
    have hR : exp (-((0 : ℝ) ^ 2) / (2 * (N * b ^ 2))) = 1 := by norm_num
    rw [hR]
    calc (Measure.pi (fun _ : Fin N => μ)).real {x | (0 : ℝ) ≤ X x}
        ≤ (Measure.pi (fun _ : Fin N => μ)).real Set.univ :=
          measureReal_mono (Set.subset_univ _) (by simp)
      _ = 1 := by simp [probReal_univ]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    set lam : ℝ := t / (N * b ^ 2) with hlam
    have hlampos : 0 < lam := by
      rw [hlam]; positivity
    have hCX : ∀ x, |X x| ≤ 2 * C := by
      intro x
      have h1 : |∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))| ≤ C := by
        calc |∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))|
            ≤ ∫ x, |f x| ∂(Measure.pi (fun _ : Fin N => μ)) := abs_integral_le_integral_abs
          _ ≤ ∫ _x, C ∂(Measure.pi (fun _ : Fin N => μ)) := by
              refine integral_mono ?_ (integrable_const C) ?_
              · exact (Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hfC)).abs
              · intro x; exact hfC x
          _ = C := by simp [integral_const, probReal_univ]
      calc |X x| = |f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))| := rfl
        _ ≤ |f x| + |∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))| := by
            simpa using abs_sub_le (f x) 0 (∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ)))
        _ ≤ C + C := by linarith [hfC x, h1]
        _ = 2 * C := by ring
    have hbounded : Integrable (fun x : Fin N → Ω => exp (lam * X x))
        (Measure.pi (fun _ : Fin N => μ)) := by
      refine Integrable.of_bound ?_ (exp (lam * (2 * C))) (ae_of_all _ ?_)
      · exact (Real.measurable_exp.comp (measurable_const.mul hmX)).aestronglyMeasurable
      · intro x
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        apply exp_le_exp.2
        have h2 : lam * X x ≤ |lam * X x| := le_abs_self _
        rw [abs_mul, abs_of_pos hlampos] at h2
        have h3 : lam * |X x| ≤ lam * (2 * C) :=
          mul_le_mul_of_nonneg_left (hCX x) hlampos.le
        linarith
    have hmgf := mgf_sub_integral_le_of_boundedDiff μ N f hm C hC0 hfC b hb.le hbd hlampos.le
    have hmgfX : mgf X (Measure.pi (fun _ : Fin N => μ)) lam
        ≤ exp (lam ^ 2 * (N * b ^ 2) / 2) := hmgf
    calc (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ X x}
        ≤ exp (-lam * t) * mgf X (Measure.pi (fun _ : Fin N => μ)) lam :=
          measure_ge_le_exp_mul_mgf t hlampos.le hbounded
      _ ≤ exp (-lam * t) * exp (lam ^ 2 * (N * b ^ 2) / 2) := by
          gcongr
      _ = exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
          rw [← exp_add]
          congr 1
          rw [hlam]
          field_simp
          ring

/-- **Two-sided bounded-difference tail bound.** -/
theorem measureReal_abs_sub_integral_ge_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (f : (Fin N → Ω) → ℝ) (hm : Measurable f) (C : ℝ) (hC0 : 0 ≤ C)
    (hfC : ∀ x, |f x| ≤ C) (b : ℝ) (hb : 0 < b)
    (hbd : ∀ (i : Fin N) (x : Fin N → Ω) (y : Ω),
      |f x - f (Function.update x i y)| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => μ)).real
        {x | t ≤ |f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))|}
      ≤ 2 * exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
  set X : (Fin N → Ω) → ℝ := fun x => f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ)) with hXdef
  have hbd_neg : ∀ (i : Fin N) (x : Fin N → Ω) (y : Ω),
      |(-f) x - (-f) (Function.update x i y)| ≤ b := by
    intro i x y
    have heq : |(-f) x - (-f) (Function.update x i y)|
        = |f x - f (Function.update x i y)| := by
      have h1 : (-f) x - (-f) (Function.update x i y)
          = -(f x - f (Function.update x i y)) := by
        simp only [Pi.neg_apply]; ring
      rw [h1, abs_neg]
    rw [heq]
    exact hbd i x y
  have hp := measure_ge_le_of_boundedDiff μ N hN f hm C hC0 hfC b hb hbd ht
  have hn := measure_ge_le_of_boundedDiff μ N hN (fun x => -f x) hm.neg C hC0
    (fun x => by simpa using hfC x) b hb hbd_neg ht
  have hn' : (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ -X x}
      ≤ exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
    have hset : {x : Fin N → Ω | t ≤ -X x}
        = {x | t ≤ (-f) x - ∫ x, (-f) x ∂(Measure.pi (fun _ : Fin N => μ))} := by
      congr 1
      ext x
      have he : (-f) x - ∫ x, (-f) x ∂(Measure.pi (fun _ : Fin N => μ)) = -X x := by
        simp only [hXdef, Pi.neg_apply]
        rw [integral_neg]
        ring
      rw [he]
    rw [hset]
    exact hn
  have hsub : ∀ x : Fin N → Ω, t ≤ |X x| → t ≤ X x ∨ t ≤ -X x := by
    intro x hx
    rcases abs_choice (X x) with h | h
    · left
      rwa [h] at hx
    · right
      rwa [h] at hx
  calc (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ |X x|}
      ≤ (Measure.pi (fun _ : Fin N => μ)).real ({x | t ≤ X x} ∪ {x | t ≤ -X x}) := by
        refine measureReal_mono ?_ (by simp)
        intro x hx
        rw [Set.mem_union]
        exact hsub x hx
    _ ≤ (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ X x}
        + (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ -X x} :=
        measureReal_union_le _ _
    _ ≤ exp (-(t ^ 2) / (2 * (N * b ^ 2))) + exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
        exact add_le_add hp hn'
    _ = 2 * exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by ring


/-- **Fiberwise Hoeffding with an a.e. range hypothesis.** If the two-point range bound holds
for almost every pair, the centred variable still has the Hoeffding MGF bound. -/
theorem hasSubgaussianMGF_fiber_sub_mean_ae
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {b : ℝ} (hb : 0 ≤ b)
    (hrange : ∀ᵐ y ∂μ, ∀ᵐ y' ∂μ, |X y - X y'| ≤ b) :
    HasSubgaussianMGF (fun y => X y - ∫ y, X y ∂μ) (Real.toNNReal (b ^ 2)) μ := by
  have hprod : ∀ᵐ p ∂(μ.prod μ), |X p.1 - X p.2| ≤ b := by
    rw [Measure.ae_prod_iff_ae_ae]
    · exact hrange
    · exact measurableSet_le (((hX.comp measurable_fst).sub (hX.comp measurable_snd)).abs)
        measurable_const
  haveI hne : (ae μ).NeBot := ae_neBot.2 (by
    intro h0
    have h1 : μ Set.univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1)
  obtain ⟨y₀, hy₀⟩ := hrange.exists
  have hbdd : ∀ᵐ y ∂μ, ‖X y‖ ≤ |X y₀| + b := by
    filter_upwards [hy₀] with y hy
    rw [Real.norm_eq_abs]
    calc |X y| = |X y₀ + (X y - X y₀)| := by ring_nf
      _ ≤ |X y₀| + |X y - X y₀| := abs_add_le _ _
      _ ≤ |X y₀| + b := by
          have h := hy
          rw [abs_sub_comm (X y₀) (X y)] at h
          linarith
  have hInt : Integrable X μ :=
    Integrable.of_bound hX.aestronglyMeasurable (|X y₀| + b) hbdd
  have hcent : ∀ᵐ y ∂μ, |X y - ∫ y, X y ∂μ| ≤ b := by
    have hfib : ∀ᵐ y ∂μ, ∫ z, |X y - X z| ∂μ ≤ b := by
      filter_upwards [hrange] with y hy
      calc ∫ z, |X y - X z| ∂μ ≤ ∫ _z, b ∂μ := by
            refine integral_mono_ae ((integrable_const (X y)).sub hInt |>.abs)
              (integrable_const b) ?_
            filter_upwards [hy] with z hz using hz
        _ = b := by simp [integral_const, probReal_univ]
    filter_upwards [hfib] with y hy
    have hEq : X y - ∫ z, X z ∂μ = ∫ z, (X y - X z) ∂μ := by
      rw [integral_sub (integrable_const (X y)) hInt]
      simp [integral_const, probReal_univ]
    rw [hEq]
    exact (abs_integral_le_integral_abs).trans hy
  have hzero : ∫ y, (X y - ∫ y, X y ∂μ) ∂μ = 0 := by
    rw [integral_sub hInt (integrable_const _), integral_const, probReal_univ]
    simp
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := μ) (X := fun y => X y - ∫ y, X y ∂μ) (a := -b) (b := b)
    (hX.aemeasurable.sub_const _)
    (by
      filter_upwards [hcent] with y hy
      exact Set.mem_Icc.2 (abs_le.1 hy))
    hzero
  have hcR : (((‖b - -b‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = b ^ 2 := by
    rw [NNReal.coe_pow]
    rw [show b - -b = 2 * b by ring]
    rw [NNReal.coe_div, NNReal.coe_ofNat]
    simp
  refine ⟨fun t => h.integrable_exp_mul t, fun t => ?_⟩
  have ht := h.mgf_le t
  rw [hcR] at ht
  rw [Real.coe_toNNReal _ (by positivity)]
  simpa [mul_comm, mul_left_comm, mul_assoc] using ht


variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- **Fubini shuffle.** From an a.e. statement in the pair `(a, x)` with an a.e. `y` statement
inside, recover the same statement with `x` outermost, then `a`, then `y`. This is the
quantifier order the a.e. McDiarmid induction needs. -/
private lemma ae_swap_left
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SFinite ν] [SFinite ρ] [SFinite μ]
    {p : α → β → γ → Prop}
    (hp : MeasurableSet {w : (α × β) × γ | p w.1.1 w.1.2 w.2})
    (h : ∀ᵐ z ∂(μ.prod ν), ∀ᵐ y ∂ρ, p z.1 z.2 y) :
    ∀ᵐ x ∂ν, ∀ᵐ a ∂μ, ∀ᵐ y ∂ρ, p a x y := by
  -- triple form on the source
  have h1 : ∀ᵐ w ∂((μ.prod ν).prod ρ), p w.1.1 w.1.2 w.2 :=
    (Measure.ae_prod_iff_ae_ae (μ := μ.prod ν) (ν := ρ)
      (p := fun z => p z.1.1 z.1.2 z.2) hp).mpr h
  -- the coordinate permutation `((a, x), y) ↦ (x, (y, a))`
  let σ : ((α × β) × γ) ≃ᵐ (β × (γ × α)) :=
    { toEquiv := { toFun := fun w => (w.1.2, (w.2, w.1.1))
                   invFun := fun v => ((v.2.2, v.1), v.2.1)
                   left_inv := fun w => rfl
                   right_inv := fun v => rfl }
      measurable_toFun := by
        show Measurable fun w : (α × β) × γ => (w.1.2, (w.2, w.1.1))
        fun_prop
      measurable_invFun := by
        show Measurable fun v : β × (γ × α) => ((v.2.2, v.1), v.2.1)
        fun_prop }
  have hcomp : (σ : ((α × β) × γ) → β × (γ × α))
      = MeasurableEquiv.prodAssoc ∘ (Prod.swap ∘ MeasurableEquiv.prodAssoc) := by
    funext w
    rfl
  have hσ : Measure.map σ ((μ.prod ν).prod ρ) = ν.prod (ρ.prod μ) := by
    rw [hcomp]
    rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    rw [Measure.prodAssoc_prod, Measure.prod_swap, Measure.prodAssoc_prod]
  -- push `h1` forward along `σ`
  have hp' : MeasurableSet {v : β × (γ × α) | p v.2.2 v.1 v.2.1} := by
    have h := hp.preimage σ.symm.measurable
    simpa [σ] using h
  have h2 : ∀ᵐ v ∂(ν.prod (ρ.prod μ)), p v.2.2 v.1 v.2.1 := by
    have h3 : ∀ᵐ w ∂((μ.prod ν).prod ρ), p (σ w).2.2 (σ w).1 (σ w).2.1 := by
      filter_upwards [h1] with w hw
      simpa [σ] using hw
    have h4 := (ae_map_iff σ.measurable.aemeasurable hp').mpr h3
    rwa [hσ] at h4
  -- unbundle `(x, (y, a))`
  have h5 : ∀ᵐ x ∂ν, ∀ᵐ w ∂(ρ.prod μ), p w.2 x w.1 :=
    (Measure.ae_prod_iff_ae_ae (p := fun v : β × (γ × α) => p v.2.2 v.1 v.2.1) hp').mp h2
  have h6 : ∀ᵐ x ∂ν, ∀ᵐ y ∂ρ, ∀ᵐ a ∂μ, p a x y := by
    filter_upwards [h5] with x hx
    refine (Measure.ae_prod_iff_ae_ae (μ := ρ) (ν := μ)
      (p := fun w : γ × α => p w.2 x w.1) ?_).mp hx
    exact hp.preimage (by fun_prop : Measurable fun w : γ × α => ((w.2, x), w.1))
  -- final swap of `y` and `a` under the outer `x`
  filter_upwards [h6] with x hx
  refine (Measure.ae_ae_comm (p := fun y a => p a x y) ?_).mp hx
  exact hp.preimage (by fun_prop : Measurable fun w : γ × α => ((w.2, x), w.1))


theorem mgf_sub_integral_le_of_boundedDiff_ae (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ (N : ℕ) (f : (Fin N → Ω) → ℝ) (hm : Measurable f) (C : ℝ) (hC0 : 0 ≤ C)
      (hfC : ∀ x, |f x| ≤ C) (b : ℝ) (hb : 0 ≤ b)
      (hbd : ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)), ∀ (i : Fin N), ∀ᵐ y ∂μ,
        |f x - f (Function.update x i y)| ≤ b)
      {lam : ℝ}, 0 ≤ lam →
      mgf (fun x => f x - ∫ x, f x ∂(Measure.pi (fun _ => μ)))
        (Measure.pi (fun _ => μ)) lam ≤ exp (lam ^ 2 * (N * b ^ 2) / 2) := by
  intro N
  induction N with
  | zero =>
    intro f hm C hC0 hfC b hb hbd lam hlam
    have hzero : (fun x : Fin 0 → Ω => f x - ∫ x, f x ∂(Measure.pi (fun _ => μ)))
        = fun _ => 0 := by
      funext x
      have hc : f = fun _ => f x := by
        funext y
        congr 1
        exact Subsingleton.elim y x
      rw [hc]
      simp [integral_const, probReal_univ]
    rw [hzero]
    simp [mgf, probReal_univ]
  | succ N ih =>
    intro f hm C hC0 hfC b hb hbd lam hlam
    classical
    have hOmega : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      haveI : IsEmpty Ω := h
      have h1 : μ Set.univ = 1 := measure_univ
      have h2 : (Set.univ : Set Ω) = ∅ := by
        ext x
        exact isEmptyElim x
      rw [h2] at h1
      simp at h1
    haveI hν : IsProbabilityMeasure (Measure.pi (fun _ : Fin N => μ)) := inferInstance
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Ω) (0 : Fin (N + 1)) with he
    set F : Ω × (Fin N → Ω) → ℝ := fun p => f (e.symm p) with hF
    have hcons : ∀ p : Ω × (Fin N → Ω), e.symm p = Fin.cons p.1 p.2 := by
      rintro ⟨a, x⟩
      ext j
      · cases j using Fin.cases with
        | zero => simp [e]
        | succ j => simp [e]
    have hFmeas : Measurable F := hm.comp e.symm.measurable
    have hFC : ∀ p, |F p| ≤ C := fun p => hfC _
    have hFint : ∀ x, Integrable (fun a => F (a, x)) μ := by
      intro x
      refine Integrable.of_bound
        (hFmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C ?_
      filter_upwards with a
      simpa [Real.norm_eq_abs] using hFC (a, x)
    set g : (Fin N → Ω) → ℝ := fun x => ∫ a, F (a, x) ∂μ with hg
    have hgmeas : Measurable g := by
      have h := hFmeas.stronglyMeasurable.integral_prod_left' (μ := μ)
      simpa [g, hF, Function.uncurry] using h.measurable
    have hgC : ∀ x, |g x| ≤ C := by
      intro x
      calc |g x| = |∫ a, F (a, x) ∂μ| := rfl
        _ ≤ ∫ a, |F (a, x)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _a, C ∂μ := by
            refine integral_mono ?_ (integrable_const C) ?_
            · exact (hFint x).abs
            · intro a; exact hFC (a, x)
        _ = C := by simp [integral_const, probReal_univ]
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (N + 1) => μ))
        (μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
      have h := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ) (0 : Fin (N + 1))
      simpa [e] using h
    -- Transport the a.e. bounded-difference hypothesis to `(a, x)` coordinates.
    have hbd_ae : ∀ᵐ q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))),
        ∀ (i : Fin (N + 1)), ∀ᵐ y ∂μ,
          |F q - f (Function.update (e.symm q) i y)| ≤ b := by
      have h := hmp.symm.quasiMeasurePreserving.ae hbd
      filter_upwards [h] with q hq
      intro i
      filter_upwards [hq i] with y hy
      simpa [F] using hy
    -- Split into the fibre (`i = 0`) and coordinate (`i = succ j`) parts.
    have hsplit : ∀ᵐ q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))),
        (∀ᵐ y ∂μ, |F q - F (y, q.2)| ≤ b) ∧
        (∀ j : Fin N, ∀ᵐ y ∂μ, |F q - F (q.1, Function.update q.2 j y)| ≤ b) := by
      filter_upwards [hbd_ae] with q hq
      constructor
      · filter_upwards [hq 0] with y hy
        have h0 : Function.update (e.symm q) 0 y = e.symm (y, q.2) := by
          rw [hcons q, Fin.update_cons_zero, ← hcons (y, q.2)]
        rw [h0] at hy
        simpa [F] using hy
      · intro j
        filter_upwards [hq (Fin.succ j)] with y hy
        have hs : Function.update (e.symm q) (Fin.succ j) y
            = e.symm (q.1, Function.update q.2 j y) := by
          rw [hcons q, ← Fin.cons_update, hcons (q.1, Function.update q.2 j y)]
        rw [hs] at hy
        simpa [F] using hy
    -- Fibre range bound, a.e. in the outer coordinates.
    have hfib : ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)), ∀ᵐ a ∂μ, ∀ᵐ y ∂μ,
        |F (a, x) - F (y, x)| ≤ b := by
      refine ae_swap_left (p := fun a x y => |F (a, x) - F (y, x)| ≤ b) ?_ ?_
      · have h1 : Measurable fun w : (Ω × (Fin N → Ω)) × Ω =>
            F (w.1.1, w.1.2) - F (w.2, w.1.2) :=
          (hFmeas.comp (measurable_fst.fst.prodMk measurable_fst.snd)).sub
            (hFmeas.comp (measurable_snd.prodMk measurable_fst.snd))
        exact measurableSet_le h1.abs measurable_const
      · filter_upwards [hsplit] with q hq
        exact hq.1
    -- The fibre mean `g` has a.e. bounded differences.
    have hbdg_each : ∀ j : Fin N, ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)),
        ∀ᵐ a ∂μ, ∀ᵐ y ∂μ, |F (a, x) - F (a, Function.update x j y)| ≤ b := by
      intro j
      refine ae_swap_left
        (p := fun a x y => |F (a, x) - F (a, Function.update x j y)| ≤ b) ?_ ?_
      · have h1 : Measurable fun w : (Ω × (Fin N → Ω)) × Ω =>
            F (w.1.1, w.1.2) - F (w.1.1, Function.update w.1.2 j w.2) :=
          (hFmeas.comp (measurable_fst.fst.prodMk measurable_fst.snd)).sub
            (hFmeas.comp (measurable_fst.fst.prodMk
              (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd))))
        exact measurableSet_le h1.abs measurable_const
      · filter_upwards [hsplit] with q hq
        exact hq.2 j
    have hbdg : ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)), ∀ j : Fin N, ∀ᵐ y ∂μ,
        |g x - g (Function.update x j y)| ≤ b := by
      have hall : ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)), ∀ j : Fin N,
          ∀ᵐ a ∂μ, ∀ᵐ y ∂μ, |F (a, x) - F (a, Function.update x j y)| ≤ b :=
        Filter.eventually_all.mpr hbdg_each
      filter_upwards [hall] with x hx
      intro j
      have hmeas : MeasurableSet {w : Ω × Ω |
          |F (w.1, x) - F (w.1, Function.update x j w.2)| ≤ b} := by
        have h1 : Measurable fun w : Ω × Ω =>
            F (w.1, x) - F (w.1, Function.update x j w.2) :=
          (hFmeas.comp (measurable_fst.prodMk measurable_const)).sub
            (hFmeas.comp (measurable_fst.prodMk
              ((measurable_update x (a := j)).comp measurable_snd)))
        exact measurableSet_le h1.abs measurable_const
      have hswap : ∀ᵐ y ∂μ, ∀ᵐ a ∂μ,
          |F (a, x) - F (a, Function.update x j y)| ≤ b :=
        (Measure.ae_ae_comm (p := fun a y => |F (a, x) - F (a, Function.update x j y)| ≤ b)
          hmeas).mp (hx j)
      filter_upwards [hswap] with y hy
      have hsub : g x - g (Function.update x j y)
          = ∫ a, (F (a, x) - F (a, Function.update x j y)) ∂μ := by
        simp only [hg]
        rw [integral_sub (hFint x) (hFint (Function.update x j y))]
      rw [hsub]
      calc |∫ a, (F (a, x) - F (a, Function.update x j y)) ∂μ|
          ≤ ∫ a, |F (a, x) - F (a, Function.update x j y)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _a, b ∂μ := by
            refine integral_mono_ae ((hFint x).sub (hFint _)).abs (integrable_const b) ?_
            filter_upwards [hy] with a ha
            exact ha
        _ = b := by simp [integral_const, probReal_univ]
    have hIH := ih g hgmeas C hC0 hgC b hb hbdg hlam
    have hIntf : ∫ x, f x ∂(Measure.pi (fun _ : Fin (N + 1) => μ))
        = ∫ p, F p ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
      have h := hmp.integral_comp' (g := F)
      have hleft : (fun x => F (e x)) = f := by
        funext x; simp [F]
      rw [hleft] at h
      exact h
    have hFInt : Integrable F (μ.prod (Measure.pi (fun _ : Fin N => μ))) :=
      Integrable.of_bound hFmeas.aestronglyMeasurable C (ae_of_all _ hFC)
    have hIntg : ∫ x, g x ∂(Measure.pi (fun _ : Fin N => μ))
        = ∫ p, F p ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
      rw [integral_prod_symm _ hFInt]
    have hmain : mgf (fun x : Fin (N + 1) → Ω => f x - ∫ x, f x ∂(Measure.pi (fun _ => μ)))
        (Measure.pi (fun _ => μ)) lam
        = ∫ p : Ω × (Fin N → Ω),
            exp (lam * (F p - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))))
              ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
      rw [mgf, hIntf]
      have h1 := hmp.integral_comp'
        (g := fun p : Ω × (Fin N → Ω) =>
          exp (lam * (F p - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))))
      have hleft : (fun x => exp (lam * (F (e x) - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))))
          = fun x => exp (lam * (f x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) := by
        funext x; simp [F]
      rw [hleft] at h1
      rw [h1.symm]
    -- integrability of the product integrand
    have hIbound : |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| ≤ C := by
      calc |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))|
          ≤ ∫ q, |F q| ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _q, C ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) := by
            refine integral_mono ?_ (integrable_const C) ?_
            · exact (hFInt.abs)
            · intro q; exact hFC q
        _ = C := by simp [integral_const, probReal_univ]
    have hprodmeas : Measurable (fun p : Ω × (Fin N → Ω) =>
        exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam * (F p - g p.2))) := by
      apply Measurable.mul
      · exact (Measurable.exp (((hgmeas.comp measurable_snd).sub measurable_const).const_mul lam))
      · exact Measurable.exp (((hFmeas.sub (hgmeas.comp measurable_snd)).const_mul lam))
    have hprodbdd : ∀ p : Ω × (Fin N → Ω),
        ‖exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam * (F p - g p.2))‖ ≤ exp (lam * (2 * C)) * exp (lam * (2 * C)) := by
      intro p
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
      have h2 : g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))) ≤ 2 * C := by
        have h1 : |g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| ≤ 2 * C := by
          calc |g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))|
              ≤ |g p.2| + |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| := by
                simpa using abs_sub_le (g p.2) 0 (∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))
            _ ≤ C + C := by linarith [hgC p.2, hIbound]
            _ = 2 * C := by ring
        exact (abs_le.1 h1).2
      have h3 : F p - g p.2 ≤ 2 * C := by
        have h1 : |F p - g p.2| ≤ 2 * C := by
          calc |F p - g p.2| ≤ |F p| + |g p.2| := by
                simpa using abs_sub_le (F p) 0 (g p.2)
            _ ≤ C + C := by linarith [hFC p, hgC p.2]
            _ = 2 * C := by ring
        exact (abs_le.1 h1).2
      apply mul_le_mul
      · exact exp_le_exp.2 (by nlinarith)
      · exact exp_le_exp.2 (by nlinarith)
      · exact (exp_pos _).le
      · exact (exp_pos _).le
    have hprodInt : Integrable (fun p : Ω × (Fin N → Ω) =>
        exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam * (F p - g p.2))) (μ.prod (Measure.pi (fun _ : Fin N => μ))) :=
      Integrable.of_bound hprodmeas.aestronglyMeasurable _
        (ae_of_all _ hprodbdd)
    rw [hmain]
    have hsplit : ∀ p : Ω × (Fin N → Ω),
        exp (lam * (F p - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))))
          = exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
            exp (lam * (F p - g p.2)) := by
      intro p
      rw [← exp_add]
      congr 1
      simp only [hg]
      ring
    simp_rw [hsplit]
    have htonelli : ∫ p : Ω × (Fin N → Ω),
          exp (lam * (g p.2 - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
            exp (lam * (F p - g p.2)) ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))
        = ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
            (∫ a, exp (lam * (F (a, x) - g x)) ∂μ) ∂(Measure.pi (fun _ : Fin N => μ)) := by
      rw [integral_prod_symm _ hprodInt]
      simp only []
      apply integral_congr_ae
      filter_upwards with x
      exact integral_const_mul _ _
    rw [htonelli]

    have hfiber : ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)),
        ∫ a, exp (lam * (F (a, x) - g x)) ∂μ ≤ exp (lam ^ 2 * b ^ 2 / 2) := by
      filter_upwards [hfib] with x hx
      have hX : Measurable (fun a => F (a, x)) :=
        hFmeas.comp (measurable_id.prodMk measurable_const)
      have hlib : HasSubgaussianMGF (fun a => F (a, x) - g x) (Real.toNNReal (b ^ 2)) μ := by
        simpa only [hg] using hasSubgaussianMGF_fiber_sub_mean_ae μ hX hb hx
      calc ∫ a, exp (lam * (F (a, x) - g x)) ∂μ
          = mgf (fun a => F (a, x) - g x) μ lam := rfl
        _ ≤ exp ((Real.toNNReal (b ^ 2)) * lam ^ 2 / 2) := hlib.mgf_le lam
        _ = exp (lam ^ 2 * b ^ 2 / 2) := by
            rw [Real.coe_toNNReal _ (by positivity)]
            congr 1; ring

    -- the truncated grid: bound the iterated integral step by step
    have hmem1 : Integrable (fun x : Fin N → Ω => exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
        (∫ a, exp (lam * (F (a, x) - g x)) ∂μ)) (Measure.pi (fun _ : Fin N => μ)) := by
      refine Integrable.of_bound ?_ (exp (lam * (2 * C)) * exp (lam ^ 2 * b ^ 2 / 2)) ?_
      · have hS : StronglyMeasurable (fun p : Ω × (Fin N → Ω) => exp (lam * (F p - g p.2))) :=
          (Measurable.exp (((hFmeas.sub (hgmeas.comp measurable_snd)).const_mul lam))).stronglyMeasurable
        have hinner := hS.integral_prod_left' (μ := μ)
        exact (Measurable.exp (((hgmeas.sub (measurable_const (a := ∫ q, F q
          ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))))).const_mul lam))).mul
          hinner.measurable |>.aestronglyMeasurable
      · filter_upwards [hfiber] with x hx
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (exp_pos _), abs_of_nonneg (integral_nonneg (fun a => (exp_pos _).le))]
        apply mul_le_mul
        · apply exp_le_exp.2
          have h1 : |g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| ≤ 2 * C := by
            calc |g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))|
                ≤ |g x| + |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| := by
                  simpa using abs_sub_le (g x) 0
                    (∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))
              _ ≤ C + C := by linarith [hgC x, hIbound]
              _ = 2 * C := by ring
          nlinarith [abs_le.1 h1]
        · exact hx
        · exact integral_nonneg (fun a => (exp_pos _).le)
        · exact (exp_pos _).le
    have hmem2 : Integrable (fun x : Fin N → Ω => exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
        exp (lam ^ 2 * b ^ 2 / 2)) (Measure.pi (fun _ : Fin N => μ)) := by
      refine Integrable.of_bound ?_ (exp (lam * (2 * C)) * exp (lam ^ 2 * b ^ 2 / 2))
        (ae_of_all _ ?_)
      · exact (Measurable.exp (((hgmeas.sub (measurable_const (a := ∫ q, F q
          ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))))).const_mul lam))).mul
          measurable_const |>.aestronglyMeasurable
      · intro x
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
        apply mul_le_mul
        · apply exp_le_exp.2
          have h1 : |g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| ≤ 2 * C := by
            calc |g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))|
                ≤ |g x| + |∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ)))| := by
                  simpa using abs_sub_le (g x) 0
                    (∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))
              _ ≤ C + C := by linarith [hgC x, hIbound]
              _ = 2 * C := by ring
          nlinarith [abs_le.1 h1]
        · exact le_rfl
        · exact (exp_pos _).le
        · exact (exp_pos _).le
    have step1 : ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          (∫ a, exp (lam * (F (a, x) - g x)) ∂μ) ∂(Measure.pi (fun _ : Fin N => μ))
        ≤ ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam ^ 2 * b ^ 2 / 2) ∂(Measure.pi (fun _ : Fin N => μ)) := by
      refine integral_mono_ae hmem1 hmem2 ?_
      filter_upwards [hfiber] with x hx
      exact mul_le_mul_of_nonneg_left hx (exp_pos _).le
    have step2 : ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) *
          exp (lam ^ 2 * b ^ 2 / 2) ∂(Measure.pi (fun _ : Fin N => μ))
        = exp (lam ^ 2 * b ^ 2 / 2) *
          ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) ∂(Measure.pi (fun _ : Fin N => μ)) := by
      rw [integral_mul_const]
      ring
    have step3 : exp (lam ^ 2 * b ^ 2 / 2) *
          ∫ x, exp (lam * (g x - ∫ q, F q ∂(μ.prod (Measure.pi (fun _ : Fin N => μ))))) ∂(Measure.pi (fun _ : Fin N => μ))
        = exp (lam ^ 2 * b ^ 2 / 2) *
          mgf (fun x => g x - ∫ x, g x ∂(Measure.pi (fun _ : Fin N => μ))) (Measure.pi (fun _ : Fin N => μ)) lam := by
      simp only [mgf, ← hIntg]
    have step4 : exp (lam ^ 2 * b ^ 2 / 2) *
          mgf (fun x => g x - ∫ x, g x ∂(Measure.pi (fun _ : Fin N => μ))) (Measure.pi (fun _ : Fin N => μ)) lam
        ≤ exp (lam ^ 2 * (((N + 1 : ℕ) : ℝ) * b ^ 2) / 2) := by
      rw [show exp (lam ^ 2 * (((N + 1 : ℕ) : ℝ) * b ^ 2) / 2)
            = exp (lam ^ 2 * b ^ 2 / 2) * exp (lam ^ 2 * (N * b ^ 2) / 2) by
        rw [← exp_add]
        congr 1
        push_cast
        ring]
      exact mul_le_mul_of_nonneg_left hIH (exp_pos _).le
    exact step1.trans (le_of_eq (step2.trans step3) |>.trans step4)

/-- **One-sided Chernoff bound for a bounded-difference statistic.** -/
theorem measure_ge_le_of_boundedDiff_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (f : (Fin N → Ω) → ℝ) (hm : Measurable f) (C : ℝ) (hC0 : 0 ≤ C)
    (hfC : ∀ x, |f x| ≤ C) (b : ℝ) (hb : 0 < b)
    (hbd : ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)), ∀ (i : Fin N), ∀ᵐ y ∂μ,
      |f x - f (Function.update x i y)| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => μ)).real
        {x | t ≤ f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))}
      ≤ exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
  have hb0 : 0 < N * b ^ 2 := by positivity
  set X : (Fin N → Ω) → ℝ := fun x => f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ)) with hXdef
  have hmX : Measurable X := hm.sub_const _
  by_cases ht0 : t = 0
  · subst ht0
    have hR : exp (-((0 : ℝ) ^ 2) / (2 * (N * b ^ 2))) = 1 := by norm_num
    rw [hR]
    calc (Measure.pi (fun _ : Fin N => μ)).real {x | (0 : ℝ) ≤ X x}
        ≤ (Measure.pi (fun _ : Fin N => μ)).real Set.univ :=
          measureReal_mono (Set.subset_univ _) (by simp)
      _ = 1 := by simp [probReal_univ]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    set lam : ℝ := t / (N * b ^ 2) with hlam
    have hlampos : 0 < lam := by
      rw [hlam]; positivity
    have hCX : ∀ x, |X x| ≤ 2 * C := by
      intro x
      have h1 : |∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))| ≤ C := by
        calc |∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))|
            ≤ ∫ x, |f x| ∂(Measure.pi (fun _ : Fin N => μ)) := abs_integral_le_integral_abs
          _ ≤ ∫ _x, C ∂(Measure.pi (fun _ : Fin N => μ)) := by
              refine integral_mono ?_ (integrable_const C) ?_
              · exact (Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hfC)).abs
              · intro x; exact hfC x
          _ = C := by simp [integral_const, probReal_univ]
      calc |X x| = |f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))| := rfl
        _ ≤ |f x| + |∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))| := by
            simpa using abs_sub_le (f x) 0 (∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ)))
        _ ≤ C + C := by linarith [hfC x, h1]
        _ = 2 * C := by ring
    have hbounded : Integrable (fun x : Fin N → Ω => exp (lam * X x))
        (Measure.pi (fun _ : Fin N => μ)) := by
      refine Integrable.of_bound ?_ (exp (lam * (2 * C))) (ae_of_all _ ?_)
      · exact (Real.measurable_exp.comp (measurable_const.mul hmX)).aestronglyMeasurable
      · intro x
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        apply exp_le_exp.2
        have h2 : lam * X x ≤ |lam * X x| := le_abs_self _
        rw [abs_mul, abs_of_pos hlampos] at h2
        have h3 : lam * |X x| ≤ lam * (2 * C) :=
          mul_le_mul_of_nonneg_left (hCX x) hlampos.le
        linarith
    have hmgf := mgf_sub_integral_le_of_boundedDiff_ae μ N f hm C hC0 hfC b hb.le hbd hlampos.le
    have hmgfX : mgf X (Measure.pi (fun _ : Fin N => μ)) lam
        ≤ exp (lam ^ 2 * (N * b ^ 2) / 2) := hmgf
    calc (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ X x}
        ≤ exp (-lam * t) * mgf X (Measure.pi (fun _ : Fin N => μ)) lam :=
          measure_ge_le_exp_mul_mgf t hlampos.le hbounded
      _ ≤ exp (-lam * t) * exp (lam ^ 2 * (N * b ^ 2) / 2) := by
          gcongr
      _ = exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
          rw [← exp_add]
          congr 1
          rw [hlam]
          field_simp
          ring

/-- **Two-sided bounded-difference tail bound.** -/
theorem measureReal_abs_sub_integral_ge_le_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (f : (Fin N → Ω) → ℝ) (hm : Measurable f) (C : ℝ) (hC0 : 0 ≤ C)
    (hfC : ∀ x, |f x| ≤ C) (b : ℝ) (hb : 0 < b)
    (hbd : ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)), ∀ (i : Fin N), ∀ᵐ y ∂μ,
      |f x - f (Function.update x i y)| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => μ)).real
        {x | t ≤ |f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ))|}
      ≤ 2 * exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
  set X : (Fin N → Ω) → ℝ := fun x => f x - ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μ)) with hXdef
  have hbd_neg : ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)), ∀ (i : Fin N), ∀ᵐ y ∂μ,
      |(-f) x - (-f) (Function.update x i y)| ≤ b := by
    filter_upwards [hbd] with x hx
    intro i
    filter_upwards [hx i] with y hy
    have heq : |(-f) x - (-f) (Function.update x i y)|
        = |f x - f (Function.update x i y)| := by
      have h1 : (-f) x - (-f) (Function.update x i y)
          = -(f x - f (Function.update x i y)) := by
        simp only [Pi.neg_apply]; ring
      rw [h1, abs_neg]
    rwa [heq]
  have hp := measure_ge_le_of_boundedDiff_ae μ N hN f hm C hC0 hfC b hb hbd ht
  have hn := measure_ge_le_of_boundedDiff_ae μ N hN (fun x => -f x) hm.neg C hC0
    (fun x => by simpa using hfC x) b hb hbd_neg ht
  have hn' : (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ -X x}
      ≤ exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
    have hset : {x : Fin N → Ω | t ≤ -X x}
        = {x | t ≤ (-f) x - ∫ x, (-f) x ∂(Measure.pi (fun _ : Fin N => μ))} := by
      congr 1
      ext x
      have he : (-f) x - ∫ x, (-f) x ∂(Measure.pi (fun _ : Fin N => μ)) = -X x := by
        simp only [hXdef, Pi.neg_apply]
        rw [integral_neg]
        ring
      rw [he]
    rw [hset]
    exact hn
  have hsub : ∀ x : Fin N → Ω, t ≤ |X x| → t ≤ X x ∨ t ≤ -X x := by
    intro x hx
    rcases abs_choice (X x) with h | h
    · left
      rwa [h] at hx
    · right
      rwa [h] at hx
  calc (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ |X x|}
      ≤ (Measure.pi (fun _ : Fin N => μ)).real ({x | t ≤ X x} ∪ {x | t ≤ -X x}) := by
        refine measureReal_mono ?_ (by simp)
        intro x hx
        rw [Set.mem_union]
        exact hsub x hx
    _ ≤ (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ X x}
        + (Measure.pi (fun _ : Fin N => μ)).real {x | t ≤ -X x} :=
        measureReal_union_le _ _
    _ ≤ exp (-(t ^ 2) / (2 * (N * b ^ 2))) + exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by
        exact add_le_add hp hn'
    _ = 2 * exp (-(t ^ 2) / (2 * (N * b ^ 2))) := by ring

end SteinGate
