/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# SB-H8 — a generic truncation/3ε CLT-transfer mechanism, kernel-proved

**Attribution note (corrected 2026-08-03).** Earlier revisions of this file and
`lean/SteinGate/LatticeCLT/BoundedFunctoriality.lean` attributed the theorem below to
"J. P. Romano & M. Wolf (1997), unpublished manuscript, Theorem 2.1 / Example 3.3." That
citation was checked against the actual published record and does not hold up: Romano &
Wolf's truncation/m-dependence CLT work appeared in 2000, not as an unpublished 1997
manuscript, and *that* paper's Theorem 2.1 is a concrete CLT for $m$-dependent triangular
arrays while its Example 3.3 concerns the moving-blocks bootstrap — neither is the abstract
truncation/3ε transfer lemma proved here. What is proved below is a genuinely generic
characteristic-function assembly mechanism (a diagonal/3ε argument in the style of
truncation-based CLT proofs going back to classical Bernstein-blocking and Lévy-continuity
techniques), not a formalization of any specific Romano–Wolf theorem statement. It is
correctly described as a *proof technique* used in that literature, not as "the
Romano–Wolf theorem." The file and declaration names are kept (to avoid churn in
downstream imports), but no citation to a specific numbered theorem is made below.

`lean/SteinGate/BoundedFunctoriality.lean` documents the unbounded extension of the
bounded finite-range CLT (SB-H8) as "research-grade, not formalized", listing two gaps:
(i) an unbounded-marginal covariance inequality, and (ii) the truncation assembly itself.
Gap (i) has since been closed in the kernel by `lean/SteinGate/Davydov.lean`
(`abs_cov_le_davydov`, the moment form of Rio's inequality). This file closes gap (ii): the
**truncation-scheme convergence theorem** — the 3ε/diagonal argument that
upgrades "CLT for every truncation level" plus "uniformly small truncation
error" to the CLT for the unbounded statistic.

## The mechanism

Let `S n` be the normalized statistics (laws `νS n`) and `T τ n` the level-`τ`
truncated normalized statistics (laws `νT τ n`), on a common probability
space. Assume:

* **per-level CLT**: for every `τ`, `νT τ n ⇒ N(0, ρ τ)` as `n → ∞`
  (this is what `bounded_finite_range_clt` delivers, since the truncated
  field is bounded);
* **variance recovery**: `ρ τ → 1` as `τ → ∞`;
* **uniform truncation error**: `E|S n − T τ n| ≤ ε τ` for all `n`, with
  `ε τ → 0` (in applications, by Cauchy–Schwarz from the tail variance, which
  the Davydov envelope `abs_cov_le_davydov` controls uniformly in `n` under a
  `(2+δ)`-moment bound).

Then `νS n ⇒ N(0,1)`. Proof: for fixed `t`, the characteristic functions
satisfy the 3ε estimate
`|φ_{S_n}(t) − e^{−t²/2}|
  ≤ |t|·ε τ + |φ_{T^τ_n}(t) − e^{−ρ_τ t²/2}| + |e^{−ρ_τ t²/2} − e^{−t²/2}|`
— the first term by the elementary perturbation bound
`|E e^{itX} − E e^{itY}| ≤ |t|·E|X − Y|` (`norm_charFun_map_sub_le`, via
`|e^{iθ} − 1| ≤ |θ|`), the second by the per-level CLT (Lévy continuity,
forward direction), the third by continuity of the Gaussian CF in the
variance. Choose `τ` then `n`. Lévy continuity (backward direction,
`ProbabilityMeasure.tendsto_of_tendsto_charFun`) concludes.

## What this closes and what honestly remains

Closed here: the assembly mechanism (ii), as
`tendsto_gaussian_of_truncation_scheme` — no `sorry`, standard axioms. What
remains user-side for a concrete unbounded field: instantiating the three
hypotheses — the per-level CLT from `bounded_finite_range_clt` applied to the
clamped field (`Davydov.clamp`), and the two quantitative inputs from the
`(2+δ)`-moment bound via `abs_cov_le_davydov` — routine instantiation in the
established hypothesis-interface discipline, not new mathematics.

**Reference.** The truncation/3ε assembly technique below is standalone and generic (see
the attribution note above — it is not a formalization of a specific Romano–Wolf theorem).
E. Rio (1993), *Ann. Inst. H. Poincaré* **29**, 587–597; Yu. A. Davydov (1968), for the
covariance inequality this mechanism is meant to be combined with.
-/
import Mathlib
import SteinGate.Lattice.Davydov

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology Complex

/-! ## The characteristic-function perturbation bound -/

/-- `|e^{ix} − 1| ≤ |x|`, in the `x * I` orientation used by `charFun`. -/
lemma norm_exp_ofReal_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  rw [mul_comm]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)

/-- The complex exponential `ω ↦ e^{i t X(ω)}` of an a.e.-measurable real
random variable is integrable (it is unimodular, and the measure is finite). -/
lemma integrable_cexp_mul_I {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    Integrable (fun ω => Complex.exp ((t : ℂ) * (X ω : ℂ) * Complex.I)) μ := by
  have hcont : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun ω => Complex.exp ((t : ℂ) * (X ω : ℂ) * Complex.I)) μ :=
    (hcont.measurable.comp_aemeasurable hX).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' hmeas ?_
  filter_upwards with ω
  rw [show (t : ℂ) * (X ω : ℂ) * Complex.I = ((t * X ω : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **Characteristic-function perturbation bound.** *For real random variables
`S, T` on a common probability space,*
`‖φ_S(t) − φ_T(t)‖ ≤ |t| · E|S − T|` — the elementary Slutsky-type estimate
from `|e^{iθ} − 1| ≤ |θ|`. -/
theorem norm_charFun_map_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S T : Ω → ℝ} (hS : AEMeasurable S μ)
    (hT : AEMeasurable T μ) (hint : Integrable (fun ω => S ω - T ω) μ) (t : ℝ) :
    ‖charFun (μ.map S) t - charFun (μ.map T) t‖
      ≤ |t| * ∫ ω, |S ω - T ω| ∂μ := by
  have hcont : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
    fun_prop
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hS hcont.aestronglyMeasurable,
    integral_map hT hcont.aestronglyMeasurable,
    ← integral_sub (integrable_cexp_mul_I μ hS t) (integrable_cexp_mul_I μ hT t)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hptw : ∀ ω : Ω,
      ‖Complex.exp ((t : ℂ) * (S ω : ℂ) * Complex.I)
          - Complex.exp ((t : ℂ) * (T ω : ℂ) * Complex.I)‖
        ≤ |t| * |S ω - T ω| := by
    intro ω
    have hfac : Complex.exp ((t : ℂ) * (S ω : ℂ) * Complex.I)
          - Complex.exp ((t : ℂ) * (T ω : ℂ) * Complex.I)
        = Complex.exp ((t : ℂ) * (T ω : ℂ) * Complex.I)
          * (Complex.exp (((t * (S ω - T ω) : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hfac, norm_mul,
      show (t : ℂ) * (T ω : ℂ) * Complex.I = ((t * T ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (norm_exp_ofReal_mul_I_sub_one_le _).trans (le_of_eq ?_)
    rw [abs_mul]
  calc ∫ ω, ‖Complex.exp ((t : ℂ) * (S ω : ℂ) * Complex.I)
        - Complex.exp ((t : ℂ) * (T ω : ℂ) * Complex.I)‖ ∂μ
      ≤ ∫ ω, |t| * |S ω - T ω| ∂μ := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => norm_nonneg _)
          (hint.abs.const_mul |t|)
          (Filter.Eventually.of_forall hptw)
    _ = |t| * ∫ ω, |S ω - T ω| ∂μ := integral_const_mul _ _

/-! ## The truncation-scheme convergence theorem -/

/-- **The Romano–Wolf truncation-scheme CLT** (SB-H8, the assembly mechanism).
*Let `S n` be normalized statistics with laws `νS n`, and `T τ n` level-`τ`
truncated versions with laws `νT τ n`, on a common probability space. If*

* *(per-level CLT)* `νT τ · ⇒ N(0, ρ τ)` *for every level* `τ`,
* *(variance recovery)* `ρ τ → 1`,
* *(uniform truncation error)* `E|S n − T τ n| ≤ ε τ` *for all* `n`, *with*
  `ε τ → 0`,

*then* `νS · ⇒ N(0,1)`. The 3ε characteristic-function argument: perturbation
(`norm_charFun_map_sub_le`), per-level convergence (Lévy, forward), and
continuity of the Gaussian CF in its variance; conclude by Lévy continuity
(backward). -/
theorem tendsto_gaussian_of_truncation_scheme
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → ℝ) (T : ℕ → ℕ → Ω → ℝ)
    (hSm : ∀ n, AEMeasurable (S n) μ) (hTm : ∀ τ n, AEMeasurable (T τ n) μ)
    (hint : ∀ τ n, Integrable (fun ω => S n ω - T τ n ω) μ)
    (ρ : ℕ → NNReal) (hρ : Tendsto ρ atTop (𝓝 1))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hR : ∀ τ n, (∫ ω, |S n ω - T τ n ω| ∂μ) ≤ ε τ)
    (νS : ℕ → ProbabilityMeasure ℝ) (hνS : ∀ n, (νS n : Measure ℝ) = μ.map (S n))
    (νT : ℕ → ℕ → ProbabilityMeasure ℝ)
    (hνT : ∀ τ n, (νT τ n : Measure ℝ) = μ.map (T τ n))
    (hT : ∀ τ, Tendsto (νT τ) atTop
      (𝓝 (⟨gaussianReal 0 (ρ τ), inferInstance⟩ : ProbabilityMeasure ℝ))) :
    Tendsto νS atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- (a) the perturbation bound, uniform in n
  have hpert : ∀ τ n,
      dist (charFun (νS n : Measure ℝ) t) (charFun (νT τ n : Measure ℝ) t)
        ≤ |t| * ε τ := by
    intro τ n
    rw [dist_eq_norm, hνS, hνT]
    exact (norm_charFun_map_sub_le μ (hSm n) (hTm τ n) (hint τ n) t).trans
      (mul_le_mul_of_nonneg_left (hR τ n) (abs_nonneg t))
  -- (b) the Gaussian CF is continuous in the variance
  have hG : Tendsto (fun τ => charFun (gaussianReal 0 (ρ τ)) t) atTop
      (𝓝 (charFun (gaussianReal 0 (1 : NNReal)) t)) := by
    simp only [charFun_gaussianReal]
    refine (Complex.continuous_exp.tendsto _).comp ?_
    refine Tendsto.sub tendsto_const_nhds (Tendsto.div_const ?_ _)
    refine Tendsto.mul_const _ ?_
    have hcoe : Continuous fun v : NNReal => ((v : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp NNReal.continuous_coe
    exact (hcoe.tendsto 1).comp hρ
  -- (c) choose the truncation level τ
  have hchoice : ∀ᶠ τ in atTop, |t| * ε τ < δ / 3
      ∧ dist (charFun (gaussianReal 0 (ρ τ)) t)
          (charFun (gaussianReal 0 (1 : NNReal)) t) < δ / 3 := by
    have h1 : Tendsto (fun τ => |t| * ε τ) atTop (𝓝 0) := by
      simpa using hε.const_mul |t|
    filter_upwards [h1.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < δ / 3)),
      hG.eventually (Metric.ball_mem_nhds _ (by linarith : (0:ℝ) < δ / 3))] with τ hτ1 hτ2
    exact ⟨hτ1, hτ2⟩
  obtain ⟨τ, hτ1, hτ2⟩ := hchoice.exists
  -- (d) the per-level CLT at level τ, at the charFun level
  have hTconv : Tendsto (fun n => charFun (νT τ n : Measure ℝ) t) atTop
      (𝓝 (charFun (gaussianReal 0 (ρ τ)) t)) :=
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun).mp (hT τ) t
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTconv (δ / 3) (by linarith)
  -- (e) assemble the 3ε estimate
  refine ⟨N, fun n hn => ?_⟩
  calc dist (charFun (νS n : Measure ℝ) t) (charFun (gaussianReal 0 (1 : NNReal)) t)
      ≤ dist (charFun (νS n : Measure ℝ) t) (charFun (νT τ n : Measure ℝ) t)
        + dist (charFun (νT τ n : Measure ℝ) t) (charFun (gaussianReal 0 (ρ τ)) t)
        + dist (charFun (gaussianReal 0 (ρ τ)) t)
            (charFun (gaussianReal 0 (1 : NNReal)) t) := dist_triangle4 _ _ _ _
    _ < δ / 3 + δ / 3 + δ / 3 :=
        add_lt_add (add_lt_add ((hpert τ n).trans_lt hτ1) (hN n hn)) hτ2
    _ = δ := by ring

end SteinGate
