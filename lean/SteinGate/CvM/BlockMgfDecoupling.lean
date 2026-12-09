/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Two-block mgf/cgf decoupling under α-mixing

`GapAWindowSumVariance.lean`'s own docstring records the honest blocker for the tightness
argument: `BennettLocalCgf.lean`'s `local_cgf_bound_of_bounded_centered`, applied to the
*whole* window sum, gives a local cgf bound whose valid range `|t| ≤ (2√|s|)⁻¹` **shrinks**
as the window grows — useless for the increasing-domain asymptotic regime this test needs.
The fix sketched there (not attempted) is a **blocking argument**: split the window into
blocks, give each *block* a fixed, window-size-independent bound, and combine blocks via
approximate independence under mixing — exactly the role `BlockingCLT.lean`'s
`stein_blocking_identity`/`norm_steinDefect_map_le` play for the CLT-*convergence* case, but
those are built around the unimodular characteristic-function exponent `z = iλ` (every
`‖e^{iλS}‖ = 1` estimate they use is specific to a purely imaginary exponent) and do not
transfer to a real exponent `z = t`, where `e^{tS}` is bounded but not unimodular.

This file supplies the missing real-exponent analogue: **not** a re-derivation of the
characteristic-function blocking identity, but a direct application of the *bounded*
(non-centered) covariance-mixing bound `CovarianceBound.lean`'s
`abs_cov_le_four_mul_alphaMixCoef` to the pair `(exp(tS₁), exp(tS₂))` for two blocks `S₁, S₂`
measurable w.r.t. far-apart σ-algebras. Since `exp(tS_i)` is bounded (as `S_i` is bounded)
even though not centered, the *same* mixing-covariance primitive Bolthausen's own `A₃` term
uses applies here without modification — the new content is recognizing that the mgf itself
(not a linear/centered functional of the field) is exactly the kind of bounded, measurable
pair that primitive was built for.

* `mgf_add_two_blocks_le` — **the two-block mgf decoupling bound**: for bounded, measurable
  `S₁` (w.r.t. `mM`), `S₂` (w.r.t. `mN`),
  $$\mathrm{mgf}(S_1+S_2,t) \le \mathrm{mgf}(S_1,t)\cdot\mathrm{mgf}(S_2,t)
    + 4\,e^{|t|b_1}e^{|t|b_2}\cdot\alpha(\mathfrak M,\mathfrak N).$$
* `mgf_pos_of_bounded`, `mgf_ge_of_bounded` — positivity and the pointwise lower bound
  `mgf(S_i,t) ≥ e^{-|t|b_i}` needed to convert the multiplicative bound above into an
  additive cumulant bound.
* `cgf_add_two_blocks_le` — **the two-block cgf/cumulant decoupling bound**, the form a
  Bernstein-chaining argument actually consumes:
  $$\mathrm{cgf}(S_1+S_2,t) \le \mathrm{cgf}(S_1,t) + \mathrm{cgf}(S_2,t)
    + 4\,e^{2|t|(b_1+b_2)}\cdot\alpha(\mathfrak M,\mathfrak N).$$

## What this does not do

This is the two-block decoupling primitive only. Assembling it into a genuine `K`-block
(dyadic-chaining-scale) additive cgf bound — telescoping the mixing remainder across all
pairs of blocks the way `GapAWindowSumVariance.lean`'s `sum_min_alpha_deltaF_le` telescopes
pairwise covariances via `Z2.sum_dist_far_le` — is real, comparable-sized remaining work,
not attempted here. Nor does this address the entropy/chaining assembly itself
(`BernsteinMaximal.lean`'s `expected_max_bernstein` still needs a genuinely `n`-independent
`(C, v, b)` triple across an entire dyadic net, not just a pairwise decoupling bound).
-/
import Mathlib
import SteinGate.Lattice.CovarianceBound
import SteinGate.Lattice.Mixing

namespace SteinGate

open MeasureTheory ProbabilityTheory Real

section MgfBasics

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Ambient helper: a bounded measurable real function is integrable against a
probability measure. -/
private theorem integrable_of_bounded {f : Ω → ℝ} {K : ℝ} (hf : Measurable f)
    (hK : ∀ ω, |f ω| ≤ K) : Integrable f μ :=
  Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hK ω)

/-- **Positivity of the mgf.** For any measurable `S` and real `t`, `mgf S μ t > 0` (the
integral of a strictly positive, bounded function against a probability measure). -/
theorem mgf_pos_of_bounded {S : Ω → ℝ} (hS : Measurable S) {b : ℝ} (hb : ∀ ω, |S ω| ≤ b)
    (t : ℝ) : 0 < mgf S μ t := by
  unfold mgf
  have hint : Integrable (fun ω => Real.exp (t * S ω)) μ :=
    integrable_of_bounded ((hS.const_mul t).exp) (K := Real.exp (|t| * b)) (fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc t * S ω ≤ |t * S ω| := le_abs_self _
        _ = |t| * |S ω| := abs_mul t (S ω)
        _ ≤ |t| * b := mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg t))
  exact integral_exp_pos hint

/-- **Pointwise lower bound for the mgf of a bounded variable.** `mgf S μ t ≥ e^{-|t|b}`
when `|S| ≤ b` a.e. — the pointwise bound `e^{tS(ω)} ≥ e^{-|t|b}` integrated against a
probability measure. -/
theorem mgf_ge_of_bounded {S : Ω → ℝ} (hS : Measurable S) {b : ℝ} (hb : ∀ ω, |S ω| ≤ b)
    (t : ℝ) : Real.exp (-(|t| * b)) ≤ mgf S μ t := by
  unfold mgf
  have hptw : ∀ ω, Real.exp (-(|t| * b)) ≤ Real.exp (t * S ω) := by
    intro ω
    apply Real.exp_le_exp.mpr
    have h1 : -(t * S ω) ≤ |t * S ω| := neg_le_abs _
    have h2 : |t * S ω| = |t| * |S ω| := abs_mul t (S ω)
    have h3 : |t| * |S ω| ≤ |t| * b := mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg t)
    linarith [h1, h2, h3]
  have hint : Integrable (fun ω => Real.exp (t * S ω)) μ :=
    integrable_of_bounded ((hS.const_mul t).exp) (K := Real.exp (|t| * b)) (fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc t * S ω ≤ |t * S ω| := le_abs_self _
        _ = |t| * |S ω| := abs_mul t (S ω)
        _ ≤ |t| * b := mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg t))
  calc Real.exp (-(|t| * b)) = ∫ _ω : Ω, Real.exp (-(|t| * b)) ∂μ := by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    _ ≤ ∫ ω, Real.exp (t * S ω) ∂μ :=
        integral_mono (integrable_const _) hint hptw

end MgfBasics

section MgfDecoupling

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {mM mN : MeasurableSpace Ω} {S1 S2 : Ω → ℝ}

/-- **The two-block mgf decoupling bound.** *For `S₁` bounded by `b₁` and `mM`-measurable,
`S₂` bounded by `b₂` and `mN`-measurable, and any real `t`,*
$$\mathrm{mgf}(S_1+S_2,t) \le \mathrm{mgf}(S_1,t)\cdot\mathrm{mgf}(S_2,t)
  + 4\,e^{|t|b_1}e^{|t|b_2}\cdot\alpha(\mathfrak M,\mathfrak N).$$
Direct application of `CovarianceBound.lean`'s `abs_cov_le_four_mul_alphaMixCoef` to the
bounded (not centered) pair `(exp(tS₁), exp(tS₂))` — no new covariance inequality, just
recognizing the mgf pair fits the existing primitive's hypotheses. -/
theorem mgf_add_two_blocks_le
    (hmM : mM ≤ m0) (hmN : mN ≤ m0)
    (hS1 : @Measurable Ω ℝ mM _ S1) (hS2 : @Measurable Ω ℝ mN _ S2)
    {b1 b2 : ℝ} (hb1 : ∀ ω, |S1 ω| ≤ b1) (hb2 : ∀ ω, |S2 ω| ≤ b2) (t : ℝ) :
    mgf (S1 + S2) μ t
      ≤ mgf S1 μ t * mgf S2 μ t
        + 4 * Real.exp (|t| * b1) * Real.exp (|t| * b2)
          * @alphaMixCoef Ω m0 μ mM mN := by
  set X : Ω → ℝ := fun ω => Real.exp (t * S1 ω) with hX_def
  set Y : Ω → ℝ := fun ω => Real.exp (t * S2 ω) with hY_def
  have hXm : @Measurable Ω ℝ mM _ X := (hS1.const_mul t).exp
  have hYm : @Measurable Ω ℝ mN _ Y := (hS2.const_mul t).exp
  have hXb : ∀ ω, |X ω| ≤ Real.exp (|t| * b1) := by
    intro ω
    rw [hX_def, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc t * S1 ω ≤ |t * S1 ω| := le_abs_self _
      _ = |t| * |S1 ω| := abs_mul t (S1 ω)
      _ ≤ |t| * b1 := mul_le_mul_of_nonneg_left (hb1 ω) (abs_nonneg t)
  have hYb : ∀ ω, |Y ω| ≤ Real.exp (|t| * b2) := by
    intro ω
    rw [hY_def, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc t * S2 ω ≤ |t * S2 ω| := le_abs_self _
      _ = |t| * |S2 ω| := abs_mul t (S2 ω)
      _ ≤ |t| * b2 := mul_le_mul_of_nonneg_left (hb2 ω) (abs_nonneg t)
  have hcov := @abs_cov_le_four_mul_alphaMixCoef Ω m0 μ inferInstance mM mN hmM hmN
    X Y hXm hYm (Real.exp (|t| * b1)) (Real.exp (|t| * b2)) hXb hYb
    (Real.exp_pos _).le (Real.exp_pos _).le
  have hptw : ∀ ω, Real.exp (t * (S1 ω + S2 ω)) = X ω * Y ω := by
    intro ω
    rw [hX_def, hY_def, ← Real.exp_add]
    congr 1
    ring
  have heq : mgf (S1 + S2) μ t = ∫ ω, X ω * Y ω ∂μ := by
    unfold mgf
    apply integral_congr_ae
    filter_upwards with ω
    rw [Pi.add_apply, hptw]
  have heqXY : (∫ ω, X ω ∂μ) = mgf S1 μ t ∧ (∫ ω, Y ω ∂μ) = mgf S2 μ t := ⟨rfl, rfl⟩
  rw [heq]
  have hle : (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)
      ≤ |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)| := le_abs_self _
  rw [heqXY.1, heqXY.2] at hle hcov
  linarith [hle, hcov]

/-- **The two-block cgf/cumulant decoupling bound.** *For `S₁` bounded by `b₁`
(`mM`-measurable), `S₂` bounded by `b₂` (`mN`-measurable), and any real `t`,*
$$\mathrm{cgf}(S_1+S_2,t) \le \mathrm{cgf}(S_1,t) + \mathrm{cgf}(S_2,t)
  + 4\,e^{2|t|(b_1+b_2)}\cdot\alpha(\mathfrak M,\mathfrak N).$$
Converts `mgf_add_two_blocks_le`'s multiplicative bound to an additive one via
`log(AB+C) = log(AB) + log(1+C/(AB)) ≤ log A + log B + C/(AB)` (`Real.add_one_le_exp`
applied to `C/(AB)`), then bounds the remainder using `mgf_ge_of_bounded`'s lower bound on
the denominator `A·B ≥ e^{-|t|(b₁+b₂)}`. -/
theorem cgf_add_two_blocks_le
    (hmM : mM ≤ m0) (hmN : mN ≤ m0)
    (hS1 : @Measurable Ω ℝ mM _ S1) (hS2 : @Measurable Ω ℝ mN _ S2)
    {b1 b2 : ℝ} (hb1 : ∀ ω, |S1 ω| ≤ b1) (hb2 : ∀ ω, |S2 ω| ≤ b2) (t : ℝ) :
    cgf (S1 + S2) μ t ≤ cgf S1 μ t + cgf S2 μ t
      + 4 * Real.exp (2 * |t| * (b1 + b2)) * @alphaMixCoef Ω m0 μ mM mN := by
  have hS1m : @Measurable Ω ℝ m0 _ S1 := @Measurable.mono Ω ℝ mM m0 _ _ S1 hS1 hmM le_rfl
  have hS2m : @Measurable Ω ℝ m0 _ S2 := @Measurable.mono Ω ℝ mN m0 _ _ S2 hS2 hmN le_rfl
  set A : ℝ := mgf S1 μ t with hA_def
  set B : ℝ := mgf S2 μ t with hB_def
  set C : ℝ := 4 * Real.exp (|t| * b1) * Real.exp (|t| * b2)
    * @alphaMixCoef Ω m0 μ mM mN with hC_def
  have hApos : 0 < A := @mgf_pos_of_bounded Ω m0 μ _ S1 hS1m b1 hb1 t
  have hBpos : 0 < B := @mgf_pos_of_bounded Ω m0 μ _ S2 hS2m b2 hb2 t
  have hAge : Real.exp (-(|t| * b1)) ≤ A := @mgf_ge_of_bounded Ω m0 μ _ S1 hS1m b1 hb1 t
  have hBge : Real.exp (-(|t| * b2)) ≤ B := @mgf_ge_of_bounded Ω m0 μ _ S2 hS2m b2 hb2 t
  have hABge : Real.exp (-(|t| * (b1 + b2))) ≤ A * B := by
    calc Real.exp (-(|t| * (b1 + b2)))
        = Real.exp (-(|t| * b1)) * Real.exp (-(|t| * b2)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ A * B := mul_le_mul hAge hBge (Real.exp_pos _).le hApos.le
  have hCnonneg : 0 ≤ C := by
    rw [hC_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (Real.exp_pos _).le) (@alphaMixCoef_nonneg Ω m0 μ _ mM mN)
  -- Inlined re-proof of `mgf_add_two_blocks_le`'s conclusion: calling that theorem directly
  -- here triggers a `MeasurableSpace Ω` instance-search ambiguity (three candidate terms
  -- `m0, mM, mN` are simultaneously in scope, and `Measurable`'s domain argument is a
  -- typeclass slot, not a plain implicit) that does not arise when the same short argument
  -- is run as a fresh tactic block against hS1/hS2 directly, as below.
  have hmgfbound : mgf (S1 + S2) μ t ≤ A * B + C := by
    rw [hA_def, hB_def, hC_def]
    set X : Ω → ℝ := fun ω => Real.exp (t * S1 ω) with hX_def
    set Y : Ω → ℝ := fun ω => Real.exp (t * S2 ω) with hY_def
    have hXm : @Measurable Ω ℝ mM _ X := (hS1.const_mul t).exp
    have hYm : @Measurable Ω ℝ mN _ Y := (hS2.const_mul t).exp
    have hXb : ∀ ω, |X ω| ≤ Real.exp (|t| * b1) := by
      intro ω
      rw [hX_def, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc t * S1 ω ≤ |t * S1 ω| := le_abs_self _
        _ = |t| * |S1 ω| := abs_mul t (S1 ω)
        _ ≤ |t| * b1 := mul_le_mul_of_nonneg_left (hb1 ω) (abs_nonneg t)
    have hYb : ∀ ω, |Y ω| ≤ Real.exp (|t| * b2) := by
      intro ω
      rw [hY_def, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc t * S2 ω ≤ |t * S2 ω| := le_abs_self _
        _ = |t| * |S2 ω| := abs_mul t (S2 ω)
        _ ≤ |t| * b2 := mul_le_mul_of_nonneg_left (hb2 ω) (abs_nonneg t)
    have hcov := @abs_cov_le_four_mul_alphaMixCoef Ω m0 μ inferInstance mM mN hmM hmN
      X Y hXm hYm (Real.exp (|t| * b1)) (Real.exp (|t| * b2)) hXb hYb
      (Real.exp_pos _).le (Real.exp_pos _).le
    have hptw : ∀ ω, Real.exp (t * (S1 ω + S2 ω)) = X ω * Y ω := by
      intro ω
      rw [hX_def, hY_def, ← Real.exp_add]
      congr 1
      ring
    have heq : mgf (S1 + S2) μ t = ∫ ω, X ω * Y ω ∂μ := by
      unfold mgf
      apply integral_congr_ae
      filter_upwards with ω
      rw [Pi.add_apply, hptw]
    have heqXY : (∫ ω, X ω ∂μ) = mgf S1 μ t ∧ (∫ ω, Y ω ∂μ) = mgf S2 μ t := ⟨rfl, rfl⟩
    rw [heq]
    have hle : (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)
        ≤ |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)| := le_abs_self _
    rw [heqXY.1, heqXY.2] at hle hcov
    linarith [hle, hcov]
  have hS12m : @Measurable Ω ℝ m0 _ (S1 + S2) := Measurable.add (m := m0) hS1m hS2m
  have hmgfSpos : 0 < mgf (S1 + S2) μ t := @mgf_pos_of_bounded Ω m0 μ _ (S1 + S2) hS12m (b1 + b2)
    (fun ω => by
      calc |(S1 + S2) ω| = |S1 ω + S2 ω| := rfl
        _ ≤ |S1 ω| + |S2 ω| := abs_add_le _ _
        _ ≤ b1 + b2 := add_le_add (hb1 ω) (hb2 ω)) t
  unfold cgf
  have hABpos : 0 < A * B := mul_pos hApos hBpos
  have hratio_nonneg : 0 ≤ C / (A * B) := div_nonneg hCnonneg hABpos.le
  have hlog_step : Real.log (mgf (S1 + S2) μ t) ≤ Real.log (A * B + C) :=
    Real.log_le_log hmgfSpos hmgfbound
  have hlog_split : Real.log (A * B + C) = Real.log (A * B) + Real.log (1 + C / (A * B)) := by
    rw [← Real.log_mul hABpos.ne' (by positivity)]
    congr 1
    field_simp
  have hlog_bound : Real.log (1 + C / (A * B)) ≤ C / (A * B) := by
    have := Real.add_one_le_exp (C / (A * B))
    calc Real.log (1 + C / (A * B)) = Real.log (C / (A * B) + 1) := by ring_nf
      _ ≤ Real.log (Real.exp (C / (A * B))) :=
          Real.log_le_log (by positivity) this
      _ = C / (A * B) := Real.log_exp _
  have hratio_bound : C / (A * B) ≤ C / Real.exp (-(|t| * (b1 + b2))) := by
    rcases eq_or_lt_of_le hCnonneg with hC0 | hCpos
    · rw [← hC0]; simp
    · apply div_le_div_of_nonneg_left hCpos.le (Real.exp_pos _) hABge
  have hfinal : C / Real.exp (-(|t| * (b1 + b2))) = 4 * Real.exp (2 * |t| * (b1 + b2))
      * @alphaMixCoef Ω m0 μ mM mN := by
    have hexp : Real.exp (|t| * b1) * Real.exp (|t| * b2) * Real.exp (|t| * (b1 + b2))
        = Real.exp (2 * |t| * (b1 + b2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [hC_def, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    calc 4 * Real.exp (|t| * b1) * Real.exp (|t| * b2) * @alphaMixCoef Ω m0 μ mM mN
          * Real.exp (|t| * (b1 + b2))
        = 4 * (Real.exp (|t| * b1) * Real.exp (|t| * b2) * Real.exp (|t| * (b1 + b2)))
            * @alphaMixCoef Ω m0 μ mM mN := by ring
      _ = 4 * Real.exp (2 * |t| * (b1 + b2)) * @alphaMixCoef Ω m0 μ mM mN := by rw [hexp]
  calc Real.log (mgf (S1 + S2) μ t)
      ≤ Real.log (A * B + C) := hlog_step
    _ = Real.log (A * B) + Real.log (1 + C / (A * B)) := hlog_split
    _ ≤ Real.log (A * B) + C / (A * B) := by linarith [hlog_bound]
    _ ≤ Real.log (A * B) + C / Real.exp (-(|t| * (b1 + b2))) := by linarith [hratio_bound]
    _ = Real.log A + Real.log B
        + 4 * Real.exp (2 * |t| * (b1 + b2)) * @alphaMixCoef Ω m0 μ mM mN := by
        rw [Real.log_mul hApos.ne' hBpos.ne', hfinal]

end MgfDecoupling

end SteinGate
