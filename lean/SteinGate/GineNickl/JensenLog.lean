/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Jensen's inequality for `log`, without the closed-domain hypothesis

**Main result.** For a probability measure `μ` and a positive integrable `f : Ω → ℝ` with
`log ∘ f` also integrable, `∫ log(f) dμ ≤ log(∫ f dμ)`.

**Why this file exists.** Mathlib's general Jensen's inequality for concave functions
(`ConcaveOn.le_map_integral`, `Mathlib/Analysis/Convex/Integral.lean`) requires the target set
`s` to be *closed* (`IsClosed s`). `Real.log` is concave only on `Set.Ioi 0` (open,
`strictConcaveOn_log_Ioi`), and a positive-but-not-uniformly-bounded-away-from-0 integrand (the
case this project needs, for a finite sum of positive exponentials with no a priori positive
lower bound) cannot be placed inside a closed subset of `(0, ∞)`. This blocked a direct
application while formalizing the expectation-of-a-finite-max step (Giné–Nickl 2021, Lemma
3.5.12, via `Theorem 3.1.10(b)`'s log-sum-exp/Jensen argument) toward M4's bracket-residual
chaining (`Ossiander.lean`/`BRACKET_RESIDUAL_ANDERSON.md`).

**Proof.** Elementary, avoiding the `ConcaveOn`/`IsClosed` machinery entirely: the single scalar
inequality `Real.log_le_sub_one_of_pos` (`log x ≤ x - 1` for `x > 0`) applied to `x = f(ω)/m`
(where `m := ∫ f dμ > 0`) gives, pointwise, `log(f(ω)) ≤ log(m) + f(ω)/m - 1`; integrating both
sides (linearity) collapses the right side to exactly `log(m)`, since `∫ f/m dμ = m/m = 1`. No
concavity/closedness infrastructure is needed — Jensen's inequality for `log` on all of `(0, ∞)`
follows from this single secant-line bound at the mean.

**Reference.** Standard (e.g. Cover & Thomas, *Elements of Information Theory*, the same
elementary route used to prove Gibbs' inequality / nonnegativity of KL divergence).

**2026-07-15 (continuation): the expectation-of-finite-max building block CLOSED.**
`integral_finset_sup'_le_of_hasSubgaussianMGF` — Giné–Nickl (2021) Lemma 3.5.12's analogue
(expectation of a finite max of sub-Gaussian variables, via the log-sum-exp/Jensen argument,
their Theorem 3.1.10(b)): for `Xᵢ`, `i ∈ s` (`s` a nonempty finite index set), each with
sub-Gaussian MGF constant `c`, and any chaining scale `λ > 0`,
`∫ (s.sup' hs X) dμ ≤ (log (s.card) + c·λ²/2) / λ`. Proved via the pointwise bound
`s.sup' X ω ≤ log(Σᵢ exp(λXᵢω))/λ` (each term `≤` the sum, `Finset.single_le_sum`, then
`Finset.sup'_le`), `integral_log_le_log_integral_of_pos` above on the log-sum-exp, and each
`Xᵢ`'s sub-Gaussian MGF bound summed over `s`. Substitutes this project's existing
`HasSubgaussianMGF` machinery (already used in `Bretagnolle.lean`) for Giné–Nickl's own exact
Bennett/Bernstein bound (Mathlib has no Bennett inequality), at the cost of a slightly weaker but
perfectly serviceable constant. `hsup_int`/`hlogsum_int` are interfaced as explicit hypotheses
(not derived from `HasSubgaussianMGF`, which gives no ready-made integrability lemma for a finite
`sup'` or a log-sum-exp) — deriving them is a further, orthogonal side-quest not attempted here.
Sorry-free, axioms `[propext, Classical.choice, Quot.sound]`. Still remaining toward M4's
bracket-residual chaining: Giné–Nickl Theorem 3.5.13's full 4-term decomposition with the
first-passage stopping time over nested bracket partitions — substantially larger, not attempted.
-/
import Mathlib

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- **Jensen's inequality for `log`, elementary form** (no closed-domain hypothesis): for a
probability measure `μ` and a positive integrable `f`, `∫ log(f) dμ ≤ log(∫ f dμ)`. Proved via
the secant-line bound `log x ≤ x - 1` at `x = f(ω)/m`, `m := ∫ f dμ`, avoiding
`ConcaveOn.le_map_integral`'s `IsClosed` requirement (which `Real.log`'s natural domain
`Set.Ioi 0` fails). -/
theorem integral_log_le_log_integral_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω)
    (hf_int : Integrable f μ) (hlog_int : Integrable (fun ω => Real.log (f ω)) μ) :
    ∫ ω, Real.log (f ω) ∂μ ≤ Real.log (∫ ω, f ω ∂μ) := by
  set m := ∫ ω, f ω ∂μ with hmdef
  by_cases hm_pos : 0 < m
  swap
  · -- `m ≤ 0` is impossible: `f > 0` a.e. and `f` integrable, not a.e. `0`, forces `m > 0`.
    exfalso
    push Not at hm_pos
    have hm_le : m ≤ 0 := hm_pos
    have hm_nonneg : 0 ≤ m := by
      rw [hmdef]
      exact integral_nonneg_of_ae (hf_pos.mono fun ω hω => hω.le)
    have hm_zero : m = 0 := le_antisymm hm_le hm_nonneg
    have hf_ae_zero : f =ᵐ[μ] 0 := by
      rw [hmdef] at hm_zero
      exact (integral_eq_zero_iff_of_nonneg_ae (hf_pos.mono fun ω hω => hω.le) hf_int).mp hm_zero
    have hboth : (∀ᵐ ω ∂μ, (0:ℝ) < f ω ∧ f ω = 0) := hf_pos.and hf_ae_zero
    have hcontra : (∀ᵐ _ω ∂μ, False) :=
      hboth.mono fun ω ⟨h1, h2⟩ => by rw [h2] at h1; exact lt_irrefl 0 h1
    have huniv : μ Set.univ = 0 := by simpa using ae_iff.mp hcontra
    simp [measure_univ] at huniv
  · have hpt : ∀ᵐ ω ∂μ, Real.log (f ω) ≤ Real.log m + f ω / m - 1 := by
      filter_upwards [hf_pos] with ω hω
      have hratio_pos : 0 < f ω / m := div_pos hω hm_pos
      have hkey := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div (ne_of_gt hω) (ne_of_gt hm_pos)] at hkey
      linarith
    have hrhs_int : Integrable (fun ω => Real.log m + f ω / m - 1) μ :=
      ((integrable_const (Real.log m)).add (hf_int.div_const m)).sub (integrable_const 1)
    have hadd_int : Integrable (fun ω => Real.log m + f ω / m) μ :=
      (integrable_const (Real.log m)).add (hf_int.div_const m)
    calc ∫ ω, Real.log (f ω) ∂μ
        ≤ ∫ ω, (Real.log m + f ω / m - 1) ∂μ := integral_mono_ae hlog_int hrhs_int hpt
      _ = Real.log m := by
          simp only [integral_sub hadd_int (integrable_const (1 : ℝ)),
            integral_add (integrable_const (Real.log m)) (hf_int.div_const m),
            integral_const, integral_div, smul_eq_mul, probReal_univ]
          rw [← hmdef]
          field_simp
          ring

/-! ## The finite-max expectation bound (Giné–Nickl Lemma 3.5.12's analogue)

The second building block toward M4's bracket-residual chaining (`BRACKET_RESIDUAL_ANDERSON.md`):
an expectation bound on the maximum of finitely many sub-Gaussian random variables, via the
classical log-sum-exp trick (Giné–Nickl 2021 Theorem 3.1.10(b)) — `λ · max ≤ log Σᵢ exp(λXᵢ)`
pointwise, then `integral_log_le_log_integral_of_pos` above turns the expectation of the
log-sum-exp into `log Σᵢ E[exp(λXᵢ)] ≤ log(N · exp(cλ²/2))` via each `Xᵢ`'s sub-Gaussian MGF
bound, and dividing by `λ` gives the bound for that scale. Substitutes this project's existing
`HasSubgaussianMGF` machinery (already used in `Bretagnolle.lean`) for Giné–Nickl's own exact
Bennett/Bernstein bound (Mathlib has no Bennett inequality), at the cost of a slightly weaker but
perfectly serviceable constant. -/

/-- **Expectation of a finite max of sub-Gaussian variables, at a fixed chaining scale `λ`**: for
`Xᵢ`, `i ∈ s` (`s` a nonempty finite index set), each with sub-Gaussian MGF constant `c`, and any
`λ > 0`, `∫ (s.sup' hs X) dμ ≤ (log (s.card) + c·λ²/2) / λ`. The optimal `λ` (minimizing the
right side) recovers the classical `√(2c·log N)`-type bound; this file states the general-`λ`
form, letting a caller substitute the scale their chaining argument actually needs.
`hsup_int`/`hlogsum_int` are supplied explicitly (not derived from `HasSubgaussianMGF`, which
does not by itself give a ready-made integrability lemma for a finite `sup'` or for the
log-sum-exp — deriving them from scratch is a further, orthogonal side-quest not attempted
here), matching this project's convention of interfacing what is not cheaply derivable. -/
theorem integral_finset_sup'_le_of_hasSubgaussianMGF {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ}
    {c : ℝ≥0} (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {lam : ℝ} (hlam : 0 < lam)
    (hsup_int : Integrable (fun ω => s.sup' hs (fun i => X i ω)) μ)
    (hlogsum_int : Integrable (fun ω => Real.log (∑ i ∈ s, Real.exp (lam * X i ω))) μ) :
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ ≤ (Real.log (s.card : ℝ) + (c : ℝ) * lam ^ 2 / 2) / lam := by
  have hexp_int : ∀ i ∈ s, Integrable (fun ω => Real.exp (lam * X i ω)) μ :=
    fun i hi => (hX i hi).integrable_exp_mul lam
  have hsumexp_int : Integrable (fun ω => ∑ i ∈ s, Real.exp (lam * X i ω)) μ :=
    integrable_finsetSum s hexp_int
  have hsumexp_pos : ∀ᵐ ω ∂μ, 0 < ∑ i ∈ s, Real.exp (lam * X i ω) := by
    filter_upwards with ω
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  -- Pointwise: `s.sup' X i ω ≤ log (Σᵢ exp(lam * Xᵢ ω)) / lam`, via `exp(lam Xᵢω) ≤ Σⱼexp(lam Xⱼω)`
  -- for each `i` (`Finset.single_le_sum`), `log` monotone, then `Finset.sup'_le`.
  have hpt : ∀ ω, s.sup' hs (fun i => X i ω)
      ≤ Real.log (∑ i ∈ s, Real.exp (lam * X i ω)) / lam := by
    intro ω
    refine Finset.sup'_le hs _ (fun i hi => ?_)
    have hterm_le : Real.exp (lam * X i ω) ≤ ∑ j ∈ s, Real.exp (lam * X j ω) :=
      Finset.single_le_sum (f := fun j => Real.exp (lam * X j ω))
        (fun j _ => (Real.exp_pos _).le) hi
    have hlog_le : lam * X i ω ≤ Real.log (∑ j ∈ s, Real.exp (lam * X j ω)) := by
      have hle := Real.log_le_log (Real.exp_pos _) hterm_le
      rwa [Real.log_exp] at hle
    rw [le_div_iff₀ hlam, mul_comm]
    exact hlog_le
  -- Integrate the pointwise bound.
  have hdiv_int : Integrable (fun ω => Real.log (∑ i ∈ s, Real.exp (lam * X i ω)) / lam) μ :=
    hlogsum_int.div_const lam
  have hstep1 : ∫ ω, s.sup' hs (fun i => X i ω) ∂μ
      ≤ ∫ ω, Real.log (∑ i ∈ s, Real.exp (lam * X i ω)) / lam ∂μ :=
    integral_mono hsup_int hdiv_int hpt
  rw [integral_div] at hstep1
  -- Jensen (`JensenLog.lean`) on the log-sum-exp.
  have hjensen := integral_log_le_log_integral_of_pos hsumexp_pos hsumexp_int hlogsum_int
  rw [integral_finsetSum s hexp_int] at hjensen
  -- Each `mgf (X i) μ lam = ∫ exp(lam Xᵢ) dμ` is positive and `≤ exp(c·lam²/2)`.
  have hmgf_pos : ∀ i ∈ s, 0 < ∫ ω, Real.exp (lam * X i ω) ∂μ := by
    intro i hi
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le)) (hexp_int i hi)]
    have hsupp : Function.support (fun ω => Real.exp (lam * X i ω)) = Set.univ :=
      Set.eq_univ_of_forall (fun ω => (Real.exp_pos _).ne')
    rw [hsupp]
    simp [measure_univ]
  have hsum_pos : 0 < ∑ i ∈ s, ∫ ω, Real.exp (lam * X i ω) ∂μ :=
    Finset.sum_pos hmgf_pos hs
  have hmgf_le : ∀ i ∈ s, (∫ ω, Real.exp (lam * X i ω) ∂μ) ≤ Real.exp ((c : ℝ) * lam ^ 2 / 2) :=
    fun i hi => (hX i hi).mgf_le lam
  have hsum_le : (∑ i ∈ s, ∫ ω, Real.exp (lam * X i ω) ∂μ)
      ≤ (s.card : ℝ) * Real.exp ((c : ℝ) * lam ^ 2 / 2) := by
    calc (∑ i ∈ s, ∫ ω, Real.exp (lam * X i ω) ∂μ)
        ≤ ∑ _i ∈ s, Real.exp ((c : ℝ) * lam ^ 2 / 2) := Finset.sum_le_sum hmgf_le
      _ = (s.card : ℝ) * Real.exp ((c : ℝ) * lam ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hstep2 : Real.log (∑ i ∈ s, ∫ ω, Real.exp (lam * X i ω) ∂μ)
      ≤ Real.log ((s.card : ℝ) * Real.exp ((c : ℝ) * lam ^ 2 / 2)) :=
    Real.log_le_log hsum_pos hsum_le
  have hcard_pos : (0:ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  rw [Real.log_mul (ne_of_gt hcard_pos) (Real.exp_pos _).ne', Real.log_exp] at hstep2
  calc ∫ ω, s.sup' hs (fun i => X i ω) ∂μ
      ≤ (∫ ω, Real.log (∑ i ∈ s, Real.exp (lam * X i ω)) ∂μ) / lam := hstep1
    _ ≤ Real.log (∑ i ∈ s, ∫ ω, Real.exp (lam * X i ω) ∂μ) / lam :=
        div_le_div_of_nonneg_right hjensen hlam.le
    _ ≤ (Real.log (s.card : ℝ) + (c : ℝ) * lam ^ 2 / 2) / lam :=
        div_le_div_of_nonneg_right hstep2 hlam.le

end SteinGate
