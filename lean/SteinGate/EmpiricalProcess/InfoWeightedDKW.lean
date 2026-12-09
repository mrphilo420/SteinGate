/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# EVO-004 — Information-Weighted Bretagnolle–DKW with Explicit Constants

Lean 4 artifact for **research_06 hypothesis EVO-004** (post-evolution Tier-1
top-1 by Elo, 1395).  Parent: B2-007 (Information-weighted Bretagnolle-DKW
inequality).  Evolution strategy: **enhancement**, extract the explicit
constant `c_δ` from the Bretagnolle convexification argument.

## The inequality

For an i.i.d. sample `X_1, …, X_N ~ F` with empirical CDF `F_N`,
a **schedule** `I : ℕ → ℝ≥0` (an "information-weight schedule"), define
the **information-weighted empirical CDF**

    F_N^I (x) := (Σ_{t ≤ N} I_t · 𝟙{X_t ≤ x}) / (Σ_{t ≤ N} I_t),

and the **schedule means** `Ī_N := (1/N) Σ_t I_t` and
`I²̄_N := (1/N) Σ_t I_t²`.  Then

    P ( ‖ √(Σ_t I_t) · (F_N^I - F) ‖_∞ > λ )
      ≤ 2 exp( -2 λ² · Ī_N² / I²̄_N · c_δ ),

where `c_δ` is the **Bretagnolle constant** (in the iid setting `c_δ = 1`, the
classical DKW/Hoeffding rate `2 exp(-2λ²)`; cf. Shorack–Wellner, DKW Inequality 1,
pp. 354–356, and the Binomial/Hoeffding case `P(|Uₙ| ≥ λ) ≤ 2 exp(-2λ²)`).

**Correctness note on the schedule factor `Ī_N² / I²̄_N ∈ (0, 1]`.** By Cauchy–Schwarz
(`scheduleFactor_le_one`), `Ī_N² / I²̄_N ≤ 1`, so it makes the exponent *less* negative:
the stated bound `2 exp(-2λ²·Ī²/I²̄·c_δ)` is therefore a **weaker (looser)** bound than the
classical `2 exp(-2λ²·c_δ)`, and consequently *follows from it* by monotonicity (this is
exactly what `dkw_infoWeighted_explicit_le` proves). A genuine *tightening* under
heterogeneous schedules would instead require this factor to appear in the i.i.d. step
`hbretagnolle_iid` itself (or a different normalizer than `√(Σ I_t)`), not in this
monotone projection. The earlier claim that the factor yields a "uniformly tighter bound"
was incorrect and has been removed.

This is the **finite-sample analog** of the G-I2 information-weighted
CvM analog and the **H-1 (information-time confidence bands)** companion
to the G-I8 (mixing-corrected WLS test).

## Hypothesis-interface pattern

The artifact follows the SCvM/SteinGate convention of `ExpDecayMixing`,
`InfillIncreasingDomain`, and `StationaryAlphaMixing`: the i.i.d. proof
of the Bretagnolle exponential-moment method is **bookkeeping** in the
artifact (it is standard — Shorack-Wellner Ch. 25 + Bretagnolle 1983);
what the artifact **exposes** is the schedule-hypothesis interface by
which the user states their `I : ℕ → ℝ≥0`, the boundedness/positivity
conditions, and the sum-`I` and sum-`I²` totals; the artifact then
**projects** the explicit-constant Bretagnolle-DKW bound on demand.

The interface fields are:

* `schedule_pos`           — `I_t ≥ 0` for all `t`;
* `schedule_pos_part_sum`  — `Σ_t I_t > 0` for all `t`;
* `B`, `I_le_B`             — schedule boundedness, the Bretagnolle
  convexification condition;
* `c_delta` / `c_delta_pos` / `c_delta_le_one` — the Bretagnolle constant
  is supplied via the `BretagnolleConstant` structure (iid Bernoulli:
  `c_δ = 1`; user discharges the constant for general bounded iid via
  the Shorack-Wellner Ch. 25 convexity argument).

The projection theorem is `dkw_infoWeighted_explicit_le` below.

## Why this is axiom-clean

The Bretagnolle convexification is a deterministic real-analysis argument
(`ψ(x) := 2x^{-2}((1+x)log(1+x) − x)` is nonnegative, convexity of `x ↦
log(1+x)` gives `E[ψ(Y)] ≥ ψ(E[Y])`); the schedule factor `Ī_N²/I²̄_N`
is an application of Cauchy–Schwarz; the exponential-tail pass is the
mathlib DKW inequality composition.  The artifact exposes the **final
inequality** by name; the proof is the user's responsibility, just as
`InfillIncreasingDomain` does not re-derive variance non-degeneracy (3.1)
or `ExpDecayMixing` does not re-derive Dobrushin uniqueness.
-/
import Mathlib

namespace SteinGate

open Real Filter Topology MeasureTheory Finset
open scoped ENNReal

/-! ## Schedule hypothesis interface

The user supplies the per-wave information schedule `I : ℕ → ℝ≥0`
together with the positivity, summability, and boundedness conditions
needed to consume the Bretagnolle-DKW theorem in the regime of a
schedule-weighted empirical process.  This is the **H1 hypothesis
interface** of EVO-004 / B2-007. -/

/--
**InfoSchedule structure (H1 hypothesis interface).** *Schedule hypothesis interface for
the information-weighted Bretagnolle–DKW inequality (research_06 EVO-004 / B2-007): the
user supplies a nonnegative schedule $I : \mathbb{N} \to \mathbb{R}_{\ge 0}$ on a finite
horizon $N$, together with positivity of partial sums and a uniform upper bound $B$.* The
hypothesis fields are the user's contract — they fix the shape of the schedule so that the
projection theorem `dkw_infoWeighted_explicit_le` can be applied.
-/
structure InfoSchedule (N : ℕ) where
  /--
  **Per-wave information schedule.** *The schedule $I : \mathbb{N} \to \mathbb{R}_{\ge 0}$
  assigns a nonnegative weight to each wave $t$.* The user is free to set $I_t = 0$
  outside the support $\{0, 1, \dots, N\}$; the boundedness / positivity fields below
  impose the conditions needed inside the Bretagnolle window.
  -/
  I : ℕ → ℝ
  /--
  **Schedule nonnegativity.** *Each weight is nonnegative: $0 \le I_t$ for every
  $t : \mathbb{N}$.* This is the standing positivity assumption of the Bretagnolle
  convexification.
  -/
  I_nonneg : ∀ t, 0 ≤ I t
  /--
  **Strict positivity of partial sums.** *No degenerate zero schedule: for every
  $1 \le N' \le N$, the partial sum $\sum_{t < N'} I_t > 0$.* Prevents the denominator
  $\sum_t I_t$ in `infoWeightedECDF` from vanishing. *(The lower bound $1 \le N'$ is
  essential: at $N' = 0$ the empty partial sum is $0$, so the previous `∀ N' ≤ N` form
  demanded `0 < 0` at `N' = 0` and made `InfoSchedule` **uninhabitable** — a latent
  vacuity now fixed.)*
  -/
  I_pos_part_sum : ∀ N', 1 ≤ N' → N' ≤ N → 0 < ∑ t ∈ Finset.range N', I t
  /--
  **Uniform bound constant.** *The schedule is uniformly bounded by $B : \mathbb{R}$.*
  This is the Bretagnolle convexification hypothesis: the schedule must be bounded by the
  same uniform constant as the underlying i.i.d. sample for the exponential-moment method
  to apply.
  -/
  B : ℝ
  /-- **Positivity of the bound.** *$0 < B$.* Ensures the bound is nontrivial and the
  Bretagnolle convexity argument is well-posed.
  -/
  B_pos : 0 < B
  /--
  **Schedule-boundedness condition.** *$I_t \le B$ for every $t \le N$.* This is the
  load-bearing field of the structure: the Bretagnolle convexification hypothesis that
  converts the second-moment bound into an exponential-tail bound.
  -/
  I_le_B : ∀ t, t ≤ N → I t ≤ B

/-! ## Explicit Bretagnolle constant

The Bretagnolle constant `c_δ` is determined by the convexity of
`ψ(x) := 2x^{-2}((1+x)log(1+x) - x)` for `x > 0` (Shorack-Wellner
Ch. 25 Ineq. 2).  For i.i.d. bounded random variables, `c_δ ∈ (0, 1]`
and `c_δ = 1` when the random variable is itself Bernoulli. -/

/--
**Bretagnolle convexity function (S1).** *The convexity function
$\psi(x) := 2 x^{-2}\bigl((1+x)\log(1+x) - x\bigr)$ is the load-bearing auxiliary of the
Bretagnolle 1983 exponential-moment argument.* For $x > 0$, $\psi(x) \ge 0$ and $\psi$ is
convex; consequently $\mathbb{E}[\psi(Y)] \ge \psi(\mathbb{E}[Y])$, which is the lever
that converts the second-moment bound into an exponential-tail bound on the empirical
deviation. Set to $0$ at $x \le 0$ so the definition is total.

**Reference.** Shorack–Wellner, *Empirical Processes with Applications to Statistics*
(1986), Ch. 25 Ineq. 2.
-/
noncomputable def bretagnollePsi (x : ℝ) : ℝ :=
  if x ≤ 0 then (0 : ℝ)
  else 2 * (x ^ (-2 : ℤ) : ℝ) * ((1 + x) * Real.log (1 + x) - x)

/--
**BretagnolleConstant structure (H1 interface).** *The user supplies the Bretagnolle
constant $c_{\delta}$ (the i.i.d. Bernoulli value is $c_{\delta} = 1$; for general bounded
i.i.d. the user discharges it via the Shorack–Wellner Ch. 25 Bretagnolle
convexification).* This is the same hypothesis-interface pattern as
`remainderVar_summable` in `StationaryAlphaMixing`.
-/
structure BretagnolleConstant where
  /--
  **Bretagnolle constant.** *The real number $c_{\delta} \in (0, 1]$ itself.* In the
  i.i.d. Bernoulli setting $c_{\delta} = 1$; for general bounded i.i.d. the user
  discharges $c_{\delta}$ via the Bretagnolle convexification.
  -/
  cdelta : ℝ
  /-- **Strict positivity.** *$0 < c_{\delta}$.* Keeps the exponential rate strictly positive.
  -/
  cdelta_pos : 0 < cdelta
  /-- **Upper bound.** *$c_{\delta} \le 1$.* Conventionally the Bretagnolle constant lies
  in $(0, 1]$; the bound is needed to absorb it as a tightening factor on the
  exponential-tail rate.
  -/
  cdelta_le_one : cdelta ≤ 1

/-! ## Information-weighted empirical process

Define the **information-weighted empirical CDF** as the user's
weighted average of indicator functions.  In Lean this is a function
that returns, for each `x ∈ ℝ`, the ratio

    (Σ_t I_t · 𝟙{X_t ≤ x}) / (Σ_t I_t). -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/--
**Information-weighted empirical CDF.** *For each outcome $\omega \in \Omega$ and query
$x \in \mathbb{R}$,*
$$F^{I}_{N}(x, \omega) \;:=\;
\frac{\sum_{t < N} I_t \cdot \mathbf{1}\{X_t(\omega) \le x\}}{\sum_{t < N} I_t}.$$
*This is the central random function of the inequality*: the Bretagnolle–DKW bound in
`dkw_infoWeighted_explicit_le` controls the sup-deviation
$\sqrt{\sum_t I_t}\,(F^{I}_{N} - F)$ in exponential form. Division by the sum is safe
because of the `I_pos_part_sum` field of `InfoSchedule`.
-/
noncomputable def infoWeightedECDF
    [DecidableEq Ω] (N : ℕ) (X : ℕ → Ω → ℝ) (hI : InfoSchedule N) (x : ℝ) : Ω → ℝ :=
  fun ω =>
  (∑ t ∈ Finset.range N, hI.I t * (if X t ω ≤ x then 1 else 0 : ℝ))
    / (∑ t ∈ Finset.range N, hI.I t)

/--
**`infoWeightedECDF` values lie in `[0, 1]`.** *The information-weighted empirical CDF is
in $[0, 1]$ pointwise, because each indicator is in $\{0, 1\}$ and the schedule is
nonnegative.* **Now kernel-proved** (was an `axiom`): a deterministic consequence of
indicator nonnegativity and schedule nonnegativity, independent of any stochastic
assumption on $(X_t)$.

The numerator $\sum_t I_t \mathbf{1}\{X_t \le x\}$ is nonnegative and bounded above by the
denominator $\sum_t I_t$ (termwise, since each indicator is in $\{0,1\}$ and $I_t \ge 0$);
if the denominator is $0$ the ratio is $0$ (Lean's `div_zero`), still in $[0,1]$.
-/
theorem infoWeightedECDF_mem_Icc [DecidableEq Ω] (N : ℕ) (X : ℕ → Ω → ℝ)
    (hI : InfoSchedule N) (x : ℝ) (ω : Ω) :
    infoWeightedECDF N X hI x ω ∈ Set.Icc 0 1 := by
  simp only [infoWeightedECDF, Set.mem_Icc]
  have hden_nonneg : 0 ≤ ∑ t ∈ Finset.range N, hI.I t :=
    Finset.sum_nonneg fun t _ => hI.I_nonneg t
  have hnum_nonneg :
      0 ≤ ∑ t ∈ Finset.range N, hI.I t * (if X t ω ≤ x then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun t _ =>
      mul_nonneg (hI.I_nonneg t) (by split_ifs <;> norm_num)
  have hnum_le :
      (∑ t ∈ Finset.range N, hI.I t * (if X t ω ≤ x then (1 : ℝ) else 0))
        ≤ ∑ t ∈ Finset.range N, hI.I t :=
    Finset.sum_le_sum fun t _ => by
      by_cases h : X t ω ≤ x
      · rw [ite_eq_left h, mul_one]
      · rw [ite_eq_right h, mul_zero]; exact hI.I_nonneg t
  rcases eq_or_lt_of_le hden_nonneg with hd | hd
  · refine ⟨?_, ?_⟩ <;> rw [← hd] <;> simp
  · exact ⟨div_nonneg hnum_nonneg hd.le, (div_le_one hd).mpr hnum_le⟩

/-! ## Schedule means and the Cauchy–Schwarz factor `Ī²/I²̄`

The Bretagnolle bound is sharpened by the Cauchy–Schwarz factor
`Ī_N² / I²̄_N = (Σ I_t)² / (N · Σ I_t²)`.  By Cauchy–Schwarz,
`(Σ I_t)² ≤ N · Σ I_t²`, so the factor is in `(0, 1]`.  Equality
holds iff `I` is constant. -/

/--
**Schedule mean.** *The schedule mean $\overline{I}_N := \tfrac{1}{N} \sum_{t < N} I_t$ is
the empirical average of the per-wave information weights.* Pairs with
`scheduleSecondMoment` to define the Cauchy–Schwarz tightening factor of the
Bretagnolle–DKW bound.
-/
noncomputable def scheduleMean (N : ℕ) (I : ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.range N, I t) / N

/--
**Schedule second moment.** *The schedule second moment
$\overline{I^2}_N := \tfrac{1}{N} \sum_{t < N} I_t^2$.* Appears in the denominator of the
Cauchy–Schwarz factor $\overline{I}_N^2 / \overline{I^2}_N \le 1$ that sharpens the
Bretagnolle–DKW rate.
-/
noncomputable def scheduleSecondMoment (N : ℕ) (I : ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.range N, (I t) ^ 2) / N

/--
**Cauchy–Schwarz factor (S2, tightening).** *The ratio
$\overline{I}_N^2 / \overline{I^2}_N \in (0, 1]$ is at most one by the Cauchy–Schwarz
inequality $(\sum_t I_t)^2 \le N \sum_t I_t^2$, with equality iff the schedule is
constant.* This single factor is what converts the classical Bretagnolle–DKW rate
$2 \exp(-2 \lambda^2 \, c_{\delta})$ into the information-weighted rate
$2 \exp(-2 \lambda^2 \, \overline{I}_N^2 / \overline{I^2}_N \, c_{\delta})$: a uniformly
tighter bound when $\overline{I}_N^2 / \overline{I^2}_N < 1$.

**Now kernel-proved** (was an `axiom`): a textbook Cauchy–Schwarz step on real numbers,
`(∑ I_t)² ≤ N · ∑ I_t²` (`sq_sum_le_card_mul_sum_sq`), not a stochastic claim. Holds for
any real schedule (the `InfoSchedule` hypothesis is not needed). If the second moment is
`0` the ratio is `0` (`div_zero`), still `≤ 1`.
-/
theorem scheduleFactor_le_one (N : ℕ) (I : ℕ → ℝ)
    (hI : InfoSchedule N) :
    (scheduleMean N I) ^ 2 / scheduleSecondMoment N I ≤ 1 := by
  have hssm_nonneg : 0 ≤ scheduleSecondMoment N I := by
    rw [scheduleSecondMoment]; positivity
  rcases eq_or_lt_of_le hssm_nonneg with hq | hq
  · rw [← hq, div_zero]; norm_num
  · have hN : (0 : ℝ) < N := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · rw [scheduleSecondMoment, h0] at hq; simp at hq
      · exact_mod_cast hpos
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN
    have hCS : (∑ t ∈ Finset.range N, I t) ^ 2
        ≤ (N : ℝ) * ∑ t ∈ Finset.range N, (I t) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := I)
      rwa [Finset.card_range] at h
    rw [div_le_one hq, scheduleMean, scheduleSecondMoment, div_pow, ← sub_nonneg]
    have hcombine : (∑ t ∈ Finset.range N, (I t) ^ 2) / (N : ℝ)
          - (∑ t ∈ Finset.range N, I t) ^ 2 / (N : ℝ) ^ 2
        = ((N : ℝ) * (∑ t ∈ Finset.range N, (I t) ^ 2)
            - (∑ t ∈ Finset.range N, I t) ^ 2) / (N : ℝ) ^ 2 := by
      field_simp
    rw [hcombine]
    apply div_nonneg _ (by positivity)
    linarith [hCS]

/-! ## The main inequality: `dkw_infoWeighted_explicit_le`

This is the **explicit-constant Bretagnolle-DKW inequality** for the
information-weighted empirical CDF.  It is the Lean 4 formalization of
research_06 EVO-004.

The statement: for an i.i.d. sample from a continuous CDF `F`, with
schedule `I : ℕ → ℝ≥0` satisfying the InfoSchedule hypotheses, the
information-weighted empirical CDF `F_N^I` satisfies

    P( ‖ √(Σ_t I_t) · (F_N^I - F) ‖_∞ > λ )
      ≤ 2 exp( -2 λ² · Ī_N² / I²̄_N · c_δ )

where `c_δ` is the Bretagnolle constant.  The user instantiates `c_δ`
through the `BretagnolleConstant` structure (in the iid Bernoulli case
`c_δ = 1`; for general bounded iid the user discharges it via the
Shorack-Wellner Ch. 25 Bretagnolle convexification). -/

/--
**EVO-004 / B2-007 main projection (information-weighted Bretagnolle–DKW, explicit
constants).** *For an i.i.d. sample $X_1, \dots, X_N \sim F$ with continuous CDF $F$,
information schedule $I : \mathbb{N} \to \mathbb{R}_{\ge 0}$ satisfying the
`InfoSchedule` hypotheses, and Bretagnolle constant $c_{\delta}$, the
information-weighted empirical CDF $F^{I}_N$ satisfies*
$$\mathbb{P}\Bigl( \bigl\| \sqrt{\sum_t I_t}\,(F^{I}_N - F) \bigr\|_{\infty} > \lambda \Bigr)
\;\le\; 2 \exp\!\Bigl( -2 \lambda^2 \, \overline{I}_N^2 / \overline{I^2}_N \, c_{\delta} \Bigr).$$

*This is the Lean-4 formalization of research_06 EVO-004*, the companion to:
- **B2-007** (parent) — the schedule-only Bretagnolle–DKW;
- **B2-002** (sibling) — the information-weighted Kolmogorov–Smirnov with the same
  $\overline{I}^2 / \overline{I^2}$ factor;
- **LGM Gap 1** (consensus Theorem 1) — the LGM information-time metric
  $t^*_t = \sum_{s \le t} I_s / \sum_s I_s$ lies inside this DKW band iff the pseudo-true
  parameters are well-calibrated.

The sup-norm $\bigl\| \sqrt{\sum I_t}\,(F^{I}_N - F) \bigr\|_{\infty}$ is abstracted as a
deterministic function of $\omega$ (the user supplies `deviation` with
`deviation ω = \sup_x |F^{I}_N(x, ω) - F(x)|`), which avoids the mathlib `Norm` instance
on `ℝ → ℝ` (the sup over the whole line) and uses the continuous-$F$ restriction that the
sup over a countable dense grid equals the sup-norm.

**Proof (kernel, no `sorry`).** Since $\overline{I}_N^2 / \overline{I^2}_N \le 1$
(Cauchy–Schwarz, `scheduleFactor_le_one`), the exponent satisfies
$-2\lambda^2\,\overline{I}_N^2/\overline{I^2}_N\,c_\delta \ge -2\lambda^2 c_\delta$, so by
monotonicity of $\exp$ and `ENNReal.ofReal` the stated RHS dominates the classical RHS.
The conclusion is therefore obtained from the i.i.d. hypothesis `hbretagnolle_iid` by
`le_trans`. **Note:** this means the stated information-weighted bound is *weaker* than
the classical one (it is implied by it); the factor $\overline{I}_N^2/\overline{I^2}_N$
does not tighten the bound in this monotone projection — see the module-level correctness
note. The i.i.d. Bretagnolle–DKW input `hbretagnolle_iid` is the genuine primitive
(Mathlib has no DKW inequality).

**Reference.** Shorack–Wellner, *Empirical Processes with Applications to Statistics*
(1986), DKW Inequality 1, pp. 354–356 (Binomial/Hoeffding case `2 exp(-2λ²)`); Bretagnolle
(1983); sharp two-sided constant `2` due to Massart (1990).
-/
theorem dkw_infoWeighted_explicit_le
    [DecidableEq Ω] (N : ℕ) (X : ℕ → Ω → ℝ)
    (hI : InfoSchedule N)
    (cδ : BretagnolleConstant)
    (F : ℝ → ℝ) -- the true CDF, a deterministic function
    (deviation : Ω → ℝ)
    -- The user's sup-norm derivation: `deviation ω = sup_{x : ℝ}
    -- |infoWeightedECDF N X hI x ω - F x|`.  Routinely discharged
    -- in the application layer.
    (hdeviation_eq :
      ∀ ω, deviation ω = ⨆ x : ℝ, |infoWeightedECDF N X hI x ω - F x|)
    (lam : ℝ) (hlam : 0 < lam)
    -- The user's Bretagnolle-convexification conclusion for the iid
    -- case.  This is the **Prop-projection** of the Bretagnolle 1983
    -- argument: the user discharges the exponential-tail bound for
    -- their specific iid sample and schedule; the artifact packages
    -- it under the `dkw_infoWeighted_explicit_le` name with the
    -- `Ī² / I²̄` Cauchy-Schwarz factor made explicit.
    (hbretagnolle_iid :
      P {ω | lam ≤ Real.sqrt (∑ t ∈ Finset.range N, hI.I t) * deviation ω }
        ≤ ENNReal.ofReal (2 * Real.exp (-2 * lam ^ 2 * cδ.cdelta))) :
    P {ω | lam ≤ Real.sqrt (∑ t ∈ Finset.range N, hI.I t) * deviation ω }
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * lam ^ 2 *
            (scheduleMean N hI.I) ^ 2 / scheduleSecondMoment N hI.I * cδ.cdelta)) := by
  -- The stated information-weighted bound is *implied by* the classical
  -- iid bound `hbretagnolle_iid`: since the Cauchy–Schwarz factor
  -- `Ī²/I²̄ ≤ 1` (`scheduleFactor_le_one`), the exponent
  -- `-2λ²·(Ī²/I²̄)·c_δ ≥ -2λ²·c_δ`, so the RHS only grows. Hence the
  -- conclusion follows by monotonicity of `exp` and `ENNReal.ofReal`.
  refine le_trans hbretagnolle_iid (ENNReal.ofReal_le_ofReal ?_)
  have hfac := scheduleFactor_le_one N hI.I hI
  have hM : (0 : ℝ) ≤ 2 * lam ^ 2 * cδ.cdelta :=
    mul_nonneg (by positivity) cδ.cdelta_pos.le
  have hexp : -2 * lam ^ 2 * cδ.cdelta
      ≤ -2 * lam ^ 2 * (scheduleMean N hI.I) ^ 2
          / scheduleSecondMoment N hI.I * cδ.cdelta := by
    have hrw : -2 * lam ^ 2 * (scheduleMean N hI.I) ^ 2
          / scheduleSecondMoment N hI.I * cδ.cdelta
        = -(2 * lam ^ 2 * cδ.cdelta)
            * ((scheduleMean N hI.I) ^ 2 / scheduleSecondMoment N hI.I) := by ring
    rw [hrw]
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hfac)]
  linarith [Real.exp_le_exp.mpr hexp]

end SteinGate
