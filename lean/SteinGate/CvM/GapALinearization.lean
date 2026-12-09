/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Gap A: the Hájek-projection linearization of the spatial CvM discrepancy

Lean 4 artifact for the paper "A spatial Cramér–von Mises test for
independence of random fields". `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`
(Gap A) flagged the linearization step "sits between the test statistic
and a functional `BoundedFunctoriality` can consume... this is genuinely
new proof engineering, not a slot-in" — no file in the repo formally
carried out the Hájek projection turning the raw discrepancy
`D_n(x,y) = Ĥ_{n,t}(x,y) − F̂_n(x)F̂_n(y)` into a bounded, centered,
range-0 site functional. This file supplies the first pieces:

* `sample_cov_recenter_identity` — **the exact recentering identity**, a
  purely algebraic fact for a finite family of real pairs `(p_a, q_a)`
  and *arbitrary* recentering constants `c, d` (not just the sample
  means): the sample covariance `(1/n)Σp_aq_a − p̄q̄` equals
  `(1/n)Σ(p_a−c)(q_a−d) − (p̄−c)(q̄−d)`. No probability, no mixing, no
  independence — this is the algebraic core of every Hájek-projection
  argument for a product-of-empirical-means statistic, and it is
  *exact*, not asymptotic.
* Specialised to the spatial lag-`t` discrepancy **at a general base
  site `a`** (`X : (ℤ×ℤ) → Ω → ℝ`, matching `BoundedFunctoriality.lean`'s
  lattice convention, thresholds `x y : ℝ`): `linearizedTerm` is the
  leading term
  `ψ_{a,x,y}(ω) = (1{X_a≤x}(ω) − P(X_a≤x))(1{X_{a+t}≤y}(ω) − P(X_{a+t}≤y))`;
  `integral_linearizedTerm_eq_indicatorCov` shows `E[ψ_{a,x,y}]` is
  *exactly* `indicatorCov μ {X_a≤x} {X_{a+t}≤y}` (Bolthausen's own
  null-hypothesis quantity at site `a` — `gammaField μ X t x y` is the
  `a=0` special case, `SteinGate.Integrability.gammaField`) — in
  particular `ψ_{a,x,y}` is exactly centered under the lag-`t`
  independence null at every site `a`; `abs_linearizedTerm_le_one` shows
  it is bounded by `1` — together, `ψ_{a,x,y}` is a genuine bounded,
  centered, range-`0` (single-site) field functional at *every* site
  `a`, the input shape `BoundedFunctoriality.lean`'s
  `bounded_finite_range_clt` needs for a growing-window sum over `a`.
* `integral_sq_linearizedTerm_diff_le` — **the pseudo-metric
  identification**: for a fixed `y` (the general two-threshold case
  follows by the standard Minkowski/triangle argument combining this
  with the symmetric `y`-move — documented, not formalised here),
  `E[(ψ_{a,x,y} − ψ_{a,x',y})²] ≤ |P(X_a≤x) − P(X_a≤x')|`, uniformly in
  the base site `a`. This identifies the natural pseudo-metric
  `d(x,x') := √|F(x)−F(x')|` for the process `(x,y) ↦ ψ_{a,x,y}` —
  exactly the metric a chaining/Dudley argument
  (`lean/SteinGate/SltDudley.lean`, `lean/SteinGate/BernsteinMaximal.lean`) needs
  its sub-Gaussian or local-cgf bound to scale with, and (via
  `lean/SteinGate/VarianceScaledMixingCovariance.lean`'s field-form
  corollary) exactly what a *pairwise*, cross-site covariance bound
  between `ψ_{a,x,y}−ψ_{a,x',y}` and `ψ_{b,x,y}−ψ_{b,x',y}` needs as
  its per-site second-moment input.

## Why the base site `a` matters (this file's generalization)

An earlier version of this file hardcoded the base site to `0`
(`ψ_{x,y}(ω) = (1{X_0≤x}−F(x))(1{X_t≤y}−F(y))`), matching
`gammaField`'s own single-pair convention. That is enough to identify
`ψ` with Bolthausen's null-hypothesis quantity, but a *window-summed*
statistic `Σ_{a∈window} ψ_{a,x,y}` — and a *pairwise* covariance bound
between the terms at two different sites `a, b` in that sum (needed for
`Var(window sum)`, `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s items 1–2)
— needs `ψ` itself defined at an arbitrary site `a`, not just `0`. This
file now carries that base site as an explicit parameter throughout;
none of the proofs needed anything special about `0` as opposed to a
general `a` — the site `0` was never anything but "some fixed site,"
so every proof below is verbatim the same argument, just parameterized.

## What this file does NOT do (honest scope boundary)

This is *not* a finished local cgf bound. The window-summed identity and
its probabilistic negligibility (`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s
items 1–2) are not built here — this file supplies the per-site building
blocks (now at a general site `a`) those items need to instantiate.
-/
import Mathlib
import SteinGate.Lattice.Frechet

namespace SteinGate

open MeasureTheory Set Finset

/-! ## Part 1: the exact recentering identity (pure algebra) -/

section RecenterIdentity

variable {ι : Type*}

/--
**The exact sample-covariance recentering identity.** *For a finite family of
pairs `(p_a, q_a) : ℝ × ℝ` indexed by `a ∈ s` and **arbitrary** constants `c, d : ℝ`
(not just the sample means `p̄, q̄`),*
$$\frac{1}{n}\sum_{a \in s} p_a q_a - \bar p \bar q
  = \frac{1}{n}\sum_{a \in s} (p_a - c)(q_a - d) - (\bar p - c)(\bar q - d),$$
*where `n = |s|`, `p̄ = (1/n)Σp_a`, `q̄ = (1/n)Σq_a`.* This is the algebraic core of
every Hájek-projection argument for a product-of-empirical-means statistic: taking
`c = F(x)`, `d = F(y)` (the true marginal probabilities) turns the empirical-marginal
product `F̂_n(x)F̂_n(y)` into the centered site-sum `(1/n)Σψ_{x,y}` plus an *exact*,
not merely asymptotic, quadratic remainder `(p̄-c)(q̄-d)`.

**Proof idea.** Expand `(p_a-c)(q_a-d) = (p_a-p̄+p̄-c)(q_a-q̄+q̄-d)` and use
`Σ(p_a-p̄) = Σ(q_a-q̄) = 0` to kill the cross terms, leaving the sample covariance plus
the `(p̄-c)(q̄-d)` correction.
-/
theorem sample_cov_recenter_identity
    (s : Finset ι) (hs : s.Nonempty) (p q : ι → ℝ) (c d : ℝ) :
    (s.card : ℝ)⁻¹ * ∑ a ∈ s, p a * q a
        - ((s.card : ℝ)⁻¹ * (∑ a ∈ s, p a)) * ((s.card : ℝ)⁻¹ * (∑ a ∈ s, q a))
      = (s.card : ℝ)⁻¹ * ∑ a ∈ s, (p a - c) * (q a - d)
        - ((s.card : ℝ)⁻¹ * (∑ a ∈ s, p a) - c) * ((s.card : ℝ)⁻¹ * (∑ a ∈ s, q a) - d) := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hn_ne : (s.card : ℝ) ≠ 0 := hn_pos.ne'
  set n : ℝ := (s.card : ℝ) with hn_def
  set pbar : ℝ := n⁻¹ * (∑ a ∈ s, p a) with hpbar_def
  set qbar : ℝ := n⁻¹ * (∑ a ∈ s, q a) with hqbar_def
  have hpsum_eq : ∑ a ∈ s, p a = n * pbar := by
    rw [hpbar_def]; rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  have hqsum_eq : ∑ a ∈ s, q a = n * qbar := by
    rw [hqbar_def]; rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  have hsum_p_center : ∑ a ∈ s, (p a - pbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hn_def, hpsum_eq]
    ring
  have hsum_q_center : ∑ a ∈ s, (q a - qbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hn_def, hqsum_eq]
    ring
  have hexpand : ∀ a ∈ s, (p a - c) * (q a - d)
      = (p a - pbar) * (q a - qbar) + (pbar - c) * (q a - qbar) + (qbar - d) * (p a - pbar)
        + (pbar - c) * (qbar - d) := by
    intro a _; ring
  have hsum_expand : ∑ a ∈ s, (p a - c) * (q a - d)
      = ∑ a ∈ s, (p a - pbar) * (q a - qbar)
        + (pbar - c) * ∑ a ∈ s, (q a - qbar)
        + (qbar - d) * ∑ a ∈ s, (p a - pbar)
        + n * ((pbar - c) * (qbar - d)) := by
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, ← hn_def]
  have hexp2 : ∀ a ∈ s, (p a - pbar) * (q a - qbar)
      = p a * q a - pbar * q a - qbar * p a + pbar * qbar := fun a _ => by ring
  have hpbar_mul : pbar * ∑ a ∈ s, q a = n * (pbar * qbar) := by rw [hqsum_eq]; ring
  have hqbar_mul : qbar * ∑ a ∈ s, p a = n * (qbar * pbar) := by rw [hpsum_eq]; ring
  have hsum_pq_center : ∑ a ∈ s, (p a - pbar) * (q a - qbar)
      = ∑ a ∈ s, p a * q a - n * (pbar * qbar) := by
    rw [Finset.sum_congr rfl hexp2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, ← hn_def, hpbar_mul, hqbar_mul]
    ring
  rw [hsum_expand, hsum_p_center, hsum_q_center, hsum_pq_center]
  simp only [mul_zero, add_zero]
  field_simp
  ring

end RecenterIdentity

/-! ## Part 2: the linearized site functional for the lag-`t` spatial discrepancy -/

section LinearizedTerm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
/-- Pointwise fact: the product of two `{0,1}`-indicators is the indicator of the
intersection. -/
private lemma indicator_mul_indicator_eq {A B : Set Ω} (ω : Ω) :
    A.indicator (1 : Ω → ℝ) ω * B.indicator (1 : Ω → ℝ) ω
      = (A ∩ B).indicator (1 : Ω → ℝ) ω := by
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB, Set.mem_inter_iff]

/--
**The leading (linear) term of the Hájek projection, at a general base site `a`.**
*For a field `X : (ℤ×ℤ) → Ω → ℝ`, a base site `a : ℤ×ℤ`, a lag `t : ℤ × ℤ`, and
thresholds `x y : ℝ`,*
$$\psi_{a,x,y}(\omega) = \bigl(\mathbf 1\{X_a(\omega) \le x\} - \mathbb P(X_a \le x)\bigr)
  \bigl(\mathbf 1\{X_{a+t}(\omega) \le y\} - \mathbb P(X_{a+t} \le y)\bigr).$$
*This is exactly the site functional `sample_cov_recenter_identity` produces as the
leading term when `c, d` are the true marginal probabilities* — a genuine bounded,
range-`0` field functional at every site `a`, the shape `BoundedFunctoriality.lean`
consumes for a window sum over `a`.
-/
noncomputable def linearizedTerm (μ : Measure Ω) (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ)
    (x y : ℝ) (ω : Ω) : ℝ :=
  ({ω | X a ω ≤ x}.indicator (1 : Ω → ℝ) ω - μ.real {ω | X a ω ≤ x})
    * ({ω | X (a + t) ω ≤ y}.indicator (1 : Ω → ℝ) ω - μ.real {ω | X (a + t) ω ≤ y})

/-- **Boundedness.** `|ψ_{a,x,y}| ≤ 1` — no independence, mixing, or CDF hypothesis
needed; just `μ.real` of any set lies in `[0,1]` on a probability measure. -/
theorem abs_linearizedTerm_le_one (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ) (x y : ℝ) (ω : Ω) :
    |linearizedTerm μ X a t x y ω| ≤ 1 := by
  unfold linearizedTerm
  have hA : μ.real {ω | X a ω ≤ x} ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hB : μ.real {ω | X (a + t) ω ≤ y} ∈ Set.Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [abs_mul]
  have h1 : |{ω | X a ω ≤ x}.indicator (1 : Ω → ℝ) ω - μ.real {ω | X a ω ≤ x}| ≤ 1 := by
    rw [Set.indicator_apply]; simp only [Pi.one_apply]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      [linarith [hA.1, hA.2]; linarith [hA.1, hA.2]; linarith [hA.1, hA.2]; linarith [hA.1, hA.2]]
  have h2 : |{ω | X (a + t) ω ≤ y}.indicator (1 : Ω → ℝ) ω
      - μ.real {ω | X (a + t) ω ≤ y}| ≤ 1 := by
    rw [Set.indicator_apply]; simp only [Pi.one_apply]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      [linarith [hB.1, hB.2]; linarith [hB.1, hB.2]; linarith [hB.1, hB.2]; linarith [hB.1, hB.2]]
  calc |{ω | X a ω ≤ x}.indicator (1 : Ω → ℝ) ω - μ.real {ω | X a ω ≤ x}|
        * |{ω | X (a + t) ω ≤ y}.indicator (1 : Ω → ℝ) ω - μ.real {ω | X (a + t) ω ≤ y}|
      ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    _ = 1 := by ring

omit [IsProbabilityMeasure μ] in
/-- **Measurability.** `ψ_{a,x,y}` is measurable whenever `X a, X (a+t)` are. -/
theorem measurable_linearizedTerm (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ) (x y : ℝ)
    (hXam : Measurable (X a)) (hXatm : Measurable (X (a + t))) :
    Measurable (linearizedTerm μ X a t x y) := by
  unfold linearizedTerm
  exact ((measurable_const.indicator (hXam measurableSet_Iic)).sub measurable_const).mul
    ((measurable_const.indicator (hXatm measurableSet_Iic)).sub measurable_const)

/-- **`E[ψ_{a,x,y}] = indicatorCov μ {X_a≤x} {X_{a+t}≤y}` exactly**
(`= gammaField μ X t x y` when `a = 0`). No asymptotics: this is a finite identity for
every `n`, using only measurability of `X a, X (a+t)` and linearity of the integral on a
probability space. In particular, under Bolthausen's lag-`t` independence null hypothesis
at site `a`, `ψ_{a,x,y}` is *exactly* centered. -/
theorem integral_linearizedTerm_eq_indicatorCov
    (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ) (x y : ℝ)
    (hXam : Measurable (X a)) (hXatm : Measurable (X (a + t))) :
    ∫ ω, linearizedTerm μ X a t x y ω ∂μ
      = indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ y} := by
  set A : Set Ω := {ω | X a ω ≤ x} with hA_def
  set B : Set Ω := {ω | X (a + t) ω ≤ y} with hB_def
  have hmeasA : MeasurableSet A := hXam measurableSet_Iic
  have hmeasB : MeasurableSet B := hXatm measurableSet_Iic
  have hmeasAB : MeasurableSet (A ∩ B) := hmeasA.inter hmeasB
  set p : ℝ := μ.real A with hp_def
  set q : ℝ := μ.real B with hq_def
  have hptw : ∀ ω, linearizedTerm μ X a t x y ω
      = (A ∩ B).indicator (1 : Ω → ℝ) ω
        - p * B.indicator (1 : Ω → ℝ) ω - q * A.indicator (1 : Ω → ℝ) ω + p * q := by
    intro ω
    show (A.indicator (1 : Ω → ℝ) ω - p) * (B.indicator (1 : Ω → ℝ) ω - q) = _
    rw [← indicator_mul_indicator_eq]
    ring
  have hintA : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const 1).indicator hmeasA
  have hintB : Integrable (B.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const 1).indicator hmeasB
  have hintAB : Integrable ((A ∩ B).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const 1).indicator hmeasAB
  calc ∫ ω, linearizedTerm μ X a t x y ω ∂μ
      = ∫ ω, ((A ∩ B).indicator (1 : Ω → ℝ) ω
          - p * B.indicator (1 : Ω → ℝ) ω - q * A.indicator (1 : Ω → ℝ) ω
          + p * q) ∂μ := by
        exact integral_congr_ae (ae_of_all μ hptw)
    _ = (∫ ω, (A ∩ B).indicator (1 : Ω → ℝ) ω ∂μ)
          - p * (∫ ω, B.indicator (1 : Ω → ℝ) ω ∂μ)
          - q * (∫ ω, A.indicator (1 : Ω → ℝ) ω ∂μ) + p * q := by
        have hint1 : Integrable
            (fun ω => (A ∩ B).indicator (1 : Ω → ℝ) ω - p * B.indicator (1 : Ω → ℝ) ω) μ :=
          hintAB.sub (hintB.const_mul p)
        have hint2 : Integrable
            (fun ω => (A ∩ B).indicator (1 : Ω → ℝ) ω - p * B.indicator (1 : Ω → ℝ) ω
              - q * A.indicator (1 : Ω → ℝ) ω) μ :=
          hint1.sub (hintA.const_mul q)
        rw [integral_add hint2 (integrable_const (p * q)), integral_sub hint1 (hintA.const_mul q),
          integral_sub hintAB (hintB.const_mul p), integral_const_mul, integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ = μ.real (A ∩ B) - p * μ.real B - q * μ.real A + p * q := by
        rw [integral_indicator_one hmeasAB, integral_indicator_one hmeasB,
          integral_indicator_one hmeasA]
    _ = indicatorCov μ A B := by
        unfold indicatorCov; rw [← hp_def, ← hq_def]; ring

end LinearizedTerm

/-! ## Part 3: the pseudo-metric identification -/

section PseudoMetric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
/-- The single-coordinate increment: `1{X≤x} − 1{X≤x'}` is exactly `±` the indicator
of the interval between `x'` and `x` — an idempotent `{0,1}`-valued (or its negation)
random variable, whichever order `x, x'` come in. -/
private lemma sq_diff_indicator_eq (X : Ω → ℝ) (x x' : ℝ) (ω : Ω) :
    ({ω | X ω ≤ x}.indicator (1 : Ω → ℝ) ω
        - {ω | X ω ≤ x'}.indicator (1 : Ω → ℝ) ω) ^ 2
      = |{ω | X ω ≤ x}.indicator (1 : Ω → ℝ) ω
          - {ω | X ω ≤ x'}.indicator (1 : Ω → ℝ) ω| := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> norm_num

/-- **The pseudo-metric identification (single coordinate, fixed `y`, general base
site `a`).** *`E[(ψ_{a,x,y} − ψ_{a,x',y})²] ≤ |F_a(x) − F_a(x')|`* where
`F_a(z) = μ.real{X_a ≤ z}` is the (marginal) CDF of the field at site `a`. This identifies
the natural pseudo-metric `d(x,x') := √|F_a(x)−F_a(x')|` — the metric a chaining/Dudley
argument's sub-Gaussian or local-cgf bound needs to scale with, in place of a constant
tied only to the crude range bound `|ψ_{a,x,y}| ≤ 1` — uniformly in the base site `a`,
which is exactly what a *pairwise*, cross-site covariance bound (`a` vs. a different site
`b`) needs as its per-site second-moment input.

**Proof idea.** `ψ_{a,x,y} − ψ_{a,x',y} = (Δ − ΔF)·(1{X_{a+t}≤y} − F_{a+t}(y))` where
`Δ = 1{X_a≤x} − 1{X_a≤x'}` and `ΔF = F_a(x) − F_a(x')`; the second factor is bounded by
`1`, so `E[(ψ_{a,x,y}−ψ_{a,x',y})²] ≤ E[(Δ−ΔF)²] = Var(Δ)`. Since `E[Δ] = ΔF` exactly and
`Δ² = |Δ|` pointwise (an indicator, up to sign), `E[Δ²] = E[|Δ|] = |ΔF|`
(`Δ`'s support is exactly the symmetric-difference event, of measure `|ΔF|`), so
`Var(Δ) = E[Δ²] − (E[Δ])² = |ΔF| − ΔF² ≤ |ΔF|`. -/
theorem integral_sq_linearizedTerm_diff_le
    (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ) (x x' y : ℝ)
    (hXam : Measurable (X a)) (hXatm : Measurable (X (a + t))) :
    ∫ ω, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2 ∂μ
      ≤ |μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}| := by
  set A : Set Ω := {ω | X a ω ≤ x} with hA_def
  set A' : Set Ω := {ω | X a ω ≤ x'} with hA'_def
  set B : Set Ω := {ω | X (a + t) ω ≤ y} with hB_def
  have hmeasA : MeasurableSet A := hXam measurableSet_Iic
  have hmeasA' : MeasurableSet A' := hXam measurableSet_Iic
  have hmeasB : MeasurableSet B := hXatm measurableSet_Iic
  set Δ : Ω → ℝ := fun ω => A.indicator (1 : Ω → ℝ) ω - A'.indicator (1 : Ω → ℝ) ω
    with hΔ_def
  set ΔF : ℝ := μ.real A - μ.real A' with hΔF_def
  -- Step 1: pointwise, `(ψ_{a,x,y}-ψ_{a,x',y})² ≤ (Δ-ΔF)²`.
  have hdiff_eq : ∀ ω, linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω
      = (Δ ω - ΔF) * (B.indicator (1 : Ω → ℝ) ω - μ.real B) := by
    intro ω
    show ({ω | X a ω ≤ x}.indicator (1 : Ω → ℝ) ω - μ.real A)
          * (B.indicator (1 : Ω → ℝ) ω - μ.real B)
        - ({ω | X a ω ≤ x'}.indicator (1 : Ω → ℝ) ω - μ.real A')
          * (B.indicator (1 : Ω → ℝ) ω - μ.real B) = _
    rw [hΔ_def, hΔF_def]; ring
  have hB_bound : ∀ ω, (B.indicator (1 : Ω → ℝ) ω - μ.real B) ^ 2 ≤ 1 := by
    intro ω
    have h01 : B.indicator (1 : Ω → ℝ) ω = 0 ∨ B.indicator (1 : Ω → ℝ) ω = 1 := by
      rw [Set.indicator_apply]; split_ifs <;> simp
    have hb01 : μ.real B ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    rcases h01 with h0 | h1
    · rw [h0]; nlinarith [hb01.1, hb01.2]
    · rw [h1]; nlinarith [hb01.1, hb01.2]
  have hpointwise_le : ∀ ω,
      (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2 ≤ (Δ ω - ΔF) ^ 2 := by
    intro ω
    rw [hdiff_eq ω, mul_pow]
    calc (Δ ω - ΔF) ^ 2 * (B.indicator (1 : Ω → ℝ) ω - μ.real B) ^ 2
        ≤ (Δ ω - ΔF) ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left (hB_bound ω) (sq_nonneg _)
      _ = (Δ ω - ΔF) ^ 2 := by ring
  -- Step 2: `E[(Δ-ΔF)²] = |ΔF|` exactly.
  have hΔ_sq_eq_abs : ∀ ω, Δ ω ^ 2 = |Δ ω| := sq_diff_indicator_eq (X a) x x'
  have hEΔ : ∫ ω, Δ ω ∂μ = ΔF := by
    have hsub : ∫ ω, (A.indicator (1 : Ω → ℝ) ω - A'.indicator (1 : Ω → ℝ) ω) ∂μ =
        ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂μ - ∫ ω, A'.indicator (1 : Ω → ℝ) ω ∂μ :=
      integral_sub ((integrable_const (μ := μ) (1 : ℝ)).indicator hmeasA)
        ((integrable_const (μ := μ) (1 : ℝ)).indicator hmeasA')
    change ∫ ω, (A.indicator (1 : Ω → ℝ) ω - A'.indicator (1 : Ω → ℝ) ω) ∂μ = ΔF
    rw [hsub, integral_indicator_one hmeasA, integral_indicator_one hmeasA']
  have hEΔabs : ∫ ω, |Δ ω| ∂μ = |ΔF| := by
    -- `{X_a≤x}` and `{X_a≤x'}` are nested, so `Δ` has a fixed sign — no symmetric-difference
    -- machinery needed, just monotonicity of `μ.real` and of the indicator.
    rcases le_total x x' with hxx' | hxx'
    · -- `x ≤ x'`: `A ⊆ A'`, so `Δ ≤ 0` pointwise and `ΔF ≤ 0`.
      have hAsub : A ⊆ A' := fun ω hω => le_trans hω hxx'
      have hΔ_nonpos : ∀ ω, Δ ω ≤ 0 := by
        intro ω
        have h1 : A.indicator (1 : Ω → ℝ) ω ≤ A'.indicator (1 : Ω → ℝ) ω := by
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hAsub hω)]
          · rw [Set.indicator_of_notMem hω]
            exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
        simp only [hΔ_def]; linarith
      have hΔF_nonpos : ΔF ≤ 0 := by
        have hmono := measureReal_mono (μ := μ) hAsub (measure_ne_top μ A')
        rw [hΔF_def]; linarith
      simp_rw [fun ω => abs_of_nonpos (hΔ_nonpos ω)]
      rw [integral_neg, hEΔ, abs_of_nonpos hΔF_nonpos]
    · -- `x' ≤ x`: `A' ⊆ A`, so `Δ ≥ 0` pointwise and `ΔF ≥ 0`.
      have hA'sub : A' ⊆ A := fun ω hω => le_trans hω hxx'
      have hΔ_nonneg : ∀ ω, 0 ≤ Δ ω := by
        intro ω
        have h1 : A'.indicator (1 : Ω → ℝ) ω ≤ A.indicator (1 : Ω → ℝ) ω := by
          by_cases hω : ω ∈ A'
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hA'sub hω)]
          · rw [Set.indicator_of_notMem hω]
            exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
        simp only [hΔ_def]; linarith
      have hΔF_nonneg : 0 ≤ ΔF := by
        have hmono := measureReal_mono (μ := μ) hA'sub (measure_ne_top μ A)
        rw [hΔF_def]; linarith
      simp_rw [fun ω => abs_of_nonneg (hΔ_nonneg ω)]
      rw [hEΔ, abs_of_nonneg hΔF_nonneg]
  -- Step 3: assemble `E[(Δ-ΔF)²] = |ΔF| - ΔF² ≤ |ΔF|`.
  have hΔ_int : Integrable Δ μ :=
    ((integrable_const 1).indicator hmeasA).sub ((integrable_const 1).indicator hmeasA')
  have hΔ_bdd : ∀ ω, |Δ ω| ≤ 1 := by
    intro ω
    rw [hΔ_def]
    have h1 : A.indicator (1 : Ω → ℝ) ω ∈ Set.Icc (0:ℝ) 1 := by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; exact ⟨zero_le_one, le_refl 1⟩
      · rw [Set.indicator_of_notMem hω]; exact ⟨le_refl 0, zero_le_one⟩
    have h2 : A'.indicator (1 : Ω → ℝ) ω ∈ Set.Icc (0:ℝ) 1 := by
      by_cases hω : ω ∈ A'
      · rw [Set.indicator_of_mem hω]; exact ⟨zero_le_one, le_refl 1⟩
      · rw [Set.indicator_of_notMem hω]; exact ⟨le_refl 0, zero_le_one⟩
    rw [abs_le]; constructor <;> [linarith [h1.1, h1.2, h2.1, h2.2]; linarith [h1.1, h1.2, h2.1, h2.2]]
  have hΔsq_int : Integrable (fun ω => Δ ω ^ 2) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ))
      (hΔ_int.1.aemeasurable.pow_const 2).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc Δ ω ^ 2 = |Δ ω| ^ 2 := by rw [sq_abs]
      _ ≤ 1 ^ 2 := by apply pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd ω)
      _ = 1 := by ring
  have hexpand : ∀ ω, (Δ ω - ΔF) ^ 2 = Δ ω ^ 2 - 2 * ΔF * Δ ω + ΔF ^ 2 := fun ω => by ring
  have hΔdiff_int : Integrable (fun ω => (Δ ω - ΔF) ^ 2) μ := by
    rw [show (fun ω => (Δ ω - ΔF) ^ 2) = (fun ω => Δ ω ^ 2 - 2 * ΔF * Δ ω + ΔF ^ 2) from
      funext hexpand]
    exact (hΔsq_int.sub (hΔ_int.const_mul (2 * ΔF))).add (integrable_const (ΔF ^ 2))
  have hEΔsq : ∫ ω, Δ ω ^ 2 ∂μ = |ΔF| := by
    rw [show (fun ω => Δ ω ^ 2) = (fun ω => |Δ ω|) from funext hΔ_sq_eq_abs, hEΔabs]
  have hint_sub : Integrable (fun ω => Δ ω ^ 2 - 2 * ΔF * Δ ω) μ :=
    hΔsq_int.sub (hΔ_int.const_mul (2 * ΔF))
  have hE_diff_sq : ∫ ω, (Δ ω - ΔF) ^ 2 ∂μ = |ΔF| - ΔF ^ 2 := by
    rw [show (fun ω => (Δ ω - ΔF) ^ 2) = (fun ω => Δ ω ^ 2 - 2 * ΔF * Δ ω + ΔF ^ 2) from
      funext hexpand]
    rw [integral_add hint_sub (integrable_const (ΔF ^ 2)),
      integral_sub hΔsq_int (hΔ_int.const_mul (2 * ΔF)), integral_const_mul, hEΔ, hEΔsq,
      integral_const, probReal_univ, one_smul]
    ring
  have hψ_meas : Measurable
      (fun ω => linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) :=
    (measurable_linearizedTerm X a t x y hXam hXatm).sub
      (measurable_linearizedTerm X a t x' y hXam hXatm)
  have hψ_bdd : ∀ ω, |linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω| ≤ 2 := by
    intro ω
    calc |linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω|
        ≤ |linearizedTerm μ X a t x y ω| + |linearizedTerm μ X a t x' y ω| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_linearizedTerm_le_one X a t x y ω)
          (abs_linearizedTerm_le_one X a t x' y ω)
      _ = 2 := by ring
  have hfinal_int : Integrable
      (fun ω => (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2) μ := by
    apply Integrable.mono' (integrable_const (4:ℝ)) (hψ_meas.pow_const 2).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2
        = |linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω| ^ 2 := (sq_abs _).symm
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hψ_bdd ω) 2
      _ = 4 := by ring
  calc ∫ ω, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2 ∂μ
      ≤ ∫ ω, (Δ ω - ΔF) ^ 2 ∂μ := by
        apply integral_mono hfinal_int hΔdiff_int hpointwise_le
    _ = |ΔF| - ΔF ^ 2 := hE_diff_sq
    _ ≤ |ΔF| := by nlinarith [sq_nonneg ΔF]

end PseudoMetric

end SteinGate
