/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Gap B, second-moment half: the exact Chebyshev/chaining budget criterion

`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s Gap B thread has a confirmed negative finding
(2026-07-18): the only second-moment input this repository has for the single-field lag-`t`
CvM increment is `GapAWindowSumVariance.normalizedWindowSum_variance_le`,
$$\operatorname{Var}(T_s)\ \le\ \Delta F + 32\sqrt{\Delta F}\,T,
\qquad T=\sum_{k\ge1} k\sqrt{\alpha(k)},$$
whose leading term is `ΔF^{1/2}`, not `ΔF`. The recorded reading is that this gives
Billingsley's exponent `α = 1/4 < 1/2`. This module makes the underlying *chaining budget*
statement exact and kernel-checked, in three pieces — a schedule criterion, a net-level
maximal inequality consuming it, and a verified failure of the criterion for the available
envelope. It does **not** prove tightness; it pins down precisely which inequality would be
needed.

## The three pieces

**1. The schedule criterion (`exists_chaining_thresholds`).** Let level `j` carry net edges
whose increments have second moment bounded by `V j`, and put `N j` for the level's edge
count, `a j := N j * V j` — the level-`j` union-bound numerator. If `a j ≤ b j ^ 3` for a
sequence with `∑ j, b j = S < ∞`, then for every total-increment budget `η > 0` there are
positive thresholds `ε j` with
$$\sum_j \varepsilon_j \le \eta
\quad\text{and}\quad
\sum_j \frac{a_j}{\varepsilon_j^{2}} \le \frac{S^{3}}{\eta^{2}}.$$
So the exact sufficient condition is `∑_j (N_j V_j)^{1/3} < ∞` (take
`b j = (N_j V_j)^{1/3}`). The proof is the substitution `ε j := b j·η/S` — no optimization,
no Hölder, no cube roots.

**2. The net-level maximal inequality (`measureReal_exists_link_ge_le_of_cbrt_budget`).**
Composing 1 with a level-dependent Chebyshev/Boole bound
(`measureReal_exists_ge_le_sum_div_sq`) gives, for any finite family of level increments
`Y j` with `∫ (Y j)^2 ≤ a j`,
$$\mu\Bigl\{\omega : \exists j < K,\ \varepsilon_j \le |Y_j(\omega)|\Bigr\}
  \le \frac{S^{3}}{\eta^{2}}.$$
This is a genuine *conditional* equicontinuity statement at net level: with probability at
least `1 - S^3/η^2` every level link is below its threshold, hence (by the deterministic
telescope) the chained oscillation is at most `η`. It is *not* a continuum statement: the
net-to-continuum step is exactly the missing piece, and is not claimed here.

**3. The failure for the spatial envelope (`not_summable_dyadic_budget_cbrt`,
`chebyshev_chaining_budget_diverges`).** For a dyadic schedule `ΔF_j = 2^{-j}` with `N_j`
doubling (`N_j = 2^j` — the natural cardinality of a `2^{-j}`-mesh in one threshold
coordinate), the level budget is
$$a_j \;=\; 2^{j}\Bigl(2^{-j} + 32\sqrt{2^{-j}}\,T\Bigr),$$
and its `√`-term alone grows like `(√2)^j`:
`32 T (√2)^j ≤ 2^j * spatialVarianceEnvelope T j` (arithmetic only). Consequently every
majorant `b` with `a j ≤ b j ^ 3` is unbounded, hence `¬ Summable b`: the criterion of
piece 1 is **not** satisfiable with this envelope, for any `T > 0`. Sharper still,
`chebyshev_chaining_budget_diverges` proves the union-bound budget itself diverges: for
every `q, η > 0` there is a level count `K` such that *no* threshold schedule with total
`∑_{j<K} ε j ≤ η` has `∑_{j<K} a_j/ε_j^2 ≤ q`.

## What this means, and what it does not

* ✔ The criterion is `∑_j (N_j V_j)^{1/3} < ∞`. For `N_j = 2^j` this is `V_j ≲ ρ^j` with
  `ρ < 1/2`, i.e. `V(Δ) ≲ Δ^{1+β}` for some `β > 0` — strictly stronger than the available
  `V(Δ) ~ Δ^{1/2}`.
* ✗ The available envelope fails the criterion for every `T > 0` — so no chaining schedule
  of this shape, at this variance rate, certifies tightness. This is a statement about the
  *method*, not about the truth of tightness: it says the union-bound budget computed from
  the repository's sharpest second-moment bound cannot be made small.
* ⏳ The continuum step (net → `sup` over `ℝ²`) is untouched and remains the second Gap B
  obstruction; it is not reducible to this file.
* ⏳ An exponential-mixing hypothesis `α(k) ≲ e^{-ck}` does not by itself repair piece 3:
  `T = ∑ k√α(k)` finite only changes the *constant*, not the `√Δ` exponent. Repairing the
  exponent needs a variance bound of order `Δ^{1+β}`, i.e. a genuinely sharper covariance
  estimate than `sum_min_alpha_deltaF_le`'s AM–GM loss.

## Roadmap

- ✔ `measureReal_exists_ge_le_sum_div_sq` — level-dependent Chebyshev/Boole maximal bound.
- ✔ `integral_sq_normalizedWindowSumDiff_le` — the spatial level second moment, in the exact
  form the chaining theorem consumes as `a j` (so the criterion's failure is a *rate* fact,
  not an availability fact).
- ✔ `spatialVarianceEnvelope` — the `normalizedWindowSum_variance_le` envelope at `ΔF_j = 2^{-j}`.
- ✔ `exists_chaining_thresholds` — the `∑ (N V)^{1/3} < ∞` schedule criterion.
- ✔ `measureReal_exists_link_ge_le_of_cbrt_budget` — net-level conditional equicontinuity.
- ✔ `dyadic_mul_sqrt_half_pow`, `dyadic_budget_geometric` — the `(√2)^j` growth arithmetic.
- ✔ `not_summable_dyadic_budget_cbrt`, `chebyshev_chaining_budget_diverges` — the verified
  failure of the criterion and the divergence of the union-bound budget.
- ✗ Not formalized: tightness, the continuum step, or any mixing maximal inequality beyond
  Chebyshev. Recorded in `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md` (2026-11-03).
-/

import SteinGate.CvM.ChebyshevMaximal
import SteinGate.CvM.ChebyshevWindowSumGrid

namespace SteinGate

open MeasureTheory Set Finset
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## 1. Level-dependent Chebyshev/Boole maximal inequality -/

/-- **Level-dependent second-moment maximal inequality.** *For a finite family `Y : ι → Ω → ℝ`
and level-dependent thresholds `ε : ι → ℝ`,*
$$\mu\Bigl(\bigl\{\omega : \exists i \in s,\ \varepsilon_i \le |Y_i(\omega)|\bigr\}\Bigr)
  \le \sum_{i \in s} \frac{\int (Y_i)^2\,d\mu}{\varepsilon_i^{2}}.$$
This is `ChebyshevMaximal.measureReal_exists_ge_le_sum_secondMoment_div_sq` with a
per-index threshold instead of one global `r` — the form a chaining schedule needs, since
each level's threshold is chosen separately. Same Boole + Markov proof. -/
theorem measureReal_exists_ge_le_sum_div_sq {ι : Type*} {Y : ι → Ω → ℝ} {s : Finset ι}
    {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i)
    (hY : ∀ i ∈ s, Integrable (fun ω => (Y i ω) ^ 2) μ) :
    μ.real {ω | ∃ i ∈ s, ε i ≤ |Y i ω|}
      ≤ ∑ i ∈ s, (∫ ω, (Y i ω) ^ 2 ∂μ) / (ε i) ^ 2 := by
  have hset_eq : {ω | ∃ i ∈ s, ε i ≤ |Y i ω|} = ⋃ i ∈ s, {ω | ε i ≤ |Y i ω|} := by
    ext ω; simp
  rw [hset_eq]
  calc μ.real (⋃ i ∈ s, {ω | ε i ≤ |Y i ω|})
      ≤ ∑ i ∈ s, μ.real {ω | ε i ≤ |Y i ω|} := measureReal_biUnion_finset_le s _
    _ ≤ ∑ i ∈ s, (∫ ω, (Y i ω) ^ 2 ∂μ) / (ε i) ^ 2 := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hnonneg : 0 ≤ᵐ[μ] (fun ω => (Y i ω) ^ 2) :=
          Filter.Eventually.of_forall (fun ω => sq_nonneg _)
        have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg (hY i hi) ((ε i) ^ 2)
        have hset_sq : {ω | ε i ≤ |Y i ω|} = {ω | (ε i) ^ 2 ≤ (Y i ω) ^ 2} := by
          ext ω
          simp only [mem_ofPred_eq]
          constructor
          · intro h
            rw [← sq_abs (Y i ω)]
            exact pow_le_pow_left₀ (hε i hi).le h 2
          · intro h
            by_contra hcon
            push Not at hcon
            have hlt : (Y i ω) ^ 2 < (ε i) ^ 2 := by
              rw [← sq_abs (Y i ω)]
              exact pow_lt_pow_left₀ hcon (abs_nonneg _) (by norm_num)
            linarith
        rw [hset_sq, le_div_iff₀ (pow_pos (hε i hi) 2)]
        linarith [hmarkov]

/-! ## 1b. The spatial level second moment, in consumable form -/

section SecondMoment

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The level second-moment budget in consumable form.** Under the per-edge hypotheses of
`normalizedWindowSum_variance_le` (mixing domination, lag-`t` independence at both thresholds,
the `ΔF` bound and the two integrability facts), the *second moment* of the normalized window
increment — exactly the quantity `measureReal_exists_link_ge_le_of_cbrt_budget` consumes as
its level budget `a j` — is bounded by `ΔF + 32√ΔF·T`. So the chaining criterion's failure for
the spatial process is a statement about the `√ΔF` *rate*, not about availability of the
second moment: the budget is `a j = N_j · V_j` with `V_j` this bound at `ΔF = ΔF_j`. -/
theorem integral_sq_normalizedWindowSumDiff_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (x x' y ΔF : ℝ) (hΔF0 : 0 ≤ ΔF) (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ y} = 0)
    (hindep2 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x'} {ω | X (a + t) ω ≤ y} = 0)
    (hΔFbound : ∀ a ∈ s, |μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}| ≤ ΔF)
    (hWWint : ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
          * (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω)) μ)
    (hW2int : ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2) μ) :
    ∫ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2 ∂μ
      ≤ ΔF + 32 * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) := by
  have hmean := normalizedWindowSumDiff_mean_zero X hXm s t x x' y hindep1 hindep2
  have hvar := normalizedWindowSum_variance_le X hXm s hs t x x' y ΔF hΔF0 α hα0 hαsum
    hmix hindep1 hindep2 hΔFbound hWWint hW2int
  rw [hmean] at hvar
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hvar
  calc ∫ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2 ∂μ
      ≤ |∫ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2 ∂μ| := le_abs_self _
    _ ≤ ΔF + 32 * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) := hvar

end SecondMoment

/-! ## 2. The variance envelope of `normalizedWindowSum_variance_le`, at `ΔF_j = 2^{-j}` -/

/-- **The spatial second-moment envelope at dyadic resolution.**
`spatialVarianceEnvelope T j` is `GapAWindowSumVariance.normalizedWindowSum_variance_le`'s
bound `ΔF + 32√ΔF·T` evaluated at `ΔF = 2^{-j}`, where `T = ∑' k, k√(α k)` is the mixing
tail sum of Assumption 1. This definition is the *plug-in value* the Chebyshev bound would
use at level `j`; the lemmas below are arithmetic statements about it. -/
noncomputable def spatialVarianceEnvelope (T : ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ j + 32 * Real.sqrt ((1 / 2 : ℝ) ^ j) * T

/-- **The `√`-term of the envelope dominates `(√2)^j`.** `(2)^j·√((1/2)^j) = (√2)^j`, so at
level `j` the envelope's mixing term is `32·T·(√2)^j`, growing geometrically at rate
`√2 > 1`. -/
theorem dyadic_mul_sqrt_half_pow (j : ℕ) :
    (2 : ℝ) ^ j * Real.sqrt ((1 / 2 : ℝ) ^ j) = Real.sqrt 2 ^ j := by
  have h1 : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
  have h2 : (2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 := by
    rw [h1]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    calc (2 : ℝ) * (Real.sqrt 2)⁻¹
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [hsq]
      _ = Real.sqrt 2 := by field_simp
  induction j with
  | zero => simp
  | succ j ih =>
      have hsq : Real.sqrt ((1 / 2 : ℝ) ^ (j + 1))
          = Real.sqrt ((1 / 2 : ℝ) ^ j) * Real.sqrt (1 / 2 : ℝ) := by
        rw [pow_succ]
        exact Real.sqrt_mul (by positivity) (1 / 2 : ℝ)
      calc (2 : ℝ) ^ (j + 1) * Real.sqrt ((1 / 2 : ℝ) ^ (j + 1))
          = ((2 : ℝ) ^ j * Real.sqrt ((1 / 2 : ℝ) ^ j))
              * ((2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) := by
            rw [hsq, pow_succ (2 : ℝ)]
            ring
        _ = Real.sqrt 2 ^ j * Real.sqrt 2 := by rw [ih, h2]
        _ = Real.sqrt 2 ^ (j + 1) := by rw [pow_succ]

/-- **Geometric growth of the dyadic level budget.** For `T ≥ 0`,
`32·T·(√2)^j ≤ 2^j · spatialVarianceEnvelope T j`: the `2^j`-edge dyadic level's union-bound
numerator grows at least geometrically with ratio `√2`. -/
theorem dyadic_budget_geometric (T : ℝ) (j : ℕ) :
    32 * T * Real.sqrt 2 ^ j ≤ (2 : ℝ) ^ j * spatialVarianceEnvelope T j := by
  have hmul := dyadic_mul_sqrt_half_pow j
  have h1 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have hexp : (2 : ℝ) ^ j * spatialVarianceEnvelope T j
      = (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j
        + 32 * T * ((2 : ℝ) ^ j * Real.sqrt ((1 / 2 : ℝ) ^ j)) := by
    unfold spatialVarianceEnvelope
    ring
  rw [hexp, h1, hmul]
  linarith

/-! ## 3. The schedule criterion and the failure of the available envelope -/

/-- **The chaining schedule criterion.** *If the level budgets `a j = N j * V j` are dominated
by cubes `b j ^ 3` of a sequence with finite total `S = ∑_{j<K} b j`, then for every total
increment budget `η > 0` there is a positive threshold schedule with `∑_{j<K} ε j ≤ η` and
union-bound budget `≤ S^3/η^2`.* Taking `b j = (N j · V j)^{1/3}`, the hypothesis is exactly
`∑_j (N_j V_j)^{1/3} < ∞`. -/
theorem exists_chaining_thresholds {K : ℕ} (hK : 0 < K) (a b : ℕ → ℝ)
    (hb : ∀ j, 0 < b j) (hbound : ∀ j, a j ≤ b j ^ 3)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧
      (∑ j ∈ Finset.range K, ε j ≤ η) ∧
      (∑ j ∈ Finset.range K, a j / (ε j) ^ 2)
        ≤ (∑ j ∈ Finset.range K, b j) ^ 3 / η ^ 2 := by
  classical
  set S : ℝ := ∑ j ∈ Finset.range K, b j with hS
  have hSpos : 0 < S := by
    rw [hS]
    exact Finset.sum_pos (fun j _ => hb j) ⟨0, Finset.mem_range.mpr hK⟩
  refine ⟨fun j => b j * η / S, fun j => div_pos (mul_pos (hb j) hη) hSpos, ?_, ?_⟩
  · have hsum : ∑ j ∈ Finset.range K, b j * η / S
        = (∑ j ∈ Finset.range K, b j) * η / S := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [hsum, ← hS, mul_div_cancel_left₀ η (ne_of_gt hSpos)]
  · have hterm : ∀ j ∈ Finset.range K,
        a j / (b j * η / S) ^ 2 ≤ b j * S ^ 2 / η ^ 2 := by
      intro j hj
      have hstep : a j / (b j * η / S) ^ 2 ≤ b j ^ 3 / (b j * η / S) ^ 2 :=
        div_le_div_of_nonneg_right (hbound j) (sq_nonneg _)
      have heq : b j ^ 3 / (b j * η / S) ^ 2 = b j * S ^ 2 / η ^ 2 := by
        have hbne : b j ≠ 0 := ne_of_gt (hb j)
        have hηne : η ≠ 0 := ne_of_gt hη
        have hSne : S ≠ 0 := ne_of_gt hSpos
        field_simp
        try ring
      rw [heq] at hstep
      exact hstep
    calc ∑ j ∈ Finset.range K, a j / (b j * η / S) ^ 2
        ≤ ∑ j ∈ Finset.range K, b j * S ^ 2 / η ^ 2 := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range K, b j) * S ^ 2 / η ^ 2 := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = S ^ 3 / η ^ 2 := by
          rw [← hS]
          ring

/-- **Conditional net-level equicontinuity.** *Given `K` levels, level increments `Y j` with
second moments bounded by `a j ≤ b j ^ 3`, and `η > 0`, there is a threshold schedule
`ε j > 0` with total `≤ η` such that the probability that any level's link exceeds its
threshold is at most `(∑_{j<K} b j)^3 / η^2`.* So `∑_j (N_j V_j)^{1/3} < ∞` is a sufficient
condition for net-level asymptotic equicontinuity with total oscillation budget `η`. -/
theorem measureReal_exists_link_ge_le_of_cbrt_budget {K : ℕ} (hK : 0 < K)
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hbound : ∀ j, a j ≤ b j ^ 3)
    (hY : ∀ j, Integrable (fun ω => (Y j ω) ^ 2) μ)
    (hmom : ∀ j, ∫ ω, (Y j ω) ^ 2 ∂μ ≤ a j)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧
      (∑ j ∈ Finset.range K, ε j ≤ η) ∧
      μ.real {ω | ∃ j ∈ Finset.range K, ε j ≤ |Y j ω|}
        ≤ (∑ j ∈ Finset.range K, b j) ^ 3 / η ^ 2 := by
  obtain ⟨ε, hεpos, hεsum, hεbudget⟩ :=
    exists_chaining_thresholds hK a b hb hbound hη
  refine ⟨ε, hεpos, hεsum, ?_⟩
  refine (measureReal_exists_ge_le_sum_div_sq (s := Finset.range K) (ε := ε)
    (fun i _ => hεpos i) (fun i _ => hY i)).trans ?_
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans hεbudget
  exact div_le_div_of_nonneg_right (hmom j) (sq_nonneg _)

/-- **The available envelope has no summable cube-root majorant.** If `b` dominates the cube
roots of the dyadic level budgets `2^j · spatialVarianceEnvelope T j` for `T > 0`, then `b` is
not summable. Hence `exists_chaining_thresholds`'s hypothesis — equivalently
`∑_j (N_j V_j)^{1/3} < ∞` — fails for every positive mixing tail `T`. -/
theorem not_summable_dyadic_budget_cbrt (T : ℝ) (hT : 0 < T) (b : ℕ → ℝ)
    (hb : ∀ j, 0 < b j)
    (hbound : ∀ j, 32 * T * Real.sqrt 2 ^ j ≤ b j ^ 3) : ¬ Summable b := by
  intro hsum
  have hzero : Filter.Tendsto b Filter.atTop (nhds 0) := Summable.tendsto_atTop_zero hsum
  have hlt : ∀ᶠ j in Filter.atTop, b j < 1 :=
    hzero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hgrowth : ∀ᶠ j in Filter.atTop, (1 : ℝ) ≤ 32 * T * Real.sqrt 2 ^ j := by
    have htop : Filter.Tendsto (fun j : ℕ => Real.sqrt 2 ^ j) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_sqrt_two
    have hkey : ∀ᶠ j in Filter.atTop, (32 * T)⁻¹ ≤ Real.sqrt 2 ^ j :=
      htop.eventually (Filter.eventually_ge_atTop ((32 * T)⁻¹))
    have hTpos : 0 < 32 * T := by positivity
    filter_upwards [hkey] with j hj
    calc (1 : ℝ) = (32 * T) * (32 * T)⁻¹ := (mul_inv_cancel₀ (ne_of_gt hTpos)).symm
      _ ≤ 32 * T * Real.sqrt 2 ^ j := mul_le_mul_of_nonneg_left hj hTpos.le
  obtain ⟨j, hjlt, hjge⟩ := (hlt.and hgrowth).exists
  have hcube : 1 ≤ b j ^ 3 := le_trans hjge (hbound j)
  have hlt3 : b j ^ 3 < 1 := pow_lt_one₀ (hb j).le hjlt (by norm_num)
  linarith

/-- **The union-bound budget diverges for every threshold schedule.** If the level budgets
`a j` dominate a geometric sequence `c·ρ^j` with `ρ > 1`, then for every target failure
probability `q` and every total increment budget `η` there is a level count `K` such that no
positive threshold schedule with `∑_{j<K} ε j ≤ η` has `∑_{j<K} a j / ε j^2 ≤ q`. So the
Chebyshev/Boole chaining budget cannot be made small at this growth rate, whatever the
schedule. -/
theorem chaining_budget_diverges (a : ℕ → ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 1 < ρ)
    (hge : ∀ j, c * ρ ^ j ≤ a j) {q η : ℝ} (hq : 0 < q) (hη : 0 < η) :
    ∃ K : ℕ, ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) →
      (∑ j ∈ Finset.range K, ε j ≤ η) → q < ∑ j ∈ Finset.range K, a j / (ε j) ^ 2 := by
  have hgrowth : ∀ B : ℝ, ∃ K : ℕ, B ≤ ρ ^ K := by
    intro B
    have ht : 0 < ρ - 1 := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (B / (ρ - 1))
    refine ⟨K, ?_⟩
    have hbern : 1 + (K : ℝ) * (ρ - 1) ≤ ρ ^ K := by
      have h := one_add_mul_le_pow (a := ρ - 1) (by linarith) K
      have h1 : 1 + (ρ - 1) = ρ := by ring
      rwa [h1] at h
    have hKB : B < (K : ℝ) * (ρ - 1) := by
      have := (div_lt_iff₀ ht).mp hK
      linarith
    linarith
  obtain ⟨K, hK⟩ := hgrowth (q * η ^ 2 / c + 1)
  refine ⟨K + 1, fun ε hε hsum => ?_⟩
  have hle : ∀ j ∈ Finset.range (K + 1), ε j ≤ η := by
    intro j hj
    calc ε j ≤ ∑ i ∈ Finset.range (K + 1), ε i :=
          Finset.single_le_sum (f := ε) (fun i _ => (hε i).le) hj
      _ ≤ η := hsum
  have hterm : ∀ j ∈ Finset.range (K + 1), a j / η ^ 2 ≤ a j / (ε j) ^ 2 := by
    intro j hj
    exact div_le_div_of_nonneg_left
      (le_trans (mul_nonneg hc.le (pow_nonneg (by linarith : (0:ℝ) ≤ ρ) j)) (hge j))
      (pow_pos (hε j) 2) (pow_le_pow_left₀ (hε j).le (hle j hj) 2)
  have hsumterm := Finset.sum_le_sum hterm
  have hgeosum : ρ ^ K ≤ ∑ j ∈ Finset.range (K + 1), ρ ^ j := by
    exact Finset.single_le_sum (s := Finset.range (K + 1)) (f := fun j => ρ ^ j)
      (fun i _ => pow_nonneg (by linarith : (0:ℝ) ≤ ρ) i)
      (Finset.mem_range.mpr (Nat.lt_succ_self K))
  have hlow : c * ρ ^ K / η ^ 2 ≤ ∑ j ∈ Finset.range (K + 1), a j / η ^ 2 := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg η)
    calc c * ρ ^ K ≤ c * ∑ j ∈ Finset.range (K + 1), ρ ^ j :=
          mul_le_mul_of_nonneg_left hgeosum hc.le
      _ = ∑ j ∈ Finset.range (K + 1), c * ρ ^ j := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range (K + 1), a j :=
          Finset.sum_le_sum (fun j _ => hge j)
  have hqK : q < c * ρ ^ K / η ^ 2 := by
    have hcne : c ≠ 0 := ne_of_gt hc
    have hηne : η ≠ 0 := ne_of_gt hη
    have h1 : c * (q * η ^ 2 / c + 1) / η ^ 2 = q + c / η ^ 2 := by
      field_simp
      try ring
    have h2 : c * (q * η ^ 2 / c + 1) / η ^ 2 ≤ c * ρ ^ K / η ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg η)
      exact mul_le_mul_of_nonneg_left hK hc.le
    rw [h1] at h2
    linarith [div_pos hc (by positivity : (0:ℝ) < η ^ 2)]
  linarith [hqK, hlow, hsumterm]

/-- **Gap B's second-moment obstruction, specialized to the spatial envelope.** For every
positive mixing tail `T` and every target `q, η > 0`, some level count `K` makes *every*
threshold schedule with total `∑_{j<K} ε j ≤ η` have union-bound budget exceeding `q`:
$$\sum_{j<K} \frac{2^{j}\,\bigl(2^{-j} + 32\sqrt{2^{-j}}\,T\bigr)}{\varepsilon_j^{2}} > q.$$
So the Chebyshev/Boole chaining route cannot certify tightness at the available
`V(Δ) ~ Δ^{1/2}` variance rate — what it needs instead is `V_j ≲ ρ^j` with `ρ < 1/2`
(`∑_j (N_j V_j)^{1/3} < ∞`, i.e. `V(Δ) ≲ Δ^{1+β}`). -/
theorem chebyshev_chaining_budget_diverges (T : ℝ) (hT : 0 < T) {q η : ℝ}
    (hq : 0 < q) (hη : 0 < η) :
    ∃ K : ℕ, ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) →
      (∑ j ∈ Finset.range K, ε j ≤ η) →
      q < ∑ j ∈ Finset.range K, ((2 : ℝ) ^ j * spatialVarianceEnvelope T j) / (ε j) ^ 2 := by
  have hc : 0 < 32 * T := by positivity
  have hge : ∀ j, 32 * T * Real.sqrt 2 ^ j ≤ (2 : ℝ) ^ j * spatialVarianceEnvelope T j :=
    fun j => dyadic_budget_geometric T j
  exact chaining_budget_diverges (fun j => (2 : ℝ) ^ j * spatialVarianceEnvelope T j)
    hc Real.one_lt_sqrt_two hge hq hη

end SteinGate
