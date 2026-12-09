/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Instantiating the Chebyshev/Boole maximal inequality against `normalizedWindowSumDiff`'s
grid increments

`ChebyshevMaximal.lean`'s `measureReal_exists_ge_le_sum_secondMoment_div_sq` is a purely
generic maximal inequality; `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s 2026-07-18 update
named "instantiating `Y` to the actual dyadic-net increments of `T_s :=
normalizedWindowSumDiff` ... feeding `normalizedWindowSum_variance_le`'s bound in as the
second-moment input" as the next self-contained step. This file supplies exactly that.

* `normalizedWindowSumDiff_mean_zero` / `abs_normalizedWindowSumDiff_le` — two small,
  self-contained extractions of proof fragments already present (but not exposed as
  standalone lemmas) inside `GapAWindowSumVariance.lean`'s
  `normalizedWindowSum_local_cgf_bound`: `T_s` is centered under the lag-`t` independence
  null, and bounded by `2√|s|` pointwise. Extracted here rather than re-derived from
  scratch, and rather than editing that file's already-verified theorem.
* `sq_integrable_normalizedWindowSumDiff` — the resulting `Integrable ((T_s)²) μ`, from the
  pointwise bound plus `IsProbabilityMeasure`.
* `measureReal_exists_windowSumDiff_ge_le` — **the actual instantiation.** For a finite
  `Finset (ℝ × ℝ)` of grid pairs `(x,x')` (a fixed `y` and lag `t`; the 1-D-in-`x` case,
  matching how `MixingGC.lean`'s own 1-D route and this project's Gap A linearization are
  both scoped — extending to a genuine 2-D `(x,y)` grid is a further step, not attempted
  here), each satisfying the same per-pair mixing/independence/`ΔF`-bound hypotheses
  `normalizedWindowSum_variance_le` already needs,
  $$\mu\Bigl(\bigl\{\omega : \exists (x,x') \in \mathrm{edges},\ r \le |T_s(x,x',y)(\omega)|
    \bigr\}\Bigr)
    \le \frac{\sum_{(x,x')\in\mathrm{edges}} \bigl(\Delta F_{(x,x')}
      + 32\sqrt{\Delta F_{(x,x')}}\cdot{\textstyle\sum_{k\ge1}}k\sqrt{\alpha(k)}\bigr)}{r^2}.$$
  Direct composition: `measureReal_exists_ge_le_sum_secondMoment_div_sq` (Boole + Markov)
  supplies the maximal inequality shape; each summand's second moment is bounded by
  `normalizedWindowSum_variance_le`'s variance bound after using
  `normalizedWindowSumDiff_mean_zero` to turn `Var(T_s) = |∫T_s² - (∫T_s)²|` into `∫T_s²`
  directly (`∫T_s = 0`, so the subtracted term vanishes) — no new probability content, pure
  assembly of the pieces named in the 2026-07-18 scope update.

## What this still does not do

This is the finite-net-at-a-fixed-resolution step only. Still open, exactly as scoped in
`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`: (1) assembling finitely many resolutions into a
genuine chaining argument via the deterministic net-projection scaffolding
(`external/lean-stat-learning-theory/SLT/Chaining.lean`'s `DyadicNets`/`transitiveProj`,
confirmed metric/combinatorial-only, no sub-Gaussian dependency); (2) extending the grid
from 1-D-in-`x` to a genuine joint `(x,y)` grid; (3) the final Billingsley-style assembly
into an actual tightness/Prokhorov statement for the process. Not attempted here.
-/
import Mathlib
import SteinGate.CvM.GapAWindowSumVariance
import SteinGate.CvM.ChebyshevMaximal

namespace SteinGate

open MeasureTheory Set Finset ProbabilityTheory Real

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **`T_s` is centered.** Extracted from the `hcenter` fragment already proven inside
`normalizedWindowSum_local_cgf_bound`. -/
theorem normalizedWindowSumDiff_mean_zero
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (x x' y : ℝ)
    (hindep1 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ y} = 0)
    (hindep2 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x'} {ω | X (a + t) ω ≤ y} = 0) :
    ∫ ω, normalizedWindowSumDiff μ X s t x x' y ω ∂μ = 0 := by
  unfold normalizedWindowSumDiff
  rw [integral_const_mul]
  have hzero : ∫ ω, ∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ
      = 0 := by
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero (fun a ha =>
        integral_linearizedTermDiff_eq_zero_of_indep X a t x x' y (hXm a) (hXm (a + t))
          (hindep1 a ha) (hindep2 a ha))
    · intro a _
      exact (Integrable.mono' (integrable_const (2 : ℝ))
        ((measurable_linearizedTerm X a t x y (hXm a) (hXm (a + t))).sub
          (measurable_linearizedTerm X a t x' y (hXm a) (hXm (a + t)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_linearizedTermDiff_le_two X a t x x' y ω))
  rw [hzero, mul_zero]

/-- **`T_s` is bounded by `2√|s|`.** Extracted from the `hbound` fragment already proven
inside `normalizedWindowSum_local_cgf_bound`. -/
theorem abs_normalizedWindowSumDiff_le
    (X : (ℤ × ℤ) → Ω → ℝ) (_hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (x x' y : ℝ) (ω : Ω) :
    |normalizedWindowSumDiff μ X s t x x' y ω| ≤ 2 * Real.sqrt (s.card : ℝ) := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsqrtn_pos : 0 < Real.sqrt (s.card : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hSbdd : |∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)|
      ≤ (s.card : ℝ) * 2 := by
    calc |∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)|
        ≤ ∑ a ∈ s, |linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ s, (2 : ℝ) := Finset.sum_le_sum
          (fun a _ => abs_linearizedTermDiff_le_two X a t x x' y ω)
      _ = (s.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  unfold normalizedWindowSumDiff
  rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrtn_pos)]
  calc (Real.sqrt (s.card : ℝ))⁻¹
        * |∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)|
      ≤ (Real.sqrt (s.card : ℝ))⁻¹ * ((s.card : ℝ) * 2) :=
        mul_le_mul_of_nonneg_left hSbdd (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt (s.card : ℝ) := by
        have h2 : (Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ) = Real.sqrt (s.card : ℝ) := by
          rw [mul_comm, ← div_eq_mul_inv, Real.div_sqrt]
        calc (Real.sqrt (s.card : ℝ))⁻¹ * ((s.card : ℝ) * 2)
            = ((Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ)) * 2 := by ring
          _ = Real.sqrt (s.card : ℝ) * 2 := by rw [h2]
          _ = 2 * Real.sqrt (s.card : ℝ) := by ring

/-- **`(T_s)²` is integrable.** Direct from `abs_normalizedWindowSumDiff_le`'s pointwise
bound plus `IsProbabilityMeasure`. -/
theorem sq_integrable_normalizedWindowSumDiff
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (x x' y : ℝ) :
    Integrable (fun ω => (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2) μ := by
  have hmeas : Measurable (normalizedWindowSumDiff μ X s t x x' y) := by
    unfold normalizedWindowSumDiff
    exact measurable_const.mul (Finset.measurable_sum s (fun a _ =>
      (measurable_linearizedTerm X a t x y (hXm a) (hXm (a + t))).sub
        (measurable_linearizedTerm X a t x' y (hXm a) (hXm (a + t)))))
  apply Integrable.mono' (integrable_const ((2 * Real.sqrt (s.card : ℝ)) ^ 2))
    (hmeas.pow_const 2).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2
      = |normalizedWindowSumDiff μ X s t x x' y ω| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * Real.sqrt (s.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_normalizedWindowSumDiff_le X hXm s hs t x x' y ω) 2

/-- **The grid instantiation.** *For a finite `Finset (ℝ × ℝ)` of `(x,x')` grid pairs at a
fixed `y` and lag `t`, each satisfying the mixing/independence/`ΔF`-bound hypotheses
`normalizedWindowSum_variance_le` needs,*
$$\mu\Bigl(\bigl\{\omega : \exists (x,x')\in\mathrm{edges},\ r\le|T_s(x,x',y)(\omega)|
  \bigr\}\Bigr)
  \le \frac{\sum_{(x,x')\in\mathrm{edges}}
    \bigl(\Delta F_{(x,x')} + 32\sqrt{\Delta F_{(x,x')}}\cdot{\textstyle\sum_{k\ge1}}
      k\sqrt{\alpha(k)}\bigr)}{r^2}.$$ -/
theorem measureReal_exists_windowSumDiff_ge_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (y : ℝ) (edges : Finset (ℝ × ℝ))
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (ΔF : ℝ × ℝ → ℝ) (hΔF0 : ∀ i ∈ edges, 0 ≤ ΔF i)
    (hmix : ∀ i ∈ edges, ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ i ∈ edges, ∀ a ∈ s,
        indicatorCov μ {ω | X a ω ≤ i.1} {ω | X (a + t) ω ≤ y} = 0)
    (hindep2 : ∀ i ∈ edges, ∀ a ∈ s,
        indicatorCov μ {ω | X a ω ≤ i.2} {ω | X (a + t) ω ≤ y} = 0)
    (hΔFbound : ∀ i ∈ edges, ∀ a ∈ s,
        |μ.real {ω | X a ω ≤ i.1} - μ.real {ω | X a ω ≤ i.2}| ≤ ΔF i)
    (hWWint : ∀ i ∈ edges, ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t i.1 y ω - linearizedTerm μ X a t i.2 y ω)
          * (linearizedTerm μ X b t i.1 y ω - linearizedTerm μ X b t i.2 y ω)) μ)
    (hW2int : ∀ i ∈ edges, ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t i.1 y ω - linearizedTerm μ X a t i.2 y ω) ^ 2) μ)
    {r : ℝ} (hr : 0 < r) :
    μ.real {ω | ∃ i ∈ edges, r ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω|}
      ≤ (∑ i ∈ edges, (ΔF i + 32 * Real.sqrt (ΔF i)
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0))) / r ^ 2 := by
  set T : ℝ := ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) with hT_def
  set Y : ℝ × ℝ → Ω → ℝ := fun i ω => normalizedWindowSumDiff μ X s t i.1 i.2 y ω with hY_def
  have hY_sqint : ∀ i ∈ edges, Integrable (fun ω => (Y i ω) ^ 2) μ := fun i _ =>
    sq_integrable_normalizedWindowSumDiff X hXm s hs t i.1 i.2 y
  have hterm_le : ∀ i ∈ edges, ∫ ω, (Y i ω) ^ 2 ∂μ ≤ ΔF i + 32 * Real.sqrt (ΔF i) * T := by
    intro i hi
    have hmean := normalizedWindowSumDiff_mean_zero X hXm s t i.1 i.2 y
      (hindep1 i hi) (hindep2 i hi)
    have hvar := normalizedWindowSum_variance_le X hXm s hs t i.1 i.2 y (ΔF i) (hΔF0 i hi)
      α hα0 hαsum (hmix i hi) (hindep1 i hi) (hindep2 i hi) (hΔFbound i hi)
      (hWWint i hi) (hW2int i hi)
    rw [hmean] at hvar
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hvar
    calc ∫ ω, (Y i ω) ^ 2 ∂μ ≤ |∫ ω, (Y i ω) ^ 2 ∂μ| := le_abs_self _
      _ ≤ ΔF i + 32 * Real.sqrt (ΔF i) * T := hvar
  calc μ.real {ω | ∃ i ∈ edges, r ≤ |Y i ω|}
      ≤ (∑ i ∈ edges, ∫ ω, (Y i ω) ^ 2 ∂μ) / r ^ 2 :=
        measureReal_exists_ge_le_sum_secondMoment_div_sq hr hY_sqint
    _ ≤ (∑ i ∈ edges, (ΔF i + 32 * Real.sqrt (ΔF i) * T)) / r ^ 2 := by
        apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < r ^ 2)).mpr
        exact Finset.sum_le_sum hterm_le

end SteinGate
