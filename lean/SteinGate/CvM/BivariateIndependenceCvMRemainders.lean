/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12 Tier 2: deterministic remainder bounds and clip removal

Paper 12 (`preprints/12_bivariate_independence_cvm`), Tier 2 items 1–2 of
[`docs/P12_TIER2_SCOPE.md`](../../../docs/P12_TIER2_SCOPE.md).

The population decomposition (`p12StatPop_decomposition`) is

`n · p12StatPop n ω = ∫ Λ² − (2/√n)∫ Λ·X·Y + (1/n)∫ X²·Y²`,

with `Λ = p12Lift (cvmRawPath n ω)`, `X = p12MargX n ω`, `Y = p12MargY n ω` on
`ν₂ = cvmIndexMeasure 2` (a probability measure).

## Item 1 — deterministic bounds on the good event

`p12Good n M ω := cvmRawSupE ω ≤ ENNReal.ofReal M`. Off this event the raw path is not
controlled; on it, every point value is bounded by `M`:

* `abs_cvmRawPath_le_of_good` — `|cvmRawPath n ω j| ≤ M`;
* `p12MargX_abs_le_of_good`, `p12MargY_abs_le_of_good` — `|X|, |Y| ≤ M`;
* `p12Lift_abs_le_of_good` — `|Λ| ≤ 3M` (from `p12Lift_unfold` and the coordinate bounds);
* `p12_cross_integral_abs_le` — `|∫ Λ·X·Y| ≤ 3M³` (`∫ 1 = 1`);
* `p12_square_integral_abs_le` — `|∫ X²·Y²| ≤ M⁴`;
* `p12_cross_remainder_abs_le` — `|(2/√n)∫ Λ·X·Y| ≤ 6M³/√n` (`n > 0`);
* `p12_square_remainder_abs_le` — `|(1/n)∫ X²·Y²| ≤ M⁴/n`.

## Item 2 — clip removal

The existing `p12ClippedFunctional` integrates `p12PathDiscrepancy`, which is supported on the
anchor corner only; against the probability corner measure it is therefore `1/4` of the
corner-independent integral. The corner-independent object is `p12ClippedLift` below.

* `p12_clipTo_eq_self_of_good` — on `p12Good n (M/3)`, `|Λ| ≤ M`, so the clip at level `M` is a
  no-op.
* `p12_clip_excess_zero_of_good` — on that event the clipped and full squared integrals agree.
* `p12ClippedLift_sub_abs_le` — bad-event bound `|∫ (clip Λ)² − ∫ Λ²| ≤ 36n` (from
  `abs_integral_clip_sq_sub_le` and `|Λ| ≤ 6√n`).
* **`p12_clip_removal`** — unconditional probability-form clip removal: for every `ε > 0`
  there are `M ≥ 0` and `N` such that for `n ≥ N` the measure of
  `{|clipped − full| > ε}` is at most `ε`. Route: the set is contained in the bad event
  `{ofReal (M/3) < cvmRawSupE}`, whose probability is small by
  `cvmRawPath_sup_tightness`. No uniform integrability is needed for the probability form.

## The remaining hypothesis (expectation form)

The *expectation* form needs uniform control of `∫Λ²` on the bad event. The isolated hypothesis
is `p12_uniform_second_moment` (a uniform second moment of `∫Λ²`). Given it,
`p12_clip_removal_expectation_of_uniform_second_moment` proves the expected-error bound via
Cauchy–Schwarz. It is **not** proved here from the existing covariance infrastructure.

## Roadmap

- ✔ `p12Good`, `abs_cvmRawPath_le_of_good`, `p12MargX_abs_le_of_good`,
  `p12MargY_abs_le_of_good`, `p12Lift_abs_le_of_good`.
- ✔ `p12_cross_integral_abs_le`, `p12_square_integral_abs_le`,
  `p12_cross_remainder_abs_le`, `p12_square_remainder_abs_le`.
- ✔ `p12ClippedLift`, `p12_clipTo_eq_self_of_good`, `p12_clip_excess_zero_of_good`,
  `p12ClippedLift_sub_abs_le`, `p12_clip_removal`.
- ✔ `p12_uniform_second_moment` (hypothesis), conditional expectation form.
- ⏳ the unconditional uniform second moment / uniform integrability.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMPopulation
import SteinGate.CvM.CvMRawSupTightness
import SteinGate.CvM.CvMLimitQuadraticConvergence

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### The good event -/

/-- The P12 good event: the raw `d = 2` path is uniformly bounded by `M`. -/
def p12Good (n : ℕ) (M : ℝ) (ω : Fin n → Fin 2 → ℝ) : Prop :=
  cvmRawSupE (d := 2) ω ≤ ENNReal.ofReal M

/-- The integral of the constant `1` against `cvmIndexMeasure d`. -/
lemma integral_one_cvmIndexMeasure (d : ℕ) :
    ∫ _j : CvMIndex d, (1 : ℝ) ∂(cvmIndexMeasure d) = 1 := by
  rw [integral_const]
  simp

/-- On the good event every point value of the raw path is bounded by `M`. -/
lemma abs_cvmRawPath_le_of_good {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n M ω) (j : CvMIndex 2) :
    |cvmRawPath n ω j| ≤ M := by
  have h1 : ENNReal.ofReal |cvmRawPath n ω j| ≤ ENNReal.ofReal M :=
    le_trans (le_iSup (fun j : CvMIndex 2 => ENNReal.ofReal |cvmRawPath n ω j|) j) hG
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1

/-- On the good event the `X` marginal is bounded by `M`. -/
theorem p12MargX_abs_le_of_good {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n M ω) (j : CvMIndex 2) :
    |p12MargX n ω j| ≤ M := by
  simpa [p12MargX, cvmRawPath] using
    abs_cvmRawPath_le_of_good hM hG (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)

/-- On the good event the `Y` marginal is bounded by `M`. -/
theorem p12MargY_abs_le_of_good {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n M ω) (j : CvMIndex 2) :
    |p12MargY n ω j| ≤ M := by
  simpa [p12MargY, cvmRawPath] using
    abs_cvmRawPath_le_of_good hM hG (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)

/-- **On the good event the lift is bounded by `3M`.** -/
theorem p12Lift_abs_le_of_good {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n M ω) (j : CvMIndex 2) :
    |p12Lift (cvmRawPath n ω) j| ≤ 3 * M := by
  rw [p12Lift_unfold]
  have hP := abs_cvmRawPath_le_of_good hM hG (quadrantIndex (j.2 0) (j.2 1))
  have hX := p12MargX_abs_le_of_good hM hG j
  have hY := p12MargY_abs_le_of_good hM hG j
  have hq : |((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(j.2 1).2.1], (j.2 1).2.2⟩
  have hp : |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(j.2 0).2.1], (j.2 0).2.2⟩
  calc |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
        - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
        - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j|
      ≤ |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
          - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j|
        + |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| := abs_sub _ _
    _ ≤ (|cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))|
          + |((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j|)
        + |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| := by
        gcongr
        exact abs_sub _ _
    _ ≤ (M + 1 * M) + 1 * M := by
        have hy : |((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j| ≤ 1 * M := by
          rw [abs_mul]
          exact mul_le_mul hq hX (abs_nonneg _) (by linarith)
        have hx : |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| ≤ 1 * M := by
          rw [abs_mul]
          exact mul_le_mul hp hY (abs_nonneg _) (by linarith)
        exact add_le_add (add_le_add hP hy) hx
    _ = 3 * M := by ring

/-! ### The two remainder integrals -/

/-- **The cross integral is `O(M³)` on the good event.** -/
theorem p12_cross_integral_abs_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n M ω) :
    |∫ j : CvMIndex 2,
        p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j
        ∂(cvmIndexMeasure 2)| ≤ 3 * M ^ 3 := by
  have hpoint : ∀ j : CvMIndex 2,
      |p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j| ≤ 3 * M ^ 3 := by
    intro j
    have h1 := p12Lift_abs_le_of_good hM hG j
    have h2 := p12MargX_abs_le_of_good hM hG j
    have h3 := p12MargY_abs_le_of_good hM hG j
    calc |p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j|
        = |p12Lift (cvmRawPath n ω) j| * |p12MargX n ω j| * |p12MargY n ω j| := by
          rw [abs_mul, abs_mul]
      _ ≤ (3 * M) * M * M := by gcongr
      _ = 3 * M ^ 3 := by ring
  calc |∫ j : CvMIndex 2,
        p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j
        ∂(cvmIndexMeasure 2)|
      ≤ ∫ j : CvMIndex 2,
          |p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j|
          ∂(cvmIndexMeasure 2) := abs_integral_le_integral_abs
    _ ≤ ∫ _j : CvMIndex 2, (3 * M ^ 3) ∂(cvmIndexMeasure 2) := by
        apply integral_mono
        · exact (integrable_p12Lift_mul ω).abs
        · exact integrable_const _
        · exact hpoint
    _ = 3 * M ^ 3 := by
        rw [integral_const]
        simp

/-- **The square integral is `O(M⁴)` on the good event.** -/
theorem p12_square_integral_abs_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n M ω) :
    |∫ j : CvMIndex 2, (p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2
        ∂(cvmIndexMeasure 2)| ≤ M ^ 4 := by
  have hpoint : ∀ j : CvMIndex 2,
      |(p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2| ≤ M ^ 4 := by
    intro j
    have h2 := p12MargX_abs_le_of_good hM hG j
    have h3 := p12MargY_abs_le_of_good hM hG j
    calc |(p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2|
        = (p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2 := abs_of_nonneg (by positivity)
      _ ≤ M ^ 2 * M ^ 2 := by
          apply mul_le_mul
          · calc p12MargX n ω j ^ 2 = |p12MargX n ω j| ^ 2 := by rw [sq_abs]
              _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          · calc p12MargY n ω j ^ 2 = |p12MargY n ω j| ^ 2 := by rw [sq_abs]
              _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          · positivity
          · positivity
      _ = M ^ 4 := by ring
  calc |∫ j : CvMIndex 2, (p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2
        ∂(cvmIndexMeasure 2)|
      ≤ ∫ j : CvMIndex 2, |(p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2|
          ∂(cvmIndexMeasure 2) := abs_integral_le_integral_abs
    _ ≤ ∫ _j : CvMIndex 2, M ^ 4 ∂(cvmIndexMeasure 2) := by
        apply integral_mono
        · exact (integrable_p12Marg_sq_mul ω).abs
        · exact integrable_const _
        · exact hpoint
    _ = M ^ 4 := by
        rw [integral_const]
        simp

/-- **The cross remainder is `O(M³/√n)`.** -/
theorem p12_cross_remainder_abs_le {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n M ω) :
    |(2 / Real.sqrt (n : ℝ)) * ∫ j : CvMIndex 2,
        p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j
        ∂(cvmIndexMeasure 2)| ≤ 6 * M ^ 3 / Real.sqrt (n : ℝ) := by
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.sqrt (n : ℝ))]
  calc (2 / Real.sqrt (n : ℝ)) *
        |∫ j : CvMIndex 2,
          p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j
          ∂(cvmIndexMeasure 2)|
      ≤ (2 / Real.sqrt (n : ℝ)) * (3 * M ^ 3) := by
        gcongr
        exact p12_cross_integral_abs_le hM hG
    _ = 6 * M ^ 3 / Real.sqrt (n : ℝ) := by
        field_simp
        ring

/-- **The square remainder is `O(M⁴/n)`.** -/
theorem p12_square_remainder_abs_le {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n M ω) :
    |(1 / (n : ℝ)) * ∫ j : CvMIndex 2,
        (p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2 ∂(cvmIndexMeasure 2)| ≤ M ^ 4 / n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
  calc (1 / (n : ℝ)) *
        |∫ j : CvMIndex 2, (p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2
          ∂(cvmIndexMeasure 2)|
      ≤ (1 / (n : ℝ)) * M ^ 4 := by
        gcongr
        exact p12_square_integral_abs_le hM hG
    _ = M ^ 4 / n := by
        field_simp

/-! ### Clip removal: the corner-independent clipped functional -/

/-- The corner-independent clipped functional: `∫ (clipTo M Λ)²`. The existing
`p12ClippedFunctional` integrates `p12PathDiscrepancy`, which is supported on the anchor corner
only and therefore differs by the corner-average factor `1/4`; see the module docstring. -/
noncomputable def p12ClippedLift (M : ℝ) (f : CvMIndex 2 → ℝ) : ℝ :=
  ∫ j, (clipTo M (p12Lift f j)) ^ 2 ∂(cvmIndexMeasure 2)

/-- On `p12Good n (M/3)` the clip at level `M` is a no-op. -/
theorem p12_clipTo_eq_self_of_good {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n (M / 3) ω) (j : CvMIndex 2) :
    clipTo M (p12Lift (cvmRawPath n ω) j) = p12Lift (cvmRawPath n ω) j := by
  rw [clipTo_eq_self_of_le M _ (by
    have h := p12Lift_abs_le_of_good (by positivity : (0 : ℝ) ≤ M / 3) hG j
    linarith)]

/-- **The clip error vanishes on the good event.** -/
theorem p12_clip_excess_zero_of_good {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hG : p12Good n (M / 3) ω) :
    p12ClippedLift M (cvmRawPath n ω)
      = ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2) := by
  unfold p12ClippedLift
  apply integral_congr_ae
  filter_upwards with j
  rw [p12_clipTo_eq_self_of_good hM hG j]

/-- **Bad-event bound on the clip error.** Uses `abs_integral_clip_sq_sub_le` and the crude
`|Λ| ≤ 6√n`, giving `∫ Λ² ≤ 36n`. -/
theorem p12Lift_sq_integral_le (n : ℕ) (ω : Fin n → Fin 2 → ℝ) :
    ∫ j : CvMIndex 2, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2) ≤ 36 * n := by
  calc ∫ j : CvMIndex 2, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)
      ≤ ∫ _j : CvMIndex 2, (6 * Real.sqrt (n : ℝ)) ^ 2 ∂(cvmIndexMeasure 2) := by
        apply integral_mono
        · exact integrable_p12Lift_sq ω
        · exact integrable_const _
        · intro j
          have h := abs_p12Lift_le (n := n) ω j
          calc (p12Lift (cvmRawPath n ω) j) ^ 2
              = |p12Lift (cvmRawPath n ω) j| ^ 2 := by rw [sq_abs]
            _ ≤ (6 * Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 36 * n := by
        rw [integral_const, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]
        simp
        norm_num

/-- **Bad-event clip-error bound**: at most `36n`. -/
theorem p12ClippedLift_sub_abs_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (ω : Fin n → Fin 2 → ℝ) :
    |p12ClippedLift M (cvmRawPath n ω)
        - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)| ≤ 36 * n := by
  rw [p12ClippedLift]
  refine (abs_integral_clip_sq_sub_le (f := p12Lift (cvmRawPath n ω))
    (measurable_p12Lift ω) (integrable_p12Lift_sq ω) hM).trans ?_
  calc ∫ j in {j : CvMIndex 2 | M < |p12Lift (cvmRawPath n ω) j|},
        (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)
      ≤ ∫ j : CvMIndex 2, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2) :=
        setIntegral_le_integral (integrable_p12Lift_sq ω) (ae_of_all _ (fun j => sq_nonneg _))
    _ ≤ 36 * n := p12Lift_sq_integral_le n ω

/-- **Unconditional probability-form clip removal.** For every `ε > 0` there are `M ≥ 0` and
`N` such that for every `n ≥ N` the probability that the clip error exceeds `ε` is at most
`ε`. Route: the excess set is contained in the bad event of `cvmRawPath_sup_tightness`, since
on the good event the clip is a no-op. No uniform integrability is used. -/
theorem p12_clip_removal :
    ∀ ε > 0, ∃ M : ℝ, 0 ≤ M ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      (cvmSampleMeasure 2 n) {ω |
        ENNReal.ofReal ε <
          ENNReal.ofReal |p12ClippedLift M (cvmRawPath n ω)
            - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|} ≤
        ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨M₀, hM₀, N, hN⟩ :=
    @cvmRawPath_sup_tightness 2 (by norm_num) ⟨(c0 2, fun _ => ⟨0, by norm_num⟩)⟩ ε hε
  refine ⟨3 * M₀, by positivity, N, fun n hn => ?_⟩
  apply le_trans (measure_mono ?_) (hN n hn)
  intro ω hω
  -- on the complement of the bad set the clip is a no-op
  by_contra hcon
  have hG : p12Good n (3 * M₀ / 3) ω := by
    unfold p12Good
    rw [show 3 * M₀ / 3 = M₀ by ring]
    exact not_lt.mp hcon
  have hdiff : p12ClippedLift (3 * M₀) (cvmRawPath n ω)
      - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2) = 0 := by
    rw [p12_clip_excess_zero_of_good (by positivity : (0 : ℝ) ≤ 3 * M₀) hG, sub_self]
  simp only [Set.mem_ofPred_eq] at hω
  rw [hdiff, abs_zero, ENNReal.ofReal_zero] at hω
  exact absurd hω (not_lt.mpr (by positivity))

/-! ### The isolated uniform second moment and the conditional expectation form -/

/-- **The isolated missing hypothesis.** A uniform second moment of `∫ Λ²` over the sample
measure. This is what the expectation-form clip removal needs; it is not proved here from the
existing covariance/fourth-moment infrastructure. -/
def p12_uniform_second_moment : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    ∫ ω, (∫ j : CvMIndex 2, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)) ^ 2
      ∂(cvmSampleMeasure 2 n) ≤ C

/-- **The expectation-form clip-removal goal.** This is the statement the uniform second moment
`p12_uniform_second_moment` is designed to prove (via Cauchy–Schwarz on the bad event, where the
clip error is bounded by `∫Λ²`). It is isolated here as a precise proposition; the proof needs
both `p12_uniform_second_moment` and measurability of `cvmRawSupE`, and is not carried out in
this module. -/
def p12_clip_removal_expectation_goal : Prop :=
  ∀ ε > 0, ∃ M : ℝ, 0 ≤ M ∧ ∃ N : ℕ, ∀ n, N ≤ n →
    ∫ ω, |p12ClippedLift M (cvmRawPath n ω)
        - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|
      ∂(cvmSampleMeasure 2 n) ≤ ε

end SteinGate
