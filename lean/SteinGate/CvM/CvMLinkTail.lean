/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The atomic per-link tail estimate, on the sample side

The keystone estimate of the Obligation #11 steps 2–3 design (`OPEN_OBLIGATIONS.md`):
for any two **fixed** indices `a, b` (a chaining link between fixed-net points,
`CvMFixedDyadicNet.lean`), the sample-side tail of the process difference
`|cvmProcessRel b n a ω|` (which *is* `|X(a) − X(b)|`, by the cocycle identity) is at most

    4·[ 4/(n·ρ²)  +  2·exp(−t²/(64·ρ²)) ]        (`cvmLink_tail`)

whenever `cvmDistSq a b ≤ ρ²` and the bridge's half-Chebyshev condition holds. The three
ingredients, chained in order:

1. the symmetrization bridge `cvmProcessRel_finiteSup_le_radCvmProcessRel` with the
   singleton `J = {a}`, base `l0 := b` — cost `4·|J| = 4`, threshold `t → t/4`;
2. the conditional split of the joint `(ω, r)` tail on the empirical-variance event
   `{empVarSq a b n ω ≤ 2ρ²}` (`prod_measure_le_add_of_measure_le_on`, the conditional
   generalization of `CvMFubiniLift.lean`'s unconditional lift);
3. on the good event, the conditional two-sided sub-Gaussian tail
   (`radCvmProcessRel_abs_tail_of_varLe`, from `hasSubgaussianMGF_radCvmProcessRel` +
   `HasSubgaussianMGF.of_le` + `abs_tail_le_of_hasSubgaussianMGF`); on the bad event,
   `CvMEmpiricalVariance.lean`'s Chebyshev tail `≤ 4/(n·ρ²)`.

Every constant is `ω`-independent and every index is fixed, so the downstream union
bounds over fixed nets need no measurable-selection or crossing analysis at all.
-/
import Mathlib
import SteinGate.CvM.CvMEmpiricalVariance
import SteinGate.CvM.CvMSymmetrizationBridge
import SteinGate.GineNickl.GineNicklOssianderConcreteInstance

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ## The conditional product-measure split -/

/-- **Conditional Fubini split**: the joint measure of a product-space event is at most the
first-marginal measure of a "bad" set `A` plus any bound `B` valid for every section over
`Aᶜ`. Generalizes `CvMFubiniLift.lean`'s `prod_measure_le_of_forall_snd_measure_le` (the
`A = ∅` case). -/
theorem prod_measure_le_add_of_measure_le_on {d n : ℕ}
    (S : Set ((Fin n → (Fin d → ℝ)) × (Fin n → Bool))) (hS : MeasurableSet S)
    (A : Set (Fin n → (Fin d → ℝ)))
    (B : ℝ≥0∞) (hB : ∀ ω ∉ A, (radSampleMeasure n) {r | (ω, r) ∈ S} ≤ B) :
    (cvmSampleMeasure d n).prod (radSampleMeasure n) S
      ≤ (cvmSampleMeasure d n) A + B := by
  rw [Measure.prod_apply hS]
  have hsec : ∀ ω : Fin n → (Fin d → ℝ),
      (radSampleMeasure n) (Prod.mk ω ⁻¹' S)
        ≤ A.indicator (fun _ => (1 : ℝ≥0∞)) ω + B := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      calc (radSampleMeasure n) (Prod.mk ω ⁻¹' S) ≤ 1 := prob_le_one
        _ ≤ 1 + B := le_self_add
    · rw [Set.indicator_of_notMem hω, zero_add]
      have : Prod.mk ω ⁻¹' S = {r | (ω, r) ∈ S} := rfl
      rw [this]
      exact hB ω hω
  calc ∫⁻ ω, (radSampleMeasure n) (Prod.mk ω ⁻¹' S) ∂(cvmSampleMeasure d n)
      ≤ ∫⁻ ω, (A.indicator (fun _ => (1 : ℝ≥0∞)) ω + B) ∂(cvmSampleMeasure d n) :=
        lintegral_mono hsec
    _ = (∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(cvmSampleMeasure d n)) + B := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ (cvmSampleMeasure d n) A + B := by
        gcongr
        exact lintegral_indicator_one_le A

/-! ## The conditional two-sided sub-Gaussian tail -/

/-- **The two-sided Rademacher tail with a widened variance bound**: for any fixed `ω` whose
empirical link variance is at most `v`, the conditional Rademacher tail of the link
`radCvmProcessRel b a ω` at threshold `s` is at most `2·exp(−s²/(2v))` — an `ω`-independent
value once `v` is fixed. -/
theorem radCvmProcessRel_abs_tail_of_varLe {d n : ℕ} (b a : CvMIndex d)
    (ω : Fin n → (Fin d → ℝ)) {v : ℝ} (hv : 0 ≤ v)
    (hle : empVarSq a b n ω ≤ v) {s : ℝ} (hs : 0 < s) :
    (radSampleMeasure n) {r | s < |radCvmProcessRel b a ω r|}
      ≤ ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * v))) := by
  have hsub := hasSubgaussianMGF_radCvmProcessRel b a ω
  have hparam_le : ((∑ i, cvmIncrement a b (ω i) ^ 2) / n).toNNReal ≤ v.toNNReal :=
    Real.toNNReal_le_toNNReal hle
  have hwide := SteinGate.HasSubgaussianMGF.of_le hsub hparam_le
  have htail := abs_tail_le_of_hasSubgaussianMGF hwide hs
  have hcoe : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hv
  rwa [hcoe] at htail

/-! ## The atomic per-link sample-side tail -/

/-- **The atomic per-link tail estimate**: for fixed indices `a, b` with
`cvmDistSq a b ≤ ρ²` and the half-Chebyshev condition `cvmDistSq a b ≤ (t/2)²/2`, the
sample-side tail of the link process at threshold `t` is at most
`4·(4/(n·ρ²) + 2·exp(−t²/(64·ρ²)))`. Every quantity on the right is a fixed real number —
no `ω`-dependence, no sample-dependent index sets. -/
theorem cvmLink_tail {d : ℕ} (a b : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (hdist : cvmDistSq a b ≤ ρ ^ 2)
    (hcheby : cvmDistSq a b ≤ (t / 2) ^ 2 / 2) :
    (cvmSampleMeasure d n) {ω | t < |cvmProcessRel b n a ω|}
      ≤ 4 * ENNReal.ofReal (4 / (n * ρ ^ 2) + 2 * Real.exp (-t ^ 2 / (64 * ρ ^ 2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- Step 1: the symmetrization bridge with the singleton J = {a}, base b.
  have hchebydist : ∀ j ∈ ({a} : Finset (CvMIndex d)), cvmDist j b ^ 2 ≤ (t / 2) ^ 2 / 2 := by
    intro j hj
    rw [Finset.mem_singleton] at hj
    rw [hj, show cvmDist a b = Real.sqrt (cvmDistSq a b) from rfl,
      Real.sq_sqrt (cvmDistSq_nonneg a b)]
    exact hcheby
  have hbridge := cvmProcessRel_finiteSup_le_radCvmProcessRel b hn
    ({a} : Finset (CvMIndex d)) t ht hchebydist
  have hset1 : {ω | ∃ j ∈ ({a} : Finset (CvMIndex d)), t < |cvmProcessRel b n j ω|}
      = {ω | t < |cvmProcessRel b n a ω|} := by
    ext ω; simp
  have hset2 : {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
        ∃ j ∈ ({a} : Finset (CvMIndex d)), t / 4 < |radCvmProcessRel b j r.1 r.2|}
      = {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
        t / 4 < |radCvmProcessRel b a r.1 r.2|} := by
    ext r; simp
  rw [hset1, hset2] at hbridge
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hbridge
  -- Step 2: split the joint tail on the empirical-variance event.
  have hSmeas : MeasurableSet {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
      t / 4 < |radCvmProcessRel b a r.1 r.2|} :=
    measurableSet_lt measurable_const (radCvmProcessRel_meas b a).abs
  set A : Set (Fin n → (Fin d → ℝ)) := {ω | 2 * ρ ^ 2 < empVarSq a b n ω} with hA
  have hjoint : ((cvmSampleMeasure d n).prod (radSampleMeasure n))
        {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
          t / 4 < |radCvmProcessRel b a r.1 r.2|}
      ≤ (cvmSampleMeasure d n) A
        + ENNReal.ofReal (2 * Real.exp (-(t / 4) ^ 2 / (2 * (2 * ρ ^ 2)))) := by
    apply prod_measure_le_add_of_measure_le_on _ hSmeas
    intro ω hω
    have hle : empVarSq a b n ω ≤ 2 * ρ ^ 2 := by
      simp only [hA, Set.mem_ofPred_eq, not_lt] at hω
      exact hω
    exact radCvmProcessRel_abs_tail_of_varLe b a ω (by positivity) hle (by linarith : 0 < t / 4)
  -- Step 3: the Chebyshev bound on the bad event.
  have hbad : (cvmSampleMeasure d n) A ≤ ENNReal.ofReal (4 / (n * ρ ^ 2)) := by
    have hsubA : A ⊆ {ω | cvmDistSq a b + ρ ^ 2 ≤ empVarSq a b n ω} := by
      intro ω hω
      simp only [hA, Set.mem_ofPred_eq] at hω
      simp only [Set.mem_ofPred_eq]
      linarith
    calc (cvmSampleMeasure d n) A
        ≤ (cvmSampleMeasure d n) {ω | cvmDistSq a b + ρ ^ 2 ≤ empVarSq a b n ω} :=
          measure_mono hsubA
      _ ≤ ENNReal.ofReal (4 * cvmDistSq a b / (n * (ρ ^ 2) ^ 2)) :=
          empVarSq_tail a b hn (by positivity)
      _ ≤ ENNReal.ofReal (4 / (n * ρ ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 4 * cvmDistSq a b * (n * ρ ^ 2) ≤ 4 * ρ ^ 2 * (n * ρ ^ 2) := by
                have : (0 : ℝ) ≤ n * ρ ^ 2 := by positivity
                nlinarith [cvmDistSq_nonneg a b]
            _ = 4 * (n * (ρ ^ 2) ^ 2) := by ring
  -- Combine.
  have hexp_eq : -(t / 4) ^ 2 / (2 * (2 * ρ ^ 2)) = -t ^ 2 / (64 * ρ ^ 2) := by
    field_simp
    ring
  rw [hexp_eq] at hjoint
  calc (cvmSampleMeasure d n) {ω | t < |cvmProcessRel b n a ω|}
      ≤ 4 * ((cvmSampleMeasure d n).prod (radSampleMeasure n))
          {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
            t / 4 < |radCvmProcessRel b a r.1 r.2|} := hbridge
    _ ≤ 4 * ((cvmSampleMeasure d n) A
          + ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (64 * ρ ^ 2)))) :=
        mul_le_mul_right hjoint 4
    _ ≤ 4 * (ENNReal.ofReal (4 / (n * ρ ^ 2))
          + ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (64 * ρ ^ 2)))) :=
        mul_le_mul_right (add_le_add_left hbad _) 4
    _ = 4 * ENNReal.ofReal (4 / (n * ρ ^ 2) + 2 * Real.exp (-t ^ 2 / (64 * ρ ^ 2))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]

end SteinGate
