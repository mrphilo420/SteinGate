/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The general-`d` CvM independence test

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, stage 4/4 ("test
assembly"). Assembles the atomlessness (`CvMWeightedChiSquareAtomless.lean`), quantile
(`CvMCriticalValue.lean`), and tail-convergence (`CvMOuterTailConvergence.lean`,
`CvMOmegaBarMeasurable.lean`) stages into the actual rejection rule and its headline
properties: reflection invariance, measurability, exact asymptotic size, and unconditional
fixed-alternative power (`CvMConsistencyFull.lean`).
-/
import Mathlib
import SteinGate.CvM.CvMCriticalValue
import SteinGate.CvM.CvMOuterTailConvergence
import SteinGate.CvM.GeneralDCvMReflectionInvariance
import SteinGate.CvM.CvMConsistency
import SteinGate.CvM.CvMConsistencyFull

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter SteinGate
open scoped Topology

variable {d n : ℕ}

/-- **The general-`d` CvM rejection rule** at level `α`: reject the null (complete spatial
randomness) when the normalized statistic `n·ω̄²_{n,d}` exceeds the level-`α` critical
value. -/
def rejectCvM (hd : 1 ≤ d) [Nonempty (CvMIndex d)] (α : ℝ) (X : Fin n → Fin d → ℝ) : Prop :=
  cvmCriticalValue d hd α < (n : ℝ) * omegaBarSqD X

/-- **Reflection invariance.** The rejection decision is unchanged under reflecting the
sample through any corner of the unit cube — inherited directly from
`omegaBarSqD_reflection_invariant`. -/
theorem rejectCvM_reflection_invariant (hd : 1 ≤ d) [Nonempty (CvMIndex d)] (α : ℝ)
    (b : Corner d) (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    rejectCvM hd α (reflectSample b X) ↔ rejectCvM hd α X := by
  unfold rejectCvM
  rw [omegaBarSqD_reflection_invariant b X hX]

/-- **Measurability.** The rejection event is a genuine `MeasurableSet`, via
`measurable_omegaBarSqD`. -/
theorem rejectCvM_measurableSet (hd : 1 ≤ d) [Nonempty (CvMIndex d)] (α : ℝ) :
    MeasurableSet {X : Fin n → Fin d → ℝ | rejectCvM hd α X} := by
  unfold rejectCvM
  exact measurableSet_lt measurable_const (measurable_const.mul measurable_omegaBarSqD)

/-- **Exact asymptotic size.** The finite-sample rejection probability under the null
converges to the nominal level `α`, for `0 < α < 1` — immediate from
`cvm_null_rejection_probability_tendsto`. -/
theorem rejectCvM_asymptotic_size (hd : 1 ≤ d) [Nonempty (CvMIndex d)] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => (cvmSampleMeasure d n).real {X : Fin n → Fin d → ℝ | rejectCvM hd α X})
      atTop (𝓝 α) :=
  cvm_null_rejection_probability_tendsto hd hα0 hα1

/-- **Consistency (power → 1) under the a.s.-divergence hypothesis.** If `n·ω̄²_{n,d} → ∞`
almost surely (`hconv` + `hpos`, from `CvMConsistency.lean`), the rejection probability
tends to `1`. Uses `consistency_tendstoProb` at the shifted threshold `q_{d,α} + 1`: its
event `{q_{d,α} + 1 ≤ n·ω̄²_{n,d}}` is contained in the strict rejection event
`{q_{d,α} < n·ω̄²_{n,d}}`, so the squeeze theorem (sandwiched between this and the constant
`1` sequence) transports the power-1 conclusion without needing an equality of events.
This is the conditional version; for the unconditional version, see
`rejectCvM_consistent_full`. -/
theorem rejectCvM_consistent_of_positive_limit (hd : 1 ≤ d) [Nonempty (CvMIndex d)] (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → ℝ) (F : (Fin d → ℝ) → ℝ)
    (hmeas : ∀ n : ℕ, Measurable (fun ω : Ω => normStat X n ω))
    (hconv : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => omegaBarSqD (fun i : Fin n => X (i : ℕ) ω)) atTop
        (𝓝 (popOmegaBarSqD d F)))
    (hpos : 0 < popOmegaBarSqD d F) :
    Tendsto (fun n : ℕ => P.real {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)})
      atTop (𝓝 1) := by
  have hpow := consistency_tendstoProb P X F hmeas hconv hpos (cvmCriticalValue d hd α + 1)
  have hsub : ∀ n : ℕ, {ω : Ω | cvmCriticalValue d hd α + 1 ≤ normStat X n ω}
      ⊆ {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)} := by
    intro n ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    unfold rejectCvM
    unfold normStat at hω
    linarith [hω]
  have hle : ∀ n : ℕ, P.real {ω : Ω | cvmCriticalValue d hd α + 1 ≤ normStat X n ω}
      ≤ P.real {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)} :=
    fun n => measureReal_mono (hsub n)
  have hupper : ∀ n : ℕ, P.real {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)} ≤ 1 :=
    fun _ => measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds hle hupper

/-- **Unconditional fixed-alternative power.** For an i.i.d. sample with common law `P` on
the unit cube, if the population discrepancy `popOmegaBarSqDFull P` is positive, the
rejection probability tends to `1`. The divergence hypothesis (`omegaBarSqD → popOmegaBarSqDFull`)
is proved internally by `consistency_ae_full`, not assumed. -/
theorem rejectCvM_consistent_full (hd : 1 ≤ d) [Nonempty (CvMIndex d)] (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (hmeas : ∀ n : ℕ, Measurable (fun ω : Ω => normStat X n ω))
    (hpos : 0 < popOmegaBarSqDFull P) :
    Tendsto (fun n : ℕ => μ.real {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)})
      atTop (𝓝 1) := by
  have hpow := consistency_tendstoProb_full X hXm hindep hident hlaw hmeas hpos
    (cvmCriticalValue d hd α + 1)
  have hsub : ∀ n : ℕ, {ω : Ω | cvmCriticalValue d hd α + 1 ≤ normStat X n ω}
      ⊆ {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)} := by
    intro n ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    unfold rejectCvM
    unfold normStat at hω
    linarith [hω]
  have hle : ∀ n : ℕ, μ.real {ω : Ω | cvmCriticalValue d hd α + 1 ≤ normStat X n ω}
      ≤ μ.real {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)} :=
    fun n => measureReal_mono (hsub n)
  have hupper : ∀ n : ℕ, μ.real {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)} ≤ 1 :=
    fun _ => measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds hle hupper

/-- **Bundled fixed-alternative consistency against a Dirac alternative.** For an i.i.d.
sample whose common law is a point mass `δ_p` at an interior point `p ∈ (0,1)^d`, the
general-`d` CvM rejection probability tends to `1`. This is the concrete, fully-unbundled
capstone: the positivity hypothesis `0 < popOmegaBarSqDFull (δ_p)` — the only non-mechanical
input to `rejectCvM_consistent_full` — is discharged by
`popOmegaBarSqDFull_pos_of_dirac`, so the theorem holds for every interior point `p` and
every level `α`, with no further assumptions on the sample beyond i.i.d.-ness. -/
theorem rejectCvM_consistent_of_dirac (hd : 1 ≤ d) [Nonempty (CvMIndex d)] (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (p : Fin d → ℝ) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hlaw : μ.map (X 0) = Measure.dirac p)
    (hmeas : ∀ n : ℕ, Measurable (fun ω : Ω => normStat X n ω)) :
    Tendsto (fun n : ℕ => μ.real {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)})
      atTop (𝓝 1) := by
  exact rejectCvM_consistent_full hd α μ X hXm hindep hident hlaw hmeas
    (popOmegaBarSqDFull_pos_of_dirac hd p hp0 hp1)

end SteinGate
