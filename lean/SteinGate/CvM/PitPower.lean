/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# PIT calibration: power of the calibrated rule under a fixed alternative

`CvM/PitSize.lean` proves the asymptotic null size of `rejectPitCvM`. This module
proves the complementary power statement: for an i.i.d. sequence `X` with
one-sample law `μ₁`, if the PIT-transformed law
`P = map (fun x => fun _ => cdf ν (x 0)) μ₁` has positive population CvM
discrepancy, then the calibrated rule rejects with probability tending to one.

The i.i.d. sequence is taken as data in `rejectPitCvM_tendsto_one` (measurable,
pairwise independent, identically distributed with common law `μ₁`), exactly as
in the existing fixed-alternative consistency theorem
`rejectCvM_consistent_full`. The unconditional form
`rejectPitCvM_tendsto_one_infinitePi` builds it as the coordinate sequence of
Mathlib's `Measure.infinitePi`, so no sequence is assumed there.

**Scope.** Fixed alternative and continuous null CDF. The estimated-parameter
case (PIT with a fitted `F_θ̂`) is not covered.

## Roadmap

- ✔ `rejectPitCvM_tendsto_one` — power tends to one under a positive population
  PIT discrepancy, for a given i.i.d. sequence
- ✔ `rejectPitCvM_tendsto_one_infinitePi` — the unconditional form, with the
  sequence the coordinate process of `Measure.infinitePi`
- ✗ estimated-parameter power theory
-/
import SteinGate.CvM.PitSize

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace SteinGate

/-- **Power of the calibrated rule.** Let `ν` have continuous CDF and let
`X : ℕ → Ω → Fin 1 → ℝ` be an i.i.d. sequence with common law `μ₁`. If the
PIT-transformed law has positive population CvM discrepancy, then the PIT
rejection probability tends to one. -/
theorem rejectPitCvM_tendsto_one
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x))
    {Ω : Type*} [MeasurableSpace Ω] (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (X : ℕ → Ω → Fin 1 → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μΩ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μΩ μΩ)
    (μ₁ : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure μ₁] (hlaw₁ : μΩ.map (X 0) = μ₁)
    (α : ℝ)
    (hpos : 0 < popOmegaBarSqDFull (d := 1)
      (Measure.map (fun x : Fin 1 → ℝ => fun _ => ProbabilityTheory.cdf ν (x 0)) μ₁)) :
    Tendsto (fun n => μΩ.real
        {ω : Ω | rejectPitCvM ν α (fun i : Fin n => X i ω)})
      atTop (𝓝 1) := by
  let hg : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x => fun _ => ProbabilityTheory.cdf ν (x 0)
  have hg_meas : Measurable hg := by
    refine Measurable.of_eval fun _ => ?_
    exact hcont.measurable.comp (measurable_pi_apply (a := (0 : Fin 1)))
  let P : Measure (Fin 1 → ℝ) := Measure.map hg μ₁
  let Y : ℕ → Ω → (Fin 1 → ℝ) := fun i ω => hg (X i ω)
  have hY : ∀ i, Measurable (Y i) := fun i => hg_meas.comp (hXm i)
  have hlaw : μΩ.map (Y 0) = P := by
    show μΩ.map (hg ∘ X 0) = Measure.map hg μ₁
    rw [← Measure.map_map hg_meas (hXm 0), hlaw₁]
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) μΩ μΩ := by
    intro i
    refine ⟨(hY i).aemeasurable, (hY 0).aemeasurable, ?_⟩
    calc μΩ.map (Y i) = Measure.map hg (μΩ.map (X i)) :=
          (Measure.map_map hg_meas (hXm i)).symm
      _ = Measure.map hg (μΩ.map (X 0)) := by rw [(hident i).map_eq]
      _ = μΩ.map (Y 0) := Measure.map_map hg_meas (hXm 0)
  have hindepY : Pairwise (fun i j => IndepFun (Y i) (Y j) μΩ) := by
    intro i j hij
    exact (hindep hij).comp hg_meas hg_meas
  have hmeas : ∀ n, Measurable (fun ω : Ω => normStat Y n ω) := by
    intro n
    unfold normStat
    refine measurable_const.mul ?_
    exact measurable_omegaBarSqD.comp (measurable_pi_iff.mpr fun i => hY i)
  have h := rejectCvM_consistent_full (d := 1) (by norm_num) (P := P) α μΩ Y hY hindepY
    hidentY hlaw hmeas hpos
  have heq : ∀ n, μΩ.real
      {ω : Ω | rejectPitCvM ν α (fun i : Fin n => X i ω)}
      = μΩ.real {ω : Ω | rejectCvM (d := 1) (by norm_num) α (fun i : Fin n => Y i ω)} := by
    intro n
    have hset : {ω : Ω | rejectPitCvM ν α (fun i : Fin n => X i ω)}
        = {ω : Ω | rejectCvM (d := 1) (by norm_num) α (fun i : Fin n => Y i ω)} := by
      ext ω
      unfold rejectPitCvM rejectCvM pitCvmCdf pitCvm pitSample Y hg
      simp only [Set.mem_ofPred_eq]
    rw [hset]
  simp_rw [heq]
  exact h


/-- **Unconditional power of the calibrated rule.** The i.i.d. sample is now the
coordinate sequence of the infinite product measure `Measure.infinitePi`, so no
sequence is taken as data: for every probability law `μ₁` on `Fin 1 → ℝ` with
positive population PIT discrepancy, the calibrated rejection probability tends
to one. -/
theorem rejectPitCvM_tendsto_one_infinitePi
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x))
    (μ₁ : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure μ₁] (α : ℝ)
    (hpos : 0 < popOmegaBarSqDFull (d := 1)
      (Measure.map (fun x : Fin 1 → ℝ => fun _ => ProbabilityTheory.cdf ν (x 0)) μ₁)) :
    Tendsto (fun n => (Measure.infinitePi (fun _ : ℕ => μ₁)).real
        {ω : ℕ → Fin 1 → ℝ | rejectPitCvM ν α (fun i : Fin n => ω i)})
      atTop (𝓝 1) := by
  let μΩ : Measure (ℕ → Fin 1 → ℝ) := Measure.infinitePi (fun _ : ℕ => μ₁)
  let X : ℕ → (ℕ → Fin 1 → ℝ) → (Fin 1 → ℝ) := fun i ω => ω i
  have hXm : ∀ i, Measurable (X i) := fun i => measurable_pi_apply i
  have hlaw : ∀ i, μΩ.map (X i) = μ₁ := fun i => Measure.infinitePi_map_eval (fun _ : ℕ => μ₁) i
  have hident : ∀ i, IdentDistrib (X i) (X 0) μΩ μΩ := by
    intro i
    refine ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, ?_⟩
    rw [hlaw i, hlaw 0]
  have hindep : Pairwise (fun i j => IndepFun (X i) (X j) μΩ) := by
    have hall : iIndepFun X μΩ := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' (fun i => (hXm i).aemeasurable)]
      have hmap : μΩ.map (fun ω i => X i ω) = μΩ := by
        rw [show (fun ω : ℕ → Fin 1 → ℝ => fun i => X i ω) = id from rfl, Measure.map_id]
      rw [hmap]
      simp only [X, μΩ, Measure.infinitePi_map_eval]
    exact fun i j hij => hall.indepFun hij
  exact rejectPitCvM_tendsto_one ν hcont μΩ X hXm hindep hident μ₁ (hlaw 0) α hpos

end SteinGate
