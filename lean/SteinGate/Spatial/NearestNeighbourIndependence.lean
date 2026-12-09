/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-P12-HB2: Nearest-neighbour independence on a finite ground space

**Source.** *Handbook of Spatial Statistics* (Gelfand, Diggle, Fuentes and Guttorp, eds.,
Chapman & Hall/CRC, 2010), §18.7.1 (Diggle, "Nonparametric Methods", pp. 310–312),
equation (18.16). For independent component patterns, the nearest-neighbour distribution
of the superposition satisfies

    F(u) = 1 - ∏_k (1 - F_k(u)).

This module formalises the finite-ground-space form of that identity. A point pattern is
a `Finset ι`, and `noPointWithin X x u` says that no point of `X` lies within distance
`u` of `x`. For independent component patterns, the event that the superposition has no
point within `u` of `x` is the intersection of the component events, so its probability
factorises; taking complements gives (18.16).

**Scope.** This is (18.16) for a finite ground space, not the full point-process theorem
on a continuous window: no point-process law, intensity measure or stationarity is
modelled. Equations (18.17) (the `G`-function analogue) and (18.19)
(`K_{jk}(u) = π u²`) are **not** covered here; they need nearest-neighbour distance
distributions and cross-`K` functions, which this development does not yet have.

## Roadmap

- ✔ `noPointWithin`, `nearestWithin` — finite-pattern events
- ✔ `noPointWithin_union`, `noPointWithin_biUnion` — union decomposition
- ✔ `measurableSet_noPointEvent_comap` — event measurability in the component comap
- ✔ `measure_noPointWithin_biUnion_eq_prod` — the survival-factorisation form of (18.16)
- ✔ `measure_nearestWithin_biUnion_eq_one_sub_prod` — the handbook's `F(u)` form
- ✗ full point-process (18.16) — needs a point-process law on a continuous window
- ✗ (18.17), (18.19) — need `G`- and `K`-function infrastructure
-/
import Mathlib

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-- No point of the finite pattern `X` lies within distance `u` of `x`. -/
def noPointWithin {ι : Type*} [Dist ι] (X : Finset ι) (x : ι) (u : ℝ) : Prop :=
  ∀ y ∈ X, u < dist x y

/-- Some point of the finite pattern `X` lies within distance `u` of `x`. -/
def nearestWithin {ι : Type*} [Dist ι] (X : Finset ι) (x : ι) (u : ℝ) : Prop :=
  ∃ y ∈ X, dist x y ≤ u

theorem noPointWithin_union {ι : Type*} [DecidableEq ι] [Dist ι]
    {X Y : Finset ι} {x : ι} {u : ℝ} :
    noPointWithin (X ∪ Y) x u ↔ noPointWithin X x u ∧ noPointWithin Y x u := by
  constructor
  · intro h
    exact ⟨fun y hy => h y (Finset.mem_union_left Y hy),
      fun y hy => h y (Finset.mem_union_right X hy)⟩
  · rintro ⟨hX, hY⟩ y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hX y hy
    · exact hY y hy

theorem noPointWithin_biUnion {ι κ : Type*} [DecidableEq ι] [Fintype κ] [Dist ι]
    (X : κ → Finset ι) (x : ι) (u : ℝ) :
    noPointWithin (Finset.univ.biUnion X) x u ↔ ∀ k, noPointWithin (X k) x u := by
  constructor
  · intro h k y hy
    exact h y (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hy⟩)
  · intro h y hy
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hy
    exact h k y hk

theorem nearestWithin_iff_not_noPointWithin {ι : Type*} [Dist ι]
    (X : Finset ι) (x : ι) (u : ℝ) :
    nearestWithin X x u ↔ ¬ noPointWithin X x u := by
  constructor
  · rintro ⟨y, hy, hxy⟩ h
    exact (not_lt.mpr hxy) (h y hy)
  · intro h
    rw [noPointWithin] at h
    push Not at h
    exact h

/-- The event that the `k`-th component has no point within distance `u` of `x`. -/
def noPointEvent {ι Ω κ : Type*} [Dist ι] (X : κ → Ω → Finset ι) (x : ι) (u : ℝ)
    (k : κ) : Set Ω :=
  {ω | noPointWithin (X k ω) x u}

theorem measurableSet_noPointEvent_comap {ι Ω κ : Type*} [Fintype ι] [DecidableEq ι] [Dist ι]
    (X : κ → Ω → Finset ι) (x : ι) (u : ℝ) (k : κ) :
    MeasurableSet[(Finset.instMeasurableSpace).comap (X k)] (noPointEvent X x u k) := by
  rw [noPointEvent, MeasurableSpace.measurableSet_comap]
  exact ⟨{X | noPointWithin X x u}, MeasurableSet.of_discrete, rfl⟩

/-- **Handbook (18.16), survival form, finite ground space.** For independent component
patterns, the probability that the superposition has no point within distance `u` of `x`
is the product of the component probabilities. -/
theorem measure_noPointWithin_biUnion_eq_prod {ι Ω κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Dist ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Finset ι) (hX : iIndepFun X μ) (x : ι) (u : ℝ) :
    μ {ω | noPointWithin (Finset.univ.biUnion (fun k => X k ω)) x u}
      = ∏ k, μ {ω | noPointWithin (X k ω) x u} := by
  have hset : {ω | noPointWithin (Finset.univ.biUnion (fun k => X k ω)) x u}
      = ⋂ k, noPointEvent X x u k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, noPointEvent]
    exact noPointWithin_biUnion (fun k => X k ω) x u
  rw [hset]
  exact hX.meas_iInter (fun k => measurableSet_noPointEvent_comap X x u k)

/-- **Handbook (18.16), distribution-function form, finite ground space.** Writing
`F(u) = P(the superposition has a point within distance u of x)` and
`F_k(u) = P(component k has a point within distance u of x)`,

    F(u) = 1 - ∏_k (1 - F_k(u)).

The proof is the complement of `measure_noPointWithin_biUnion_eq_prod`; the explicit
measurability hypothesis is what the complement step consumes. -/
theorem measure_nearestWithin_biUnion_eq_one_sub_prod {ι Ω κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Dist ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Finset ι) (hX : iIndepFun X μ) (hX_meas : ∀ k, Measurable (X k))
    (x : ι) (u : ℝ) :
    μ.real {ω | nearestWithin (Finset.univ.biUnion (fun k => X k ω)) x u}
      = 1 - ∏ k, (1 - μ.real {ω | nearestWithin (X k ω) x u}) := by
  have hsurv := measure_noPointWithin_biUnion_eq_prod (μ := μ) X hX x u
  have hcomp : ∀ (Y : Finset ι),
      {ω : Ω | nearestWithin Y x u} = {ω : Ω | noPointWithin Y x u}ᶜ := by
    intro Y
    ext ω
    exact nearestWithin_iff_not_noPointWithin Y x u
  have hhit : ∀ k, μ.real {ω | nearestWithin (X k ω) x u}
      = 1 - μ.real {ω | noPointWithin (X k ω) x u} := by
    intro k
    have hset : {ω : Ω | nearestWithin (X k ω) x u}
        = {ω : Ω | noPointWithin (X k ω) x u}ᶜ := by
      ext ω
      exact nearestWithin_iff_not_noPointWithin (X k ω) x u
    rw [hset]
    change μ.real ((X k ⁻¹' {X : Finset ι | noPointWithin X x u})ᶜ)
      = 1 - μ.real (X k ⁻¹' {X : Finset ι | noPointWithin X x u})
    rw [measureReal_compl ((hX_meas k) (MeasurableSet.of_discrete :
      MeasurableSet {X : Finset ι | noPointWithin X x u}))]
    simp [Measure.real]
  have hsurv_meas :
      MeasurableSet {ω | noPointWithin (Finset.univ.biUnion (fun k => X k ω)) x u} := by
    have hset : {ω | noPointWithin (Finset.univ.biUnion (fun k => X k ω)) x u}
        = ⋂ k, {ω | noPointWithin (X k ω) x u} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact noPointWithin_biUnion (fun k => X k ω) x u
    rw [hset]
    exact MeasurableSet.iInter (fun k =>
      (hX_meas k) (MeasurableSet.of_discrete :
        MeasurableSet {X : Finset ι | noPointWithin X x u}))
  have hsurv_real : μ.real {ω | noPointWithin (Finset.univ.biUnion (fun k => X k ω)) x u}
      = ∏ k, μ.real {ω | noPointWithin (X k ω) x u} := by
    rw [Measure.real, hsurv, ENNReal.toReal_prod]
    simp [Measure.real]
  have hcomp_union :
      {ω : Ω | nearestWithin (Finset.univ.biUnion (fun k => X k ω)) x u}
        = {ω : Ω | noPointWithin (Finset.univ.biUnion (fun k => X k ω)) x u}ᶜ := by
    ext ω
    exact nearestWithin_iff_not_noPointWithin _ x u
  rw [hcomp_union, measureReal_compl hsurv_meas]
  rw [hsurv_real]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  have hk := hhit k
  simp only [Measure.real] at hk ⊢
  linarith
end SteinGate
