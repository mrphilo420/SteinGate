/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-PITQ: general PIT law via the quantile theorem (candidate)

This file proves the continuous-CDF probability integral transform by the
quantile-transport route, reusing the quantile API already in
`CvM/CvMQuantileGrid.lean`:

1. `quantile ν u = sInf {x | u ≤ cdf ν x}` (existing);
2. `quantile ν u ≤ x ↔ u ≤ cdf ν x` for `u ∈ (0,1)`;
3. the pushforward of the uniform law by `quantile` is `ν`;
4. for continuous `cdf ν`, `cdf ν (quantile ν u) = u` on `(0,1)`;
5. hence `Measure.map (cdf ν) ν = uniform`, because `cdf ∘ quantile = id` a.e.

This is the golf of Angus (1994) Theorem 1: the quantile theorem is Angus
Theorem 2, and PIT is the composition in step 5. The generalized inverse is the
Embrechts–Hofert (2013) object. See `docs/pit_sources.md`.

## Roadmap

- ✔ `cdf_quantile` — `cdf ν (quantile ν u) = u` for continuous `cdf ν`
- ✔ `quantile_le_iff` — `quantile ν u ≤ x ↔ u ≤ cdf ν x`
- ✔ `map_quantile_subtype_uniform` — the quantile pushforward is `ν`
- ✔ `map_cdf_eq_uniform_of_continuous` — the general continuous-CDF PIT law
- ✔ `map_cdf_comp_eq_uniform` — the random-variable form
- ⏳ randomized PIT for atomic CDFs; estimated-parameter null law; calibration
-/

import Mathlib
import SteinGate.CvM.PitCalibrationCvM
import SteinGate.CvM.CvMQuantileGrid

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace SteinGate

/-! ### The quantile attains its level -/

/-- **The quantile attains the level.** For a continuous CDF and `u ∈ (0,1)`,
    `cdf ν (quantile ν u) = u`. The lower bound is the existing
    `quantile_cdf_ge`; the upper bound uses continuity and the existing
    `cdf_lt_of_lt_quantile` for points below the quantile. -/
theorem cdf_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ProbabilityTheory.cdf ν (quantile ν u) = u := by
  refine le_antisymm ?_ (quantile_cdf_ge (ν := ν) hu0 hu1)
  by_contra hle
  have hlt : u < ProbabilityTheory.cdf ν (quantile ν u) := lt_of_not_ge hle
  have hnhds : ∀ᶠ x in 𝓝 (quantile ν u), u < ProbabilityTheory.cdf ν x :=
    hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hnhds
  rcases hnhds with ⟨ε, hε, hball⟩
  have hxlt : quantile ν u - ε / 2 < quantile ν u := by linarith
  have hdist : dist (quantile ν u - ε / 2) (quantile ν u) < ε := by
    rw [Real.dist_eq]
    rw [show quantile ν u - ε / 2 - quantile ν u = -ε / 2 by ring]
    rw [abs_of_neg (by linarith)]
    linarith
  have hupper : u < ProbabilityTheory.cdf ν (quantile ν u - ε / 2) := hball hdist
  have hlower : ProbabilityTheory.cdf ν (quantile ν u - ε / 2) < u :=
    cdf_lt_of_lt_quantile (ν := ν) hu0 hxlt
  linarith

/-- **The generalized-inverse equivalence.** For `u ∈ (0,1)`,
    `quantile ν u ≤ x` iff `u ≤ cdf ν x`. -/
theorem quantile_le_iff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x))
    {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    quantile ν u ≤ x ↔ u ≤ ProbabilityTheory.cdf ν x := by
  constructor
  · intro hle
    rw [← cdf_quantile ν hcont hu0 hu1]
    exact ProbabilityTheory.monotone_cdf ν hle
  · intro hu
    exact csInf_le (levelSet_bddBelow (ν := ν) hu0) hu

/-! ### The quantile pushforward -/

/-- The quantile function restricted to the open unit interval, where the
    generalized-inverse lemmas apply. -/
noncomputable def quantileSubtype (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (u : Set.Ioo (0 : ℝ) 1) : ℝ :=
  quantile ν (u : ℝ)

@[simp] theorem quantileSubtype_coe (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (u : Set.Ioo (0 : ℝ) 1) :
    quantileSubtype ν u = quantile ν (u : ℝ) := rfl

theorem quantileSubtype_le_iff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x))
    (u : Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    quantileSubtype ν u ≤ x ↔ (u : ℝ) ≤ ProbabilityTheory.cdf ν x :=
  quantile_le_iff ν hcont u.2.1 u.2.2

theorem measurable_quantileSubtype (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) :
    Measurable (quantileSubtype ν) := by
  have hmono : Monotone (quantileSubtype ν) := by
    intro u v huv
    rw [quantileSubtype_le_iff ν hcont u (quantileSubtype ν v)]
    rw [quantileSubtype_coe, cdf_quantile ν hcont v.2.1 v.2.2]
    exact_mod_cast huv
  exact hmono.measurable

/-- The subtype uniform measure is finite (indeed it has total mass one). -/
instance instIsFiniteMeasureUniformOnOpenUnitIntervalSubtype :
    IsFiniteMeasure uniformOnOpenUnitIntervalSubtype := by
  constructor
  rw [uniformOnOpenUnitIntervalSubtype, comap_subtype_coe_apply measurableSet_Ioo]
  have himage : (Subtype.val '' (Set.univ : Set (Set.Ioo (0 : ℝ) 1))) =
      Set.Ioo (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨u, _, rfl⟩
      exact u.2
    · intro hy
      exact ⟨⟨y, hy⟩, trivial, rfl⟩
  rw [himage, uniformOnOpenUnitInterval, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_self, Real.volume_Ioo]
  norm_num

/-- **Quantile pushforward.** The uniform law pushed forward by the quantile
    function is `ν`: Angus's quantile theorem (Theorem 2). -/
theorem map_quantile_subtype_uniform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) :
    Measure.map (quantileSubtype ν) uniformOnOpenUnitIntervalSubtype = ν := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_quantileSubtype ν hcont) measurableSet_Iic]
  change uniformOnOpenUnitIntervalSubtype {u | quantileSubtype ν u ≤ x} = ν (Set.Iic x)
  have hpre : {u : Set.Ioo (0 : ℝ) 1 | quantileSubtype ν u ≤ x} =
      {u : Set.Ioo (0 : ℝ) 1 | (u : ℝ) ≤ ProbabilityTheory.cdf ν x} := by
    ext u
    exact quantileSubtype_le_iff ν hcont u x
  rw [hpre, uniformOnOpenUnitIntervalSubtype,
    comap_subtype_coe_apply measurableSet_Ioo]
  have himage : (Subtype.val '' {u : Set.Ioo (0 : ℝ) 1 | (u : ℝ) ≤ ProbabilityTheory.cdf ν x}) =
      Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf ν x) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, hu⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨y, hy1⟩, hy2, rfl⟩
  rw [himage, uniformOnOpenUnitInterval,
    Measure.restrict_apply (measurableSet_Ioo.inter measurableSet_Iic)]
  have ht1 : ProbabilityTheory.cdf ν x ≤ 1 := ProbabilityTheory.cdf_le_one ν x
  have hsimp : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf ν x) ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf ν x) := by
    ext y
    simp only [Set.mem_inter_iff]
    tauto
  rw [hsimp]
  have hvol : volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf ν x)) =
      ENNReal.ofReal (ProbabilityTheory.cdf ν x) := by
    by_cases ht : ProbabilityTheory.cdf ν x = 1
    · rw [ht]
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Iic (1 : ℝ) := fun y hy => le_of_lt hy.2
      rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      norm_num
    · have htlt : ProbabilityTheory.cdf ν x < 1 := lt_of_le_of_ne ht1 ht
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf ν x) =
          Set.Ioc (0 : ℝ) (ProbabilityTheory.cdf ν x) := by
        ext y
        constructor
        · rintro ⟨hy1, hy2⟩
          exact ⟨hy1.1, hy2⟩
        · intro hy
          exact ⟨⟨hy.1, lt_of_le_of_lt hy.2 htlt⟩, hy.2⟩
      rw [hset, Real.volume_Ioc]
      rw [show ProbabilityTheory.cdf ν x - 0 = ProbabilityTheory.cdf ν x by ring]
  rw [hvol, ProbabilityTheory.ofReal_cdf]

/-! ### PIT by composition -/

/-- **General continuous-CDF PIT law.** If `ν` is a probability measure with
    continuous CDF, then `cdf ν` pushes `ν` forward to the uniform law on
    `(0,1)`. The proof is the composition
    `map cdf ν = map cdf (map quantile uniform) = map (cdf ∘ quantile) uniform`
    and `cdf (quantile u) = u`. -/
theorem map_cdf_eq_uniform_of_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) :
    Measure.map (fun x => ProbabilityTheory.cdf ν x) ν = uniformOnOpenUnitInterval := by
  nth_rewrite 2 [← map_quantile_subtype_uniform ν hcont]
  rw [Measure.map_map]
  · have hcomp : ((fun x => ProbabilityTheory.cdf ν x) ∘ quantileSubtype ν) =
        (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) := by
      funext u
      exact cdf_quantile ν hcont u.2.1 u.2.2
    rw [hcomp]
    rw [uniformOnOpenUnitIntervalSubtype]
    rw [map_comap_subtype_coe measurableSet_Ioo]
    unfold uniformOnOpenUnitInterval
    rw [Measure.restrict_restrict measurableSet_Ioo]
    simp
  · exact hcont.measurable
  · exact measurable_quantileSubtype ν hcont

/-- **PIT for a random variable.** If `X` has law `ν` and `cdf ν` is continuous,
    then `cdf ν (X)` is uniform on the open unit interval. -/
theorem map_cdf_comp_eq_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : Measure.map X μ = ν)
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) :
    Measure.map (fun ω => ProbabilityTheory.cdf ν (X ω)) μ = uniformOnOpenUnitInterval := by
  rw [show (fun ω => ProbabilityTheory.cdf ν (X ω)) =
      ((fun x => ProbabilityTheory.cdf ν x) ∘ X) by rfl]
  rw [← Measure.map_map]
  · rw [hν]
    exact map_cdf_eq_uniform_of_continuous ν hcont
  · exact hcont.measurable
  · exact hX

end SteinGate
