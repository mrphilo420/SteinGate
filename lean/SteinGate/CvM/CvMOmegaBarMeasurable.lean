/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Measurability of the general-`d` CvM statistic `omegaBarSqD`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, stage 3/4 ("tail
convergence"). Proves `X ↦ omegaBarSqD X` is measurable — needed so the finite-sample
rejection event `{X | q < n·omegaBarSqD X}` is a genuine `MeasurableSet`, upgrading the
tail-convergence statement from an outer probability to an ordinary one.

**Route**, following `LagWeightedCvM.lean`'s `measurable_lagWeightedCvM` template
(structurally the same "finite-count empirical CDF, squared, integrated over a fixed cube"
shape): each corner-side comparison event `cornerLe c (X i) x` is jointly measurable in
`(X, x)` (a finite conjunction of `≤`/`≥` comparisons between coordinate projections); the
finite indicator sum makes `edf c X x` jointly measurable; `cornerCdf c x` is continuous in
`x` alone; squaring and restricting to `unitCube d` (via `Set.indicator`) preserves joint
measurability; and `StronglyMeasurable.integral_prod_right` (the measurability half of
Fubini) pushes this through the `x`-integral, giving measurability of `X ↦ cvmAtCorner c X`
for each fixed corner `c`. Averaging over the finite corner set (`zimmermanAvg`) closes
`omegaBarSqD`.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM

open MeasureTheory SteinGate

namespace SteinGate

variable {d n : ℕ}

/-- The corner-side comparison event is jointly measurable in `(X, x)`. -/
theorem measurableSet_cornerLe_prod (c : Corner d) (i : Fin n) :
    MeasurableSet {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | cornerLe c (q.1 i) q.2} := by
  have hset : {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | cornerLe c (q.1 i) q.2}
      = ⋂ k : Fin d, {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) |
          if c k then q.2 k ≤ q.1 i k else q.1 i k ≤ q.2 k} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, cornerLe]
  rw [hset]
  refine MeasurableSet.iInter (fun k => ?_)
  have hXik : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => q.1 i k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
  have hxk : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => q.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  rcases Bool.eq_false_or_eq_true (c k) with hck | hck
  · simp only [hck, ite_true]
    exact measurableSet_le hxk hXik
  · simp only [hck, Bool.false_eq_true, ite_false]
    exact measurableSet_le hXik hxk

/-- The corner-`c`-oriented empirical CDF `edf` is jointly measurable in `(X, x)`. -/
theorem measurable_edf_prod (c : Corner d) :
    Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => edf c q.1 q.2) := by
  unfold edf
  have hcard : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      (((Finset.univ.filter (fun i => cornerLe c (q.1 i) q.2)).card : ℕ) : ℝ)) := by
    have heq : (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
        (((Finset.univ.filter (fun i => cornerLe c (q.1 i) q.2)).card : ℕ) : ℝ))
        = fun q => ∑ i : Fin n, (if cornerLe c (q.1 i) q.2 then (1 : ℝ) else 0) := by
      funext q
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [heq]
    exact Finset.univ.measurable_sum (fun i _ =>
      Measurable.ite (measurableSet_cornerLe_prod c i) measurable_const measurable_const)
  exact hcard.div measurable_const

private lemma measurable_cornerCdf_aux (c : Corner d) :
    Measurable (fun x : Fin d → ℝ => cornerCdf c x) := by
  unfold cornerCdf
  refine Finset.univ.measurable_prod fun k _ => ?_
  rcases Bool.eq_false_or_eq_true (c k) with hck | hck
  · simp only [hck, ite_true]
    exact measurable_const.sub (measurable_pi_apply k)
  · simp only [hck, Bool.false_eq_true, ite_false]
    exact measurable_pi_apply k

/-- **`X ↦ cvmAtCorner c X` is measurable**, for each fixed corner `c`. -/
theorem measurable_cvmAtCorner (c : Corner d) :
    Measurable (fun X : Fin n → Fin d → ℝ => cvmAtCorner (d := d) c X) := by
  have hjoint : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      (edf c q.1 q.2 - cornerCdf c q.2) ^ 2) :=
    ((measurable_edf_prod c).sub ((measurable_cornerCdf_aux c).comp measurable_snd)).pow_const 2
  have hunitCubeMeas : MeasurableSet (unitCube d) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Icc)
  have hunitCube : MeasurableSet {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | q.2 ∈ unitCube d} :=
    hunitCubeMeas.preimage measurable_snd
  have hind : StronglyMeasurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | q.2 ∈ unitCube d}.indicator
        (fun q => (edf c q.1 q.2 - cornerCdf c q.2) ^ 2) q) :=
    (hjoint.indicator hunitCube).stronglyMeasurable
  have hmeas := hind.integral_prod_right' (ν := (volume : Measure (Fin d → ℝ)))
  have heq : (fun X : Fin n → Fin d → ℝ =>
      ∫ x, {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | q.2 ∈ unitCube d}.indicator
        (fun q => (edf c q.1 q.2 - cornerCdf c q.2) ^ 2) (X, x))
      = fun X => cvmAtCorner (d := d) c X := by
    funext X
    unfold cvmAtCorner
    rw [← integral_indicator hunitCubeMeas]
    congr 1
  rw [heq] at hmeas
  exact hmeas.measurable

/-- **`omegaBarSqD` is measurable.** The general-`d` origin-invariant Cramér–von Mises
statistic is a measurable function of the finite sample `X`, since it is a finite average
(over the `2^d` corners) of the individually-measurable `cvmAtCorner c ·`. -/
theorem measurable_omegaBarSqD : Measurable (fun X : Fin n → Fin d → ℝ => omegaBarSqD (d := d) X) := by
  unfold omegaBarSqD zimmermanAvg
  exact (Finset.univ.measurable_sum (fun c _ => measurable_cvmAtCorner c)).div_const _

end SteinGate
