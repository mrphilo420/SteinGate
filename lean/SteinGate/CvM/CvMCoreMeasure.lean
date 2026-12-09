/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Shared cube-measure and corner-moment infrastructure (WP0)

**Plan-id:** SB-P11-CORE (Work Package 0 of the general-d origin-invariant
CvM ledger plan).

**Purpose.** Several important facts were historically duplicated as
file-private lemmas in the scalar (`GeneralDCvMGaussianLimit`), vector
(`GeneralDCvMGaussianLimitVector`), all-corner
(`GeneralDCvMGaussianLimitAllCorners`), computing-formula
(`GeneralDCvMComputingFormula`, `GeneralDCvMGeneralCorner`), projective-
family (`GeneralDCvMProcessProjectiveFamily`), power-dimension
(`CvMPowerDimension`), and index-Lipschitz (`CvMIndexLipschitz`) files:
  * the factorization of the `unitCube d`-restricted Lebesgue measure as a
    `Measure.pi` of per-coordinate restricted measures
    (`unitCube_restrict_eq_pi`),
  * measurability of corner-side indicators
    (`measurable_cvmInd`, `cornerLe_indicator_measurable`),
  * their means (`integral_cvmInd_eq_cornerCdf`,
    `integral_cornerInd_eq_cornerCdf`),
  * their cross-moments
    (`integral_cvmInd_mul_eq_crossPairProb`,
    `integral_cornerInd_mul_eq_crossPairProb`),
  * the `[0,1]`-bounds of the corner CDF (`cornerCdf_mem_Icc`),
  * the unit-cube volume `1` and the induced probability-measure instance
    (`volume_unitCube`, `isProbabilityMeasure_restrict_unitCube`, already
    public in `GeneralDCvMProcessProjectiveFamily`),
  * the exact cardinality `|Corner d| = 2^d` (`card_corner`, already public
    in `CvMCornerMeasureFubini`).

This module is the single public home for these facts. New work packages
(reflection invariance, full consistency, the raw process, the quadratic
identity, the L² covariance operator, the KL expansion, the final test)
import this module instead of re-deriving any of the above.

**Status of the old private copies.** The file-private duplicates in the
upstream files listed above are *not* removed here: they live in modules
that this one imports (removing them is a per-file follow-up), and being
`private` they do not pollute the public API. The rule going forward is:
no *new* proof may copy `unitCube_restrict_eq_pi`, `mean_indicator`,
`pairProb`, or any cube-product lemma — it must import this module.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily
import SteinGate.CvM.CvMCornerMeasureFubini

open MeasureTheory ProbabilityTheory
open SteinGate

namespace SteinGate

/-- The Lebesgue measure on `[0,1]^d`, restricted, factors as a `Measure.pi`
    of per-coordinate restricted Lebesgue measures — the bridge that lets
    `MeasureTheory.integral_fintype_prod_eq_prod` apply to `unitCube`-
    restricted integrals. -/
theorem unitCube_restrict_eq_pi (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- The unit cube has volume exactly `1`, so `volume.restrict (unitCube d)`
    is a genuine probability measure. -/
theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  unfold unitCube
  rw [MeasureTheory.volume_pi_pi]
  simp

/-- `0 ≤ cornerCdf c x ≤ 1` for `x` in the unit cube: the corner CDF of the
    Uniform([0,1]^d) null is a value in `[0,1]`. -/
theorem cornerCdf_mem_Icc {d : ℕ} (c : Corner d) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    cornerCdf c x ∈ Set.Icc (0 : ℝ) 1 := by
  have hxk : ∀ k, x k ∈ Set.Icc (0:ℝ) 1 := fun k => hx k (Set.mem_univ k)
  have hnn : ∀ k : Fin d, (0:ℝ) ≤ (if c k then 1 - x k else x k) := by
    intro k
    by_cases hck : c k
    · rw [ite_eq_left hck]; linarith [(hxk k).2]
    · rw [ite_eq_right hck]; exact (hxk k).1
  have hle1 : ∀ k : Fin d, (if c k then 1 - x k else x k) ≤ 1 := by
    intro k
    by_cases hck : c k
    · rw [ite_eq_left hck]; linarith [(hxk k).1]
    · rw [ite_eq_right hck]; exact (hxk k).2
  unfold cornerCdf
  exact ⟨Finset.prod_nonneg (fun k _ => hnn k), Finset.prod_le_one₀ (fun k _ => hnn k)
    (fun k _ => hle1 k)⟩

/-- Measurability of the corner-`j`-side indicator `cvmInd j`, as a function
    of a single `Uniform([0,1]^d)` draw. -/
theorem measurable_cvmInd {d : ℕ} (j : CvMIndex d) : Measurable (cvmInd j) :=
  cvmInd_meas j

/-- Measurability of the corner-`c`-side indicator at a fixed evaluation
    point, at the unconstrained (corner, point) level. -/
theorem cornerLe_indicator_measurable {d : ℕ} (c : Corner d) (pt : Fin d → ℝ) :
    Measurable (fun a : Fin d → ℝ => if cornerLe c a pt then (1:ℝ) else 0) := by
  have hset_eq : {a : Fin d → ℝ | cornerLe c a pt}
      = Set.pi Set.univ (fun k => if c k then Set.Ici (pt k) else Set.Iic (pt k)) := by
    ext a
    unfold cornerLe
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h k
      have hk := h k
      by_cases hck : c k
      · simpa [hck, Set.mem_Ici] using hk
      · simpa [hck, Set.mem_Iic] using hk
    · intro h k
      have hk := h k
      by_cases hck : c k
      · simpa [hck, Set.mem_Ici] using hk
      · simpa [hck, Set.mem_Iic] using hk
  have hsetmeas : MeasurableSet {a : Fin d → ℝ | cornerLe c a pt} := by
    rw [hset_eq]
    refine MeasurableSet.pi Set.countable_univ (fun k _ => ?_)
    split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic]
  have hindeq : (fun a : Fin d → ℝ => if cornerLe c a pt then (1:ℝ) else 0)
      = Set.indicator {a | cornerLe c a pt} (fun _ => (1:ℝ)) := by
    funext a; simp [Set.indicator_apply]
  rw [hindeq]
  exact measurable_const.indicator hsetmeas

/-- `E[cvmInd j] = cornerCdf j.1 j.pt` under `Uniform([0,1]^d)`, in
    set-integral form over the unit cube. -/
theorem integral_cvmInd_eq_cornerCdf {d : ℕ} (j : CvMIndex d) :
    ∫ x in unitCube d, cvmInd j x = cornerCdf j.1 j.pt := by
  simpa [cvmP] using cvmInd_mean j

/-- `E[𝟙{cornerLe c s pt}] = cornerCdf c pt` under `Uniform([0,1]^d)`, at
    the unconstrained (corner, point) level. -/
theorem integral_cornerInd_eq_cornerCdf {d : ℕ} (c : Corner d) (pt : Fin d → ℝ)
    (hpt : ∀ k, pt k ∈ Set.Icc (0:ℝ) 1) :
    ∫ s in unitCube d, (if cornerLe c s pt then (1:ℝ) else 0) = cornerCdf c pt := by
  have hptdef : CvMIndex.pt (⟨c, fun k => ⟨pt k, hpt k⟩⟩ : CvMIndex d) = pt := rfl
  have hc : (⟨c, fun k => ⟨pt k, hpt k⟩⟩ : CvMIndex d).1 = c := rfl
  simpa [cvmInd, hc, hptdef] using
    (integral_cvmInd_eq_cornerCdf (j := ⟨c, fun k => ⟨pt k, hpt k⟩⟩))

/-- `Cov(cvmInd j, cvmInd l) = CvMCov j l` under `Uniform([0,1]^d)`, i.e.
    the cross-moment identity `E[cvmInd j · cvmInd l] = crossPairProb` in
    set-integral form. -/
theorem integral_cvmInd_mul_eq_crossPairProb {d : ℕ} (j l : CvMIndex d) :
    ∫ x in unitCube d, cvmInd j x * cvmInd l x = crossPairProb j.1 l.1 j.pt l.pt := by
  have hcov := cvmInd_cov j l
  unfold CvMCov at hcov
  rw [covariance_eq_sub (cvmInd_memLp j) (cvmInd_memLp l)] at hcov
  rw [show (cvmInd j * cvmInd l) = fun a => cvmInd j a * cvmInd l a from rfl] at hcov
  rw [cvmInd_mean j, cvmInd_mean l] at hcov
  have hmain : (cvmP d)[fun a => cvmInd j a * cvmInd l a] = crossPairProb j.1 l.1 j.pt l.pt := by
    linarith
  simpa [cvmP] using hmain

/-- `E[𝟙{cornerLe c1 s pt1} · 𝟙{cornerLe c2 s pt2}] = crossPairProb c1 c2
    pt1 pt2` under `Uniform([0,1]^d)`, at the unconstrained (corner, point)
    level. -/
theorem integral_cornerInd_mul_eq_crossPairProb {d : ℕ} (c1 c2 : Corner d)
    (pt1 pt2 : Fin d → ℝ) (hpt1 : ∀ k, pt1 k ∈ Set.Icc (0:ℝ) 1)
    (hpt2 : ∀ k, pt2 k ∈ Set.Icc (0:ℝ) 1) :
    ∫ s in unitCube d,
      (if cornerLe c1 s pt1 then (1:ℝ) else 0) * (if cornerLe c2 s pt2 then (1:ℝ) else 0)
      = crossPairProb c1 c2 pt1 pt2 := by
  have hptdef1 : CvMIndex.pt (⟨c1, fun k => ⟨pt1 k, hpt1 k⟩⟩ : CvMIndex d) = pt1 := rfl
  have hptdef2 : CvMIndex.pt (⟨c2, fun k => ⟨pt2 k, hpt2 k⟩⟩ : CvMIndex d) = pt2 := rfl
  have hc1 : (⟨c1, fun k => ⟨pt1 k, hpt1 k⟩⟩ : CvMIndex d).1 = c1 := rfl
  have hc2 : (⟨c2, fun k => ⟨pt2 k, hpt2 k⟩⟩ : CvMIndex d).1 = c2 := rfl
  simpa [cvmInd, hc1, hc2, hptdef1, hptdef2] using
    (integral_cvmInd_mul_eq_crossPairProb (j := ⟨c1, fun k => ⟨pt1 k, hpt1 k⟩⟩)
      (l := ⟨c2, fun k => ⟨pt2 k, hpt2 k⟩⟩))

end SteinGate
