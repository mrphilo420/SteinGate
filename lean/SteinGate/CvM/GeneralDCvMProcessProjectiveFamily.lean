/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Existence of the general-d CvM limit process (Kolmogorov extension)

`lean/SteinGate/GeneralDCvMGaussianLimitAllCorners.lean` (Part L) proves that for ANY finite
set of (corner, evaluation point) pairs, the normalized empirical-process vector
converges jointly to a mean-zero multivariate Gaussian, with covariance given by
`crossPairProb`/`cornerCdf`. That result is purely finite-dimensional: it says nothing
about whether these consistent finite-dimensional Gaussian laws are the marginals of
some single limit PROCESS indexed by ALL (corner, point) pairs simultaneously.

This file closes that gap for the EXISTENCE half of "process-level weak convergence":
it builds the projective family of finite-dimensional Gaussian laws indexed by finite
subsets of `CvMIndex d := Corner d × [0,1]^d`, proves it is a genuine
`IsProjectiveMeasureFamily` (Part L's covariance restricts consistently under
`Finset.restrict₂`, mirroring `Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily`'s
construction for Brownian motion essentially verbatim), and applies the
Kolmogorov extension theorem (ported into this project in `lean/SteinGate/KolmogorovExtension.lean`,
see that file's header) to obtain a single probability measure on the FULL process space
`CvMIndex d → ℝ` whose finite-dimensional marginals are exactly Part L's limits.

**What this does NOT yet prove**: that the actual sequence of (normalized, finite-`n`)
empirical CvM processes converges weakly to this limit process (that needs tightness,
e.g. via a Dudley-chaining/entropy argument — flagged as a separate, later sub-project
in the design brainstorm) — only that the limit object is well-defined and consistent.
It also does not yet identify `n·omegaBarSqD`'s asymptotic null distribution as a
quadratic functional of this process (a separate Karhunen–Loève step).

**Reference.** Kolmogorov (1933), *Grundbegriffe der Wahrscheinlichkeitsrechnung*;
the construction pattern follows E. Marion's `BrownianReal.projectiveFamily`
(`Mathlib/Probability/BrownianMotion/GaussianProjectiveFamily.lean`, 2025).
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.CvM.GeneralDCvMGaussianLimitAllCorners

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp SteinGate
open scoped ENNReal

/-- The unit cube has volume exactly `1`, so `volume.restrict (unitCube d)` is a genuine
    probability measure. -/
private lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  unfold unitCube
  rw [MeasureTheory.volume_pi_pi]
  simp

instance isProbabilityMeasure_restrict_unitCube (d : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) := by
  constructor
  rw [MeasureTheory.Measure.restrict_apply_univ]
  exact volume_unitCube d

private lemma unitCube_restrict_eq_pi' (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- Measurability of the corner-`c` sample-side indicator at a fixed evaluation point
    (duplicated from Part L/K, `private` there so file-scoped). -/
private lemma cornerLe_indicator_measurable' {d : ℕ} (c : Corner d) (pt : Fin d → ℝ) :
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

/-- `E[𝟙{cornerLe c s pt}] = cornerCdf c pt` (duplicated from Part L/K). -/
private lemma mean_indicator' {d : ℕ} (c : Corner d) (pt : Fin d → ℝ)
    (hpt : ∀ k, pt k ∈ Set.Icc (0:ℝ) 1) :
    ∫ s in unitCube d, (if cornerLe c s pt then (1:ℝ) else 0) = cornerCdf c pt := by
  have hrw : ∀ s : Fin d → ℝ, (if cornerLe c s pt then (1:ℝ) else 0)
      = ∏ k : Fin d, (if (if c k then pt k ≤ s k else s k ≤ pt k) then (1:ℝ) else 0) := by
    intro s
    by_cases h : cornerLe c s pt
    · rw [ite_eq_left h]
      have h' := h
      unfold cornerLe at h'
      symm
      exact Finset.prod_eq_one
        (fun k _ => (ite_eq_left (h' k) :
          (if (if c k then pt k ≤ s k else s k ≤ pt k) then (1:ℝ) else 0) = 1))
    · rw [ite_eq_right h]
      unfold cornerLe at h
      obtain ⟨k0, hk0⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k0)
        (ite_eq_right hk0 :
          (if (if c k0 then pt k0 ≤ s k0 else s k0 ≤ pt k0) then (1:ℝ) else 0) = 0)
  simp_rw [hrw]
  show ∫ s, (∏ k : Fin d, (if (if c k then pt k ≤ s k else s k ≤ pt k) then (1:ℝ) else 0))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi']
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ => if (if c k then pt k ≤ t else t ≤ pt k) then (1:ℝ) else 0)]
  unfold cornerCdf
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨hk0, hk1⟩ := hpt k
  by_cases hck : c k
  · simp only [ite_eq_left hck]
    have hind : (fun t => (if pt k ≤ t then (1:ℝ) else 0))
        = (Set.Ici (pt k)).indicator (fun _ => (1:ℝ)) := by
      funext t; simp [Set.indicator_apply, Set.mem_Ici]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Ici (pt k) = Set.Icc (pt k) 1 := by
      ext t
      constructor
      · rintro ⟨⟨_, ht1⟩, hta⟩; exact ⟨hta, ht1⟩
      · rintro ⟨hat, ht1⟩; exact ⟨⟨hk0.trans hat, ht1⟩, hat⟩
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hk1]
    ring
  · simp only [ite_eq_right hck]
    have hind : (fun t => (if t ≤ pt k then (1:ℝ) else 0))
        = (Set.Iic (pt k)).indicator (fun _ => (1:ℝ)) := by
      funext t; simp [Set.indicator_apply, Set.mem_Iic]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Iic (pt k) = Set.Icc 0 (pt k) := by
      ext t
      constructor
      · rintro ⟨⟨h0, _⟩, hta⟩; exact ⟨h0, hta⟩
      · rintro ⟨h0, hta⟩; exact ⟨⟨h0, hta.trans hk1⟩, hta⟩
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hk0]
    ring

/-- `crossFactorPair` is symmetric under swapping both arguments together (duplicated
    from Part L). -/
private lemma crossFactorPair_symm' (cA cB : Bool) (pA pB : ℝ) :
    crossFactorPair cA cB pA pB = crossFactorPair cB cA pB pA := by
  unfold crossFactorPair
  rcases Bool.eq_false_or_eq_true cA with hA | hA <;>
    rcases Bool.eq_false_or_eq_true cB with hB | hB <;>
    simp [hA, hB, max_comm, min_comm]

/-- `crossPairProb` is symmetric under swapping both corner/point pairs together
    (duplicated from Part L). -/
private lemma crossPairProb_symm' {d : ℕ} (c1 c2 : Corner d) (pt1 pt2 : Fin d → ℝ) :
    crossPairProb c1 c2 pt1 pt2 = crossPairProb c2 c1 pt2 pt1 := by
  unfold crossPairProb
  apply Finset.prod_congr rfl
  intro k _
  exact crossFactorPair_symm' (c1 k) (c2 k) (pt1 k) (pt2 k)

/-- **Cross-corner joint probability, computing formula** (duplicated from Part L). -/
private lemma pairProbCross' {d : ℕ} (c1 c2 : Corner d) (pt1 pt2 : Fin d → ℝ)
    (hpt1 : ∀ k, pt1 k ∈ Set.Icc (0:ℝ) 1) (hpt2 : ∀ k, pt2 k ∈ Set.Icc (0:ℝ) 1) :
    ∫ s in unitCube d,
      (if cornerLe c1 s pt1 then (1:ℝ) else 0) * (if cornerLe c2 s pt2 then (1:ℝ) else 0)
      = crossPairProb c1 c2 pt1 pt2 := by
  have hrw : ∀ s : Fin d → ℝ,
      (if cornerLe c1 s pt1 then (1:ℝ) else 0) * (if cornerLe c2 s pt2 then (1:ℝ) else 0)
      = ∏ k : Fin d, ((if (if c1 k then pt1 k ≤ s k else s k ≤ pt1 k) then (1:ℝ) else 0) *
          (if (if c2 k then pt2 k ≤ s k else s k ≤ pt2 k) then (1:ℝ) else 0)) := by
    intro s
    rw [Finset.prod_mul_distrib]
    congr 1
    · by_cases h : cornerLe c1 s pt1
      · rw [ite_eq_left h]
        have h' := h
        unfold cornerLe at h'
        symm
        exact Finset.prod_eq_one
          (fun k _ => (ite_eq_left (h' k) :
            (if (if c1 k then pt1 k ≤ s k else s k ≤ pt1 k) then (1:ℝ) else 0) = 1))
      · rw [ite_eq_right h]
        unfold cornerLe at h
        obtain ⟨k0, hk0⟩ := not_forall.mp h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k0)
          (ite_eq_right hk0 :
            (if (if c1 k0 then pt1 k0 ≤ s k0 else s k0 ≤ pt1 k0) then (1:ℝ) else 0) = 0)
    · by_cases h : cornerLe c2 s pt2
      · rw [ite_eq_left h]
        have h' := h
        unfold cornerLe at h'
        symm
        exact Finset.prod_eq_one
          (fun k _ => (ite_eq_left (h' k) :
            (if (if c2 k then pt2 k ≤ s k else s k ≤ pt2 k) then (1:ℝ) else 0) = 1))
      · rw [ite_eq_right h]
        unfold cornerLe at h
        obtain ⟨k0, hk0⟩ := not_forall.mp h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k0)
          (ite_eq_right hk0 :
            (if (if c2 k0 then pt2 k0 ≤ s k0 else s k0 ≤ pt2 k0) then (1:ℝ) else 0) = 0)
  simp_rw [hrw]
  show ∫ s, (∏ k : Fin d,
      ((if (if c1 k then pt1 k ≤ s k else s k ≤ pt1 k) then (1:ℝ) else 0) *
       (if (if c2 k then pt2 k ≤ s k else s k ≤ pt2 k) then (1:ℝ) else 0)))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi']
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ =>
      (if (if c1 k then pt1 k ≤ t else t ≤ pt1 k) then (1:ℝ) else 0) *
      (if (if c2 k then pt2 k ≤ t else t ≤ pt2 k) then (1:ℝ) else 0))]
  unfold crossPairProb
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨h10, h11⟩ := hpt1 k
  obtain ⟨h20, h21⟩ := hpt2 k
  unfold crossFactorPair
  rcases Bool.eq_false_or_eq_true (c1 k) with hck1 | hck1 <;>
    rcases Bool.eq_false_or_eq_true (c2 k) with hck2 | hck2
  · -- c1 k = true, c2 k = true : both "≥" conditions, overlap [max, 1]
    simp only [hck1, hck2, ite_true]
    have hrw2 : (fun t => (if pt1 k ≤ t then (1:ℝ) else 0) * (if pt2 k ≤ t then (1:ℝ) else 0))
        = (fun t => if max (pt1 k) (pt2 k) ≤ t then (1:ℝ) else 0) := by
      funext t
      by_cases hh1 : pt1 k ≤ t <;> by_cases hh2 : pt2 k ≤ t <;> simp [hh1, hh2]
    rw [hrw2]
    have hmax0 : 0 ≤ max (pt1 k) (pt2 k) := le_max_of_le_left h10
    have hmax1 : max (pt1 k) (pt2 k) ≤ 1 := max_le h11 h21
    have hind : (fun t => (if max (pt1 k) (pt2 k) ≤ t then (1:ℝ) else 0))
        = (Set.Ici (max (pt1 k) (pt2 k))).indicator (fun _ => (1:ℝ)) := by
      funext t; simp [Set.indicator_apply, Set.mem_Ici]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Ici (max (pt1 k) (pt2 k))
        = Set.Icc (max (pt1 k) (pt2 k)) 1 := by
      ext t
      constructor
      · rintro ⟨⟨_, ht1⟩, hta⟩; exact ⟨hta, ht1⟩
      · rintro ⟨hat, ht1⟩; exact ⟨⟨hmax0.trans hat, ht1⟩, hat⟩
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hmax1]
    ring
  · -- c1 k = true, c2 k = false : [pt1 k, 1] ∩ [0, pt2 k]
    simp only [hck1, hck2, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
    have hrw2 : (fun t => (if pt1 k ≤ t then (1:ℝ) else 0) * (if t ≤ pt2 k then (1:ℝ) else 0))
        = (Set.Icc (pt1 k) (pt2 k)).indicator (fun _ => (1:ℝ)) := by
      funext t
      by_cases hh1 : pt1 k ≤ t <;> by_cases hh2 : t ≤ pt2 k <;>
        simp [hh1, hh2, Set.mem_Icc]
    rw [hrw2, MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Icc (pt1 k) (pt2 k) = Set.Icc (pt1 k) (pt2 k) := by
      ext t
      constructor
      · rintro ⟨_, hta⟩; exact hta
      · rintro hta
        by_cases hle : pt1 k ≤ pt2 k
        · exact ⟨⟨h10.trans hta.1, hta.2.trans h21⟩, hta⟩
        · exact absurd (hta.1.trans hta.2) hle
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc, max_comm]
    simp
  · -- c1 k = false, c2 k = true : [0, pt1 k] ∩ [pt2 k, 1]
    simp only [hck1, hck2, ite_true, ite_false, Bool.false_eq_true]
    have hrw2 : (fun t => (if t ≤ pt1 k then (1:ℝ) else 0) * (if pt2 k ≤ t then (1:ℝ) else 0))
        = (Set.Icc (pt2 k) (pt1 k)).indicator (fun _ => (1:ℝ)) := by
      funext t
      by_cases hh1 : t ≤ pt1 k <;> by_cases hh2 : pt2 k ≤ t <;>
        simp [hh1, hh2, Set.mem_Icc, and_comm]
    rw [hrw2, MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Icc (pt2 k) (pt1 k) = Set.Icc (pt2 k) (pt1 k) := by
      ext t
      constructor
      · rintro ⟨_, hta⟩; exact hta
      · rintro hta
        by_cases hle : pt2 k ≤ pt1 k
        · exact ⟨⟨h20.trans hta.1, hta.2.trans h11⟩, hta⟩
        · exact absurd (hta.1.trans hta.2) hle
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc, max_comm]
    simp
  · -- c1 k = false, c2 k = false : both "≤" conditions, overlap [0, min]
    simp only [hck1, hck2, ite_true, ite_false, Bool.false_eq_true]
    have hrw2 : (fun t => (if t ≤ pt1 k then (1:ℝ) else 0) * (if t ≤ pt2 k then (1:ℝ) else 0))
        = (fun t => if t ≤ min (pt1 k) (pt2 k) then (1:ℝ) else 0) := by
      funext t
      by_cases hh1 : t ≤ pt1 k <;> by_cases hh2 : t ≤ pt2 k <;> simp [hh1, hh2]
    rw [hrw2]
    have hmin0 : 0 ≤ min (pt1 k) (pt2 k) := le_min h10 h20
    have hmin1 : min (pt1 k) (pt2 k) ≤ 1 := (min_le_left _ _).trans h11
    have hind : (fun t => (if t ≤ min (pt1 k) (pt2 k) then (1:ℝ) else 0))
        = (Set.Iic (min (pt1 k) (pt2 k))).indicator (fun _ => (1:ℝ)) := by
      funext t; simp [Set.indicator_apply, Set.mem_Iic]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Iic (min (pt1 k) (pt2 k)) = Set.Icc 0 (min (pt1 k) (pt2 k)) := by
      ext t
      constructor
      · rintro ⟨⟨h0, _⟩, hta⟩; exact ⟨h0, hta⟩
      · rintro ⟨h0, hta⟩; exact ⟨⟨h0, hta.trans hmin1⟩, hta⟩
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hmin0]
    ring

/-! ### The index type, the limit covariance kernel, and the projective family -/

/-- The full index set of the limit CvM process: a corner together with an evaluation
    point constrained to the unit cube (so `hpts`-style side conditions become automatic,
    as needed everywhere in `crossPairProb`/`cornerCdf`). -/
def CvMIndex (d : ℕ) := Corner d × (Fin d → Set.Icc (0:ℝ) 1)

noncomputable instance (d : ℕ) : DecidableEq (CvMIndex d) := Classical.decEq _

/-- The evaluation point of an index, as an unconstrained `Fin d → ℝ`. -/
def CvMIndex.pt {d : ℕ} (j : CvMIndex d) : Fin d → ℝ := fun k => (j.2 k : ℝ)

lemma CvMIndex.pt_mem {d : ℕ} (j : CvMIndex d) : ∀ k, j.pt k ∈ Set.Icc (0:ℝ) 1 :=
  fun k => (j.2 k).2

/-- **Limit covariance kernel.** `CvMCov j l` is `Cov(𝟙{corner j.1-side of j.pt},
    𝟙{corner l.1-side of l.pt})` for a single `Uniform([0,1]^d)` draw — exactly the
    `(j,l)` entry of Part L's limiting covariance matrix
    (`tendsto_multivariateGaussian_edf_allCorners`), restated at the level of the
    infinite index set `CvMIndex d` rather than a single finite `ι`. -/
def CvMCov {d : ℕ} (j l : CvMIndex d) : ℝ :=
  crossPairProb j.1 l.1 j.pt l.pt - cornerCdf j.1 j.pt * cornerCdf l.1 l.pt

private lemma CvMCov_symm {d : ℕ} (j l : CvMIndex d) : CvMCov j l = CvMCov l j := by
  unfold CvMCov
  rw [crossPairProb_symm' j.1 l.1 j.pt l.pt]
  ring

/-- The covariance matrix of the limit process's finite-dimensional marginal at a finite
    index set `I`. -/
noncomputable def covMatrix {d : ℕ} (I : Finset (CvMIndex d)) : Matrix I I ℝ :=
  .of fun j l => CvMCov (j : CvMIndex d) l

/-- `covMatrix` restricts consistently: the submatrix of `covMatrix I` on `J ⊆ I` is
    exactly `covMatrix J`, since `CvMCov` depends only on the two `CvMIndex` values, not
    on the ambient finite set. This is the algebraic core of projectivity, matching
    `BrownianReal.covMatrix_submatrix` in
    `Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily`. -/
private lemma covMatrix_submatrix {d : ℕ} {I J : Finset (CvMIndex d)} (hJI : J ⊆ I) :
    (covMatrix I).submatrix (fun i : J => ⟨i.1, hJI i.2⟩) (fun i : J => ⟨i.1, hJI i.2⟩) =
    covMatrix J := rfl

/-- The Uniform([0,1]^d) sample space, as used throughout Part O. Kept `abbrev` (fully
    reducible) so `IsProbabilityMeasure`/`IsFiniteMeasure` instances for
    `volume.restrict (unitCube d)` are found through it automatically. -/
@[reducible] noncomputable def cvmP (d : ℕ) : Measure (Fin d → ℝ) :=
  (volume : Measure (Fin d → ℝ)).restrict (unitCube d)

/-- **The corner-`j`-side indicator**, as a function of a single `Uniform([0,1]^d)` draw.
    Exposed publicly (unlike Part L/K's file-private `ind`) so downstream files (e.g. the
    Bernstein-chaining local cgf instance) can state per-pair moment facts about it without
    re-deriving `mean_indicator'`/`pairProbCross'` from scratch a third time. -/
noncomputable def cvmInd {d : ℕ} (j : CvMIndex d) (a : Fin d → ℝ) : ℝ :=
  if cornerLe j.1 a j.pt then (1 : ℝ) else 0

lemma cvmInd_meas {d : ℕ} (j : CvMIndex d) : Measurable (cvmInd j) :=
  cornerLe_indicator_measurable' j.1 j.pt

lemma cvmInd_bdd {d : ℕ} (j : CvMIndex d) (a : Fin d → ℝ) : cvmInd j a = 0 ∨ cvmInd j a = 1 := by
  unfold cvmInd; split_ifs <;> simp

lemma cvmInd_memLp {d : ℕ} (j : CvMIndex d) : MemLp (cvmInd j) 2 (cvmP d) := by
  apply MemLp.of_bound (C := 1) (cvmInd_meas j).aestronglyMeasurable
  filter_upwards with a
  rcases cvmInd_bdd j a with h | h <;> simp [h]

/-- `E[cvmInd j] = cornerCdf j.1 j.pt` under `Uniform([0,1]^d)`. -/
lemma cvmInd_mean {d : ℕ} (j : CvMIndex d) : (cvmP d)[cvmInd j] = cornerCdf j.1 j.pt :=
  mean_indicator' j.1 j.pt j.pt_mem

/-- `Cov(cvmInd j, cvmInd l) = CvMCov j l` under `Uniform([0,1]^d)` — the defining moment
    identity behind `CvMCov`. -/
lemma cvmInd_cov {d : ℕ} (j l : CvMIndex d) : cov[cvmInd j, cvmInd l; cvmP d] = CvMCov j l := by
  rw [covariance_eq_sub (cvmInd_memLp j) (cvmInd_memLp l)]
  have hE : (cvmP d)[fun a => cvmInd j a * cvmInd l a] = crossPairProb j.1 l.1 j.pt l.pt :=
    pairProbCross' j.1 l.1 j.pt l.pt j.pt_mem l.pt_mem
  rw [show (cvmInd j * cvmInd l) = fun a => cvmInd j a * cvmInd l a from rfl, hE,
    cvmInd_mean j, cvmInd_mean l]
  rfl

lemma covMatrix_posSemidef {d : ℕ} (I : Finset (CvMIndex d)) :
    (covMatrix I).PosSemidef := by
  have hSherm : (covMatrix I).IsHermitian := by
    unfold Matrix.IsHermitian
    ext j l
    simp only [Matrix.conjTranspose_apply, star_trivial, covMatrix, Matrix.of_apply]
    exact CvMCov_symm l.1 j.1
  set ind' : I → (Fin d → ℝ) → ℝ := fun j => cvmInd j.1 with hind'def
  have hvar : ∀ x : I → ℝ,
      Var[fun a => ∑ j : I, x j * ind' j a; cvmP d] = x ⬝ᵥ covMatrix I *ᵥ x := by
    intro x
    have := SteinGate.variance_linear_combination (μ := cvmP d) x ind'
      (fun j : I => cvmInd_memLp (j : CvMIndex d))
    rw [this, SteinGate.dotProduct_mulVec_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [hind'def, cvmInd_cov (j : CvMIndex d) (l : CvMIndex d)]
    simp only [covMatrix, Matrix.of_apply]
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSherm (fun x => by
    simp only [star_trivial]
    rw [← hvar x]
    exact variance_nonneg (fun a => ∑ j : I, x j * ind' j a) (cvmP d))

/-- **The projective family of finite-dimensional limit laws.** For each finite set of
    (corner, point) indices `I`, `projectiveFamily I` is the centered Gaussian measure
    on `I → ℝ` with covariance `covMatrix I` — the exact limit law Part L's
    `tendsto_multivariateGaussian_edf_allCorners` establishes for that choice of `cs`,
    `pts`. Built over `I → ℝ` rather than `EuclideanSpace ℝ I`, matching the
    `Finset.restrict₂`-based statement of `IsProjectiveMeasureFamily`/`IsProjectiveLimit`
    (as in `BrownianReal.projectiveFamily`). -/
noncomputable def projectiveFamily (d : ℕ) (I : Finset (CvMIndex d)) : Measure (I → ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)).map
    (MeasurableEquiv.toLp 2 (I → ℝ)).symm

instance isProbabilityMeasure_projectiveFamily (d : ℕ) (I : Finset (CvMIndex d)) :
    IsProbabilityMeasure (projectiveFamily d I) := by
  unfold projectiveFamily
  exact Measure.isProbabilityMeasure_map (Measurable.aemeasurable (by fun_prop))

/-- **`projectiveFamily` is a genuine projective measure family.** Restricting the
    finite-dimensional limit law over `I` to a subset `J ⊆ I` of coordinates gives back
    the finite-dimensional limit law over `J` — the consistency condition Kolmogorov
    extension needs. Proof follows `BrownianReal.isProjectiveMeasureFamily_projectiveFamily`
    (`Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily`) essentially verbatim,
    using `covMatrix_submatrix` in place of `BrownianReal.covMatrix_submatrix` and
    `covMatrix_posSemidef` in place of `BrownianReal.posSemidef_covMatrix`. -/
theorem isProjectiveMeasureFamily_projectiveFamily (d : ℕ) :
    IsProjectiveMeasureFamily (α := fun _ : CvMIndex d => ℝ) (projectiveFamily d) := by
  intro I J hJI
  nth_rw 2 [projectiveFamily]
  rw [Measure.map_map]
  · have heq : (Finset.restrict₂ (π := fun _ : CvMIndex d => ℝ) hJI
        ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
        WithLp.ofLp ∘ (EuclideanSpace.restrict₂ hJI) := by
      ext x j
      simp [EuclideanSpace.restrict₂, Finset.restrict₂]
    rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop : Measurable (EuclideanSpace.restrict₂ hJI))]
    rw [(measurePreserving_restrict₂_multivariateGaussian (covMatrix_posSemidef I) hJI).map_eq,
      covMatrix_submatrix hJI]
    rfl
  · exact Finset.measurable_restrict₂ _
  · fun_prop

/-- **Existence of the general-d CvM limit process (Kolmogorov extension).** There is a
    single probability measure on the full process space `CvMIndex d → ℝ` whose
    restriction to every finite index set `I` recovers `projectiveFamily d I` — i.e.,
    recovers exactly the finite-dimensional Gaussian limits Part L proves. This is the
    existence half of "process-level weak convergence": the candidate limit OBJECT is
    now well-defined and consistent with every finite-dimensional projection Part L
    computes. Tightness (upgrading fidi convergence of the actual empirical processes to
    convergence IN LAW to this object) is a separate, not-yet-attempted step. -/
noncomputable def cvmLimitProcess (d : ℕ) : Measure (CvMIndex d → ℝ) :=
  MeasureTheory.projectiveLimit (projectiveFamily d) (isProjectiveMeasureFamily_projectiveFamily d)

theorem isProjectiveLimit_cvmLimitProcess (d : ℕ) :
    MeasureTheory.IsProjectiveLimit (cvmLimitProcess d) (projectiveFamily d) :=
  MeasureTheory.isProjectiveLimit_projectiveLimit (isProjectiveMeasureFamily_projectiveFamily d)

instance isProbabilityMeasure_cvmLimitProcess (d : ℕ) [Nonempty (CvMIndex d)] :
    IsProbabilityMeasure (cvmLimitProcess d) := by
  unfold cvmLimitProcess
  exact MeasureTheory.isProbabilityMeasure_projectiveLimit (isProjectiveMeasureFamily_projectiveFamily d)

end SteinGate
