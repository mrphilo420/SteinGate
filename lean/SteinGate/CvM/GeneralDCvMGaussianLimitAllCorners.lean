/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Finite-dimensional Gaussian limit, index-dependent corners (paper #11, Part L)

**Purpose.** Part K (`GeneralDCvMGaussianLimitVector.lean`) proved the vector-valued
finite-dimensional Gaussian limit for *one fixed corner* `c`, at any finite set of
evaluation points. This file removes that restriction: each index `j` in the finite index
set now carries its **own** corner `cs j`, not just its own point `pts j`. This is exactly
the ingredient needed to reach the actual paper-eligible statistic `omegaBarSqD` (Zimmerman's
`2^d`-corner-orbit average): any finite linear combination mixing several *different*
corners — in particular the one that assembles `omegaBarSqD` itself — is a direction vector
in the index space this file's theorem covers.

**What's new versus Part K.** Only the covariance structure changes. Part K's `pairProb`
computed `P(sample c-side of pt1 AND c-side of pt2)` for a *single* corner `c` — a 2-branch
per-coordinate case split (`c k` true/false). Here, with two potentially *different* corners
`c1 k`, `c2 k` per coordinate, computing `P(sample c1-side of pt1 AND c2-side of pt2)` is a
4-branch per-coordinate case split: writing the per-coordinate regions as intervals
(`[0,pA]` or `[pA,1]` depending on the corner bit), the four cases are two "same-direction"
overlaps (reducing to `min`/`1−max`, exactly Part K's two cases) and two "opposite-direction"
overlaps (`[0,pA]∩[pB,1]` and `[pA,1]∩[0,pB]`, giving `max(0,pA−pB)`/`max(0,pB−pA)` — an
interval intersection that can be *empty*, unlike the same-corner case). This four-branch
formula (`crossFactorPair`) was verified both by direct case-split proof and by a Monte Carlo
check (300k samples, `cA,cB ∈ {false,true}`, exact agreement to 3 decimal places) before
formalizing.

**Main result.** `tendsto_multivariateGaussian_edf_allCorners`: for `n` iid
`Uniform([0,1]^d)` sample points, any finite index set `ι` with an index-dependent corner
assignment `cs : ι → Corner d` and evaluation points `pts : ι → Fin d → ℝ`, the normalized
vector of centered corner-`(cs j)` empirical-process values converges jointly in
distribution to a mean-zero multivariate Gaussian with covariance
`S j l = crossPairProb (cs j) (cs l) (pts j) (pts l) − cornerCdf (cs j) (pts j) ·
cornerCdf (cs l) (pts l)`. Specializing `cs` to a constant function recovers Part K exactly.

**What remains open.** This file gives the joint Gaussian limit at any *finite* selection
of (corner, point) pairs — enough to identify the limiting law of any finite linear
functional of the `2^d`-corner-indexed empirical process, including `omegaBarSqD` itself
evaluated at finitely many points. The full functional (process-level, not just
finite-dimensional) weak convergence — and the resulting asymptotic null distribution of
`n·ω̄²_d` as a quadratic functional of a Gaussian process — is not attempted here; that is
a genuinely different (tightness + continuous-mapping) argument, out of scope for a
finite-dimensional-distributions result. -/
import Mathlib
import SteinGate.Compatibility
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.GeneralDCvMGaussianLimit
import SteinGate.CvM.GeneralDCvMGaussianLimitVector
import SteinGate.Lattice.CramerWold

open MeasureTheory ProbabilityTheory Filter Topology SteinGate Matrix
open scoped RealInnerProductSpace Matrix

namespace SteinGate

private lemma unitCube_restrict_eq_pi3 (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- Measurability of the corner-`c` sample-side indicator at a fixed evaluation point
    (Part K's private lemma, duplicated here since `private` is file-scoped). -/
private lemma cornerLe_indicator_measurable {d : ℕ} (c : Corner d) (pt : Fin d → ℝ) :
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

/-- `E[𝟙{cornerLe c s pt}] = cornerCdf c pt` (Part K's private lemma, duplicated here). -/
private lemma mean_indicator {d : ℕ} (c : Corner d) (pt : Fin d → ℝ)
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
  rw [unitCube_restrict_eq_pi3]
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

/-- The per-coordinate cross-corner overlap length: `P(t on the cA-side of pA AND the
    cB-side of pB)` for `t` uniform on `[0,1]`. Two "same-direction" branches (matching
    Part K's `pairProb` case split) and two "opposite-direction" branches (a possibly-empty
    interval intersection). -/
def crossFactorPair (cA cB : Bool) (pA pB : ℝ) : ℝ :=
  if cA = cB then (if cA then 1 - max pA pB else min pA pB)
  else (if cA then max 0 (pB - pA) else max 0 (pA - pB))

/-- `crossFactorPair` is symmetric under swapping both arguments together. -/
private lemma crossFactorPair_symm (cA cB : Bool) (pA pB : ℝ) :
    crossFactorPair cA cB pA pB = crossFactorPair cB cA pB pA := by
  unfold crossFactorPair
  rcases Bool.eq_false_or_eq_true cA with hA | hA <;>
    rcases Bool.eq_false_or_eq_true cB with hB | hB <;>
    simp [hA, hB, max_comm, min_comm]

/-- Cross-corner joint probability: `P(sample c1-side of pt1 AND c2-side of pt2)`, as a
    product of per-coordinate `crossFactorPair` values. -/
def crossPairProb {d : ℕ} (c1 c2 : Corner d) (pt1 pt2 : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, crossFactorPair (c1 k) (c2 k) (pt1 k) (pt2 k)

/-- `crossPairProb` is symmetric under swapping both corner/point pairs together. -/
private lemma crossPairProb_symm {d : ℕ} (c1 c2 : Corner d) (pt1 pt2 : Fin d → ℝ) :
    crossPairProb c1 c2 pt1 pt2 = crossPairProb c2 c1 pt2 pt1 := by
  unfold crossPairProb
  apply Finset.prod_congr rfl
  intro k _
  exact crossFactorPair_symm (c1 k) (c2 k) (pt1 k) (pt2 k)

/-- **Cross-corner joint probability, computing formula.** `P(sample c1-side of pt1 AND
    c2-side of pt2) = crossPairProb c1 c2 pt1 pt2`, for `pt1, pt2` in the unit cube. -/
private lemma pairProbCross {d : ℕ} (c1 c2 : Corner d) (pt1 pt2 : Fin d → ℝ)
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
  rw [unitCube_restrict_eq_pi3]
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

/-- Measurability of the whole normalized `n`-sample vector, indexed by index-dependent
    corners, as a function into `EuclideanSpace ℝ ι`. -/
private lemma vec_measurable_allCorners {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (cs : ι → Corner d) (pts : ι → Fin d → ℝ) (n : ℕ) :
    Measurable (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j))))) := by
  apply (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
  apply Measurable.of_eval
  intro j
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact ((cornerLe_indicator_measurable (cs j) (pts j)).comp (hXm k)).sub_const
    (cornerCdf (cs j) (pts j))

/-- **Finite-dimensional Gaussian limit, index-dependent corners.** For `n` iid
    `Uniform([0,1]^d)` sample points, any finite index set `ι` with an index-dependent
    corner assignment `cs : ι → Corner d` and evaluation points `pts : ι → Fin d → ℝ`, the
    normalized vector of centered corner-`(cs j)` empirical-process values converges
    jointly in distribution to the mean-zero multivariate Gaussian with covariance
    `S j l = crossPairProb (cs j) (cs l) (pts j) (pts l) − cornerCdf (cs j) (pts j) ·
    cornerCdf (cs l) (pts l)`. Specializing `cs` to a constant function recovers Part K's
    `tendsto_multivariateGaussian_edf` exactly, since `crossPairProb c c = pairProb c`. -/
theorem tendsto_multivariateGaussian_edf_allCorners
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hXlaw : ∀ i, HasLaw (X i) ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) P)
    (hXindep : iIndepFun X P)
    (cs : ι → Corner d)
    (pts : ι → Fin d → ℝ) (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι))
      (fun n : ℕ => (⟨P.map (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
          (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
            ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j))))),
          Measure.isProbabilityMeasure_map
            (vec_measurable_allCorners X hXm cs pts n).aemeasurable⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι)))
      atTop
      (𝓝 (⟨multivariateGaussian 0
        (Matrix.of (fun j l => crossPairProb (cs j) (cs l) (pts j) (pts l)
            - cornerCdf (cs j) (pts j) * cornerCdf (cs l) (pts l))),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι))) := by
  set S : Matrix ι ι ℝ := Matrix.of (fun j l => crossPairProb (cs j) (cs l) (pts j) (pts l)
      - cornerCdf (cs j) (pts j) * cornerCdf (cs l) (pts l)) with hSdef
  set ind : ι → (Fin d → ℝ) → ℝ := fun j a => if cornerLe (cs j) a (pts j) then (1:ℝ) else 0
    with hinddef
  set W : ι → ℕ → Ω → ℝ := fun j k ω => ind j (X k ω) with hWdef
  have hindmeas : ∀ j, Measurable (ind j) := fun j => cornerLe_indicator_measurable (cs j) (pts j)
  have hWlaw : ∀ j k, HasLaw (W j k) ((volume.restrict (unitCube d)).map (ind j)) P := fun j k =>
    (⟨(hindmeas j).aemeasurable, rfl⟩ :
      HasLaw (ind j) ((volume.restrict (unitCube d)).map (ind j))
        (volume.restrict (unitCube d))).fun_comp (hXlaw k)
  have hindbdd : ∀ j a, ind j a = 0 ∨ ind j a = 1 := by
    intro j a; simp only [hinddef]; split_ifs <;> simp
  have hWmemLp : ∀ j k, MemLp (W j k) 2 P := by
    intro j k
    apply MemLp.of_bound (C := 1)
    · exact ((hindmeas j).comp (hXm k)).aestronglyMeasurable
    · filter_upwards with ω
      rcases hindbdd j (X k ω) with h | h <;> simp [W, h]
  have hmeanW : ∀ j k, P[W j k] = cornerCdf (cs j) (pts j) := by
    intro j k
    have h : P[W j k] = ∫ a in unitCube d, ind j a :=
      (hXlaw k).integral_comp (f := ind j) (hindmeas j).aestronglyMeasurable
    rw [h]
    exact mean_indicator (cs j) (pts j) (hpts j)
  have hcov : ∀ j l k, cov[W j k, W l k; P] = S j l := by
    intro j l k
    have hEjl : P[W j k * W l k] = crossPairProb (cs j) (cs l) (pts j) (pts l) := by
      have h : P[fun ω => (ind j) (X k ω) * (ind l) (X k ω)]
          = ∫ a in unitCube d, ind j a * ind l a :=
        (hXlaw k).integral_comp (f := fun a => ind j a * ind l a)
          ((hindmeas j).fun_mul (hindmeas l)).aestronglyMeasurable
      rw [show (W j k * W l k) = fun ω => (ind j) (X k ω) * (ind l) (X k ω) from rfl]
      rw [h]
      exact pairProbCross (cs j) (cs l) (pts j) (pts l) (hpts j) (hpts l)
    rw [covariance_eq_sub (hWmemLp j k) (hWmemLp l k), hEjl, hmeanW j k, hmeanW l k, hSdef]
    simp only [Matrix.of_apply]
  have hSsymm : ∀ j l, S j l = S l j := by
    intro j l
    simp only [hSdef, Matrix.of_apply]
    rw [crossPairProb_symm (cs j) (cs l) (pts j) (pts l)]
    ring
  have hSherm : S.IsHermitian := by
    unfold Matrix.IsHermitian
    ext j l
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact hSsymm l j
  have hWindep : ∀ j, iIndepFun (W j) P := fun j =>
    hXindep.comp (fun _ => ind j) (fun _ => hindmeas j)
  have hWident : ∀ j i, IdentDistrib (W j i) (W j 0) P P := fun j i =>
    ⟨(hWlaw j i).aemeasurable, (hWlaw j 0).aemeasurable,
      (hWlaw j i).map_eq.trans (hWlaw j 0).map_eq.symm⟩
  have hvar : ∀ t : ι → ℝ,
      Var[fun ω => ∑ j, t j * W j 0 ω; P] = t ⬝ᵥ S *ᵥ t := by
    intro t
    have := variance_linear_combination (μ := P) t (fun j ω => W j 0 ω)
      (fun j => hWmemLp j 0)
    rw [this, dotProduct_mulVec_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [hcov j l 0]
  apply tendsto_multivariateGaussian_of_forall_map_inner
    (S := S) (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSherm (fun x => by
      simpa [hvar x] using variance_nonneg (fun ω => ∑ j, x j * W j 0 ω) P))
  intro t
  set w : ℕ → Ω → ℝ := fun k ω => ∑ j, t j * W j k ω with hwdef
  have hgmeas : Measurable (fun s : Fin d → ℝ => ∑ j, t j * ind j s) :=
    Finset.measurable_sum Finset.univ (fun j _ => (hindmeas j).const_mul (t j))
  have hwlaw : ∀ k, HasLaw (w k) ((volume.restrict (unitCube d)).map
      (fun s : Fin d → ℝ => ∑ j, t j * ind j s)) P := fun k =>
    (⟨hgmeas.aemeasurable, rfl⟩ :
      HasLaw (fun s : Fin d → ℝ => ∑ j, t j * ind j s)
        ((volume.restrict (unitCube d)).map (fun s : Fin d → ℝ => ∑ j, t j * ind j s))
        (volume.restrict (unitCube d))).fun_comp (hXlaw k)
  have hwindep : iIndepFun w P :=
    hXindep.comp (fun _ => fun s => ∑ j, t j * ind j s) (fun _ => hgmeas)
  have hwident : ∀ k, IdentDistrib (w k) (w 0) P P := fun k =>
    ⟨(hwlaw k).aemeasurable, (hwlaw 0).aemeasurable,
      (hwlaw k).map_eq.trans (hwlaw 0).map_eq.symm⟩
  have hwmemLp : MemLp (w 0) 2 P := by
    have hbdd : ∀ j, ∃ B, ∀ ω, |t j * W j 0 ω| ≤ B := by
      intro j
      refine ⟨|t j|, fun ω => ?_⟩
      rcases hindbdd j (X 0 ω) with h | h <;> simp [W, h]
    apply MemLp.of_bound (C := ∑ j, |t j|)
    · exact (Finset.measurable_sum Finset.univ
        (fun j _ => ((hindmeas j).comp (hXm 0)).const_mul (t j))).aestronglyMeasurable
    · filter_upwards with ω
      calc ‖w 0 ω‖ = |∑ j, t j * W j 0 ω| := rfl
        _ ≤ ∑ j, |t j * W j 0 ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |t j| := by
            apply Finset.sum_le_sum
            intro j _
            rcases hindbdd j (X 0 ω) with h | h <;> simp [W, h]
  have hmeanw0 : P[w 0] = ∑ j, t j * cornerCdf (cs j) (pts j) := by
    rw [hwdef]
    simp only
    rw [integral_finsetSum Finset.univ
      (fun j _ => ((hWmemLp j 0).integrable one_le_two).const_mul (t j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, hmeanW j 0]
  have hvarw0 : Var[w 0; P] = t ⬝ᵥ S *ᵥ t := hvar (fun j => t j)
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := w) (P := P)
    (Y := id) (P' := (gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal))
    (by rw [← hvarw0]; exact HasLaw.id)
    hwmemLp hwindep hwident
  have hwmeas : ∀ k, Measurable (w k) := fun k =>
    Finset.measurable_sum Finset.univ
      (fun j _ => ((hindmeas j).comp (hXm k)).const_mul (t j))
  let μ0 : ℝ := P[w 0]
  let g : ℕ → Ω → ℝ := fun n ω =>
    (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, w k ω - (n : ℝ) * μ0)
  have hrhsmeas : ∀ n : ℕ, Measurable (g n) :=
    fun n => measurable_inv_sqrt_mul_sum_sub w hwmeas n ((n : ℝ) * μ0)
  have hmap_eq : ∀ n : ℕ, ProbabilityMeasure.map (⟨P.map (fun ω =>
        (EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j))))),
        Measure.isProbabilityMeasure_map
          (vec_measurable_allCorners X hXm cs pts n).aemeasurable⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ι))
        (f := fun x => ⟪x, t⟫)
      = (⟨P.map (g n),
        Measure.isProbabilityMeasure_map (hrhsmeas n).aemeasurable⟩ :
        ProbabilityMeasure ℝ) := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    show Measure.map (fun x => ⟪x, t⟫) (Measure.map _ P) = P.map (g n)
    rw [Measure.map_map (measurable_inner_right t) (vec_measurable_allCorners X hXm cs pts n)]
    dsimp only [g, μ0]
    congr 1
    funext ω
    have hpt : ∀ j : ι, ((EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j))))) j
        = (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
            ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j)))
        := fun j => rfl
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, hpt]
    have step1 : ∀ j : ι, t j * ((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j))))
        = (Real.sqrt n)⁻¹ * (t j * ∑ k ∈ Finset.range n,
          ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j)))
        := fun j => by ring
    have hswap : ∑ j, t j * ((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j))))
        = (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, ∑ j, t j *
            ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j))) := by
      simp_rw [step1]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hswap]
    congr 1
    have hwkeq : ∀ k, w k ω = ∑ j, t j *
        (if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) := by
      intro k
      simp only [hwdef, hWdef, hinddef]
    have stepA : ∀ k ∈ Finset.range n, ∑ j, t j *
        ((if cornerLe (cs j) (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf (cs j) (pts j))
        = w k ω - ∑ j, t j * cornerCdf (cs j) (pts j) := by
      intro k _
      rw [hwkeq k]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl stepA, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hmeanw0]
  exact tendsto_probMap_of_tendstoInDistribution hrhsmeas hmap_eq hCLT

end SteinGate
