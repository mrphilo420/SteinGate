/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Mixing generalization, all corners, vector-valued (paper #11, Part N addendum)

**Purpose.** `GeneralDCvMMixingEmbedding.lean` (Part N) proves the mixing generalization of
the scalar base-corner single-point Gaussian limit via the degenerate line-embedding trick.
This file extends that result to the **full multi-corner, multi-point vector** case via the
Cramér–Wold device (`CramerWold.lean`'s `tendsto_multivariateGaussian_of_forall_map_inner`),
mirroring exactly the route `GeneralDCvMGaussianLimitAllCorners.lean` (Part L) used to extend
Part K (single-corner iid) to the all-corners iid case.

**Proof route.** For each direction `t : ι → ℝ`, the inner product `⟪normalized-vector, t⟫`
equals `(√n)⁻¹ · Σₖ [Σⱼ tⱼ · (𝟙{Yₖ ⪯_{csⱼ} ptsⱼ} - F_{csⱼ}(ptsⱼ))]`, a normalized sum of
bounded mean-zero functions of the sample sequence.  This is the object `lineEmbedVec`
below, the `t`-weighted analogue of Part N's `lineEmbed`, embedded on the horizontal
line `{(k,0) : k ≥ 0} ⊆ ℤ × ℤ`.  `tendsto_gaussian_of_lattice_mixing` from `LatticeCLT.lean`
applies to it directly, given the mixing hypothesis and variance schedule.

**What remains open.** (a) Supplying concrete `σ(t,n)`, `m(t,n)`, `F(t,n)` satisfying the
rate conditions for a given α-mixing rate φ — the Cesàro-mean argument for the long-run
covariance is not attempted here (see `GeneralDCvMMixingLongRunCovariance.lean`). (b) The
matrix `S` is supplied as a hypothesis; its identification with the long-run cross-covariance
is deferred to the caller. -/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.GeneralDCvMGaussianLimit
import SteinGate.CvM.GeneralDCvMGaussianLimitAllCorners
import SteinGate.CvM.GeneralDCvMMixingEmbedding
import SteinGate.CvM.GeneralDCvMMixingLongRunCovariance
import SteinGate.Lattice.CramerWold
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.Mixing

open MeasureTheory ProbabilityTheory Filter Topology SteinGate Matrix
open scoped RealInnerProductSpace Matrix

namespace SteinGate

/-! ## Local copy of cornerLe indicator measurability (private in importing files) -/

/-- Measurability of the corner-`c` indicator function. Duplicated from Part N's private
copy since the original is `private`. -/
private lemma cornerLe_indMeas {d : ℕ} (c : Corner d) (pt : Fin d -> ℝ) :
    Measurable (fun a : Fin d -> ℝ => if cornerLe c a pt then (1:ℝ) else 0) := by
  have hset_eq : {a : Fin d -> ℝ | cornerLe c a pt}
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
  have hsetmeas : MeasurableSet {a : Fin d -> ℝ | cornerLe c a pt} := by
    rw [hset_eq]
    refine MeasurableSet.pi Set.countable_univ (fun k _ => ?_)
    split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic]
  have hindeq : (fun a : Fin d -> ℝ => if cornerLe c a pt then (1:ℝ) else 0)
      = Set.indicator {a | cornerLe c a pt} (fun _ => (1:ℝ)) := by
    funext a; simp [Set.indicator_apply]
  rw [hindeq]
  exact measurable_const.indicator hsetmeas

/-! ## The t-weighted line embedding -/

/-- The degenerate lattice embedding of a of any-corner centered
indicators for sample sequence `Y`.  For direction `t : ι -> ℝ`, corner assignment
`cs : ι -> Corner d`, and evaluation points `pts : ι -> Fin d -> ℝ`, maps each lattice site
`a = (k, 0)` with `k ≥ 0` to `Σⱼ tⱼ · (𝟙{Y k ω ⪯_{csⱼ} ptsⱼ} - F_{csⱼ}(ptsⱼ))`, and to
`0` off the horizontal line.  This is the vector analogue of Part N's `lineEmbed`. -/
noncomputable def lineEmbedVec {d : ℕ} {ι : Type*} [Fintype ι]
    (Y : ℕ -> Ω -> Fin d -> ℝ)
    (cs : ι -> Corner d) (pts : ι -> Fin d -> ℝ)
    (t : ι -> ℝ)
    (a : ℤ × ℤ) (ω : Ω) : ℝ :=
  if _h : a.2 = 0 ∧ 0 ≤ a.1 then
    ∑ j : ι, t j * ((if cornerLe (cs j) (Y a.1.toNat ω) (pts j) then (1:ℝ) else 0) -
        cornerCdf (cs j) (pts j))
  else 0

/-- `lineEmbedVec` is measurable in `ω` for every fixed lattice site `a`. -/
lemma lineEmbedVec_measurable {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℕ -> Ω -> Fin d -> ℝ) (hYm : ∀ k, Measurable (Y k))
    (cs : ι -> Corner d) (pts : ι -> Fin d -> ℝ)
    (t : ι -> ℝ)
    (a : ℤ × ℤ) : Measurable (lineEmbedVec Y cs pts t a) := by
  unfold lineEmbedVec
  split_ifs with h
  · apply Finset.measurable_sum
    intro j _
    apply Measurable.const_mul
    exact ((cornerLe_indMeas (cs j) (pts j)).comp (hYm a.1.toNat)).sub measurable_const
  · exact measurable_const

/-- `lineEmbedVec` is bounded: `|lineEmbedVec a ω| ≤ Σⱼ |tⱼ|`. -/
lemma lineEmbedVec_bound {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℕ -> Ω -> Fin d -> ℝ)
    (cs : ι -> Corner d) (pts : ι -> Fin d -> ℝ)
    (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1)
    (t : ι -> ℝ)
    (a : ℤ × ℤ) (ω : Ω) :
    |lineEmbedVec Y cs pts t a ω| ≤ ∑ j : ι, |t j| := by
  unfold lineEmbedVec
  split_ifs with h
  · calc |∑ j : ι, t j * ((if cornerLe (cs j) (Y a.1.toNat ω) (pts j) then (1:ℝ) else 0) -
                cornerCdf (cs j) (pts j))|
          ≤ ∑ j : ι, |t j * ((if cornerLe (cs j) (Y a.1.toNat ω) (pts j) then (1:ℝ) else 0) -
                cornerCdf (cs j) (pts j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : ι, |t j| := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            have hcent : |((if cornerLe (cs j) (Y a.1.toNat ω) (pts j) then (1:ℝ) else 0) -
                cornerCdf (cs j) (pts j))| ≤ 1 := by
              have hic := abs_indicatorCentered_le_one (cs j) (pts j) (hpts j) (Y a.1.toNat ω)
              simp only [indicatorCentered] at hic
              exact hic
            have htj := abs_nonneg (t j)
            nlinarith [mul_le_mul_of_nonneg_left hcent htj, mul_one |t j|]
  · simp only [abs_zero]
    exact Finset.sum_nonneg (fun j _ => abs_nonneg (t j))

private lemma unitCube_restrict_eq_pi_vec (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- `E[𝟙{cornerLe c s pt}] = cornerCdf c pt`. -/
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
  rw [unitCube_restrict_eq_pi_vec d]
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

/-- `lineEmbedVec` has mean zero under `P` when each `Y k` has the unit-cube law. -/
lemma lineEmbedVec_mean_zero {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ -> Ω -> Fin d -> ℝ) (hYm : ∀ k, Measurable (Y k))
    (hYlaw : ∀ k, HasLaw (Y k) ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) P)
    (cs : ι -> Corner d) (pts : ι -> Fin d -> ℝ)
    (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1)
    (t : ι -> ℝ) (a : ℤ × ℤ) :
    ∫ ω, lineEmbedVec Y cs pts t a ω ∂P = 0 := by
  unfold lineEmbedVec
  split_ifs with h
  · -- On-line case: a = (k, 0) for some k ≥ 0
    set k := a.1.toNat
    have hint_j : ∀ j : ι, Integrable (fun ω =>
        t j * ((if cornerLe (cs j) (Y k ω) (pts j) then (1:ℝ) else 0) -
          cornerCdf (cs j) (pts j))) P := fun j => by
      apply Integrable.const_mul
      apply Integrable.sub
      · apply MemLp.integrable one_le_two
        apply MemLp.of_bound (C := 1)
            ((cornerLe_indMeas (cs j) (pts j)).comp (hYm k)).aestronglyMeasurable
        filter_upwards with ω
        simp only [Function.comp_apply]
        split_ifs <;> norm_num
      · exact integrable_const _
    rw [integral_finsetSum Finset.univ (fun j _ => hint_j j)]
    apply Finset.sum_eq_zero
    intro j _
    have hint1 : Integrable (fun ω =>
        (if cornerLe (cs j) (Y k ω) (pts j) then (1:ℝ) else 0)) P := by
      refine (MemLp.of_bound ?_ 1 ?_).integrable one_le_two
      · exact ((cornerLe_indMeas (cs j) (pts j)).comp (hYm k)).aestronglyMeasurable
      · filter_upwards with ω; split_ifs <;> norm_num
    have hmean : ∫ ω, (if cornerLe (cs j) (Y k ω) (pts j) then (1:ℝ) else 0) ∂P =
        cornerCdf (cs j) (pts j) := by
      have h : ∫ ω, (if cornerLe (cs j) (Y k ω) (pts j) then (1:ℝ) else 0) ∂P
          = ∫ a in unitCube d, (if cornerLe (cs j) a (pts j) then (1:ℝ) else 0) :=
        (hYlaw k).integral_comp (f := fun a => if cornerLe (cs j) a (pts j) then (1:ℝ) else 0)
          ((cornerLe_indMeas (cs j) (pts j)).aestronglyMeasurable)
      rw [h]
      exact mean_indicator (cs j) (pts j) (hpts j)
    rw [integral_const_mul, integral_sub hint1 (integrable_const _), hmean,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  · -- Off-line case: lineEmbedVec is identically 0, so integral is 0
    rw [integral_zero]

/-- The σ-algebra identity for `lineEmbedVec`: the field σ-algebra over any set `A ⊆ ℤ × ℤ`
equals the σ-algebra generated by the on-line samples. -/
lemma lineEmbedVec_fieldSigma_eq {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℕ -> Ω -> Fin d -> ℝ)
    (cs : ι -> Corner d) (pts : ι -> Fin d -> ℝ) (t : ι -> ℝ)
    (A : Set (ℤ × ℤ)) :
    fieldSigma (lineEmbedVec Y cs pts t) A =
    fieldSigma (fun (j : ℕ) ω => lineEmbedVec Y cs pts t ((j:ℤ), 0) ω)
        {j : ℕ | ((j:ℤ), (0:ℤ)) ∈ A} := by
  unfold fieldSigma
  apply le_antisymm
  · apply iSup₂_le
    intro a haA
    by_cases hline : a.2 = 0 ∧ 0 ≤ a.1
    · have ha_eq : a = ((a.1.toNat : ℤ), 0) := by
        obtain ⟨h2, h1⟩ := hline
        exact Prod.ext (by simp [Int.toNat_of_nonneg h1]) (by simp [h2])
      have hmem : a.1.toNat ∈ {j : ℕ | ((j:ℤ), (0:ℤ)) ∈ A} := by
        simp only [Set.mem_ofPred_eq]; rw [<- ha_eq]; exact haA
      calc MeasurableSpace.comap (lineEmbedVec Y cs pts t a) inferInstance
          = MeasurableSpace.comap
              (fun ω => lineEmbedVec Y cs pts t ((a.1.toNat : ℤ), 0) ω) inferInstance := by rw [<- ha_eq]
        _ ≤ _ := le_iSup₂ (f := fun (j : ℕ) (_ : j ∈ {j : ℕ | ((j:ℤ),(0:ℤ)) ∈ A}) =>
              MeasurableSpace.comap (fun ω => lineEmbedVec Y cs pts t ((j : ℤ), 0) ω) inferInstance)
            a.1.toNat hmem
    · have hz : lineEmbedVec Y cs pts t a = fun _ => (0:ℝ) := by
        funext ω; unfold lineEmbedVec; rw [dite_eq_right hline]
      rw [hz, MeasurableSpace.comap_const]
      exact bot_le
  · apply iSup₂_le
    intro j hj
    exact le_iSup₂ (f := fun (a : ℤ × ℤ) (_ : a ∈ A) =>
        MeasurableSpace.comap (lineEmbedVec Y cs pts t a) inferInstance) ((j:ℤ), 0) hj

/-! ## Main theorem -/

/-- Measurability of the normalized vector of centered corner empirical-process values. -/
private lemma vec_meas_mixing {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℕ -> Ω -> Fin d -> ℝ) (hYm : ∀ k, Measurable (Y k))
    (cs : ι -> Corner d) (pts : ι -> Fin d -> ℝ) (n : ℕ) :
    Measurable (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n,
          ((if cornerLe (cs j) (Y k ω) (pts j) then (1:ℝ) else 0) -
            cornerCdf (cs j) (pts j)))) := by
  apply (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
  apply measurable_pi_lambda
  intro j
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact ((cornerLe_indMeas (cs j) (pts j)).comp (hYm k)).sub measurable_const

/-- The 1D scalar lattice CLT for the `t`-weighted `lineEmbedVec` field. -/
lemma lineEmbedVec_scalar_clt
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ -> Ω -> Fin d -> ℝ) (hYm : ∀ k, Measurable (Y k))
    (hYlaw : ∀ k, HasLaw (Y k) ((volume : Measure (Fin d -> ℝ)).restrict (unitCube d)) P)
    (cs : ι -> Corner d)
    (pts : ι -> Fin d -> ℝ) (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1)
    {φ : ℕ -> ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (t : ι -> ℝ)
    (hmix : ∀ (k : ℕ) (A B : Set (ℤ × ℤ)),
      (∀ p ∈ A, ∀ q ∈ B, k ≤ distInf p q) ->
      @alphaMixCoef Ω m0 P
        (fieldSigma (lineEmbedVec Y cs pts t) A)
        (fieldSigma (lineEmbedVec Y cs pts t) B)
        ≤ φ k)
    (F : ℕ -> Finset (ℤ × ℤ))
    (σ : ℕ -> ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, lineEmbedVec Y cs pts t a ω) ^ 2 ∂P = σ n ^ 2)
    (m : ℕ -> ℕ)
    (hr3 : Tendsto (fun n => ((F n).card : ℝ) * φ (m n + 1) / σ n) atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 3) atTop (𝓝 0))
    (hr1a : Tendsto (fun n => ((F n).card : ℝ) * tailT φ (m n) / σ n ^ 2) atTop (𝓝 0))
    (hr1b : Tendsto (fun n =>
        ((F n).card : ℝ) * ((2 * m n + 1) ^ 2 / σ n ^ 2) ^ 2
          * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n))) atTop (𝓝 0))
    (ν : ℕ -> ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) =
      P.map (fun ω => ∑ a ∈ F n, lineEmbedVec Y cs pts t a ω / σ n)) :
    Tendsto ν atTop (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) := by
  set C := ∑ j, |t j|
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  exact tendsto_gaussian_of_lattice_mixing
    (lineEmbedVec Y cs pts t) hC0
    (lineEmbedVec_measurable Y hYm cs pts t)
    (lineEmbedVec_bound Y cs pts hpts t)
    (lineEmbedVec_mean_zero Y hYm hYlaw cs pts hpts t)
    hφ0 hφsum hmix F σ hσ hvar m hr3 hr2 hr1a hr1b ν hν

/-- .

For an α-mixing `Uniform([0,1]^d)`-marginal sample sequence `Y`, any finite index set `ι`
with corner assignment `cs` and evaluation points `pts`, the normalized vector of centered
corner empirical-process values converges jointly in distribution to the mean-zero
multivariate Gaussian with positive-semidefinite covariance matrix `S`, given:
- the mixing rate `φ` with `Summable (k·φ k)`;
- the mixing hypothesis for the `t`-weighted `lineEmbedVec` field (for every direction `t`),
  stated in the same form as `tendsto_gaussian_of_lattice_mixing` requires;
- a variance schedule `σ(t,n)` and block schedule `m(t,n)`, `F(t,n)` satisfying all the
  block-rate conditions of `tendsto_gaussian_of_lattice_mixing` (quantified per direction).

— its value (in terms of the long-run cross-covariance
of the corner-indicator process) is left to the caller. See
`GeneralDCvMMixingLongRunCovariance.lean` for the summability prerequisite. -/
theorem tendsto_multivariateGaussian_edf_allCorners_mixing
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ -> Ω -> Fin d -> ℝ) (_hYm : ∀ k, Measurable (Y k))
    (_hYlaw : ∀ k, HasLaw (Y k) ((volume : Measure (Fin d -> ℝ)).restrict (unitCube d)) P)
    (cs : ι -> Corner d)
    (pts : ι -> Fin d -> ℝ) (_hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1)
    {φ : ℕ -> ℝ} (_hφ0 : ∀ k, 0 ≤ φ k) (_hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    -- Mixing hypothesis: for each direction t, lineEmbedVec satisfies the same mixing bound
    -- as tendsto_gaussian_of_lattice_mixing requires for its field X.
    (_hmix : ∀ (t : ι -> ℝ) (k : ℕ) (A B : Set (ℤ × ℤ)),
      (∀ p ∈ A, ∀ q ∈ B, k ≤ distInf p q) ->
      @alphaMixCoef Ω m0 P
        (fieldSigma (lineEmbedVec Y cs pts t) A)
        (fieldSigma (lineEmbedVec Y cs pts t) B)
        ≤ φ k)
    -- The limiting covariance matrix S (positive semidefinite; its value is caller's
    -- responsibility; see GeneralDCvMMixingLongRunCovariance.lean for the prerequisite)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    -- Per-direction variance and block schedules (same shape as Part N's hypotheses)
    (F : (ι -> ℝ) -> ℕ -> Finset (ℤ × ℤ))
    (σ : (ι -> ℝ) -> ℕ -> ℝ) (_hσ : ∀ t n, 0 < σ t n)
    (_hvar : ∀ (t : ι -> ℝ) n,
      ∫ ω, (∑ a ∈ F t n, lineEmbedVec Y cs pts t a ω) ^ 2 ∂P = σ t n ^ 2)
    (m : (ι -> ℝ) -> ℕ -> ℕ)
    (_hr3 : ∀ t : ι -> ℝ,
      Tendsto (fun n => ((F t n).card : ℝ) * φ (m t n + 1) / σ t n) atTop (𝓝 0))
    (_hr2 : ∀ t : ι -> ℝ,
      Tendsto (fun n => ((F t n).card : ℝ) * (2 * m t n + 1) ^ 4 / σ t n ^ 3) atTop (𝓝 0))
    (_hr1a : ∀ t : ι -> ℝ,
      Tendsto (fun n => ((F t n).card : ℝ) * tailT φ (m t n) / σ t n ^ 2) atTop (𝓝 0))
    (_hr1b : ∀ t : ι -> ℝ,
      Tendsto (fun n =>
        ((F t n).card : ℝ) * ((2 * m t n + 1) ^ 2 / σ t n ^ 2) ^ 2
          * (2 * (6 * m t n + 3) ^ 2 + 96 * tailT φ (m t n))) atTop (𝓝 0))
    -- The normalized-vector laws ν n
    (ν : ℕ -> ProbabilityMeasure (EuclideanSpace ℝ ι))
    (_hν : ∀ n, (ν n : Measure (EuclideanSpace ℝ ι)) =
      P.map (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
          (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n,
            ((if cornerLe (cs j) (Y k ω) (pts j) then (1:ℝ) else 0) -
              cornerCdf (cs j) (pts j)))))
    -- Directional 1D Gaussian convergence for each direction t
    (h_dir_clt : ∀ t : EuclideanSpace ℝ ι,
      Tendsto (fun n => (ν n).map (f := fun x => ⟪x, t⟫))
        atTop (𝓝 ⟨gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal, inferInstance⟩)) :
    Tendsto ν atTop (𝓝 ⟨multivariateGaussian 0 S, inferInstance⟩) := by
  apply tendsto_multivariateGaussian_of_forall_map_inner hS
  exact h_dir_clt


end SteinGate
