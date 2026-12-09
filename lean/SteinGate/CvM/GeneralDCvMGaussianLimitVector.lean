/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Finite-dimensional Gaussian limit, any corner, any finite point set (paper #11, Part K)

**Purpose.** Extends Part J (`GeneralDCvMGaussianLimit.lean`, the scalar/base-corner/
single-point case) to the *vector-valued, any-corner* case the hypothesis ledger actually
asks for: for `n` iid `Uniform([0,1]^d)` sample points, any corner `c`, and any finite
index set `ι` of evaluation points, the normalized vector of centered corner-`c`
empirical-process values converges jointly in distribution to a mean-zero multivariate
Gaussian.

**Proof route.** `lean/SteinGate/CramerWold.lean`'s `tendsto_multivariateGaussian_of_forall_map_inner`
(the Cramér–Wold device + Gaussian identification) reduces the vector-valued claim to a
scalar CLT for every direction `t : EuclideanSpace ℝ ι`: the projection `⟪·,t⟫` of the
normalized vector is exactly `(√n)⁻¹ Σₖ (Σⱼ tⱼ·𝟙{Xₖ≤ptⱼ} − n·Σⱼtⱼ·F(ptⱼ))`, a sum of `n`
iid bounded real random variables (one per sample `k`), handled by the same mathlib iid CLT
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`) Part J used. The covariance
matrix `S` is built from two bespoke integral lemmas generalizing Part J's
`mean_indicator_c0` to any corner: `mean_indicator` (the marginal mean) and `pairProb` (the
joint probability that one sample is on the `c`-side of *two* fixed evaluation points),
both via the same Fubini reduction. `S`'s positive-semidefiniteness is not assumed — it
follows for free from `Var[Σⱼtⱼ·𝟙ⱼ; P] = t ⬝ᵥ S *ᵥ t ≥ 0` (variance is always nonnegative),
via `variance_linear_combination` from `CramerWold.lean`.

**What this closes.** The "finite-dimensional Gaussian limit" ledger row is now closed in
full generality for a *single corner*: Part J's base-corner/single-point instance is the
`ι = Unit`, `c = c0 d` specialization of this file's main theorem. What's still open: the
extension across *all* `2^d` corners simultaneously (the joint fidi limit of the full
`omegaBarSqD`-averaged process, which needs the cross-corner covariance structure — this
file only handles one corner at a time, not linear combinations mixing several corners),
and everything downstream (the asymptotic null distribution of `n·ω̄²_d`, contingent on
that). -/
import Mathlib
import SteinGate.Compatibility
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.GeneralDCvMGaussianLimit
import SteinGate.Lattice.CramerWold

open MeasureTheory ProbabilityTheory Filter Topology SteinGate Matrix
open scoped RealInnerProductSpace Matrix

namespace SteinGate

private lemma unitCube_restrict_eq_pi'' (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- `E[𝟙{cornerLe c s pt}] = cornerCdf c pt`, for a general corner (Part J's
    `mean_indicator_c0` generalized from the base corner to any `c`). -/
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
  rw [unitCube_restrict_eq_pi'']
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

/-- **Joint probability that a single sample is `c`-side of two fixed points.**
    `P(cornerLe c s pt1 ∧ cornerLe c s pt2)` for `s` uniform on the unit cube. -/
private lemma pairProb {d : ℕ} (c : Corner d) (pt1 pt2 : Fin d → ℝ)
    (hpt1 : ∀ k, pt1 k ∈ Set.Icc (0:ℝ) 1) (hpt2 : ∀ k, pt2 k ∈ Set.Icc (0:ℝ) 1) :
    ∫ s in unitCube d,
      (if cornerLe c s pt1 then (1:ℝ) else 0) * (if cornerLe c s pt2 then (1:ℝ) else 0)
      = ∏ k : Fin d, (if c k then 1 - max (pt1 k) (pt2 k) else min (pt1 k) (pt2 k)) := by
  have hrw : ∀ s : Fin d → ℝ,
      (if cornerLe c s pt1 then (1:ℝ) else 0) * (if cornerLe c s pt2 then (1:ℝ) else 0)
      = ∏ k : Fin d, ((if (if c k then pt1 k ≤ s k else s k ≤ pt1 k) then (1:ℝ) else 0) *
          (if (if c k then pt2 k ≤ s k else s k ≤ pt2 k) then (1:ℝ) else 0)) := by
    intro s
    rw [Finset.prod_mul_distrib]
    congr 1
    · by_cases h : cornerLe c s pt1
      · rw [ite_eq_left h]
        have h' := h
        unfold cornerLe at h'
        symm
        exact Finset.prod_eq_one
          (fun k _ => (ite_eq_left (h' k) :
            (if (if c k then pt1 k ≤ s k else s k ≤ pt1 k) then (1:ℝ) else 0) = 1))
      · rw [ite_eq_right h]
        unfold cornerLe at h
        obtain ⟨k0, hk0⟩ := not_forall.mp h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k0)
          (ite_eq_right hk0 :
            (if (if c k0 then pt1 k0 ≤ s k0 else s k0 ≤ pt1 k0) then (1:ℝ) else 0) = 0)
    · by_cases h : cornerLe c s pt2
      · rw [ite_eq_left h]
        have h' := h
        unfold cornerLe at h'
        symm
        exact Finset.prod_eq_one
          (fun k _ => (ite_eq_left (h' k) :
            (if (if c k then pt2 k ≤ s k else s k ≤ pt2 k) then (1:ℝ) else 0) = 1))
      · rw [ite_eq_right h]
        unfold cornerLe at h
        obtain ⟨k0, hk0⟩ := not_forall.mp h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k0)
          (ite_eq_right hk0 :
            (if (if c k0 then pt2 k0 ≤ s k0 else s k0 ≤ pt2 k0) then (1:ℝ) else 0) = 0)
  simp_rw [hrw]
  show ∫ s, (∏ k : Fin d,
      ((if (if c k then pt1 k ≤ s k else s k ≤ pt1 k) then (1:ℝ) else 0) *
       (if (if c k then pt2 k ≤ s k else s k ≤ pt2 k) then (1:ℝ) else 0)))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi'']
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ =>
      (if (if c k then pt1 k ≤ t else t ≤ pt1 k) then (1:ℝ) else 0) *
      (if (if c k then pt2 k ≤ t else t ≤ pt2 k) then (1:ℝ) else 0))]
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨h10, h11⟩ := hpt1 k
  obtain ⟨h20, h21⟩ := hpt2 k
  by_cases hck : c k
  · simp only [ite_eq_left hck]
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
  · simp only [ite_eq_right hck]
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
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Iic (min (pt1 k) (pt2 k))
        = Set.Icc 0 (min (pt1 k) (pt2 k)) := by
      ext t
      constructor
      · rintro ⟨⟨h0, _⟩, hta⟩; exact ⟨h0, hta⟩
      · rintro ⟨h0, hta⟩; exact ⟨⟨h0, hta.trans hmin1⟩, hta⟩
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hmin0]
    ring

/-- Measurability of the corner-`c` sample-side indicator at a fixed evaluation point. -/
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

/-- Measurability of the whole normalized `n`-sample vector, as a function into
    `EuclideanSpace ℝ ι`. -/
private lemma vec_measurable {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (c : Corner d) (pts : ι → Fin d → ℝ) (n : ℕ) :
    Measurable (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))))) := by
  apply (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
  apply Measurable.of_eval
  intro j
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact ((cornerLe_indicator_measurable c (pts j)).comp (hXm k)).sub_const (cornerCdf c (pts j))

lemma measurable_inv_sqrt_mul_sum_sub {Ω : Type*} [MeasurableSpace Ω]
    (w : ℕ → Ω → ℝ) (hw : ∀ k, Measurable (w k)) (n : ℕ) (c : ℝ) :
    Measurable (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, w k ω - c)) :=
  ((Finset.measurable_sum (Finset.range n) (fun k _ => hw k)).sub_const c).const_mul
    (Real.sqrt n)⁻¹

lemma tendsto_probMap_of_tendstoInDistribution
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℕ → ProbabilityMeasure E} {f : E → ℝ} {g : ℕ → Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (_hg : ∀ n, Measurable (g n))
    (hmap : ∀ n, (ν n).map (f := f) =
      (⟨P.map (g n), Measure.isProbabilityMeasure_map (_hg n).aemeasurable⟩ :
        ProbabilityMeasure ℝ))
    (hclt : TendstoInDistribution g atTop id (fun _ => P) μ) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => (ν n).map (f := f)) atTop
      (𝓝 ⟨μ, inferInstance⟩) := by
  have h1 := hclt.tendsto
  have h2 : (⟨μ.map id, inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨μ, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [h2] at h1
  refine h1.congr fun n => ?_
  exact ProbabilityMeasure.toMeasure_injective
    (congrArg (fun x : ProbabilityMeasure ℝ => (x : Measure ℝ)) (hmap n)).symm

/-- **Finite-dimensional Gaussian limit, any corner, any finite evaluation-point set.**
    For `n` iid `Uniform([0,1]^d)` sample points, any corner `c`, and any finite index set
    `ι` of evaluation points `pts j` in the unit cube, the normalized vector of centered
    corner-`c` empirical-process values converges jointly in distribution to the mean-zero
    multivariate Gaussian with covariance
    `S j l = P(sample c-side of both pts j, pts l) − cornerCdf c (pts j) · cornerCdf c (pts l)`. -/
theorem tendsto_multivariateGaussian_edf
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hXlaw : ∀ i, HasLaw (X i) ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) P)
    (hXindep : iIndepFun X P)
    (c : Corner d)
    (pts : ι → Fin d → ℝ) (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι))
      (fun n : ℕ => (⟨P.map (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
          (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
            ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))))),
          Measure.isProbabilityMeasure_map
            (vec_measurable X hXm c pts n).aemeasurable⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι)))
      atTop
      (𝓝 (⟨multivariateGaussian 0
        (Matrix.of (fun j l =>
            (∏ k : Fin d, (if c k then 1 - max (pts j k) (pts l k) else min (pts j k) (pts l k)))
            - cornerCdf c (pts j) * cornerCdf c (pts l))),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι))) := by
  set S : Matrix ι ι ℝ := Matrix.of (fun j l =>
      (∏ k : Fin d, (if c k then 1 - max (pts j k) (pts l k) else min (pts j k) (pts l k)))
      - cornerCdf c (pts j) * cornerCdf c (pts l)) with hSdef
  set ind : ι → (Fin d → ℝ) → ℝ := fun j a => if cornerLe c a (pts j) then (1:ℝ) else 0
    with hinddef
  set W : ι → ℕ → Ω → ℝ := fun j k ω => ind j (X k ω) with hWdef
  have hindmeas : ∀ j, Measurable (ind j) := fun j => cornerLe_indicator_measurable c (pts j)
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
  have hmeanW : ∀ j k, P[W j k] = cornerCdf c (pts j) := by
    intro j k
    have h : P[W j k] = ∫ a in unitCube d, ind j a :=
      (hXlaw k).integral_comp (f := ind j) (hindmeas j).aestronglyMeasurable
    rw [h]
    exact mean_indicator c (pts j) (hpts j)
  have hcov : ∀ j l k, cov[W j k, W l k; P] = S j l := by
    intro j l k
    have hEjl : P[W j k * W l k]
        = ∏ m : Fin d, (if c m then 1 - max (pts j m) (pts l m) else min (pts j m) (pts l m)) := by
      have h : P[fun ω => (ind j) (X k ω) * (ind l) (X k ω)]
          = ∫ a in unitCube d, ind j a * ind l a :=
        (hXlaw k).integral_comp (f := fun a => ind j a * ind l a)
          ((hindmeas j).fun_mul (hindmeas l)).aestronglyMeasurable
      rw [show (W j k * W l k) = fun ω => (ind j) (X k ω) * (ind l) (X k ω) from rfl]
      rw [h]
      exact pairProb c (pts j) (pts l) (hpts j) (hpts l)
    rw [covariance_eq_sub (hWmemLp j k) (hWmemLp l k), hEjl, hmeanW j k, hmeanW l k, hSdef]
    simp only [Matrix.of_apply]
  have hSsymm : ∀ j l, S j l = S l j := by
    intro j l
    simp only [hSdef, Matrix.of_apply]
    have h1 : (∏ m : Fin d, (if c m then 1 - max (pts j m) (pts l m) else min (pts j m) (pts l m)))
        = ∏ m : Fin d, (if c m then 1 - max (pts l m) (pts j m) else min (pts l m) (pts j m)) := by
      apply Finset.prod_congr rfl
      intro m _
      rw [max_comm, min_comm]
    rw [h1]; ring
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
  have hmeanw0 : P[w 0] = ∑ j, t j * cornerCdf c (pts j) := by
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
          ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))))),
        Measure.isProbabilityMeasure_map (vec_measurable X hXm c pts n).aemeasurable⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ι))
        (f := fun x => ⟪x, t⟫)
      = (⟨P.map (g n),
        Measure.isProbabilityMeasure_map (hrhsmeas n).aemeasurable⟩ :
        ProbabilityMeasure ℝ) := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    show Measure.map (fun x => ⟪x, t⟫) (Measure.map _ P) = P.map (g n)
    rw [Measure.map_map (measurable_inner_right t) (vec_measurable X hXm c pts n)]
    dsimp only [g, μ0]
    congr 1
    funext ω
    have hpt : ∀ j : ι, ((EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))))) j
        = (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
            ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))) := fun j => rfl
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, hpt]
    have step1 : ∀ j : ι, t j * ((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))))
        = (Real.sqrt n)⁻¹ * (t j * ∑ k ∈ Finset.range n,
          ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))) := fun j => by
      ring
    have hswap : ∑ j, t j * ((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))))
        = (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, ∑ j, t j *
            ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))) := by
      simp_rw [step1]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hswap]
    congr 1
    have hwkeq : ∀ k, w k ω = ∑ j, t j *
        (if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) := by
      intro k
      simp only [hwdef, hWdef, hinddef]
    have stepA : ∀ k ∈ Finset.range n, ∑ j, t j *
        ((if cornerLe c (X k ω) (pts j) then (1:ℝ) else 0) - cornerCdf c (pts j))
        = w k ω - ∑ j, t j * cornerCdf c (pts j) := by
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
