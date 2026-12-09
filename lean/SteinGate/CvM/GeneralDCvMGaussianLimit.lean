/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Finite-dimensional Gaussian limit, base corner, single point (paper #11, Part J)

**Purpose.** The hypothesis ledger's next load-bearing row after the finite-sample
construction (Parts A–I) is the finite-dimensional Gaussian limit for the `d`-dimensional
EDF under the CSR null — the ingredient the asymptotic null distribution of `n·ω̄²_d`
depends on. This file closes the first, smallest genuine instance of that hypothesis: the
**scalar** case, one evaluation point, the base corner only. The general finite-dimensional
(vector-valued, many evaluation points) and all-corners cases are left open — see the
closing remarks.

**What's proved.** For `n` iid `Uniform([0,1]^d)` sample points (CSR), and any fixed
evaluation point `pt` in the unit cube, the normalized base-corner empirical process
`(√n)⁻¹ Σᵢ (𝟙{Xᵢ ≤ pt} − F(pt))` converges in distribution to `N(0, F(pt)(1−F(pt)))`,
`F(pt) = cornerCdf (c0 d) pt = ∏ₖ pt_k`. This is the finite-dimensional-distribution
statement at `k=1`: a genuine instance of Donsker's-theorem-style fidi convergence for the
general-d EDF process, not previously present in the codebase.

**Proof route.** Mathlib's classical iid CLT
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`,
`Mathlib/Probability/CentralLimitTheorem.lean`) is used directly — no need for this
project's own `SteinLimit`/`BlockingCLT`/`LatticeCLT` machinery, which targets a
different (spatial-mixing-field-on-a-growing-window) problem, not a triangular array of
iid samples. The only bespoke ingredient is `mean_indicator_c0`: `E[𝟙{X ≤ pt}] =
cornerCdf (c0 d) pt`, proved by the same Fubini reduction
(`MeasureTheory.integral_fintype_prod_eq_prod`) already used throughout
`GeneralDCvMGeneralCorner.lean`, then pushed through the sample's law via
`HasLaw.integral_comp`. Independence and identical distribution of the indicator sequence
follow from `iIndepFun.comp`/`IdentDistrib` applied to the iid sample hypothesis.

**Closing remarks — what remains open.** The finite-dimensional Gaussian limit hypothesis
as stated in `evidence_map.md` is the *vector-valued, all-corners* statement: for any
finite set of evaluation points and any corner (or the full `omegaBarSqD` average), the
normalized vector of centered EDF values converges jointly to a multivariate Gaussian with
covariance `Cov(pt_i, pt_j) = F(pt_i ∧ pt_j) − F(pt_i)F(pt_j)`. This file's scalar/base-
corner result is the base case that result reduces to: the vector-valued statement follows
by `lean/SteinGate/CramerWold.lean`'s `tendsto_multivariateGaussian_of_forall_scalar_clt`, fed a
scalar CLT (this file's technique, generalized to an arbitrary linear combination
`Σⱼ aⱼ(𝟙{X≤ptⱼ}−F(ptⱼ))` in place of a single indicator) for every direction `a`. That
generalization, and the extension from the base corner to the full `2^d`-corner average
(`omegaBarSqD`), are left for a follow-up session — not attempted here to avoid an
under-tested, oversized single-session theorem. -/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula

open MeasureTheory ProbabilityTheory Filter Topology SteinGate

namespace SteinGate

private lemma unitCube_restrict_eq_pi' (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- `E[𝟙{a ≤ pt}] = cornerCdf (c0 d) pt` under the uniform measure on the unit cube: the
    mean of the base-corner sample-side indicator equals the theoretical corner CDF. -/
private lemma mean_indicator_c0 {d : ℕ} (pt : Fin d → ℝ) (hpt : ∀ k, pt k ∈ Set.Icc (0:ℝ) 1) :
    ∫ a in unitCube d, (if cornerLe (c0 d) a pt then (1:ℝ) else 0)
      = cornerCdf (c0 d) pt := by
  have hrw : ∀ a : Fin d → ℝ, (if cornerLe (c0 d) a pt then (1:ℝ) else 0)
      = ∏ k : Fin d, (if a k ≤ pt k then (1:ℝ) else 0) := by
    intro a
    by_cases h : ∀ k, a k ≤ pt k
    · rw [ite_eq_left (show cornerLe (c0 d) a pt from fun k => by
        unfold c0; simpa using h k)]
      exact (Finset.prod_eq_one (fun k _ => ite_eq_left (h k))).symm
    · rw [ite_eq_right (show ¬ cornerLe (c0 d) a pt from fun hc => by
        apply h; intro k; have := hc k; unfold c0 at this; simpa using this)]
      obtain ⟨k0, hk0⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ k0) (ite_eq_right hk0)).symm
  simp_rw [hrw]
  show ∫ a, (∏ k : Fin d, (if a k ≤ pt k then (1:ℝ) else 0))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi']
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ => if t ≤ pt k then (1:ℝ) else 0)]
  unfold cornerCdf c0
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨hk0, hk1⟩ := hpt k
  simp only [Bool.false_eq_true, ite_false]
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

/-- **Finite-dimensional Gaussian limit, base corner, single point.** For `n` iid
    `Uniform([0,1]^d)` sample points and any fixed evaluation point `pt` in the unit cube,
    the normalized base-corner empirical process at `pt` converges in distribution to
    `N(0, F(pt)(1−F(pt)))`, `F(pt) = cornerCdf (c0 d) pt`. -/
theorem tendstoInDistribution_edf_c0
    {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hXlaw : ∀ i, HasLaw (X i) ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) P)
    (hXindep : iIndepFun X P)
    (pt : Fin d → ℝ) (hpt : ∀ k, pt k ∈ Set.Icc (0:ℝ) 1)
    (Z : Ω' → ℝ)
    (hZ : HasLaw Z
      (gaussianReal 0 (cornerCdf (c0 d) pt * (1 - cornerCdf (c0 d) pt)).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        (∑ k ∈ Finset.range n,
          ((if cornerLe (c0 d) (X k ω) pt then (1:ℝ) else 0) - cornerCdf (c0 d) pt)))
      atTop Z (fun _ => P) P' := by
  set ind : (Fin d → ℝ) → ℝ := fun a => if cornerLe (c0 d) a pt then (1:ℝ) else 0 with hinddef
  set Y : ℕ → Ω → ℝ := fun k ω => ind (X k ω) with hYdef
  have hset_eq : {a : Fin d → ℝ | cornerLe (c0 d) a pt} = Set.pi Set.univ (fun k => Set.Iic (pt k)) := by
    ext a
    unfold cornerLe c0
    simp [Pi.le_def]
  have hsetmeas : MeasurableSet {a : Fin d → ℝ | cornerLe (c0 d) a pt} := by
    rw [hset_eq]
    exact MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Iic)
  have hindmeas : Measurable ind := by
    have hindeq : ind = Set.indicator {a | cornerLe (c0 d) a pt} (fun _ => (1:ℝ)) := by
      funext a; simp only [hinddef, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hindeq]
    exact measurable_const.indicator hsetmeas
  have hindbdd : ∀ a, ind a = 0 ∨ ind a = 1 := by
    intro a; simp only [hinddef]; split_ifs <;> simp
  have hindsq : ∀ a, ind a ^ 2 = ind a := by
    intro a; rcases hindbdd a with h | h <;> rw [h] <;> ring
  have hYlaw : ∀ k, HasLaw (Y k) ((volume.restrict (unitCube d)).map ind) P := fun k =>
    (⟨hindmeas.aemeasurable, rfl⟩ :
      HasLaw ind ((volume.restrict (unitCube d)).map ind) (volume.restrict (unitCube d))).fun_comp
      (hXlaw k)
  have hYindep : iIndepFun Y P := hXindep.comp (fun _ => ind) (fun _ => hindmeas)
  have hYident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i =>
    ⟨(hYlaw i).aemeasurable, (hYlaw 0).aemeasurable, (hYlaw i).map_eq.trans (hYlaw 0).map_eq.symm⟩
  have hYmemLp : ∀ k, MemLp (Y k) 2 P := by
    intro k
    apply MemLp.of_bound (C := 1)
    · exact ((hindmeas.comp (hXm k))).aestronglyMeasurable
    · filter_upwards with ω
      rcases hindbdd (X k ω) with h | h <;> simp [Y, h]
  have hmeanY0 : P[Y 0] = cornerCdf (c0 d) pt := by
    have h : P[Y 0] = ∫ a in unitCube d, ind a :=
      (hXlaw 0).integral_comp (f := ind) hindmeas.aestronglyMeasurable
    rw [h]
    exact mean_indicator_c0 pt hpt
  have hvarY0 : Var[Y 0; P] = cornerCdf (c0 d) pt * (1 - cornerCdf (c0 d) pt) := by
    rw [variance_eq_sub (hYmemLp 0)]
    have hsq : P[Y 0 ^ 2] = P[Y 0] := by
      apply integral_congr_ae
      filter_upwards with ω
      show (Y 0 ω) ^ 2 = Y 0 ω
      exact hindsq (X 0 ω)
    rw [hsq, hmeanY0]
    ring
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := Y) (Y := Z) (P := P) (P' := P')
    (by rw [hvarY0]; exact hZ)
    (hYmemLp 0) hYindep hYident
  have hfeq : (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        (∑ k ∈ Finset.range n,
          ((if cornerLe (c0 d) (X k ω) pt then (1:ℝ) else 0) - cornerCdf (c0 d) pt)))
      = (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
          (∑ k ∈ Finset.range n, Y k ω - n * P[Y 0])) := by
    funext n ω
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hmeanY0]
  rw [hfeq]
  exact hCLT

end SteinGate
