/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Even/mixed Galerkin capstone (ledger item 12.22c3 + 12.21c)

**Plan-id:** SB-P11-GALERKIN-CAPSTONE

**Purpose.** Composes the d=2 rational certificate from `CvMGalerkinD2Certificate.lean`
with the generic probability bounds from `CvMGalerkinHeadTail.lean` and
`CvMTestIntegrable.lean` to produce the final Galerkin tail probability bound.

**Parameters.** d=2, K=1, m=4, N=64, r=32.

**Roadmap.**

✔ §1  Concrete parameters and equivalence — provided by `CvMGalerkinD2Certificate.lean`
✔ §2  Transport: `Fin64` basis → `CvMGalerkinActiveIndex 2 4` basis (real side) —
     provided by `CvMGalerkinD2Certificate.lean`
✔ §3  Orthonormality on the active-index type (via Equiv.sum_comp + Rat.cast)
✔ §4  Head quadratic and full CvM quadratic on the probability side
✔ §5  Tail coupling: P(Q > q) ≤ P(Q^head > q − s) + τ_w/s
✔ §6  Head covariance eigenvalues and conservative bounds —
     provided by `CvMGalerkinD2Certificate.lean`
✔ §7  Residual certificate for Laurent–Massart tail
✔ §8  Head threshold h(t) = tr(θ) + 2√(tr(θ²)t) + 2‖θ‖t
✔ §9  Head tail bound: P(Q^head > h(t)) ≤ exp(−t)
✔ §10 Weight constant: c = 1/64, c ≤ 1, c > 0
✔ §11 Composed capstone: P(Q > h(t)+s) ≤ exp(−t) + τ_w/s
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinD2Certificate
import SteinGate.CvM.CvMTestIntegrable
import SteinGate.CvM.CvMResidualConcentration
import SteinGate.CvM.CvMGalerkinHeadDiagonalization
import SteinGate.CvM.CvMGalerkinHeadTail

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal Classical

/-! ## §1--§2 Concrete parameters and head-basis transport

`D2ActiveIndex`, `d2_activeEquivFin`, `d2_headBasisActiveQ`, and
`d2_headBasisActiveReal` now live in `CvMGalerkinD2Certificate.lean`, so the
numerical D2 chain can use the pilot data without importing this capstone. -/

/-! ## §3 Orthonormality on the active-index type -/

/-- Orthonormality of the transported basis: V^T V = I. -/
theorem d2_headBasisActiveReal_orthonormal :
    d2_headBasisActiveRealᵀ * d2_headBasisActiveReal = 1 := by
  -- V_active = (A.submatrix e id).map (Rat.castHom ℝ), e = d2_activeEquivFin.
  -- Vᵀ * V = ((Aᵀ.submatrix id e) * (A.submatrix e id)).map f = (Aᵀ * A).map f = 1.map f = 1.
  have hsubQ : d2_headBasisActiveQ =
      d2_headBasisFin.submatrix d2_activeEquivFin id := rfl
  have hsubR : d2_headBasisActiveReal =
      (d2_headBasisFin.submatrix d2_activeEquivFin id).map (Rat.castHom ℝ : ℚ →+* ℝ) := by
    rw [← hsubQ]; rfl
  rw [hsubR, ← Matrix.transpose_map, ← Matrix.map_mul, Matrix.transpose_submatrix,
    submatrix_mul_equiv, Matrix.submatrix_id_id, d2_headBasisFin_orthonormal,
    Matrix.map_one (Rat.castHom ℝ : ℚ →+* ℝ) Rat.cast_zero Rat.cast_one]

/-! ## §4 Head quadratic and full CvM quadratic -/

noncomputable def d2_headQuadratic : (CvMIndex 2 → ℝ) → ℝ :=
  cvmGalerkinHeadQuadratic d2_K d2_headBasisActiveReal

noncomputable def d2_cvmQuadratic : (CvMIndex 2 → ℝ) → ℝ :=
  cvmGalerkinQuadratic (cvmIndexMeasure 2) d2_K

/-! ## §10 Weight constant: c = 1/64 -/

/-- The active-grid weight constant c = 1/(2^d·m^d) = 1/64 for d=2, K=1. -/
noncomputable def d2_weightConst : ℝ := (1 / (2 ^ 2 * (d2_m : ℝ) ^ 2 : ℝ))

/-- c = 1/64. -/
theorem d2_weightConst_eq : d2_weightConst = (1 / 64 : ℝ) := by
  unfold d2_weightConst d2_m d2_K
  norm_num1

theorem d2_weightConst_pos : 0 < d2_weightConst := by
  rw [d2_weightConst_eq]
  norm_num1

theorem d2_weightConst_le_one : d2_weightConst ≤ 1 := by
  rw [d2_weightConst_eq]
  norm_num1

/-! ## §5 Tail coupling -/

noncomputable def d2_activeWeightedCov :
    Matrix D2ActiveIndex D2ActiveIndex ℝ :=
  cvmGalerkinActiveWeightedCovMatrix 2 d2_K

/-- The weighted residual trace: τ_w = tr(B_K) − tr(VᵀB_KV). -/
noncomputable def d2_weightedResidualTrace : ℝ :=
  d2_activeWeightedCov.trace
    - (d2_headBasisActiveRealᵀ * d2_activeWeightedCov
        * d2_headBasisActiveReal).trace

theorem d2_tail_coupling (q s : ℝ) (hs : 0 < s) :
    (cvmLimitProcess 2).real {ω | q < d2_cvmQuadratic ω}
      ≤ (cvmLimitProcess 2).real {ω | q - s < d2_headQuadratic ω}
        + d2_weightedResidualTrace / s := by
  have hd : 1 ≤ (2 : ℕ) := by norm_num
  have hV := d2_headBasisActiveReal_orthonormal
  exact (cvmGalerkinQuadratic_tail_coupling (d := 2) hd d2_K
    d2_headBasisActiveReal hV q s hs).2

/-! ## §6 Head covariance eigenvalues and conservative bounds

`d2_headCovRaw`, `d2_headCovRaw_herm`, `d2_headCovRaw_psd`, `d2_eigenvalues`,
and their immediate corollaries now live in `CvMGalerkinD2Certificate.lean`, so
the numerical D2 chain can use them without importing this capstone. -/

/-! ## §8 Head threshold h(t) = tr(θ) + 2√(tr(θ²)t) + 2‖θ‖t -/

noncomputable def d2_headThreshold (t : ℝ) : ℝ :=
  (∑ i, d2_eigenvalues i)
    + 2 * Real.sqrt ((∑ i, d2_eigenvalues i ^ 2) * t)
    + 2 * (∑ i, d2_eigenvalues i) * t

/-! ## §9 Head tail bound: P(Q^head > h(t)) ≤ exp(−t) -/

theorem d2_head_tail_le_exp (t : ℝ) (ht : 0 < t) :
    (cvmLimitProcess 2).real {ω | d2_headThreshold t < d2_headQuadratic ω}
      ≤ Real.exp (-t) := by
  let c := d2_weightConst
  let θ := d2_eigenvalues
  have hc_pos : 0 < c := d2_weightConst_pos
  have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
  have hc_le_one : c ≤ 1 := d2_weightConst_le_one
  have hθ_nonneg : ∀ i, 0 ≤ θ i := d2_eigenvalues_nonneg

  -- Step 1: Pushforward to the standard Gaussian product measure.
  have hmeas : Measurable d2_headQuadratic := by
    unfold d2_headQuadratic cvmGalerkinHeadQuadratic
    fun_prop
  have hcdef : c = 1 / (2 ^ 2 * ((4 : ℝ) ^ d2_K) ^ 2) := by
    show d2_weightConst = 1 / (2 ^ 2 * ((4 : ℝ) ^ d2_K) ^ 2)
    rw [d2_weightConst_eq, d2_K]; norm_num1
  have hθdef : θ =
      (cvmGalerkinHeadCovRaw_isHermitian d2_K d2_headBasisActiveReal).eigenvalues := rfl
  have hpush :
      (cvmLimitProcess 2).real {ω : CvMIndex 2 → ℝ | d2_headThreshold t < d2_headQuadratic ω}
        = (Measure.pi (fun _ : Fin d2_r => gaussianReal 0 1)).real
            {Z : Fin d2_r → ℝ | d2_headThreshold t < c * ∑ i, θ i * (Z i) ^ 2} := by
    have hset : {ω : CvMIndex 2 → ℝ | d2_headThreshold t < d2_headQuadratic ω}
        = d2_headQuadratic ⁻¹' (Set.Ioi (d2_headThreshold t)) := rfl
    have hmap_eq : (cvmLimitProcess 2).map d2_headQuadratic
        = (cvmLimitProcess 2).map (cvmGalerkinHeadQuadratic d2_K d2_headBasisActiveReal) := rfl
    rw [hset, ← map_measureReal_apply hmeas measurableSet_Ioi, hmap_eq,
      cvmGalerkinHeadQuadratic_map_eq_weightedChiSquare d2_K d2_headBasisActiveReal
        (by norm_num [d2_K]),
      map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
    rw [← hcdef, ← hθdef]

  -- Step 2: Unpack the unscaled weighted-χ² statistics.
  -- S = Σ θᵢ, V = Σ θᵢ², M = weightOpNorm θ ≤ Σ θᵢ = S.
  have hS : weightTrace θ = ∑ i, θ i := weightTrace_def
  have hV : weightTraceSq θ = ∑ i, θ i ^ 2 := weightTraceSq_def
  have hM_bound : weightOpNorm θ ≤ ∑ i, θ i := by
    have hr : 0 < (d2_r : ℕ) := by norm_num [d2_r]
    have hM_eq : weightOpNorm θ =
        (Finset.univ : Finset (Fin d2_r)).sup'
          (⟨⟨0, hr⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d2_r)).Nonempty) θ := by
      rw [weightOpNorm, dite_eq_left hr]
    rw [hM_eq]
    exact Finset.sup'_le _ _ fun b _ => d2_eigenvalues_max_le_trace b

  -- Step 3: h(t) = S + 2√(V·t) + 2·S·t ≥ S + 2√(V·t) + 2·M·t = true_thresh (since M ≤ S).
  have hthresh_nonneg : 0 ≤ d2_headThreshold t := by
    unfold d2_headThreshold
    have h0 : 0 ≤ ∑ i, d2_eigenvalues i := Finset.sum_nonneg (fun _ _ => d2_eigenvalues_nonneg _)
    have h1 : 0 ≤ ∑ i, d2_eigenvalues i ^ 2 * t :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt ht))
    have h2 : 0 ≤ Real.sqrt (∑ i, d2_eigenvalues i ^ 2 * t) :=
      Real.sqrt_nonneg _
    positivity
  set true_thresh : ℝ := weightTrace θ + 2 * Real.sqrt (weightTraceSq θ * t)
    + 2 * weightOpNorm θ * t
  have htrue_le_h : true_thresh ≤ d2_headThreshold t := by
    have hsqrtnonneg : 0 ≤ Real.sqrt (∑ i, θ i ^ 2 * t) :=
      Real.sqrt_nonneg _
    have htheta2t_nonneg : 0 ≤ ∑ i, θ i ^ 2 * t :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt ht))
    unfold true_thresh d2_headThreshold weightTrace weightTraceSq
    nlinarith [hM_bound, hthresh_nonneg, hc_le_one, hsqrtnonneg, htheta2t_nonneg]

  -- Step 4: Since c ≤ 1 and Q_θ ≥ 0, c·Q_θ ≤ Q_θ, hence
  -- {Z | c·Q_θ > h(t)} ⊆ {Z | Q_θ > h(t)} ⊆ {Z | Q_θ > true_thresh}.
  have hQ_nonneg : ∀ (Z : Fin d2_r → ℝ), 0 ≤ ∑ i, θ i * (Z i) ^ 2 := fun Z =>
    Finset.sum_nonneg (fun _ _ => mul_nonneg (hθ_nonneg _) (sq_nonneg _))
  have hset1 :
      {Z : Fin d2_r → ℝ | d2_headThreshold t < c * ∑ i, θ i * (Z i) ^ 2}
        ⊆ {Z : Fin d2_r → ℝ | d2_headThreshold t < ∑ i, θ i * (Z i) ^ 2} := by
    rintro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    exact lt_of_lt_of_le hZ (mul_le_of_le_one_left (hQ_nonneg Z) hc_le_one)
  have hset2 :
      {Z : Fin d2_r → ℝ | d2_headThreshold t < ∑ i, θ i * (Z i) ^ 2}
        ⊆ {Z : Fin d2_r → ℝ | true_thresh < ∑ i, θ i * (Z i) ^ 2} := by
    rintro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    exact lt_of_le_of_lt htrue_le_h hZ

  -- Step 5: Apply weightedChiSq_tail_le to bound P(Q_θ > true_thresh) ≤ exp(−t).
  have hfin : (Measure.pi (fun _ : Fin d2_r => gaussianReal 0 1))
      {Z | true_thresh < ∑ i, θ i * (Z i) ^ 2} < ∞ := by
    have hbound : (Measure.pi (fun _ : Fin d2_r => gaussianReal 0 1))
      {Z | true_thresh < ∑ i, θ i * (Z i) ^ 2} ≤ 1 :=
      prob_le_one (μ := Measure.pi (fun _ : Fin d2_r => gaussianReal 0 1))
        (s := {Z | true_thresh < ∑ i, θ i * (Z i) ^ 2})
    exact lt_of_le_of_lt hbound ENNReal.one_lt_top
  have htail := weightedChiSq_tail_le hθ_nonneg ht
  have htail_real :
      (Measure.pi (fun _ : Fin d2_r => gaussianReal 0 1)).real
        {Z : Fin d2_r → ℝ | true_thresh < ∑ i, θ i * (Z i) ^ 2}
        ≤ Real.exp (-t) := by
    have heq : {Z | true_thresh < ∑ i, θ i * (Z i) ^ 2}
        = {Z | weightedChiSq θ Z > true_thresh} := by
      ext Z
      simp only [Set.mem_ofPred_eq, weightedChiSq]
    have hexp_nn : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
    rw [heq, measureReal_def]
    refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail) ?_
    rw [ENNReal.toReal_ofReal hexp_nn]

  -- Compose: hpush ⊆ hset1 ⊆ hset2 ⊆ exp(−t).
  rw [hpush]
  exact le_trans (measureReal_mono hset1 (by finiteness))
    (le_trans (measureReal_mono hset2 (by finiteness)) htail_real)

/-! ## §11 Composed capstone -/

/-- **The Galerkin capstone bound** (d=2, K=1).

For any s > 0 and t > 0:
  P(Q > h(t) + s) ≤ exp(−t) + τ_w / s
-/
theorem d2_composed_tail_bound (s t : ℝ) (ht : 0 < t) (hs : 0 < s) :
    (cvmLimitProcess 2).real {ω | d2_headThreshold t + s < d2_cvmQuadratic ω}
      ≤ Real.exp (-t) + d2_weightedResidualTrace / s := by
  have hcoupling := d2_tail_coupling (d2_headThreshold t + s) s hs
  have hhead := d2_head_tail_le_exp t ht
  -- hcoupling: P(Q > h(t)+s) ≤ P(Q^head > h(t)) + τ_w/s
  have : d2_headThreshold t + s - s = d2_headThreshold t := by ring
  rw [this] at hcoupling
  -- hcoupling: LHS ≤ P(Q^head > h(t)) + τ_w/s
  -- hhead: P(Q^head > h(t)) ≤ exp(-t)
  -- So LHS ≤ exp(-t) + τ_w/s by add_le_add + le_trans
  exact le_trans hcoupling (add_le_add hhead (le_refl (d2_weightedResidualTrace / s)))

end SteinGate
