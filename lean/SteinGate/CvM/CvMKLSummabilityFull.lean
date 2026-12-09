/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP6 part IV: `cvmCovOperator` is trace class — `Summable (eigVal μ)`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (CLT for
the CvM test statistic; the `prop:hilbert-clt` gap in
`preprints/13_dependence_robust_cvm/lean_support_index.md`). This file closes the summability
scope caution left open by Part III (`CvMKLEnumeration.lean`): the full flattened spectrum
`eigVal μ : CvMKLIndex μ → ℝ` (with multiplicities) is summable, i.e. `cvmCovOperator μ` is
trace class in the classical sense (`Σ_i λ_i < ∞`), not merely Hilbert–Schmidt. The exact
value `∑' eigVal μ = 2^{-d} − 3^{-d}` is `CvMTraceDiagonal.tsum_eigVal_eq`.

## Why this looked harder than it is

`GeneralDCvMMixingTraceClass.lean` (a different, harder problem — the *mixing* long-run
covariance operator) documents trace-class-ness as requiring a Mercer-type identity
(`trace = ∫ K(x,x) dν(x)`) that is not formalized in this project, and `OPEN_OBLIGATIONS.md`
flagged WP7 Track A (certified Galerkin / the explicit even-index spectrum) as not started.
Neither of those facts is actually needed here. **Mercer's theorem is not required and the
explicit spectrum is not needed** — the WP5 identity `cvmCovOperator_inner_self_eq_integral_psi_sq`
(`CvMCovOperatorPositive.lean`) already writes `cvmCovOperator μ` as `A*A` for the bounded
"feature" operator `A f (a) := ∫ (cvmInd l a − cornerCdf l) f(l) dμ(l) = cvmPsi μ f a`, i.e.
`⟪Tf, f⟫ = ∫ (cvmPsi μ f a)² d(cvmP d)(a)`. For an eigenvector `e_i` of `T` with eigenvalue
`λ_i`, `λ_i = ⟪Te_i, e_i⟫ = ∫ (cvmPsi μ e_i a)² d(cvmP d)(a)`. Since `cvmPsi μ e_i a` is
itself an inner product `⟪φ_a, e_i⟫_{L²(μ)}` against the bounded feature function
`φ_a(l) := cvmInd l a − cornerCdf l` (`‖φ_a‖ ≤ 1` since `μ` is a probability measure and
`|φ_a| ≤ 1` pointwise, by `cvmFeature_abs_le_one`), **Bessel's inequality**
(`Orthonormal.sum_inner_products_le`) applied to the orthonormal family `eigVec μ` bounds,
for every finite `F` and every `a`, `Σ_{i∈F} (cvmPsi μ (eigVec μ i) a)² ≤ ‖φ_a‖² ≤ 1`.
Integrating over `a` (a finite sum, so plain linearity — no Tonelli/tsum-integral swap
needed) gives `Σ_{i∈F} λ_i ≤ ∫ 1 d(cvmP d) = 1` for every finite `F`, hence
`Summable (eigVal μ)` by the same finite-partial-sums-bounded argument mathlib's own
`Orthonormal.inner_products_summable` uses (`summable_of_sum_le`).

The key structural reason this works without Mercer or the explicit spectrum: `λ_i` is
*already* a squared quantity (`⟪Te_i,e_i⟩ = ‖Ae_i‖²` for the `A*A` factorization), so
bounding `Σλ_i` reduces to the *same* kind of Bessel argument that ordinarily only gives
Hilbert–Schmidt-ness (`Σλ_i²`) for a general compact operator — the `A*A` structure is what
upgrades it to trace class for free.

## Roadmap
* `cvmFeatureMemLp`, `cvmFeatureLp`, `cvmFeatureLp_coeFn` — ✔ the bounded feature function
  `φ_a(l) = cvmInd l a − cornerCdf l.1 l.pt` as an honest `Lp ℝ 2 μ` element
* `cvmPsi_eq_inner` — ✔ `cvmPsi μ f a = ⟪φ_a, f⟫_ℝ`, the inner-product reading of `cvmPsi`
* `cvmFeatureLp_norm_sq_le_one` — ✔ `‖φ_a‖² ≤ 1` (bounded feature, probability measure `μ`)
* `eigVal_finset_sum_le_one` — ✔ **the core estimate**: for every finite
  `F ⊆ CvMKLIndex μ`, `Σ_{i∈F} eigVal μ i ≤ 1`, via Bessel's inequality applied pointwise in
  `a` to `φ_a` against `eigVec μ`, then integrated (finite sum, plain linearity) over
  `a ∈ CvMIndex d` w.r.t. the probability measure `cvmP d`
* `eigVal_nonneg` — ✔ each eigenvalue is nonnegative (`cvmCovOperator_eigenvalue_nonneg`,
  WP5 positivity)
* `eigVal_summable` — ✔ **`cvmCovOperator μ` is trace class**: `Summable (eigVal μ)`
* `eigVal_tsum_le_one` — ✔ `∑' i, eigVal μ i ≤ 1`

**Scope note.** This gives finiteness of the trace (`Σλ_i < ∞`, in fact `≤ 1`), not its
*exact value*. The explicit trace formula `Σλₘ = 2⁻ᵈ − 3⁻ᵈ` and the full even/mixed-index
spectrum remain WP7 territory, unaffected by this file. The Gaussian KL coordinates
`Z_m := ⟨G, eigVec μ m⟩` and the capstone `cvm_limitQuadratic_eq_weighted_chiSquare`
(`‖G‖₂² = Σ_m λ_m Z_m²`) — now unblocked on the summability side — remain open next.
-/
import Mathlib
import SteinGate.CvM.CvMKLEnumeration
import SteinGate.CvM.CvMCovOperatorPositive

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- The bounded "feature" function `φ_a(l) = cvmInd l a − cornerCdf l.1 l.pt` is in
`L²(μ)` — bounded by `1` (`cvmFeature_abs_le_one`) and `μ` a probability measure. -/
theorem cvmFeatureMemLp (a : Fin d → ℝ) :
    MemLp (fun l : CvMIndex d => cvmInd l a - cornerCdf l.1 l.pt) 2 μ := by
  have hmeas : Measurable (fun l : CvMIndex d => cvmInd l a - cornerCdf l.1 l.pt) :=
    (measurable_cvmFeature_joint (d := d)).comp
      (Measurable.prodMk (measurable_const : Measurable fun _ : CvMIndex d => a) measurable_id)
  exact MemLp.of_bound hmeas.aestronglyMeasurable 1
    (ae_of_all _ fun l => by rw [Real.norm_eq_abs]; exact cvmFeature_abs_le_one l a)

/-- `φ_a` as an honest `Lp ℝ 2 μ` element. -/
noncomputable def cvmFeatureLp (a : Fin d → ℝ) : Lp ℝ (2 : ENNReal) μ :=
  (cvmFeatureMemLp μ a).toLp

theorem cvmFeatureLp_coeFn (a : Fin d → ℝ) :
    (cvmFeatureLp μ a : CvMIndex d → ℝ) =ᵐ[μ] fun l => cvmInd l a - cornerCdf l.1 l.pt :=
  (cvmFeatureMemLp μ a).coeFn_toLp

/-- `cvmPsi μ f a` is exactly the `L²(μ)` inner product of `f` against the feature `φ_a`. -/
theorem cvmPsi_eq_inner (f : Lp ℝ (2 : ENNReal) μ) (a : Fin d → ℝ) :
    cvmPsi μ f a = ⟪cvmFeatureLp μ a, f⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, cvmPsi]
  apply integral_congr_ae
  filter_upwards [cvmFeatureLp_coeFn μ a] with l hl
  rw [hl, RCLike.inner_apply]
  simp [mul_comm]

/-- `‖φ_a‖² ≤ 1`: the feature is bounded by `1` and `μ` is a probability measure. -/
theorem cvmFeatureLp_norm_sq_le_one (a : Fin d → ℝ) : ‖cvmFeatureLp μ a‖ ^ 2 ≤ 1 := by
  have hnorm : ‖cvmFeatureLp μ a‖ ^ 2 = ∫ l, (cvmInd l a - cornerCdf l.1 l.pt) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [cvmFeatureLp_coeFn μ a] with l hl
    rw [hl, RCLike.inner_apply]
    simp [sq]
  rw [hnorm]
  calc ∫ l, (cvmInd l a - cornerCdf l.1 l.pt) ^ 2 ∂μ
      ≤ ∫ _l : CvMIndex d, (1 : ℝ) ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun l => sq_nonneg _))
          (integrable_const 1)
        filter_upwards with l
        calc (cvmInd l a - cornerCdf l.1 l.pt) ^ 2 = |cvmInd l a - cornerCdf l.1 l.pt| ^ 2 := by
              rw [sq_abs]
          _ ≤ 1 ^ 2 := by gcongr; exact cvmFeature_abs_le_one l a
          _ = 1 := one_pow 2
    _ = 1 := by simp

set_option maxHeartbeats 400000 in
/-- **The core estimate.** For every finite `F ⊆ CvMKLIndex μ`, the partial sum of
eigenvalues is bounded by `1`: `λ_i = ⟪Te_i,e_i⟩ = ∫ (cvmPsi μ e_i a)² d(cvmP d)(a)`
(`cvmCovOperator_inner_self_eq_integral_psi_sq`), and pointwise in `a`,
`Σ_{i∈F} (cvmPsi μ e_i a)² = Σ_{i∈F} ⟪e_i, φ_a⟫² ≤ ‖φ_a‖² ≤ 1` by Bessel's inequality
(`Orthonormal.sum_inner_products_le`) applied to the orthonormal family `eigVec μ`. -/
theorem eigVal_finset_sum_le_one (F : Finset (CvMKLIndex μ)) :
    ∑ i ∈ F, eigVal μ i ≤ 1 := by
  have hstep : ∀ i ∈ F, eigVal μ i = ∫ a, (cvmPsi μ (eigVec μ i) a) ^ 2 ∂(cvmP d) := by
    intro i _
    have heig := eigVec_eigenvector_eq μ i
    have hinner : ⟪cvmCovOperator μ (eigVec μ i), eigVec μ i⟫_ℝ = eigVal μ i := by
      rw [heig, inner_smul_left]
      simp [(eigVec_orthonormal μ).1 i]
    rw [← hinner, cvmCovOperator_inner_self_eq_integral_psi_sq]
  calc ∑ i ∈ F, eigVal μ i = ∑ i ∈ F, ∫ a, (cvmPsi μ (eigVec μ i) a) ^ 2 ∂(cvmP d) :=
        Finset.sum_congr rfl hstep
    _ = ∫ a, ∑ i ∈ F, (cvmPsi μ (eigVec μ i) a) ^ 2 ∂(cvmP d) := by
        rw [integral_finsetSum]
        intro i _
        exact (memLp_cvmPsi μ (eigVec μ i)).integrable_sq
    _ ≤ ∫ _a : Fin d → ℝ, (1 : ℝ) ∂(cvmP d) := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall (fun a => Finset.sum_nonneg (fun i _ => sq_nonneg _)))
          (integrable_const 1)
        filter_upwards with a
        calc ∑ i ∈ F, (cvmPsi μ (eigVec μ i) a) ^ 2
            = ∑ i ∈ F, ‖⟪eigVec μ i, cvmFeatureLp μ a⟫_ℝ‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              rw [cvmPsi_eq_inner, real_inner_comm]
              simp [Real.norm_eq_abs, sq_abs]
          _ ≤ ‖cvmFeatureLp μ a‖ ^ 2 := (eigVec_orthonormal μ).sum_inner_products_le _
          _ ≤ 1 := cvmFeatureLp_norm_sq_le_one μ a
    _ = 1 := by simp

/-- Every eigenvalue is nonnegative (WP5 positivity, `cvmCovOperator_eigenvalue_nonneg`). -/
theorem eigVal_nonneg (i : CvMKLIndex μ) : 0 ≤ eigVal μ i := by
  have hvne : eigVec μ i ≠ 0 := by
    have hnorm1 := (eigVec_orthonormal μ).1 i
    intro h
    rw [h, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  have hhas : Module.End.HasEigenvalue
      (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) (eigVal μ i) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (eigVec_eigenvector_eq μ i), hvne⟩
  exact cvmCovOperator_eigenvalue_nonneg μ hhas

/-- **`cvmCovOperator μ` is trace class**: the full flattened spectrum, with
multiplicities, is summable. -/
theorem eigVal_summable : Summable (eigVal μ) :=
  summable_of_sum_le (eigVal_nonneg μ) (eigVal_finset_sum_le_one μ)

/-- The trace is bounded by `1` (not claimed sharp — the exact value `2⁻ᵈ − 3⁻ᵈ` is
WP7 territory). -/
theorem eigVal_tsum_le_one : ∑' i, eigVal μ i ≤ 1 :=
  Real.tsum_le_of_sum_le (eigVal_nonneg μ) (eigVal_finset_sum_le_one μ)

end SteinGate
