/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Parseval: `‖Ĝ‖² = Σ_p Y_p²` almost surely

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6. With
`CvMKLKernelSupport.lean` closing `Ĝ ∈ closure(span{e_p})` almost surely, this file
supplies the missing Hilbert-space ingredient — the KL eigenvectors are total in
`(ker T_d)ᗮ`, not the whole of `Lp ℝ 2 μ`, so mathlib's global `HilbertBasis.mk`
(which needs totality in the *whole* space) does not apply directly to `eigVec μ`. Instead
a `HilbertBasis` is built for the *submodule* `(ker T_d)ᗮ` itself, viewing each `eigVec μ p`
as an element of that submodule; the submodule inherits a complete inner product space
structure automatically (`instOrthogonalCompleteSpace`), and `Subtype.dense_iff` converts
the already-closed ambient closure identity `cvmKLSpan_closure_eq_ker_orthogonal` into the
totality condition the submodule-level `HilbertBasis.mk` needs.

## Route

* `eigVecInV` packages each `eigVec μ p` as an element of `(cvmCovOperator μ).kerᗮ` (it
  lies there since `span{e_p} ⊆ closure(span{e_p}) = (ker T_d)ᗮ`).
* `orthonormal_eigVecInV` transfers orthonormality via `Submodule.coe_inner` (submodule
  inner products are literally ambient inner products of the coercions).
* `span_eigVecInV_dense` transfers the ambient closure identity to totality-in-the-submodule
  via `Subtype.dense_iff` (`Dense t ↔ s ⊆ closure (Subtype.val '' t)`), reducing to the
  image-of-span identity `Submodule.map_span` plus `cvmKLSpan_closure_eq_ker_orthogonal`.
* `cvmKLHilbertBasis` assembles these into a genuine `HilbertBasis` of `(ker T_d)ᗮ`.
* Parseval for elements of the submodule follows from `lp.hasSum_norm` (the defining
  isometry `HilbertBasis.repr` transports the `lp`-norm formula) plus
  `HilbertBasis.repr_apply_apply` identifying the coordinates with inner products —
  exactly mathlib's own route to Fourier-series Parseval (`Mathlib.Analysis.Fourier.AddCircle`).
* The pathwise identity for `Ĝ` then combines this with `CvMKLKernelSupport.
  cvmLimitHatLp_mem_ker_orthogonal_ae`.

## What this closes

* **`cvmKLHilbertBasis`** — a genuine `HilbertBasis (CvMKLIndex μ) ℝ (ker T_d)ᗮ` built from
  the flattened eigenvector family.
* **`norm_sq_eq_tsum_inner_sq_of_mem_ker_orthogonal`** — Parseval's identity for any
  element of `(ker T_d)ᗮ`.
* **`cvmLimitHatLp_norm_sq_eq_tsum_ae`** — **the headline result**: almost surely,
  `‖Ĝ‖² = Σ'_p ⟪Ĝ, e_p⟫² = Σ'_p Y_p²`.

## What remains open

Substituting `Y_p = √λ_p·Z_p` (the normalized coordinates of `CvMKLNormalizedCoordinates.lean`)
to get the weighted-chi-square identity `‖Ĝ‖² = Σ'_p λ_p Z_p²`, with the accompanying
measurability/`L¹` bookkeeping, is `CvMKLWeightedChiSquare.lean` — a separate,
not-yet-started file.
-/
import Mathlib
import SteinGate.CvM.CvMKLKernelSupport

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Classical InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **Each `eigVec μ p` viewed as an element of `(ker T_d)ᗮ`.** Well-defined since
`span{e_p} ⊆ closure(span{e_p}) = (ker T_d)ᗮ`. -/
noncomputable def eigVecInV (p : CvMKLIndex μ) : (cvmCovOperator μ).kerᗮ :=
  ⟨eigVec μ p, by
    rw [← cvmKLSpan_closure_eq_ker_orthogonal]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self p))⟩

@[simp] theorem coe_eigVecInV (p : CvMKLIndex μ) :
    (eigVecInV μ p : Lp ℝ 2 μ) = eigVec μ p := rfl

/-- **Orthonormality transfers to the submodule**, since submodule inner products are
literally ambient inner products of the coercions (`Submodule.coe_inner`). -/
theorem orthonormal_eigVecInV : Orthonormal ℝ (eigVecInV μ) := by
  rw [orthonormal_iff_ite]
  intro p q
  have h := orthonormal_iff_ite.mp (eigVec_orthonormal μ) p q
  rwa [Submodule.coe_inner, coe_eigVecInV, coe_eigVecInV]

/-- **The eigenvector family is total in `(ker T_d)ᗮ`.** Transfers the ambient closure
identity `cvmKLSpan_closure_eq_ker_orthogonal` via `Subtype.dense_iff`. -/
theorem span_eigVecInV_dense :
    (Submodule.span ℝ (Set.range (eigVecInV μ))).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  rw [Subtype.dense_iff]
  show (((cvmCovOperator μ).kerᗮ : Set (Lp ℝ 2 μ))) ⊆
    closure (((↑) : (cvmCovOperator μ).kerᗮ → Lp ℝ 2 μ) ''
      (Submodule.span ℝ (Set.range (eigVecInV μ)) : Set (cvmCovOperator μ).kerᗮ))
  have himg : ((↑) : (cvmCovOperator μ).kerᗮ → Lp ℝ 2 μ) ''
      (Submodule.span ℝ (Set.range (eigVecInV μ)) : Set (cvmCovOperator μ).kerᗮ) =
      (Submodule.span ℝ (Set.range (eigVec μ)) : Set (Lp ℝ 2 μ)) := by
    show ⇑((cvmCovOperator μ).kerᗮ.subtype) ''
      (Submodule.span ℝ (Set.range (eigVecInV μ)) : Set (cvmCovOperator μ).kerᗮ) = _
    rw [← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
    congr 1
  rw [himg, ← Submodule.topologicalClosure_coe, cvmKLSpan_closure_eq_ker_orthogonal]

/-- **The genuine `HilbertBasis` of `(ker T_d)ᗮ`.** -/
noncomputable def cvmKLHilbertBasis :
    HilbertBasis (CvMKLIndex μ) ℝ (cvmCovOperator μ).kerᗮ :=
  HilbertBasis.mk (orthonormal_eigVecInV μ) (span_eigVecInV_dense μ).ge

@[simp] theorem coe_cvmKLHilbertBasis (p : CvMKLIndex μ) :
    (cvmKLHilbertBasis μ p : Lp ℝ 2 μ) = eigVec μ p := by
  show (HilbertBasis.mk (orthonormal_eigVecInV μ) (span_eigVecInV_dense μ).ge p : Lp ℝ 2 μ) = _
  rw [HilbertBasis.coe_mk]
  exact coe_eigVecInV μ p

/-- **Parseval's identity within `(ker T_d)ᗮ`.** For any `xV : (ker T_d)ᗮ`, `‖xV‖² = Σ'_p
⟪xV, e_p⟫²`. -/
theorem norm_sq_eq_tsum_inner_sq_of_mem_ker_orthogonal
    (xV : (cvmCovOperator μ).kerᗮ) :
    ‖(xV : Lp ℝ 2 μ)‖ ^ 2 = ∑' p : CvMKLIndex μ, ⟪(xV : Lp ℝ 2 μ), eigVec μ p⟫_ℝ ^ 2 := by
  set b := cvmKLHilbertBasis μ with hbdef
  have hnorm : HasSum (fun p => ‖b.repr xV p‖ ^ (2 : ℝ)) (‖b.repr xV‖ ^ (2 : ℝ)) :=
    lp.hasSum_norm (by norm_num) (b.repr xV)
  have e1 : ∀ p : CvMKLIndex μ, ‖b.repr xV p‖ ^ (2 : ℝ) = ‖b.repr xV p‖ ^ (2 : ℕ) := by
    intro p; rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : ‖b.repr xV‖ ^ (2 : ℝ) = ‖xV‖ ^ (2 : ℕ) := by
    rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_map]
  rw [funext e1, e2] at hnorm
  have hcoord : ∀ p, ‖b.repr xV p‖ ^ (2 : ℕ) = ⟪(xV : Lp ℝ 2 μ), eigVec μ p⟫_ℝ ^ 2 := by
    intro p
    rw [b.repr_apply_apply xV p, Submodule.coe_inner, coe_cvmKLHilbertBasis, real_inner_comm,
      Real.norm_eq_abs, sq_abs]
  rw [funext hcoord] at hnorm
  exact hnorm.tsum_eq.symm

/-- **Summability companion to Parseval.** For any `xV : (ker T_d)ᗮ`, the family
`⟪xV, e_p⟫²` is genuinely `Summable` (not just possessing a well-defined `tsum` value) —
extracted from the same `HasSum` fact `norm_sq_eq_tsum_inner_sq_of_mem_ker_orthogonal`
consumes via `.tsum_eq`. -/
theorem summable_inner_sq_of_mem_ker_orthogonal (xV : (cvmCovOperator μ).kerᗮ) :
    Summable (fun p : CvMKLIndex μ => ⟪(xV : Lp ℝ 2 μ), eigVec μ p⟫_ℝ ^ 2) := by
  set b := cvmKLHilbertBasis μ with hbdef
  have hnorm : HasSum (fun p => ‖b.repr xV p‖ ^ (2 : ℝ)) (‖b.repr xV‖ ^ (2 : ℝ)) :=
    lp.hasSum_norm (by norm_num) (b.repr xV)
  have e1 : ∀ p : CvMKLIndex μ, ‖b.repr xV p‖ ^ (2 : ℝ) = ‖b.repr xV p‖ ^ (2 : ℕ) := by
    intro p; rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : ‖b.repr xV‖ ^ (2 : ℝ) = ‖xV‖ ^ (2 : ℕ) := by
    rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_map]
  rw [funext e1, e2] at hnorm
  have hcoord : ∀ p, ‖b.repr xV p‖ ^ (2 : ℕ) = ⟪(xV : Lp ℝ 2 μ), eigVec μ p⟫_ℝ ^ 2 := by
    intro p
    rw [b.repr_apply_apply xV p, Submodule.coe_inner, coe_cvmKLHilbertBasis, real_inner_comm,
      Real.norm_eq_abs, sq_abs]
  rw [funext hcoord] at hnorm
  exact hnorm.summable

/-- **The headline result: `‖Ĝ‖² = Σ'_p Y_p²` almost surely.** Combines
`norm_sq_eq_tsum_inner_sq_of_mem_ker_orthogonal` with `CvMKLKernelSupport.
cvmLimitHatLp_mem_ker_orthogonal_ae`. -/
theorem cvmLimitHatLp_norm_sq_eq_tsum_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d),
      ‖cvmLimitHatLp μ ω‖ ^ 2 = ∑' p : CvMKLIndex μ, cvmLimitHatKLCoord μ p ω ^ 2 := by
  filter_upwards [cvmLimitHatLp_mem_ker_orthogonal_ae μ (hd := hd)] with ω hω
  have := norm_sq_eq_tsum_inner_sq_of_mem_ker_orthogonal μ ⟨cvmLimitHatLp μ ω, hω⟩
  simpa [cvmLimitHatKLCoord] using this

/-- **`Y_p² := ⟪Ĝ, e_p⟫²` is `Summable`, almost surely.** -/
theorem summable_cvmLimitHatKLCoord_sq_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d),
      Summable (fun p : CvMKLIndex μ => cvmLimitHatKLCoord μ p ω ^ 2) := by
  filter_upwards [cvmLimitHatLp_mem_ker_orthogonal_ae μ (hd := hd)] with ω hω
  have := summable_inner_sq_of_mem_ker_orthogonal μ ⟨cvmLimitHatLp μ ω, hω⟩
  simpa [cvmLimitHatKLCoord] using this

end SteinGate
