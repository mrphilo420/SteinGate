/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P15: the sine span, its failure to be invariant, and the ambient secular pole

`CvMEvenBlockIdentification.lean` identified the compression of the uncentered `d = 1` CvM
operator to the orthonormal system `{e_k : k ≥ 1} ∪ {1}` and proved the secular block has the
odd eigenvalues. This module takes the next two steps.

## 1. The sine span in `L²(ν₁)`

Write `S = closure (span {e_k : k ≥ 1})` inside `L²(cvmIndexMeasure 1)`. Unconditionally:

* `cvmCovOperator_mem_sineSpan` / `cvmCovOperator_maps_closure_sineSpan` — the **centred**
  CvM operator preserves the sine span (it acts as `λ_k` on each `e_k`).
* `oneLp_notMem_closure_sineSpan` — the constant `1` is *not* in `S`.
* `cornerCdfLp_notMem_closure_sineSpan` — the corner CDF `p` is *not* in `S` (its component
  along `1` is `1/2 ≠ 0`).
* `not_invariant_sineSpan` — consequently the **uncentered** operator `T₁ + p⊗p` does *not*
  preserve `S`: `T e_2 = λ_2 e_2 + m_2 p` and `m_2 ≠ 0`. This is the exact reason the ambient
  reduction needs the constant direction, and it corrects the naive hope that
  `closure (span {e_k})` alone is invariant.

## 2. The conditional ambient reduction

`SineSpanDense` is the single missing analytic input:
`p − (1/2)·1 ∈ S`. Assuming it, `closure (span ({e_k} ∪ {1}))` is `(T₁ + p⊗p)`-invariant
(`invariant_of_sineSpanDense`), and `p` lies in it. Sine-basis completeness
(`{√2 sin(kπx)}` a Hilbert basis of `L²(0,1)`) is the classical statement that implies
`SineSpanDense`; it is *not* proved here and is isolated as the exact remaining hypothesis.

## 3. The ambient secular function and the extra pole

The block `diag(λ_k ⊕ 0) + W Wᵀ` with `W = (m_k, 1/2)` has secular function
`ambientSecular μ = 1 − Σ_k m_k²/(μ − λ_k) − 1/(4μ) = secularFunction μ − 1/(4μ)`
(`ambientSecular_eq`). Hence the odd eigenvalues `λ_{2p+1}`, which *are* roots of
`secularFunction`, are **not** roots of the ambient secular function
(`ambientSecular_odd_ne_zero`): the paper's even-only secular function is not the ambient one,
exactly as the numerical check suggested. Conditionally on a root `μ` off the diagonal
spectrum, `ambientBlock_eigenvector` exhibits the explicit eigenvector
`(m_k/(μ − λ_k), 1/(2μ))` of the block, including the `1/(2μ)` corner-mean coordinate.

## Roadmap

- ✔ `memLp_modeFun`, `modeLp`, `oneLp`, `cornerCdfLp` — `L²(ν₁)` vectors.
- ✔ `inner_modeLp_modeLp`, `inner_oneLp_oneLp`, `inner_modeLp_oneLp`,
  `inner_cornerCdfLp_oneLp`, `inner_cornerCdfLp_modeLp` — the orthonormal family.
- ✔ `cvmCovOperator_modeLp` — the `L²` eigen-identity.
- ✔ `sineSpan`, `cvmCovOperator_mem_sineSpan`, `cvmCovOperator_maps_closure_sineSpan`.
- ✔ `oneLp_notMem_closure_sineSpan`, `cornerCdfLp_notMem_closure_sineSpan`,
  `not_invariant_sineSpan` — the unconditional failure of sine-span invariance.
- ✔ `SineSpanDense`, `cornerCdfLp_mem_closure_augmentedSpan`, `invariant_of_sineSpanDense`.
- ✔ `constProjection`, `sineSpanDense_iff` — `SineSpanDense` is *equivalent* to
  `p ∈ closure (span ({e_k} ∪ {1}))`, so the missing analytic input is exactly the invariant
  carrier membership.
- ✔ `ambientSecular`, `ambientSecular_eq`, `ambientSecular_odd_ne_zero` — the extra pole.
- ✔ `ambientBlock_eigenvector` — the explicit eigenvector at an ambient secular root.
- ⏳ the sine-basis completeness itself (`SineSpanDense`), and the `d ≥ 2` tensor assembly.
-/
import Mathlib
import SteinGate.CvM.CvMEvenBlockIdentification
import SteinGate.CvM.CvMCovOperatorSelfAdjoint
import SteinGate.CvM.CvMSecularL2Lift

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace

/-- The `L²` space of the `d = 1` CvM index, with the corner-uniform measure. -/
abbrev CvmL2 : Type := Lp ℝ (2 : ENNReal) (cvmIndexMeasure 1)

variable {k j : ℕ}

/-! ### `L²` vectors from the continuous representatives -/

lemma memLp_modeFun (k : ℕ) : MemLp (modeFun k) 2 (cvmIndexMeasure 1) :=
  (continuous_modeFun k).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace (modeFun k))

lemma memLp_one : MemLp (fun _ : CvMIndex 1 => (1 : ℝ)) 2 (cvmIndexMeasure 1) :=
  continuous_const.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma memLp_cornerCdfFun : MemLp cornerCdfFun 2 (cvmIndexMeasure 1) :=
  continuous_cornerCdfFun.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace cornerCdfFun)

/-- The `k`-th sine mode as an `L²` vector. -/
noncomputable def modeLp (k : ℕ) : CvmL2 :=
  (memLp_modeFun k).toLp (modeFun k)

/-- The constant unit vector in `L²(ν₁)`. -/
noncomputable def oneLp : CvmL2 :=
  memLp_one.toLp (fun _ : CvMIndex 1 => (1 : ℝ))

/-- The corner CDF as an `L²` vector. -/
noncomputable def cornerCdfLp : CvmL2 :=
  memLp_cornerCdfFun.toLp cornerCdfFun

lemma modeLp_coe (k : ℕ) :
    (⇑(modeLp k) : CvMIndex 1 → ℝ) =ᵐ[cvmIndexMeasure 1] modeFun k := by
  change (⇑((memLp_modeFun k).toLp (modeFun k)) : CvMIndex 1 → ℝ) =ᵐ[cvmIndexMeasure 1]
    modeFun k
  exact (memLp_modeFun k).coeFn_toLp

lemma oneLp_coe :
    (⇑(oneLp : CvmL2) : CvMIndex 1 → ℝ) =ᵐ[cvmIndexMeasure 1]
      fun _ => (1 : ℝ) := by
  change (⇑(memLp_one.toLp (fun _ : CvMIndex 1 => (1 : ℝ))) : CvMIndex 1 → ℝ)
    =ᵐ[cvmIndexMeasure 1] fun _ => (1 : ℝ)
  exact memLp_one.coeFn_toLp

lemma cornerCdfLp_coe :
    (⇑(cornerCdfLp : CvmL2) : CvMIndex 1 → ℝ) =ᵐ[cvmIndexMeasure 1] cornerCdfFun := by
  change (⇑(memLp_cornerCdfFun.toLp cornerCdfFun) : CvMIndex 1 → ℝ)
    =ᵐ[cvmIndexMeasure 1] cornerCdfFun
  exact memLp_cornerCdfFun.coeFn_toLp

/-! ### Inner products of the family `{e_k} ∪ {1}` -/

/-- The `L²` inner product of `f` and `g` is the integral of the pointwise real product. -/
lemma inner_eq_integral (f g : CvmL2) :
    ⟪f, g⟫_ℝ = ∫ l : CvMIndex 1, (⇑g) l * (⇑f) l ∂(cvmIndexMeasure 1) := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]

/-- **Sine orthonormality in `L²`.** -/
lemma inner_modeLp_modeLp (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ⟪modeLp j, modeLp k⟫_ℝ = if j = k then 1 else 0 := by
  rw [inner_eq_integral]
  have hae : (fun l : CvMIndex 1 => (⇑(modeLp k)) l * (⇑(modeLp j)) l)
      =ᵐ[cvmIndexMeasure 1] fun l => modeFun k l * modeFun j l := by
    filter_upwards [modeLp_coe k, modeLp_coe j] with l hk' hj'
    rw [hk', hj']
  rw [MeasureTheory.integral_congr_ae hae]
  rw [show (∫ l : CvMIndex 1, modeFun k l * modeFun j l ∂(cvmIndexMeasure 1))
      = ∫ l : CvMIndex 1, modeFun j l * modeFun k l ∂(cvmIndexMeasure 1) from by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with l
    ring]
  exact integral_modeFun_mul_modeFun j k hj hk

/-- The constant is a unit vector. -/
lemma inner_oneLp_oneLp : ⟪(oneLp : CvmL2), oneLp⟫_ℝ = 1 := by
  rw [inner_eq_integral]
  have hae : (fun l : CvMIndex 1 => (⇑(oneLp : CvmL2)) l * (⇑(oneLp : CvmL2)) l)
      =ᵐ[cvmIndexMeasure 1] fun _ => (1 : ℝ) := by
    filter_upwards [oneLp_coe] with l hl
    rw [hl]
    norm_num
  rw [MeasureTheory.integral_congr_ae hae]
  exact integral_one_cvmIndex

/-- The constant is orthogonal to every sine mode. -/
lemma inner_modeLp_oneLp (k : ℕ) : ⟪modeLp k, (oneLp : CvmL2)⟫_ℝ = 0 := by
  rw [inner_eq_integral]
  have hae : (fun l : CvMIndex 1 => (⇑(oneLp : CvmL2)) l * (⇑(modeLp k)) l)
      =ᵐ[cvmIndexMeasure 1] fun l => modeFun k l := by
    filter_upwards [oneLp_coe, modeLp_coe k] with l h1 h2
    rw [h1, h2]
    ring
  rw [MeasureTheory.integral_congr_ae hae]
  exact integral_modeFun_zero k

/-- The corner CDF pairs with the constant to `1/2`. -/
lemma inner_cornerCdfLp_oneLp : ⟪cornerCdfLp, (oneLp : CvmL2)⟫_ℝ = 1 / 2 := by
  rw [inner_eq_integral]
  have hae : (fun l : CvMIndex 1 => (⇑(oneLp : CvmL2)) l * (⇑cornerCdfLp) l)
      =ᵐ[cvmIndexMeasure 1] cornerCdfFun := by
    filter_upwards [oneLp_coe, cornerCdfLp_coe] with l h1 h2
    rw [h1, h2]
    ring
  rw [MeasureTheory.integral_congr_ae hae]
  exact integral_cornerCdfFun

/-- The corner CDF's sine moments are the cross-moments. -/
lemma inner_cornerCdfLp_modeLp (k : ℕ) :
    ⟪cornerCdfLp, modeLp k⟫_ℝ = crossMoment k := by
  rw [inner_eq_integral]
  have hae : (fun l : CvMIndex 1 => (⇑(modeLp k)) l * (⇑cornerCdfLp) l)
      =ᵐ[cvmIndexMeasure 1] fun l => cornerCdfFun l * modeFun k l := by
    filter_upwards [modeLp_coe k, cornerCdfLp_coe] with l h1 h2
    rw [h1, h2]
    ring
  rw [MeasureTheory.integral_congr_ae hae]
  exact (crossMoment_eq_integral_modeFun k).symm

/-! ### The `L²` eigenvalue identity -/

/-- **The centred CvM operator acts on `L²` sine modes by `λ_k`.** -/
theorem cvmCovOperator_modeLp (k : ℕ) (hk : 1 ≤ k) :
    cvmCovOperator (cvmIndexMeasure 1) (modeLp k) = lambda1 k • modeLp k := by
  rw [cvmCovOperator_apply]
  unfold cvmCovOperatorToFun
  have hfun : cvmIntegralOperator (cvmIndexMeasure 1) (⇑(modeLp k)) = lambda1 k • modeFun k := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
    unfold cvmIntegralOperator
    rw [show (∫ l, CvMCov j l * (⇑(modeLp k)) l ∂(cvmIndexMeasure 1))
        = ∫ l, CvMCov j l * modeFun k l ∂(cvmIndexMeasure 1) from by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [modeLp_coe k] with l hl
      rw [hl]]
    exact cvmIntegralOperator_modeFun k hk j
  have hsmul : MemLp (lambda1 k • modeFun k) 2 (cvmIndexMeasure 1) :=
    (memLp_modeFun k).const_smul (lambda1 k)
  calc (memLp_cvmIntegralOperator (cvmIndexMeasure 1) (Lp.aestronglyMeasurable (modeLp k))
          (integrable_of_Lp2 (cvmIndexMeasure 1) (modeLp k))).toLp
        (cvmIntegralOperator (cvmIndexMeasure 1) (⇑(modeLp k)))
      = hsmul.toLp (lambda1 k • modeFun k) :=
        MemLp.toLp_congr _ hsmul (Filter.EventuallyEq.of_eq hfun)
    _ = lambda1 k • (memLp_modeFun k).toLp (modeFun k) := MemLp.toLp_const_smul _ _
    _ = lambda1 k • modeLp k := by rw [modeLp]

/-! ### The sine span and its invariance properties -/

/-- The sine span: the closed real span of the positive modes `e_k`, `k ≥ 1`. -/
noncomputable def sineSpan : Submodule ℝ CvmL2 :=
  Submodule.span ℝ (Set.range fun k : ℕ => modeLp (k + 1))

/-- The centred operator preserves the unclosed sine span. -/
theorem cvmCovOperator_mem_sineSpan {x : CvmL2} (hx : x ∈ sineSpan) :
    cvmCovOperator (cvmIndexMeasure 1) x ∈ sineSpan := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [cvmCovOperator_modeLp (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
      rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul a x hx ih =>
      rw [map_smul]; exact Submodule.smul_mem _ a ih

/-- The centred operator preserves the **closed** sine span. -/
theorem cvmCovOperator_maps_closure_sineSpan {x : CvmL2}
    (hx : x ∈ sineSpan.topologicalClosure) :
    cvmCovOperator (cvmIndexMeasure 1) x ∈ sineSpan.topologicalClosure := by
  have hmap : Set.MapsTo (cvmCovOperator (cvmIndexMeasure 1)) (sineSpan : Set CvmL2)
      (sineSpan : Set CvmL2) := fun x hx => cvmCovOperator_mem_sineSpan hx
  exact hmap.closure (cvmCovOperator (cvmIndexMeasure 1)).continuous hx

/-- The constant is orthogonal to the unclosed sine span. -/
lemma inner_oneLp_eq_zero_of_mem_sineSpan {x : CvmL2} (hx : x ∈ sineSpan) :
    ⟪(oneLp : CvmL2), x⟫_ℝ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [real_inner_comm]
      exact inner_modeLp_oneLp (k + 1)
  | zero => simp
  | add x y hx hy ihx ihy =>
      rw [inner_add_right, ihx, ihy, add_zero]
  | smul a x hx ih =>
      rw [inner_smul_right, ih, mul_zero]

/-- The constant is orthogonal to the **closed** sine span (continuity of the inner product). -/
lemma inner_oneLp_eq_zero_of_mem_closure_sineSpan {x : CvmL2}
    (hx : x ∈ sineSpan.topologicalClosure) : ⟪(oneLp : CvmL2), x⟫_ℝ = 0 := by
  have hcont : Continuous fun x : CvmL2 => ⟪(oneLp : CvmL2), x⟫_ℝ :=
    continuous_const.inner continuous_id
  have hcl : IsClosed {x : CvmL2 | ⟪(oneLp : CvmL2), x⟫_ℝ = 0} :=
    isClosed_eq hcont continuous_const
  exact hcl.closure_subset_iff.mpr
    (fun x hx => inner_oneLp_eq_zero_of_mem_sineSpan hx) hx

/-- **The constant is not in the closed sine span.** -/
theorem oneLp_notMem_closure_sineSpan : (oneLp : CvmL2) ∉ sineSpan.topologicalClosure := by
  intro h
  have h0 := inner_oneLp_eq_zero_of_mem_closure_sineSpan h
  have h1 : ⟪(oneLp : CvmL2), oneLp⟫_ℝ = 1 := inner_oneLp_oneLp
  rw [h1] at h0
  exact one_ne_zero h0

/-- **The corner CDF is not in the closed sine span.** Its constant component is `1/2`. -/
theorem cornerCdfLp_notMem_closure_sineSpan :
    cornerCdfLp ∉ sineSpan.topologicalClosure := by
  intro h
  have h0 := inner_oneLp_eq_zero_of_mem_closure_sineSpan h
  have h1 : ⟪(oneLp : CvmL2), cornerCdfLp⟫_ℝ = 1 / 2 := by
    rw [real_inner_comm]
    exact inner_cornerCdfLp_oneLp
  rw [h1] at h0
  norm_num at h0

/-- `crossMoment 2` is nonzero (`−√2/(2π)`); this is the even mode that witnesses the
failure of sine-span invariance. -/
lemma crossMoment_two_ne_zero : crossMoment 2 ≠ 0 := by
  rw [crossMoment_even_closed_form (by norm_num) ⟨1, by ring⟩]
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hden : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact div_ne_zero (neg_ne_zero.mpr hsqrt) hden

/-- **The uncentered operator does not preserve the sine span.** This is the exact
obstruction: `T e_2 = λ_2 e_2 + m_2 p` with `m_2 ≠ 0` and `p ∉ sineSpan`. -/
theorem not_invariant_sineSpan :
    ∃ x ∈ sineSpan, (cvmCovOperator (cvmIndexMeasure 1) +
      InnerProductSpace.rankOne ℝ (cornerCdfLp : CvmL2) cornerCdfLp) x ∉ sineSpan := by
  refine ⟨modeLp 2, Submodule.subset_span ⟨1, rfl⟩, ?_⟩
  have hT : (cvmCovOperator (cvmIndexMeasure 1) +
      InnerProductSpace.rankOne ℝ (cornerCdfLp : CvmL2) cornerCdfLp) (modeLp 2)
      = lambda1 2 • modeLp 2 + crossMoment 2 • cornerCdfLp := by
    rw [add_apply, cvmCovOperator_modeLp 2 (by norm_num),
      InnerProductSpace.rankOne_apply, inner_cornerCdfLp_modeLp]
  intro hmem
  rw [hT] at hmem
  have he : modeLp 2 ∈ sineSpan := Submodule.subset_span ⟨1, rfl⟩
  have hsub : (lambda1 2 • modeLp 2 + crossMoment 2 • cornerCdfLp) - lambda1 2 • modeLp 2
      ∈ sineSpan := Submodule.sub_mem _ hmem (Submodule.smul_mem _ _ he)
  rw [add_sub_cancel_left] at hsub
  have hp : cornerCdfLp ∈ sineSpan := by
    have h2 := Submodule.smul_mem _ ((crossMoment 2)⁻¹) hsub
    rwa [smul_smul, inv_mul_cancel₀ crossMoment_two_ne_zero, one_smul] at h2
  exact cornerCdfLp_notMem_closure_sineSpan (Submodule.le_topologicalClosure _ hp)

/-! ### The augmented span and the conditional ambient reduction -/

/-- The span of the sine modes together with the constant: the natural carrier of the ambient
`d = 1` reduction. -/
noncomputable def augmentedSpan : Submodule ℝ CvmL2 :=
  Submodule.span ℝ (Set.range (fun k : ℕ => modeLp (k + 1)) ∪ {(oneLp : CvmL2)})

lemma sineSpan_le_augmentedSpan : sineSpan ≤ augmentedSpan := by
  apply Submodule.span_mono
  intro x hx
  exact Set.mem_union_left _ hx

/-- **The exact missing analytic input.** The corner CDF, minus its constant component, lies
in the closed sine span. This is equivalent to the completeness of `{√2 sin(kπx) : k ≥ 1}` in
`L²(0,1)` (sine-basis completeness); it is isolated here as a hypothesis. -/
def SineSpanDense : Prop :=
  cornerCdfLp - (1 / 2 : ℝ) • (oneLp : CvmL2) ∈ sineSpan.topologicalClosure

/-- Assuming `SineSpanDense`, the corner CDF belongs to the closed augmented span. -/
theorem cornerCdfLp_mem_closure_augmentedSpan (h : SineSpanDense) :
    cornerCdfLp ∈ augmentedSpan.topologicalClosure := by
  have h1 : cornerCdfLp - (1 / 2 : ℝ) • (oneLp : CvmL2) ∈ augmentedSpan.topologicalClosure :=
    (Submodule.topologicalClosure_mono sineSpan_le_augmentedSpan) h
  have h2 : (1 / 2 : ℝ) • (oneLp : CvmL2) ∈ augmentedSpan.topologicalClosure :=
    (Submodule.le_topologicalClosure augmentedSpan)
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_right _ (by simp))))
  have hsum := Submodule.add_mem _ h1 h2
  simpa [sub_add_cancel] using hsum

/-- **The centred operator annihilates the constant** in `L²`. -/
theorem cvmCovOperator_oneLp :
    cvmCovOperator (cvmIndexMeasure 1) (oneLp : CvmL2) = 0 := by
  apply Lp.ext
  rw [cvmCovOperator_apply]
  refine (memLp_cvmIntegralOperator (cvmIndexMeasure 1) (Lp.aestronglyMeasurable (oneLp : CvmL2))
    (integrable_of_Lp2 (cvmIndexMeasure 1) (oneLp : CvmL2))).coeFn_toLp.trans ?_
  filter_upwards with j
  rw [cvmIntegralOperator]
  have hcongr : (∫ l, CvMCov j l * (⇑(oneLp : CvmL2)) l ∂(cvmIndexMeasure 1))
      = ∫ l, CvMCov j l * (1 : ℝ) ∂(cvmIndexMeasure 1) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [oneLp_coe] with l hl
    rw [hl]
  rw [hcongr]
  have hzero := cvmIntegralOperator_cornerMean (φ := fun _ => (1 : ℝ)) continuous_const j
  simpa [cvmIntegralOperator] using hzero

/-- The uncentered operator `T₁ + p⊗p` as a continuous linear map on `L²`. -/
noncomputable def crossOperator : CvmL2 →L[ℝ] CvmL2 :=
  cvmCovOperator (cvmIndexMeasure 1) +
    InnerProductSpace.rankOne ℝ (cornerCdfLp : CvmL2) cornerCdfLp

/-- The uncentered operator preserves the unclosed augmented span. -/
theorem crossOperator_mem_augmentedSpan (h : SineSpanDense) {x : CvmL2}
    (hx : x ∈ augmentedSpan) : crossOperator x ∈ augmentedSpan.topologicalClosure := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with hx | hx
      · obtain ⟨k, rfl⟩ := hx
        have hmem : crossOperator (modeLp (k + 1))
            = lambda1 (k + 1) • modeLp (k + 1) + crossMoment (k + 1) • cornerCdfLp := by
          rw [crossOperator, add_apply, cvmCovOperator_modeLp (k + 1) (Nat.succ_le_succ (Nat.zero_le k)),
            InnerProductSpace.rankOne_apply, inner_cornerCdfLp_modeLp]
        rw [hmem]
        exact Submodule.add_mem augmentedSpan.topologicalClosure
          (Submodule.smul_mem augmentedSpan.topologicalClosure _
            ((Submodule.le_topologicalClosure augmentedSpan)
              (Submodule.subset_span (Set.mem_union_left _
                (Set.mem_range_self (f := fun k : ℕ => modeLp (k + 1)) k)))))
          (Submodule.smul_mem augmentedSpan.topologicalClosure _
            (cornerCdfLp_mem_closure_augmentedSpan h))
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have hmem : crossOperator (oneLp : CvmL2) = (1 / 2 : ℝ) • cornerCdfLp := by
          rw [crossOperator, add_apply, cvmCovOperator_oneLp, zero_add,
            InnerProductSpace.rankOne_apply, inner_cornerCdfLp_oneLp]
        rw [hmem]
        exact Submodule.smul_mem augmentedSpan.topologicalClosure _
          (cornerCdfLp_mem_closure_augmentedSpan h)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul a x hx ih => rw [map_smul]; exact Submodule.smul_mem _ a ih

/-- **Conditional ambient invariance.** Assuming the sine-basis density, the uncentered
operator preserves the closed augmented span `closure (span ({e_k} ∪ {1}))`. -/
theorem invariant_of_sineSpanDense (h : SineSpanDense) {x : CvmL2}
    (hx : x ∈ augmentedSpan.topologicalClosure) :
    crossOperator x ∈ augmentedSpan.topologicalClosure := by
  have hmap : Set.MapsTo crossOperator (augmentedSpan : Set CvmL2)
      (augmentedSpan.topologicalClosure : Set CvmL2) :=
    fun x hx => crossOperator_mem_augmentedSpan h hx
  have hclosed : IsClosed (augmentedSpan.topologicalClosure : Set CvmL2) := by
    rw [Submodule.topologicalClosure]
    exact isClosed_closure
  have h := hmap.closure crossOperator.continuous hx
  rwa [hclosed.closure_eq] at h

/-! ### The ambient secular function and the extra corner-mean pole -/

/-- **The ambient secular function of the block `diag(λ_k ⊕ 0) + W Wᵀ`, `W = (m_k, 1/2)`.**
It is the paper's `secularFunction` plus the corner-mean pole. -/
noncomputable def ambientSecular (μ : ℝ) : ℝ :=
  1 - (∑' k : ℕ, (crossMoment k) ^ 2 / (μ - lambda1 k)) - 1 / (4 * μ)

/-- **The extra pole.** `ambientSecular μ = secularFunction μ − 1/(4μ)`. -/
theorem ambientSecular_eq (μ : ℝ) :
    ambientSecular μ = secularFunction μ - 1 / (4 * μ) := by
  unfold ambientSecular secularFunction
  ring

/-- **The odd eigenvalues are not ambient secular roots.** This is the precise sense in which
the paper's even-only secular function is not the ambient one. -/
theorem ambientSecular_odd_ne_zero (p : ℕ) :
    ambientSecular (lambda1 (2 * p + 1)) ≠ 0 := by
  rw [ambientSecular_eq, secularFunction_odd_root p, zero_sub]
  have hpos : (0 : ℝ) < lambda1 (2 * p + 1) := lambda1_pos (by omega)
  exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (by positivity))

/-- `m_k²` is summable: the odd terms vanish and the even terms are `2λ_k`. -/
lemma summable_crossMoment_sq : Summable (fun k : ℕ => (crossMoment k) ^ 2) := by
  have hinj : Function.Injective (fun r : ℕ => 2 * (r + 1)) := by
    intro a b h
    simp only at h
    omega
  have hvanish : ∀ j ∉ Set.range (fun r : ℕ => 2 * (r + 1)), (crossMoment j) ^ 2 = 0 := by
    intro j hj
    rcases Nat.even_or_odd j with he | ho
    · obtain ⟨m, hm⟩ := he
      have hm0 : m = 0 := by
        by_contra h
        apply hj
        refine ⟨m - 1, ?_⟩
        show 2 * ((m - 1) + 1) = j
        omega
      subst hm0
      rw [show j = 0 by omega, crossMoment_zero]
      simp
    · rw [crossMoment_eq_zero_of_odd ho.pos ho]
      simp
  have hcomp : Summable ((fun k : ℕ => (crossMoment k) ^ 2) ∘ (fun r : ℕ => 2 * (r + 1))) := by
    have hfun : ((fun k : ℕ => (crossMoment k) ^ 2) ∘ (fun r : ℕ => 2 * (r + 1)))
        = fun r : ℕ => 2 * evenDiag r := by
      funext r
      rw [Function.comp_apply]
      change (evenW r) ^ 2 = 2 * evenDiag r
      rw [evenW_sq]
    rw [hfun]
    exact summable_evenDiag.mul_left 2
  exact (hinj.summable_iff hvanish).mp hcomp

/-- **The explicit ambient eigenvector at a secular root.** If `μ ≠ 0` is off the diagonal
spectrum and solves `1 − Σ_k m_k²/(μ−λ_k) − 1/(4μ) = 0`, then the vector
`x_k = m_k/(μ − λ_k)`, `x_∞ = 1/(2μ)` has square-summable sine part and satisfies the ambient
block eigen-equations with total `S = Σ_k m_k x_k + x_∞/2 = 1`. -/
theorem ambientBlock_eigenvector (μ : ℝ) (hμ0 : μ ≠ 0)
    (hμ : μ ∉ closure (Set.range lambda1)) (hsec : ambientSecular μ = 0) :
    (∑' k : ℕ, (crossMoment k) ^ 2 / (μ - lambda1 k) + 1 / (4 * μ) = 1) ∧
    Summable (fun k : ℕ => (crossMoment k / (μ - lambda1 k)) ^ 2) ∧
    (∀ k : ℕ, lambda1 k * (crossMoment k / (μ - lambda1 k)) + crossMoment k
      = μ * (crossMoment k / (μ - lambda1 k))) ∧
    ((1 / 2 : ℝ) * 1 = μ * (1 / (2 * μ))) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_abs_sub_range (ι := ℕ) (a := lambda1) hμ
  have hne : ∀ k : ℕ, μ - lambda1 k ≠ 0 := by
    intro k h
    exact hμ (subset_closure ⟨k, (sub_eq_zero.mp h).symm⟩)
  have hS : ∑' k : ℕ, (crossMoment k) ^ 2 / (μ - lambda1 k) = 1 - 1 / (4 * μ) := by
    have := hsec
    unfold ambientSecular at this
    linarith
  refine ⟨by rw [hS]; ring, ?_, ?_, ?_⟩
  · have hbound : ∀ k : ℕ, (crossMoment k / (μ - lambda1 k)) ^ 2
        ≤ (1 / δ ^ 2) * (crossMoment k) ^ 2 := by
      intro k
      have hsq : δ ^ 2 ≤ (μ - lambda1 k) ^ 2 := by
        have h := hsep k
        rw [abs_sub_comm] at h
        calc δ ^ 2 ≤ |μ - lambda1 k| ^ 2 := pow_le_pow_left₀ hδ.le h 2
          _ = (μ - lambda1 k) ^ 2 := sq_abs _
      calc (crossMoment k / (μ - lambda1 k)) ^ 2
          = (crossMoment k) ^ 2 / (μ - lambda1 k) ^ 2 := by rw [div_pow]
        _ ≤ (crossMoment k) ^ 2 / δ ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq
        _ = (1 / δ ^ 2) * (crossMoment k) ^ 2 := by ring
    exact Summable.of_nonneg_of_le (fun k => sq_nonneg _) hbound
      (summable_crossMoment_sq.mul_left (1 / δ ^ 2))
  · intro k
    have hk : μ - lambda1 k ≠ 0 := hne k
    apply mul_right_cancel₀ hk
    field_simp
    ring
  · field_simp

/-- **The uncentered operator does not preserve the closed sine span either.** -/
theorem closure_not_invariant_sineSpan :
    ∃ x ∈ sineSpan.topologicalClosure, crossOperator x ∉ sineSpan.topologicalClosure := by
  refine ⟨modeLp 2, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, rfl⟩), ?_⟩
  have hT : crossOperator (modeLp 2)
      = lambda1 2 • modeLp 2 + crossMoment 2 • cornerCdfLp := by
    rw [crossOperator, add_apply, cvmCovOperator_modeLp 2 (by norm_num),
      InnerProductSpace.rankOne_apply, inner_cornerCdfLp_modeLp]
  intro hmem
  rw [hT] at hmem
  have he : modeLp 2 ∈ sineSpan.topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, rfl⟩)
  have hsub : (lambda1 2 • modeLp 2 + crossMoment 2 • cornerCdfLp) - lambda1 2 • modeLp 2
      ∈ sineSpan.topologicalClosure :=
    Submodule.sub_mem _ hmem (Submodule.smul_mem _ _ he)
  rw [add_sub_cancel_left] at hsub
  have hp : cornerCdfLp ∈ sineSpan.topologicalClosure := by
    have h2 := Submodule.smul_mem _ ((crossMoment 2)⁻¹) hsub
    rwa [smul_smul, inv_mul_cancel₀ crossMoment_two_ne_zero, one_smul] at h2
  exact cornerCdfLp_notMem_closure_sineSpan hp

/-- The orthogonal projection onto the orthogonal complement of the constant, `x ↦ x − ⟪1,x⟫•1`. -/
noncomputable def constProjection : CvmL2 →L[ℝ] CvmL2 :=
  ContinuousLinearMap.id ℝ CvmL2 - InnerProductSpace.rankOne ℝ (oneLp : CvmL2) oneLp

lemma constProjection_modeLp (k : ℕ) :
    constProjection (modeLp k) = modeLp k := by
  rw [constProjection, sub_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, real_inner_comm, inner_modeLp_oneLp, zero_smul, sub_zero]

lemma constProjection_oneLp : constProjection (oneLp : CvmL2) = 0 := by
  rw [constProjection, sub_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, inner_oneLp_oneLp, one_smul, sub_self]

lemma constProjection_cornerCdfLp :
    constProjection cornerCdfLp = cornerCdfLp - (1 / 2 : ℝ) • (oneLp : CvmL2) := by
  rw [constProjection, sub_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, real_inner_comm, inner_cornerCdfLp_oneLp]

/-- **`SineSpanDense` is exactly the statement `p ∈ closure (span ({e_k} ∪ {1}))`.** The
projection `x ↦ x − ⟪1,x⟫•1` kills the constant, fixes every `e_k`, and is continuous, so it
carries the closed augmented span onto the closed sine span. -/
theorem sineSpanDense_iff :
    SineSpanDense ↔ cornerCdfLp ∈ augmentedSpan.topologicalClosure := by
  constructor
  · exact cornerCdfLp_mem_closure_augmentedSpan
  · intro h
    have hmap : Set.MapsTo constProjection (augmentedSpan : Set CvmL2) (sineSpan : Set CvmL2) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
          rcases hx with hx | hx
          · obtain ⟨k, rfl⟩ := hx
            rw [constProjection_modeLp]
            exact Submodule.subset_span ⟨k, rfl⟩
          · rw [Set.mem_singleton_iff] at hx
            subst hx
            rw [constProjection_oneLp]
            exact Submodule.zero_mem _
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
      | smul a x hx ih => rw [map_smul]; exact Submodule.smul_mem _ a ih
    have hmem : constProjection cornerCdfLp ∈ sineSpan.topologicalClosure :=
      hmap.closure constProjection.continuous h
    rw [constProjection_cornerCdfLp] at hmem
    exact hmem

end SteinGate
