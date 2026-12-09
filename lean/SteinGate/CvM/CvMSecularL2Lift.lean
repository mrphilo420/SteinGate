/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P15: the ℓ² (operator-level) lift of the secular equation

`CvMSecularCompleteness.lean` and `CvMSecularCopyMultiplicity.lean` close the
finite-dimensional secular engine for the matrix `diagonal a - vecMulVec w w`:
the determinant factorisation, the characteristic polynomial and the eigenvalue
equivalence `hasEigenvalue_iff_secularFactor_zero`. What those modules do not give
is the operator-level statement: the same secular equation for a
diagonal-plus-rank-one operator on an infinite-dimensional real Hilbert space.

This module builds that lift abstractly. Fix an index type `ι` (countable in the
intended application, but not needed below), a real Hilbert space `E`, a Hilbert
basis `b : HilbertBasis ι ℝ E`, a square-summable diagonal symbol `a : ι → ℝ`
(`∑ ‖a n‖² < ∞`) and a vector `w : E`. The diagonal operator is defined by its
spectral sum

`diagOp b a x = ∑' n, a n • ⟪b n, x⟫ • b n`,

and the perturbation is `pertOp b a w = diagOp b a - rankOne w w`, i.e.
`x ↦ diagOp b a x - ⟪w, x⟫ • w`. The module proves both directions of the secular
equivalence at operator level:

* `secular_root_is_eigenvalue` — a spectral parameter `μ` outside `closure (range a)`
  that solves the secular equation `∑' n, ⟪b n, w⟫² / (a n - μ) = 1` is an eigenvalue
  of `R`, with eigenvector the explicit secular vector
  `v = ∑' n, (⟪b n, w⟫ / (a n - μ)) • b n`;
* `secular_equation_of_eigenvalue` — conversely, every eigenvalue `μ` of `R` outside
  `closure (range a)` solves the secular equation, and its eigenvector is a nonzero
  multiple of `v`.

**Scope.** The statements are abstract: they do not identify `diagOp`/`pertOp` with the
concrete `cvmCovOperator` of the CvM chain. That block decomposition is a separate,
research-scale item and is deliberately not claimed here.

**Index type.** In the pinned mathlib, `OrthonormalBasis ι 𝕜 E` carries a
`[Fintype ι]` argument; the infinite-dimensional analogue is `HilbertBasis`. All
statements below are therefore phrased for a Hilbert basis, which specialises to
an orthonormal basis on a finite index type.

## Roadmap

- ✔ `memℓp_two_iff_summable_sq`, `summable_inner_sq` — coordinate ℓ² bookkeeping.
- ✔ `summable_smul_of_summable_sq` — an ℓ² coefficient sequence expands in a Hilbert basis.
- ✔ `diagFun`, `diagLinearMap`, `diagOp` — the diagonal operator `∑' a n ⟪b n, x⟫ • b n`.
- ✔ `diagOp_inner` — the coordinate identity `⟪b n, diagOp b a x⟫ = a n * ⟪b n, x⟫`.
- ✔ `pertOp` — the diagonal-plus-rank-one operator `D - w wᵀ`.
- ✔ `secular_root_is_eigenvalue` — the forward secular theorem: a secular root is an
  eigenvalue, with the secular vector as eigenvector.
- ✔ `secular_equation_of_eigenvalue` — the converse: every eigenvalue outside
  `closure (range a)` solves the secular equation, and its eigenvector is a multiple of the
  secular vector.
- ✗ the concrete `cvmCovOperator` block decomposition — separate, research-scale.
-/
import Mathlib

noncomputable section

open scoped lp

namespace SteinGate

variable {ι : Type*} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Coordinate ℓ² bookkeeping -/

/-- Membership of a real coordinate sequence in `ℓ²` is square-summability. -/
lemma memℓp_two_iff_summable_sq {f : ι → ℝ} :
    Memℓp f 2 ↔ Summable (fun n => f n ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat]
  exact summable_congr (fun i => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])

/-- **Bessel, coordinate form.** The coordinates of any vector in a Hilbert basis are
square-summable. -/
lemma summable_inner_sq (b : HilbertBasis ι ℝ E) (x : E) :
    Summable (fun n => inner ℝ (b n) x ^ 2) := by
  have h := b.orthonormal.inner_products_summable x
  exact (summable_congr (fun i => sq_abs (inner ℝ (b i) x))).mp h

/-- **Expansion of an ℓ² coefficient sequence.** If `∑ f n² < ∞`, the series
`∑ f n • b n` converges in `E`. The proof routes through `ℓ²(ι, ℝ)`: `f` is an
element of `ℓ²`, and `HilbertBasis.hasSum_repr_symm` expands it. -/
lemma summable_smul_of_summable_sq (b : HilbertBasis ι ℝ E) {f : ι → ℝ}
    (hf : Summable fun n => f n ^ 2) : Summable fun n => f n • b n := by
  have hmem : Memℓp f 2 := memℓp_two_iff_summable_sq.mpr hf
  have h := b.hasSum_repr_symm (⟨f, hmem⟩ : ℓ²(ι, ℝ))
  simpa using h.summable

/-- **Products of square-summable sequences are summable.** The AM-GM bound
`|f n * g n| ≤ (f n² + g n²)/2` dominates the product by a summable sequence. -/
lemma summable_mul_of_summable_sq {f g : ι → ℝ}
    (hf : Summable fun n => f n ^ 2) (hg : Summable fun n => g n ^ 2) :
    Summable fun n => f n * g n := by
  refine Summable.of_norm_bounded (g := fun n => (f n ^ 2 + g n ^ 2) / 2)
    ((hf.add hg).div_const 2) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [two_mul_le_add_sq |f n| |g n|, abs_nonneg (f n), abs_nonneg (g n),
    sq_abs (f n), sq_abs (g n)]

/-- The coordinate identity for a series expanded in a Hilbert basis:
`⟪b n, ∑' k, f k • b k⟫ = f n`. Orthonormality collapses the sum to its `n`-th term. -/
lemma HilbertBasis.inner_tsum_smul (b : HilbertBasis ι ℝ E) {f : ι → ℝ}
    (hf : Summable fun n => f n • b n) (n : ι) :
    inner ℝ (b n) (∑' k, f k • b k) = f n := by
  have h := (innerSL ℝ (b n)).map_tsum hf
  simp only [innerSL_apply_apply] at h
  rw [h, tsum_eq_single n]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one n]
    norm_num
  · intro k hk
    rw [inner_smul_right, b.orthonormal.inner_eq_zero (Ne.symm hk), mul_zero]

/-! ### The diagonal operator -/

/-- The spectral sum defining the diagonal operator with symbol `a`. -/
def diagFun (b : HilbertBasis ι ℝ E) (a : ι → ℝ) (x : E) : E :=
  ∑' n, (a n * inner ℝ (b n) x) • b n

/-- **Summability of the spectral sum.** Since `|⟪b n, x⟫| ≤ ‖x‖`, the coefficient
sequence is dominated by `‖x‖² a n²` and is therefore square-summable; the expansion
lemma then gives convergence. -/
lemma summable_diagFun (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (x : E) :
    Summable fun n => (a n * inner ℝ (b n) x) • b n := by
  apply summable_smul_of_summable_sq b
  have hcoord : ∀ n, inner ℝ (b n) x ^ 2 ≤ ‖x‖ ^ 2 := by
    intro n
    have h1 : |inner ℝ (b n) x| ≤ ‖x‖ := by
      simpa only [b.orthonormal.norm_eq_one n, one_mul] using abs_real_inner_le_norm (b n) x
    nlinarith [abs_nonneg (inner ℝ (b n) x), sq_abs (inner ℝ (b n) x), norm_nonneg x]
  have hdom : Summable fun n => a n ^ 2 * ‖x‖ ^ 2 := by
    refine (summable_congr ?_).mp (ha.mul_left (‖x‖ ^ 2))
    intro n
    ring
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hdom
  calc (a n * inner ℝ (b n) x) ^ 2 = a n ^ 2 * inner ℝ (b n) x ^ 2 := by ring
    _ ≤ a n ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (hcoord n) (sq_nonneg _)

/-- The diagonal operator's defining series is additive in the argument. -/
lemma diagFun_add (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (x y : E) :
    diagFun b a (x + y) = diagFun b a x + diagFun b a y := by
  unfold diagFun
  rw [← Summable.tsum_add (summable_diagFun b a ha x) (summable_diagFun b a ha y)]
  refine tsum_congr (fun n => ?_)
  rw [inner_add_right, mul_add, add_smul]

/-- The diagonal operator's defining series is homogeneous. -/
lemma diagFun_smul (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (_ha : Summable fun n => a n ^ 2) (c : ℝ) (x : E) :
    diagFun b a (c • x) = c • diagFun b a x := by
  unfold diagFun
  rw [← tsum_const_smul'']
  refine tsum_congr (fun n => ?_)
  rw [inner_smul_right,
    show a n * (c * inner ℝ (b n) x) = c * (a n * inner ℝ (b n) x) by ring, smul_smul]

/-- The diagonal operator as a linear map. -/
def diagLinearMap (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) : E →ₗ[ℝ] E where
  toFun := diagFun b a
  map_add' := diagFun_add b a ha
  map_smul' := diagFun_smul b a ha

/-- **The coordinate identity.** The `n`-th coordinate of `diagFun b a x` is `a n` times the
`n`-th coordinate of `x`. -/
lemma diagFun_inner (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (x : E) (n : ι) :
    inner ℝ (b n) (diagFun b a x) = a n * inner ℝ (b n) x :=
  HilbertBasis.inner_tsum_smul b (summable_diagFun b a ha x) n

/-- **Parseval for the diagonal series.** `‖diagFun b a x‖²` is the sum of the squares of its
coordinates. -/
lemma norm_diagFun_sq (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (x : E) :
    ‖diagFun b a x‖ ^ 2 = ∑' n, (a n * inner ℝ (b n) x) ^ 2 := by
  have h := b.tsum_inner_mul_inner (diagFun b a x) (diagFun b a x)
  have h' : ∑' i, (a i * inner ℝ (b i) x) * (a i * inner ℝ (b i) x) =
      inner ℝ (diagFun b a x) (diagFun b a x) := by
    rw [← h]
    exact tsum_congr (fun i => by
      rw [real_inner_comm (b i) (diagFun b a x), diagFun_inner b a ha x i])
  calc ‖diagFun b a x‖ ^ 2 = inner ℝ (diagFun b a x) (diagFun b a x) := by simp
    _ = ∑' i, (a i * inner ℝ (b i) x) * (a i * inner ℝ (b i) x) := h'.symm
    _ = ∑' n, (a n * inner ℝ (b n) x) ^ 2 := tsum_congr (fun i => by ring)

/-- **The operator-norm bound** `‖diagFun b a x‖ ≤ ‖a‖₂ ‖x‖`. -/
lemma norm_diagFun_le (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (x : E) :
    ‖diagFun b a x‖ ≤ Real.sqrt (∑' n, a n ^ 2) * ‖x‖ := by
  have hA : 0 ≤ ∑' n, a n ^ 2 := tsum_nonneg (fun n => sq_nonneg _)
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hcoord : ∀ n, inner ℝ (b n) x ^ 2 ≤ ‖x‖ ^ 2 := by
    intro n
    have h1 : |inner ℝ (b n) x| ≤ ‖x‖ := by
      simpa only [b.orthonormal.norm_eq_one n, one_mul] using abs_real_inner_le_norm (b n) x
    nlinarith [abs_nonneg (inner ℝ (b n) x), sq_abs (inner ℝ (b n) x), norm_nonneg x]
  have hsum : Summable fun n => a n ^ 2 * ‖x‖ ^ 2 := by
    refine (summable_congr ?_).mp (ha.mul_left (‖x‖ ^ 2))
    intro n
    ring
  have hsum' : Summable fun n => a n ^ 2 * inner ℝ (b n) x ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
    exact mul_le_mul_of_nonneg_left (hcoord n) (sq_nonneg _)
  have hbound : ∑' n, (a n * inner ℝ (b n) x) ^ 2 ≤ ‖x‖ ^ 2 * ∑' n, a n ^ 2 := by
    calc ∑' n, (a n * inner ℝ (b n) x) ^ 2
        = ∑' n, a n ^ 2 * inner ℝ (b n) x ^ 2 := tsum_congr (fun n => by ring)
      _ ≤ ∑' n, a n ^ 2 * ‖x‖ ^ 2 :=
          Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hcoord n) (sq_nonneg _))
            hsum' hsum
      _ = ‖x‖ ^ 2 * ∑' n, a n ^ 2 := by
          rw [Summable.tsum_mul_right (‖x‖ ^ 2) ha, mul_comm]
  have hsq : ‖diagFun b a x‖ ^ 2 ≤ (Real.sqrt (∑' n, a n ^ 2) * ‖x‖) ^ 2 := by
    rw [norm_diagFun_sq b a ha x, mul_pow, Real.sq_sqrt hA]
    simpa only [mul_comm] using hbound
  have h1 : 0 ≤ ‖diagFun b a x‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (∑' n, a n ^ 2) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) hx
  nlinarith [hsq, h1, h2]

/-- **The diagonal operator** `D x = ∑' n, a n • ⟪b n, x⟫ • b n` as a continuous linear map. -/
def diagOp (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) : E →L[ℝ] E :=
  (diagLinearMap b a ha).mkContinuous (Real.sqrt (∑' n, a n ^ 2))
    (norm_diagFun_le b a ha)

@[simp] lemma diagOp_apply (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (x : E) :
    diagOp b a ha x = diagFun b a x := rfl

/-- **The operator-level coordinate identity.** -/
lemma diagOp_inner (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (x : E) (n : ι) :
    inner ℝ (b n) (diagOp b a ha x) = a n * inner ℝ (b n) x :=
  diagFun_inner b a ha x n

/-! ### The diagonal-plus-rank-one operator -/

/-- **The perturbation** `R = D - w wᵀ`, where `w wᵀ` is the rank-one operator
`x ↦ ⟪w, x⟫ • w`. -/
def pertOp (b : HilbertBasis ι ℝ E) (a : ι → ℝ) (ha : Summable fun n => a n ^ 2)
    (w : E) : E →L[ℝ] E :=
  diagOp b a ha - InnerProductSpace.rankOne ℝ w w

/-- The perturbation acts as `x ↦ D x - ⟪w, x⟫ • w`. -/
@[simp] lemma pertOp_apply (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (w x : E) :
    pertOp b a ha w x = diagOp b a ha x - inner ℝ w x • w := by
  simp [pertOp, InnerProductSpace.rankOne_apply]

/-- Two vectors with equal coordinates in a Hilbert basis are equal. -/
lemma eq_of_forall_inner_basis (b : HilbertBasis ι ℝ E) {x y : E}
    (h : ∀ n, inner ℝ (b n) x = inner ℝ (b n) y) : x = y := by
  apply ext_inner_left ℝ
  intro z
  rw [← b.tsum_inner_mul_inner z x, ← b.tsum_inner_mul_inner z y]
  exact tsum_congr (fun n => by rw [h n])

/-! ### The secular vector -/

/-- **Uniform separation.** A point outside `closure (range a)` stays at positive distance from
every value `a n`, so the shifted symbol is bounded below by a positive `δ`. -/
lemma exists_pos_le_abs_sub_range {a : ι → ℝ} {μ : ℝ}
    (hμ : μ ∉ closure (Set.range a)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ |a n - μ| := by
  by_cases hι : Nonempty ι
  · have hne : (Set.range a).Nonempty := hι.elim fun i => ⟨a i, Set.mem_range_self i⟩
    have hδ : 0 < Metric.infDist μ (Set.range a) :=
      (Metric.infDist_pos_iff_notMem_closure hne).mp hμ
    refine ⟨Metric.infDist μ (Set.range a), hδ, fun n => ?_⟩
    have hle : Metric.infDist μ (Set.range a) ≤ dist μ (a n) :=
      Metric.infDist_le_dist_of_mem (Set.mem_range_self n)
    rwa [Real.dist_eq, abs_sub_comm] at hle
  · rw [not_nonempty_iff] at hι
    exact ⟨1, one_pos, fun n => isEmptyElim n⟩

/-- **The secular vector** `v = ∑' n, (⟪b n, w⟫ / (a n - μ)) • b n`. -/
def secularVector (b : HilbertBasis ι ℝ E) (a : ι → ℝ) (w : E) (μ : ℝ) : E :=
  ∑' n, (inner ℝ (b n) w / (a n - μ)) • b n

/-- **The secular vector is well defined.** The coefficients are square-summable: the uniform
separation `δ ≤ |a n - μ|` gives `(⟪b n, w⟫ / (a n - μ))² ≤ ⟪b n, w⟫² / δ²`, and the latter
is summable by Bessel. -/
lemma summable_secularTerm (b : HilbertBasis ι ℝ E) (a : ι → ℝ) (w : E) (μ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ n, δ ≤ |a n - μ|) :
    Summable fun n => (inner ℝ (b n) w / (a n - μ)) • b n := by
  apply summable_smul_of_summable_sq b
  have hw := summable_inner_sq b w
  have hδ2 : 0 < δ ^ 2 := by positivity
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    (hw.div_const (δ ^ 2))
  have hsq : δ ^ 2 ≤ (a n - μ) ^ 2 := by
    have h := hsep n
    nlinarith [abs_nonneg (a n - μ), sq_abs (a n - μ)]
  rw [div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hδ2 hsq

/-- The coordinates of the secular vector. -/
lemma secularVector_inner (b : HilbertBasis ι ℝ E) (a : ι → ℝ) (w : E) (μ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ n, δ ≤ |a n - μ|) (n : ι) :
    inner ℝ (b n) (secularVector b a w μ) = inner ℝ (b n) w / (a n - μ) :=
  HilbertBasis.inner_tsum_smul b (summable_secularTerm b a w μ hδ hsep) n

/-- **The eigen-relation in coordinates.** `R v - μ v = (1 - ⟪w, v⟫) w`, where `v` is the
secular vector. Every coordinate of the left side is `⟪b n, w⟫ * (1 - ⟪w, v⟫)`, because
`a n * (wₙ/(a n - μ)) - μ * (wₙ/(a n - μ)) = wₙ`. The secular equation is exactly the
statement that the prefactor `1 - ⟪w, v⟫` vanishes. -/
lemma pertOp_secularVector_sub (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (w : E) (μ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ n, δ ≤ |a n - μ|) :
    pertOp b a ha w (secularVector b a w μ) - μ • secularVector b a w μ =
      (1 - inner ℝ w (secularVector b a w μ)) • w := by
  apply eq_of_forall_inner_basis b
  intro n
  have hne : a n - μ ≠ 0 := by
    have h : 0 < |a n - μ| := lt_of_lt_of_le hδ (hsep n)
    exact abs_pos.mp h
  rw [inner_sub_right, inner_smul_right, inner_smul_right, pertOp_apply, inner_sub_right,
    inner_smul_right, diagOp_inner, secularVector_inner b a w μ hδ hsep n]
  field_simp
  ring

/-! ### The forward secular theorem -/

/-- **The ℓ² secular theorem (forward direction).** Let `b` be a Hilbert basis of a real
Hilbert space, `a` a square-summable diagonal symbol, `w ≠ 0`, and `μ` a spectral parameter
outside `closure (range a)`. If the secular equation
`∑' n, ⟪b n, w⟫² / (a n - μ) = 1` holds, then `μ` is an eigenvalue of
`R = diagOp b a - w wᵀ`, with eigenvector the secular vector
`v = ∑' n, (⟪b n, w⟫ / (a n - μ)) • b n`. -/
theorem secular_root_is_eigenvalue (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (w : E) (hw : w ≠ 0) (μ : ℝ)
    (hμ : μ ∉ closure (Set.range a))
    (hsec : ∑' n, inner ℝ (b n) w ^ 2 / (a n - μ) = 1) :
    ∃ v : E, v ≠ 0 ∧ pertOp b a ha w v = μ • v := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_abs_sub_range (a := a) hμ
  have hc : inner ℝ w (secularVector b a w μ) = 1 := by
    rw [← b.tsum_inner_mul_inner w (secularVector b a w μ)]
    rw [show (∑' n, inner ℝ w (b n) * inner ℝ (b n) (secularVector b a w μ)) =
        ∑' n, inner ℝ (b n) w ^ 2 / (a n - μ) from
      tsum_congr (fun n => by
        rw [← real_inner_comm w (b n), secularVector_inner b a w μ hδ hsep n]
        ring)]
    exact hsec
  refine ⟨secularVector b a w μ, ?_, ?_⟩
  · -- `v ≠ 0` because `w ≠ 0`: if `v` vanished then every coefficient `⟪b n, w⟫` would vanish,
    -- and `w = ∑' n, ⟪b n, w⟫ • b n` would be zero.
    intro hv
    apply hw
    have hcoord : ∀ n, inner ℝ (b n) w = 0 := by
      intro n
      have h := secularVector_inner b a w μ hδ hsep n
      rw [hv, inner_zero_right] at h
      exact (div_eq_zero_iff.mp h.symm).resolve_right (by
        have hpos : 0 < |a n - μ| := lt_of_lt_of_le hδ (hsep n)
        exact abs_pos.mp hpos)
    have h := b.hasSum_repr w
    have hzero : (fun n => b.repr w n • b n) = fun _ => (0 : E) := by
      funext n
      rw [b.repr_apply_apply, hcoord n, zero_smul]
    rw [hzero] at h
    simpa using h.tsum_eq.symm
  · have h := pertOp_secularVector_sub b a ha w μ hδ hsep
    rw [hc] at h
    simp at h
    exact sub_eq_zero.mp h

/-! ### The converse: eigenvalues solve the secular equation -/

/-- **The ℓ² secular theorem (converse direction).** Let `μ ∉ closure (range a)` be an
eigenvalue of `R = diagOp b a - w wᵀ` with eigenvector `x ≠ 0`. Then the secular sum converges
and equals `1`, and `x` is a nonzero multiple of the secular vector
`v = ∑' n, (⟪b n, w⟫ / (a n - μ)) • b n`.

The coordinate equations `(a n - μ) ⟪b n, x⟫ = ⟪w, x⟫ ⟪b n, w⟫` force
`⟪b n, x⟫ = c wₙ/(a n - μ)` with `c = ⟪w, x⟫`; `c ≠ 0` since otherwise `x = 0`. Summing
`⟪w, x⟫ = ∑' n, ⟪w, b n⟫ ⟪b n, x⟫` against these coordinates and cancelling `c` gives the
secular equation. -/
theorem secular_equation_of_eigenvalue (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (ha : Summable fun n => a n ^ 2) (w : E) (μ : ℝ) (hμ : μ ∉ closure (Set.range a))
    {x : E} (hx : x ≠ 0) (heig : pertOp b a ha w x = μ • x) :
    ∑' n, inner ℝ (b n) w ^ 2 / (a n - μ) = 1 ∧
      ∃ c : ℝ, c ≠ 0 ∧ x = c • secularVector b a w μ := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_abs_sub_range (a := a) hμ
  have hne : ∀ n, a n - μ ≠ 0 := fun n => by
    have h : 0 < |a n - μ| := lt_of_lt_of_le hδ (hsep n)
    exact abs_pos.mp h
  -- the coordinate equations of the eigen-relation
  have hcoord : ∀ n, (a n - μ) * inner ℝ (b n) x = inner ℝ w x * inner ℝ (b n) w := by
    intro n
    have h := congrArg (fun y => inner ℝ (b n) y) heig
    simp only [pertOp_apply, inner_sub_right, inner_smul_right, diagOp_inner] at h
    linarith
  have hxn : ∀ n, inner ℝ (b n) x = inner ℝ w x * inner ℝ (b n) w / (a n - μ) := by
    intro n
    rw [eq_div_iff (hne n), mul_comm]
    exact hcoord n
  -- the overlap `c = ⟪w, x⟫` cannot vanish
  have hc : inner ℝ w x ≠ 0 := by
    intro h0
    apply hx
    apply eq_of_forall_inner_basis b
    intro n
    rw [hxn n, h0, zero_mul, zero_div, inner_zero_right]
  have hxsum : Summable fun n => inner ℝ (b n) x ^ 2 := summable_inner_sq b x
  -- the secular coefficients are square-summable
  have hseq : Summable fun n => (inner ℝ (b n) w / (a n - μ)) ^ 2 := by
    have h3 : Summable fun n =>
        (inner ℝ w x) ^ 2 * (inner ℝ (b n) w / (a n - μ)) ^ 2 := by
      refine (summable_congr (fun n => ?_)).mp hxsum
      rw [hxn n]
      ring
    refine (summable_congr (fun n => ?_)).mp (h3.div_const ((inner ℝ w x) ^ 2))
    field_simp
  have hS : Summable fun n => inner ℝ (b n) w ^ 2 / (a n - μ) := by
    refine (summable_congr (fun n => ?_)).mp (summable_mul_of_summable_sq
      (f := fun n => inner ℝ (b n) w) (g := fun n => inner ℝ (b n) w / (a n - μ))
      (summable_inner_sq b w) hseq)
    ring
  -- cancel `c` from the basis expansion of `⟪w, x⟫`
  have hsecular : ∑' n, inner ℝ (b n) w ^ 2 / (a n - μ) = 1 := by
    have h1 := b.tsum_inner_mul_inner w x
    have h2 : ∑' n, inner ℝ w (b n) * inner ℝ (b n) x =
        inner ℝ w x * ∑' n, inner ℝ (b n) w ^ 2 / (a n - μ) := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun n => by
        rw [hxn n, ← real_inner_comm w (b n)]
        field_simp)
    rw [h2] at h1
    have h3 : inner ℝ w x * 1 =
        inner ℝ w x * ∑' n, inner ℝ (b n) w ^ 2 / (a n - μ) := by
      rw [mul_one]
      exact h1.symm
    exact mul_left_cancel₀ hc h3.symm
  refine ⟨hsecular, ⟨inner ℝ w x, hc, ?_⟩⟩
  apply eq_of_forall_inner_basis b
  intro n
  rw [hxn n, inner_smul_right, secularVector_inner b a w μ hδ hsep n]
  ring

end SteinGate
