/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P15: the sine family is dense in `L²(0,1)` — `SineSpanDense` proved

`CvMSineSpanReduction.lean` isolated `SineSpanDense : p − (1/2)·1 ∈ closure (span {e_k})` as the
exact missing analytic input (sine-basis completeness). This module proves it.

## Route: Bessel equality instead of Fourier analysis

The proof avoids Fourier/Chebyshev/Weierstrass machinery. For the specific vector
`q = p − (1/2)·1` both sides of Bessel's identity are computable:

* its sine coefficients are the cross-moments, `⟪e_k, q⟫ = m_k` (odd `k` vanish);
* `Σ_k m_k² = Σ_r 2λ_{2(r+1)} = (1/(2π²)) Σ_r 1/(r+1)² = 1/12`, using `hasSum_zeta_two`;
* `‖q‖² = ∫₀¹ (x − 1/2)² dx = 1/12`.

So `Σ_k ⟪e_k,q⟫² = ‖q‖²`. For an orthonormal family the partial sums `S_N` satisfy
`‖q − S_N‖² = ‖q‖² − Σ_{k<N} ⟪e_k,q⟫²` (Pythagoras, since `q − S_N ⟂ S_N`), hence
`‖q − S_N‖ → 0`; as `S_N` lies in the span, `q ∈ closure (span {e_k})`.

## What this closes

* `sineSpanDense : SineSpanDense` — unconditional.
* Consequently the conditional results of `CvMSineSpanReduction.lean` become unconditional:
  `invariant_augmentedSpan` and `cornerCdfLp_mem_closure_augmentedSpan_uncond`.
* Supporting lemmas: `norm_sum_smul_orthonormal`, `norm_sub_partial_sum_sq` (the Bessel
  equality), the zeta shift, and the numerical identities above.

## Roadmap

- ✔ `norm_sum_smul_orthonormal`, `norm_sub_partial_sum_sq` — orthonormal partial-sum algebra.
- ✔ `orthonormal_modeLp_succ` — `{e_k : k ≥ 1}` is orthonormal in `L²(ν₁)`.
- ✔ `integral_sq_sub_half`, `hasSum_inv_sq_succ`, `tsum_evenDiag`, `tsum_crossMoment_sq`,
  `tsum_crossMoment_succ_sq`, `norm_sq_cornerCdfLp_sub` — the numerical identities.
- ✔ `sineSpanDense` — the density theorem.
- ✔ `cornerCdfLp_mem_closure_augmentedSpan_uncond`, `invariant_augmentedSpan`.
- ⏳ the ambient eigenvector in `L²` and the `d ≥ 2` tensor assembly.
-/
import Mathlib
import SteinGate.CvM.CvMSineSpanReduction

namespace SteinGate

open MeasureTheory Filter
open scoped InnerProductSpace Topology

/-! ### Orthonormal partial sums -/

/-- **The norm of an orthonormal partial sum.** `‖∑_{k<N} c_k v_k‖² = ∑_{k<N} c_k²`. -/
lemma norm_sum_smul_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℕ → E} (hv : Orthonormal ℝ v) (c : ℕ → ℝ) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, c k • v k‖ ^ 2 = ∑ k ∈ Finset.range N, (c k) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have horth : inner ℝ (∑ k ∈ Finset.range N, c k • v k) (c N • v N) = 0 := by
        rw [sum_inner]
        apply Finset.sum_eq_zero
        intro k hk
        rw [real_inner_smul_left, real_inner_smul_right]
        have hkN : k ≠ N := by
          intro h
          rw [h] at hk
          exact Nat.lt_irrefl N (Finset.mem_range.mp hk)
        rw [hv.2 hkN]
        ring
      have hp2 : ‖(∑ k ∈ Finset.range N, c k • v k) + c N • v N‖ ^ 2
          = ‖∑ k ∈ Finset.range N, c k • v k‖ ^ 2 + ‖c N • v N‖ ^ 2 := by
        simpa [pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [hp2, ih, norm_smul, hv.1 N, mul_one, Real.norm_eq_abs, sq_abs]

/-- **Bessel equality.** `‖x − ∑_{k<N} ⟪v_k,x⟫ v_k‖² = ‖x‖² − ∑_{k<N} ⟪v_k,x⟫²`. -/
lemma norm_sub_partial_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℕ → E} (hv : Orthonormal ℝ v) (x : E) (N : ℕ) :
    ‖x - ∑ k ∈ Finset.range N, (inner ℝ (v k) x) • v k‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ k ∈ Finset.range N, (inner ℝ (v k) x) ^ 2 := by
  set S : E := ∑ k ∈ Finset.range N, (inner ℝ (v k) x) • v k with hS
  have hSS : inner ℝ S S = ∑ k ∈ Finset.range N, (inner ℝ (v k) x) ^ 2 := by
    rw [hS, sum_inner]
    apply Finset.sum_congr rfl
    intro k hk
    rw [real_inner_smul_left]
    rw [show inner ℝ (v k) S = inner ℝ (v k) x from by
      rw [hS, inner_sum, Finset.sum_eq_single k]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv.1 k]
        norm_num
      · intro j _ hj
        rw [real_inner_smul_right, hv.2 (Ne.symm hj), mul_zero]
      · intro hk'
        exact (hk' hk).elim]
    ring
  have hxS : inner ℝ x S = ∑ k ∈ Finset.range N, (inner ℝ (v k) x) ^ 2 := by
    rw [hS, inner_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [real_inner_smul_right, real_inner_comm (v k) x]
    ring
  have horth : inner ℝ (x - S) S = 0 := by
    rw [inner_sub_left, hxS, hSS, sub_self]
  have hnorm : ‖x‖ ^ 2 = ‖x - S‖ ^ 2 + ‖S‖ ^ 2 := by
    conv_lhs => rw [show x = (x - S) + S from by abel]
    rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      ← pow_two, ← pow_two]
  have hSsq : ‖S‖ ^ 2 = ∑ k ∈ Finset.range N, (inner ℝ (v k) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hSS]
  rw [hnorm, hSsq]
  ring

/-! ### The shifted sine family is orthonormal -/

lemma orthonormal_modeLp_succ : Orthonormal ℝ (fun k : ℕ => modeLp (k + 1)) := by
  constructor
  · intro k
    have h : ‖modeLp (k + 1)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      rw [inner_modeLp_modeLp (k + 1) (k + 1) (by omega) (by omega)]
      simp
    nlinarith [norm_nonneg (modeLp (k + 1))]
  · intro i j hij
    rw [inner_modeLp_modeLp (i + 1) (j + 1) (by omega) (by omega)]
    have hne : i + 1 ≠ j + 1 := by omega
    rw [ite_eq_right hne]

/-! ### Numerical identities -/

/-- `∫₀¹ (x − 1/2)² dx = 1/12`. -/
lemma integral_sq_sub_half : ∫ x in (0 : ℝ)..1, (x - 1/2) ^ 2 = 1 / 12 := by
  have h : ∀ x : ℝ, (x - 1/2) ^ 2 = x ^ 2 - x + 1/4 := by intro x; ring
  simp_rw [h]
  have h2 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have h0 : IntervalIntegrable (fun _ : ℝ => (1/4 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h2.sub h1) h0, intervalIntegral.integral_sub h2 h1,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

/-- The zeta-two shift: `Σ_{r≥0} 1/(r+1)² = π²/6`. -/
lemma hasSum_inv_sq_succ :
    HasSum (fun r : ℕ => (1 : ℝ) / ((r : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have hshift := (hasSum_nat_add_iff
    (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (g := Real.pi ^ 2 / 6) 1).mpr
    (by simpa using hasSum_zeta_two)
  simpa [Nat.cast_add, Nat.cast_one] using hshift

/-- `Σ_r evenDiag r = 1/24`. -/
lemma tsum_evenDiag : ∑' r : ℕ, evenDiag r = 1 / 24 := by
  have h : ∀ r : ℕ, evenDiag r = (1 / (4 * Real.pi ^ 2)) * (1 / ((r : ℝ) + 1) ^ 2) :=
    fun r => evenDiag_eq r
  simp_rw [h]
  rw [tsum_mul_left, hasSum_inv_sq_succ.tsum_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **`Σ_k m_k² = 1/12`.** -/
lemma tsum_crossMoment_sq : ∑' k : ℕ, (crossMoment k) ^ 2 = 1 / 12 := by
  have h0 : (fun k : ℕ => (crossMoment k) ^ 2) 0 = 0 := by
    show (crossMoment 0) ^ 2 = 0
    rw [crossMoment_zero]
    simp
  have hodd : ∀ k : ℕ, Odd k → (fun k : ℕ => (crossMoment k) ^ 2) k = 0 := by
    intro k hk
    show (crossMoment k) ^ 2 = 0
    rw [crossMoment_eq_zero_of_odd hk.pos hk]
    simp
  rw [tsum_eq_tsum_evenSucc (fun k : ℕ => (crossMoment k) ^ 2) h0 hodd]
  have hfun : (fun r : ℕ => (crossMoment (2 * (r + 1))) ^ 2) = fun r => 2 * evenDiag r := by
    funext r
    change (evenW r) ^ 2 = 2 * evenDiag r
    rw [evenW_sq]
  rw [hfun, tsum_mul_left, tsum_evenDiag]
  norm_num

/-- `Σ_k m_{k+1}² = 1/12` (drop the vanishing `k = 0` term). -/
lemma tsum_crossMoment_succ_sq : ∑' k : ℕ, (crossMoment (k + 1)) ^ 2 = 1 / 12 := by
  have hsum : Summable (fun k : ℕ => (crossMoment k) ^ 2) := summable_crossMoment_sq
  have hshift : Summable (fun k : ℕ => (crossMoment (k + 1)) ^ 2) :=
    hsum.comp_injective (fun a b h => by omega)
  have h := tsum_eq_zero_add' (f := fun k : ℕ => (crossMoment k) ^ 2) hshift
  rw [crossMoment_zero] at h
  norm_num at h
  rw [← h, tsum_crossMoment_sq]

/-- **`‖p − (1/2)·1‖² = 1/12`** in `L²(ν₁)`. -/
lemma norm_sq_cornerCdfLp_sub :
    ‖cornerCdfLp - (1 / 2 : ℝ) • (oneLp : CvmL2)‖ ^ 2 = 1 / 12 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  have hcoe : (⇑(cornerCdfLp - (1 / 2 : ℝ) • (oneLp : CvmL2)) : CvMIndex 1 → ℝ)
      =ᵐ[cvmIndexMeasure 1] fun l => cornerCdfFun l - 1 / 2 := by
    filter_upwards [Lp.coeFn_sub (cornerCdfLp : CvmL2) ((1 / 2 : ℝ) • (oneLp : CvmL2)),
      Lp.coeFn_smul (1 / 2 : ℝ) (oneLp : CvmL2), cornerCdfLp_coe, oneLp_coe] with l hsub hsmul h1 h2
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, h2]
    ring
  have hcongr : (fun l : CvMIndex 1 =>
        (⇑(cornerCdfLp - (1 / 2 : ℝ) • (oneLp : CvmL2))) l *
          (⇑(cornerCdfLp - (1 / 2 : ℝ) • (oneLp : CvmL2))) l)
      =ᵐ[cvmIndexMeasure 1] fun l => (cornerCdfFun l - 1 / 2) * (cornerCdfFun l - 1 / 2) := by
    filter_upwards [hcoe] with l hl
    rw [hl]
  rw [MeasureTheory.integral_congr_ae hcongr]
  rw [show (fun l : CvMIndex 1 => (cornerCdfFun l - 1 / 2) * (cornerCdfFun l - 1 / 2))
      = fun l => (fun c y => (cornerCdf1 c y - 1 / 2) * (cornerCdf1 c y - 1 / 2))
          (l.1 0) (l.pt 0) from rfl]
  rw [integral_cvmIndexMeasure_one
    (fun c y => (cornerCdf1 c y - 1 / 2) * (cornerCdf1 c y - 1 / 2)) (fun c => by
      exact ((continuous_cornerCdf1 c).sub continuous_const).mul
        ((continuous_cornerCdf1 c).sub continuous_const))]
  have hf : (∫ y in (0 : ℝ)..1,
      (cornerCdf1 false y - 1 / 2) * (cornerCdf1 false y - 1 / 2)) = 1 / 12 := by
    rw [show (fun y : ℝ => (cornerCdf1 false y - 1 / 2) * (cornerCdf1 false y - 1 / 2))
        = fun y => (y - 1/2) ^ 2 from by
      funext y
      unfold cornerCdf1
      simp only [Bool.false_eq_true, ite_false]
      ring]
    exact integral_sq_sub_half
  have ht : (∫ y in (0 : ℝ)..1,
      (cornerCdf1 true y - 1 / 2) * (cornerCdf1 true y - 1 / 2)) = 1 / 12 := by
    rw [show (fun y : ℝ => (cornerCdf1 true y - 1 / 2) * (cornerCdf1 true y - 1 / 2))
        = fun y => (y - 1/2) ^ 2 from by
      funext y
      unfold cornerCdf1
      simp only [ite_true]
      ring]
    exact integral_sq_sub_half
  rw [hf, ht]
  norm_num

/-! ### The density theorem -/

/-- **`SineSpanDense`, proved.** -/
theorem sineSpanDense : SineSpanDense := by
  set q : CvmL2 := cornerCdfLp - (1 / 2 : ℝ) • (oneLp : CvmL2) with hq
  have hv : Orthonormal ℝ (fun k : ℕ => modeLp (k + 1)) := orthonormal_modeLp_succ
  have hcoef : ∀ k : ℕ, ⟪modeLp (k + 1), q⟫_ℝ = crossMoment (k + 1) := by
    intro k
    rw [hq, inner_sub_right, inner_smul_right, inner_modeLp_oneLp, mul_zero, sub_zero]
    exact (real_inner_comm (modeLp (k + 1)) cornerCdfLp).symm.trans
      (inner_cornerCdfLp_modeLp (k + 1))
  set S : ℕ → CvmL2 := fun N =>
    ∑ k ∈ Finset.range N, (crossMoment (k + 1)) • modeLp (k + 1) with hS
  have hSmem : ∀ N, S N ∈ sineSpan := by
    intro N
    exact Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hnorm : ∀ N, ‖q - S N‖ ^ 2 =
      1 / 12 - ∑ k ∈ Finset.range N, (crossMoment (k + 1)) ^ 2 := by
    intro N
    have h := norm_sub_partial_sum_sq (v := fun k : ℕ => modeLp (k + 1)) hv q N
    rw [show (∑ k ∈ Finset.range N, (inner ℝ (modeLp (k + 1)) q) • modeLp (k + 1))
        = ∑ k ∈ Finset.range N, (crossMoment (k + 1)) • modeLp (k + 1) from by
      apply Finset.sum_congr rfl
      intro k _
      rw [hcoef k]] at h
    simp_rw [hcoef] at h
    rw [norm_sq_cornerCdfLp_sub] at h
    rw [congrFun hS N]
    exact h
  have hpartial : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (crossMoment (k + 1)) ^ 2)
      atTop (𝓝 (1 / 12)) := by
    have hsum' : Summable (fun k : ℕ => (crossMoment (k + 1)) ^ 2) :=
      summable_crossMoment_sq.comp_injective (fun a b h => by omega)
    have h' : HasSum (fun k : ℕ => (crossMoment (k + 1)) ^ 2) (1 / 12) := by
      rw [← tsum_crossMoment_succ_sq]
      exact hsum'.hasSum
    exact h'.tendsto_sum_nat
  have hnorm_tendsto : Tendsto (fun N => ‖q - S N‖ ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ => 1 / 12 - ∑ k ∈ Finset.range N, (crossMoment (k + 1)) ^ 2)
        atTop (𝓝 (1 / 12 - 1 / 12)) := tendsto_const_nhds.sub hpartial
    rw [sub_self] at hsub
    exact hsub.congr (fun N => (hnorm N).symm)
  have hnorm_tendsto' : Tendsto (fun N => ‖q - S N‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N => Real.sqrt (‖q - S N‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_tendsto
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have htendsto : Tendsto S atTop (𝓝 q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_sub_rev] using hnorm_tendsto'
  change (cornerCdfLp - (1 / 2 : ℝ) • (oneLp : CvmL2)) ∈ closure (sineSpan : Set CvmL2)
  rw [mem_closure_iff_seq_limit]
  exact ⟨S, hSmem, by rwa [hq] at htendsto⟩

/-- **The ambient reduction, unconditional.** `(T₁ + p⊗p)` preserves the closed augmented span
`closure (span ({e_k} ∪ {1}))`. -/
theorem invariant_augmentedSpan {x : CvmL2} (hx : x ∈ augmentedSpan.topologicalClosure) :
    crossOperator x ∈ augmentedSpan.topologicalClosure :=
  invariant_of_sineSpanDense sineSpanDense hx

/-- **`p` lies in the invariant carrier**, unconditionally. -/
theorem cornerCdfLp_mem_closure_augmentedSpan_uncond :
    cornerCdfLp ∈ augmentedSpan.topologicalClosure :=
  cornerCdfLp_mem_closure_augmentedSpan sineSpanDense

end SteinGate
