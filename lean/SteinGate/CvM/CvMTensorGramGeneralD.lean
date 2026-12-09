/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P15: the finite-sum tensor Gram identity for the general-`d` CvM operator

`CvMEigenTensorGeneralD.lean` computes the action of the CvM covariance operator on a tensor
mode `E_k` as a finite inclusion–exclusion sum over subsets `t ⊆ Fin d`:

`sumTerm_integral_eq : ∫ sumTerm j l t * E_k l = (∏_{i∈t} λ_{k_i} e_{k_i}(j_i)) * ∏_{i∉t} p(j_i) m_{k_i}`.

This module integrates that identity once more against a second tensor mode and obtains the
exact **finite-dimensional Gram matrix** of the compression to the tensor family. No Hilbert
tensor product is used: everything is a finite sum over `Finset (Fin d)`.

## Main results

* `integral_cvmEigTensor_mul` — the tensor modes are orthonormal:
  `∫ E_k E_l dν_d = δ_{kl}`.
* `cvmIntegralOperator_cvmEigTensor_eq_sum` — the operator action as the explicit finite sum.
* `tensorGram` — the Gram entry `∫ E_l · (T_d E_k) dν_d`.
* `tensorGram_eq_sum` — the finite-sum form
  `Σ_{t ≠ ∅} ∏_{i∈t} (λ_{k_i} δ_{k_i l_i}) ∏_{i∉t} (m_{k_i} m_{l_i})`.
* `tensorGram_eq_prod_sub_prod` — the product form
  `∏_i (λ_{k_i} δ_{k_i l_i} + m_{k_i} m_{l_i}) − ∏_i (m_{k_i} m_{l_i})`.
* `tensorGram_odd` — for all-odd `k`: `(∏ λ_{k_i}) · δ_{kl}` (the diagonal action).
* `tensorGram_even` — for `k = 2(r+1)`, `l = 2(s+1)`:
  `∏_i (λ_{2(r_i+1)} δ_{r_i s_i} + m_{2(r_i+1)} m_{2(s_i+1)}) − ∏_i (m_{2(r_i+1)} m_{2(s_i+1)})`,
  i.e. the all-even compression is `A_even^{⊗d} − (m mᵀ)^{⊗d}`.
* `tensorGram_eq_zero_of_odd_of_ne` — the all-odd sector is orthogonal to every other mode.

## Scope

These are statements about the **compression** to the tensor family, not about an invariant
sector. The all-odd sector is genuinely invariant and diagonal (`cvmEigTensor_eigen_eq`); the
all-even sector is not invariant (the `p` factors in the proper-subset terms expand in the full
basis), so only its compression matrix is computed here. The ambient `d ≥ 2` spectrum is not
claimed.

## Roadmap

- ✔ `integral_cvmEig1_mul`, `prod_ite_eq_fin`, `integral_cvmEigTensor_mul` — orthonormality.
- ✔ `cvmIntegralOperator_cvmEigTensor_eq_sum`, `tensorGram`, `tensorGram_eq_sum`.
- ✔ `tensorGram_eq_prod_sub_prod`, `tensorGram_odd`, `tensorGram_even`.
- ⏳ the Hilbert-tensor identification `L²(ν_d) ≃ ⊗^d L²(ν₁)` and the ambient `d ≥ 2` spectrum.
-/
import Mathlib
import SteinGate.CvM.CvMEigenTensorGeneralD
import SteinGate.CvM.CvMEvenBlockIdentification

namespace SteinGate

set_option maxHeartbeats 1000000

open MeasureTheory Real

/-- `CvMIndex d` is a Borel space (product of a discrete space and a compact cube). -/
instance instBorelSpaceCvMIndexTensor (d : ℕ) : BorelSpace (CvMIndex d) := Prod.borelSpace

/-! ### Single-coordinate orthonormality -/

/-- The `d = 1` orthonormality of the `cvmEig1` modes, in the form produced by the Fubini
reduction. -/
lemma integral_cvmEig1_mul (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ((∫ y in (0 : ℝ)..1, cvmEig1 false j y * cvmEig1 false k y) +
      (∫ y in (0 : ℝ)..1, cvmEig1 true j y * cvmEig1 true k y)) / 2 =
      if j = k then 1 else 0 := by
  have hfalse : (∫ y in (0 : ℝ)..1, cvmEig1 false j y * cvmEig1 false k y)
      = ∫ y in (0 : ℝ)..1,
          2 * Real.sin ((j : ℝ) * π * y) * Real.sin ((k : ℝ) * π * y) := by
    apply intervalIntegral.integral_congr
    intro y _
    change cvmEig1 false j y * cvmEig1 false k y = _
    rw [cvmEig1_false, cvmEig1_false]
    rw [show (Real.sqrt 2 * Real.sin ((j : ℝ) * π * y)) *
          (Real.sqrt 2 * Real.sin ((k : ℝ) * π * y)) =
        (Real.sqrt 2 * Real.sqrt 2) *
          (Real.sin ((j : ℝ) * π * y) * Real.sin ((k : ℝ) * π * y)) from by ring]
    rw [sqrt_two_mul_self]
    ring
  have htrue : (∫ y in (0 : ℝ)..1, cvmEig1 true j y * cvmEig1 true k y)
      = ∫ y in (0 : ℝ)..1,
          2 * Real.sin ((j : ℝ) * π * y) * Real.sin ((k : ℝ) * π * y) := by
    apply intervalIntegral.integral_congr
    intro y _
    change cvmEig1 true j y * cvmEig1 true k y = _
    rw [cvmEig1_true, cvmEig1_true]
    rw [show (-(Real.sqrt 2 * Real.sin ((j : ℝ) * π * y))) *
          (-(Real.sqrt 2 * Real.sin ((k : ℝ) * π * y))) =
        (Real.sqrt 2 * Real.sqrt 2) *
          (Real.sin ((j : ℝ) * π * y) * Real.sin ((k : ℝ) * π * y)) from by ring]
    rw [sqrt_two_mul_self]
    ring
  rw [hfalse, htrue]
  have h2 := integral_two_sin_mul_sin j k hj hk
  linarith

/-- The `cornerCdf1` pairing with a mode is the cross-moment (definitional). -/
lemma integral_cornerCdf1_mul_cvmEig1 (k : ℕ) :
    ((∫ y in (0 : ℝ)..1, cornerCdf1 false y * cvmEig1 false k y) +
      (∫ y in (0 : ℝ)..1, cornerCdf1 true y * cvmEig1 true k y)) / 2 = crossMoment k := rfl

/-- A product of Kronecker deltas over `Fin d` is the delta of the multi-indices. -/
lemma prod_ite_eq_fin {d : ℕ} (k l : Fin d → ℕ+) :
    (∏ i, (if k i = l i then (1 : ℝ) else 0)) = if k = l then 1 else 0 := by
  by_cases h : k = l
  · subst h
    simp
  · have hex : ∃ i, k i ≠ l i := by
      by_contra h'
      apply h
      funext i
      by_contra hi
      exact h' ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])

/-! ### Tensor orthonormality -/

/-- **The tensor modes are orthonormal**: `∫ E_k E_l dν_d = δ_{kl}`. -/
theorem integral_cvmEigTensor_mul {d : ℕ} (k l : Fin d → ℕ+) :
    ∫ j : CvMIndex d,
        cvmEigTensor (fun i => (k i : ℕ)) j * cvmEigTensor (fun i => (l i : ℕ)) j
      ∂(cvmIndexMeasure d) = if k = l then 1 else 0 := by
  have hcongr : (fun j : CvMIndex d =>
        cvmEigTensor (fun i => (k i : ℕ)) j * cvmEigTensor (fun i => (l i : ℕ)) j)
      = fun j => ∏ i, (fun (c : Bool) (y : ℝ) =>
          cvmEig1 c (k i) y * cvmEig1 c (l i) y) (j.1 i) (j.pt i) := by
    funext j
    unfold cvmEigTensor
    rw [← Finset.prod_mul_distrib]
  rw [hcongr]
  rw [cvmIndexMeasure_integral_prod_eq_prod
    (fun i (c : Bool) (y : ℝ) => cvmEig1 c (k i) y * cvmEig1 c (l i) y)]
  · rw [show (fun i => ((∫ y in (0 : ℝ)..1, cvmEig1 false (k i) y * cvmEig1 false (l i) y) +
        (∫ y in (0 : ℝ)..1, cvmEig1 true (k i) y * cvmEig1 true (l i) y)) / 2)
        = fun i => if k i = l i then (1 : ℝ) else 0 from by
      funext i
      rw [integral_cvmEig1_mul (k i) (l i) (k i).pos (l i).pos]
      by_cases h : k i = l i
      · rw [h]
        simp
      · have hc : (k i : ℕ) ≠ (l i : ℕ) := fun hh => h (Subtype.ext hh)
        rw [ite_eq_right hc, ite_eq_right h]]
    exact prod_ite_eq_fin k l
  · intro i c
    exact (continuous_cvmEig1 c (k i)).mul (continuous_cvmEig1 c (l i))

/-! ### The operator action as a finite sum -/

/-- **The operator action on a tensor mode**, as the explicit finite inclusion–exclusion sum. -/
theorem cvmIntegralOperator_cvmEigTensor_eq_sum {d : ℕ} (k : Fin d → ℕ+) (j : CvMIndex d) :
    cvmIntegralOperator (cvmIndexMeasure d) (cvmEigTensor (fun i => (k i : ℕ))) j
      = ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          (∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i))
            * ∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i) := by
  unfold cvmIntegralOperator
  rw [show (fun l : CvMIndex d => CvMCov j l * cvmEigTensor (fun i => (k i : ℕ)) l)
      = fun l => ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          sumTerm j l t * cvmEigTensor (fun i => (k i : ℕ)) l from by
    funext l
    rw [CvMCov_eq_sum, Finset.sum_mul]]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun t _ =>
      sumTerm_integral_eq j (fun i => (k i : ℕ)) (fun i => (k i).pos) t)
  · exact fun t _ => sumTerm_mul_eigTensor_integrable j _ t

/-- The tensor Gram entry: the compression of `T_d` to the tensor family. -/
noncomputable def tensorGram {d : ℕ} (k l : Fin d → ℕ+) : ℝ :=
  ∫ j : CvMIndex d,
      cvmEigTensor (fun i => (l i : ℕ)) j *
        cvmIntegralOperator (cvmIndexMeasure d) (cvmEigTensor (fun i => (k i : ℕ))) j
    ∂(cvmIndexMeasure d)

/-- `if (j : ℕ) = (l : ℕ)` is `if j = l` for `ℕ+`. -/
lemma ite_nat_eq_pnat (j l : ℕ+) :
    (if (j : ℕ) = (l : ℕ) then (1 : ℝ) else 0) = if j = l then 1 else 0 := by
  by_cases h : j = l
  · rw [h]
    simp
  · have hc : (j : ℕ) ≠ (l : ℕ) := fun hh => h (Subtype.ext hh)
    rw [ite_eq_right hc, ite_eq_right h]

/-- Continuity of a product of per-coordinate functions over `CvMIndex d`. -/
lemma continuous_prod_cvmIndex {d : ℕ} {g : Fin d → Bool → ℝ → ℝ}
    (hg : ∀ i c, Continuous (g i c)) :
    Continuous fun j : CvMIndex d => ∏ i, g i (j.1 i) (j.pt i) := by
  show Continuous (fun j : Corner d × (Fin d → Set.Icc (0 : ℝ) 1) =>
    ∏ i, g i (j.1 i) ((j.2 i : ℝ)))
  apply continuous_finsetProd
  intro i _
  rw [continuous_prod_of_discrete_left (α := Corner d)]
  intro c
  exact (hg i (c i)).comp (continuous_subtype_val.comp (continuous_apply i))

lemma integrable_of_continuous_cvmIndex {d : ℕ} {f : CvMIndex d → ℝ} (hf : Continuous f) :
    Integrable f (cvmIndexMeasure d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The pointwise identity behind the per-subset Gram integral. -/
lemma prod_g_eq {d : ℕ} (k l : Fin d → ℕ+) (t : Finset (Fin d))
    (c : Fin d → Bool) (y : Fin d → ℝ) :
    (∏ i, (if i ∈ t then (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (c i) (k i) (y i)
            else cornerCdf1 (c i) (y i) * crossMoment (k i)) * cvmEig1 (c i) (l i) (y i))
      = ((∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (c i) (k i) (y i))
          * ∏ i ∈ tᶜ, cornerCdf1 (c i) (y i) * crossMoment (k i))
        * (∏ i, cvmEig1 (c i) (l i) (y i)) := by
  classical
  rw [show (fun i => (if i ∈ t then (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (c i) (k i) (y i)
          else cornerCdf1 (c i) (y i) * crossMoment (k i)) * cvmEig1 (c i) (l i) (y i))
      = fun i => if i ∈ t
          then ((1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (c i) (k i) (y i)) * cvmEig1 (c i) (l i) (y i)
          else (cornerCdf1 (c i) (y i) * crossMoment (k i)) * cvmEig1 (c i) (l i) (y i) from by
    funext i
    by_cases hi : i ∈ t <;> simp [hi]]
  rw [prod_ite_mem_eq]
  rw [show (∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (c i) (k i) (y i) *
        cvmEig1 (c i) (l i) (y i))
      = (∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (c i) (k i) (y i)) *
        ∏ i ∈ t, cvmEig1 (c i) (l i) (y i) from by
    rw [← Finset.prod_mul_distrib]]
  rw [show (∏ i ∈ tᶜ, cornerCdf1 (c i) (y i) * crossMoment (k i) * cvmEig1 (c i) (l i) (y i))
      = (∏ i ∈ tᶜ, cornerCdf1 (c i) (y i) * crossMoment (k i)) *
        ∏ i ∈ tᶜ, cvmEig1 (c i) (l i) (y i) from by
    rw [← Finset.prod_mul_distrib]]
  rw [show (∏ i, cvmEig1 (c i) (l i) (y i))
      = (∏ i ∈ t, cvmEig1 (c i) (l i) (y i)) *
        ∏ i ∈ tᶜ, cvmEig1 (c i) (l i) (y i) from by
    rw [Finset.prod_mul_prod_compl]]
  ring

/-- **The per-subset Gram integral.** -/
lemma integral_eigTensor_mul_term {d : ℕ} (k l : Fin d → ℕ+) (t : Finset (Fin d)) :
    ∫ j : CvMIndex d,
        cvmEigTensor (fun i => (l i : ℕ)) j *
          ((∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i))
            * ∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i))
      ∂(cvmIndexMeasure d)
      = (∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * (if k i = l i then 1 else 0))
          * ∏ i ∈ tᶜ, crossMoment (k i) * crossMoment (l i) := by
  classical
  set g : Fin d → Bool → ℝ → ℝ := fun i c y =>
    (if i ∈ t then (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 c (k i) y
      else cornerCdf1 c y * crossMoment (k i)) * cvmEig1 c (l i) y with hg
  have hcongr : (fun j : CvMIndex d => cvmEigTensor (fun i => (l i : ℕ)) j *
        ((∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i))
          * ∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i)))
      = fun j => ∏ i, g i (j.1 i) (j.pt i) := by
    funext j
    rw [hg]
    rw [show (∏ i, (if i ∈ t then (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i)
            else cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i)) * cvmEig1 (j.1 i) (l i) (j.pt i))
        = ((∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i))
            * ∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i))
          * (∏ i, cvmEig1 (j.1 i) (l i) (j.pt i)) from
      prod_g_eq k l t (fun i => j.1 i) (fun i => j.pt i)]
    unfold cvmEigTensor
    simp only
    ring
  rw [hcongr]
  rw [cvmIndexMeasure_integral_prod_eq_prod g (fun i c => by
    by_cases hi : i ∈ t
    · simp only [hg, hi, ite_true]
      exact (continuous_const.mul (continuous_cvmEig1 c (k i))).mul
        (continuous_cvmEig1 c (l i))
    · simp only [hg, hi, ite_false]
      exact ((continuous_cornerCdf1 c).mul continuous_const).mul
        (continuous_cvmEig1 c (l i)))]
  have hfactor : (fun i => ((∫ y in (0 : ℝ)..1, g i false y) +
        (∫ y in (0 : ℝ)..1, g i true y)) / 2)
      = fun i => if i ∈ t
          then (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * (if k i = l i then 1 else 0)
          else crossMoment (k i) * crossMoment (l i) := by
    funext i
    by_cases hi : i ∈ t
    · simp only [hg, hi, ite_true]
      have h1 : (∫ y in (0 : ℝ)..1,
            (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 false (k i) y * cvmEig1 false (l i) y)
          = (1 / (π ^ 2 * (k i : ℝ) ^ 2)) *
            ∫ y in (0 : ℝ)..1, cvmEig1 false (k i) y * cvmEig1 false (l i) y := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro y _
        ring
      have h2 : (∫ y in (0 : ℝ)..1,
            (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 true (k i) y * cvmEig1 true (l i) y)
          = (1 / (π ^ 2 * (k i : ℝ) ^ 2)) *
            ∫ y in (0 : ℝ)..1, cvmEig1 true (k i) y * cvmEig1 true (l i) y := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro y _
        ring
      rw [h1, h2, ← ite_nat_eq_pnat (k i) (l i)]
      have hAB := integral_cvmEig1_mul (k i) (l i) (k i).pos (l i).pos
      linear_combination (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * hAB
    · simp only [hg, hi, ite_false]
      have h1 : (∫ y in (0 : ℝ)..1,
            (cornerCdf1 false y * crossMoment (k i)) * cvmEig1 false (l i) y)
          = crossMoment (k i) * ∫ y in (0 : ℝ)..1,
              cornerCdf1 false y * cvmEig1 false (l i) y := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro y _
        ring
      have h2 : (∫ y in (0 : ℝ)..1,
            (cornerCdf1 true y * crossMoment (k i)) * cvmEig1 true (l i) y)
          = crossMoment (k i) * ∫ y in (0 : ℝ)..1,
              cornerCdf1 true y * cvmEig1 true (l i) y := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro y _
        ring
      rw [h1, h2]
      have hAB := integral_cornerCdf1_mul_cvmEig1 (l i)
      linear_combination crossMoment (k i) * hAB
  rw [hfactor, prod_ite_mem_eq]

/-! ### The finite-sum and product forms -/

/-- **The finite-sum Gram identity** (the form produced by `sumTerm_integral_eq`). -/
theorem tensorGram_eq_sum {d : ℕ} (k l : Fin d → ℕ+) :
    tensorGram k l
      = ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          (∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * (if k i = l i then 1 else 0))
            * ∏ i ∈ tᶜ, crossMoment (k i) * crossMoment (l i) := by
  unfold tensorGram
  simp_rw [cvmIntegralOperator_cvmEigTensor_eq_sum]
  rw [show (fun j : CvMIndex d => cvmEigTensor (fun i => (l i : ℕ)) j *
        (∑ t ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          (∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i))
            * ∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i)))
      = fun j => ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          cvmEigTensor (fun i => (l i : ℕ)) j *
            ((∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i))
              * ∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i)) from by
    funext j
    rw [Finset.mul_sum]]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun t _ => integral_eigTensor_mul_term k l t)
  · intro t _
    apply integrable_of_continuous_cvmIndex
    have hcont : Continuous fun j : CvMIndex d => ∏ i,
        ((if i ∈ t then (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i)
          else cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i)) *
          cvmEig1 (j.1 i) (l i) (j.pt i)) :=
      continuous_prod_cvmIndex (g := fun i c y =>
        (if i ∈ t then (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 c (k i) y
          else cornerCdf1 c y * crossMoment (k i)) * cvmEig1 c (l i) y) (fun i c => by
        by_cases hi : i ∈ t
        · simp only [hi, ite_true]
          exact (continuous_const.mul (continuous_cvmEig1 c (k i))).mul
            (continuous_cvmEig1 c (l i))
        · simp only [hi, ite_false]
          exact ((continuous_cornerCdf1 c).mul continuous_const).mul
            (continuous_cvmEig1 c (l i)))
    refine hcont.congr (fun j => ?_)
    have hstep : (∏ i, ((if i ∈ t then (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i)
          else cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i)) * cvmEig1 (j.1 i) (l i) (j.pt i)))
        = ((∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i))
            * ∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i))
          * (∏ i, cvmEig1 (j.1 i) (l i) (j.pt i)) :=
      prod_g_eq k l t (fun i => j.1 i) (fun i => j.pt i)
    rw [hstep]
    unfold cvmEigTensor
    simp only
    ring

/-- **The product form.** `tensorGram k l = ∏_i (λ_{k_i}δ_{k_i l_i} + m_{k_i}m_{l_i}) − ∏_i m_{k_i}m_{l_i}`. -/
theorem tensorGram_eq_prod_sub_prod {d : ℕ} (k l : Fin d → ℕ+) :
    tensorGram k l
      = (∏ i, ((1 / (π ^ 2 * (k i : ℝ) ^ 2)) * (if k i = l i then 1 else 0)
            + crossMoment (k i) * crossMoment (l i)))
        - ∏ i, crossMoment (k i) * crossMoment (l i) := by
  classical
  rw [tensorGram_eq_sum]
  set a : Fin d → ℝ := fun i => (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * (if k i = l i then 1 else 0)
    with ha
  set b : Fin d → ℝ := fun i => crossMoment (k i) * crossMoment (l i) with hb
  have hprod : (∏ i, (a i + b i))
      = ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset,
          (∏ i ∈ t, a i) * ∏ i ∈ tᶜ, b i := by
    have h := Finset.prod_add a b (Finset.univ : Finset (Fin d))
    rw [h]
    apply Finset.sum_congr rfl
    intro t _
    have hset : (Finset.univ \ t : Finset (Fin d)) = tᶜ := by
      ext i
      simp
    rw [hset]
  have hmem : (∅ : Finset (Fin d)) ∈ (Finset.univ : Finset (Fin d)).powerset :=
    Finset.empty_mem_powerset _
  have hsplit := Finset.add_sum_erase ((Finset.univ : Finset (Fin d)).powerset)
    (fun t => (∏ i ∈ t, a i) * ∏ i ∈ tᶜ, b i) hmem
  have hempty : (∏ i ∈ (∅ : Finset (Fin d)), a i) * ∏ i ∈ (∅ : Finset (Fin d))ᶜ, b i
      = ∏ i, b i := by
    simp
  rw [hprod, ← hsplit, hempty]
  ring

/-! ### Sector statements -/

/-- Distinct tensor modes are orthogonal (the trivial `k ≠ l` case). -/
theorem integral_cvmEigTensor_mul_eq_zero {d : ℕ} {k l : Fin d → ℕ+} (h : k ≠ l) :
    ∫ j : CvMIndex d,
        cvmEigTensor (fun i => (k i : ℕ)) j * cvmEigTensor (fun i => (l i : ℕ)) j
      ∂(cvmIndexMeasure d) = 0 := by
  rw [integral_cvmEigTensor_mul, ite_eq_right h]

/-- The all-odd eigen-action, restated from `cvmEigTensor_eigen_eq`. -/
theorem cvmIntegralOperator_cvmEigTensor_odd {d : ℕ} (hd : 1 ≤ d) (k : Fin d → ℕ+)
    (hodd : ∀ i, Odd (k i : ℕ)) (j : CvMIndex d) :
    cvmIntegralOperator (cvmIndexMeasure d) (cvmEigTensor (fun i => (k i : ℕ))) j
      = tensorEigenval d k * cvmEigTensor (fun i => (k i : ℕ)) j :=
  cvmEigTensor_eigen_eq hd k hodd j

/-- **The all-odd Gram entry is diagonal** with the product eigenvalue. -/
theorem tensorGram_odd {d : ℕ} (hd : 1 ≤ d) (k l : Fin d → ℕ+)
    (hodd : ∀ i, Odd (k i : ℕ)) :
    tensorGram k l = (∏ i, (1 / (π ^ 2 * (k i : ℝ) ^ 2))) * (if k = l then 1 else 0) := by
  classical
  rw [tensorGram_eq_prod_sub_prod]
  have hb : ∀ i : Fin d, crossMoment (k i) * crossMoment (l i) = 0 := by
    intro i
    rw [crossMoment_eq_zero_of_odd (hodd i).pos (hodd i), zero_mul]
  have hbprod : (∏ i, crossMoment (k i) * crossMoment (l i)) = 0 := by
    let i0 : Fin d := ⟨0, by omega⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (hb i0)
  rw [hbprod, sub_zero]
  rw [show (∏ i, ((1 / (π ^ 2 * (k i : ℝ) ^ 2)) * (if k i = l i then 1 else 0)
        + crossMoment (k i) * crossMoment (l i)))
      = ∏ i, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * (if k i = l i then 1 else 0) from by
    apply Finset.prod_congr rfl
    intro i _
    rw [hb i, add_zero]]
  rw [Finset.prod_mul_distrib, prod_ite_eq_fin]

/-- **The all-odd sector is orthogonal to every other mode**: if `k` is all-odd and `k ≠ l`,
the Gram entry vanishes. -/
theorem tensorGram_odd_of_ne {d : ℕ} (hd : 1 ≤ d) {k l : Fin d → ℕ+}
    (hodd : ∀ i, Odd (k i : ℕ)) (hne : k ≠ l) : tensorGram k l = 0 := by
  rw [tensorGram_odd hd k l hodd, ite_eq_right hne, mul_zero]

/-- The all-even multi-index `i ↦ 2(r_i + 1)` as an element of `Fin d → ℕ+`. -/
noncomputable def evenMode {d : ℕ} (r : Fin d → ℕ) : Fin d → ℕ+ :=
  fun i => ⟨2 * (r i + 1), by positivity⟩

lemma evenMode_coe {d : ℕ} (r : Fin d → ℕ) (i : Fin d) :
    ((evenMode r i : ℕ+) : ℕ) = 2 * (r i + 1) := rfl

lemma evenMode_eq_iff {d : ℕ} (r s : Fin d → ℕ) (i : Fin d) :
    evenMode r i = evenMode s i ↔ r i = s i := by
  constructor
  · intro hh
    have h2 : ((evenMode r i : ℕ+) : ℕ) = ((evenMode s i : ℕ+) : ℕ) :=
      congrArg (fun x : ℕ+ => (x : ℕ)) hh
    rw [evenMode_coe r i, evenMode_coe s i] at h2
    omega
  · intro h
    refine Subtype.ext ?_
    show ((evenMode r i : ℕ+) : ℕ) = ((evenMode s i : ℕ+) : ℕ)
    rw [evenMode_coe r i, evenMode_coe s i, h]

/-- **The all-even compression matrix is `A_even^{⊗d} − (m mᵀ)^{⊗d}`.** With
`a_r = evenDiag r = λ_{2(r+1)}` and `w_r = evenW r = m_{2(r+1)}`, the `(r,s)` entry is
`∏_i (a_{r_i} δ_{r_i s_i} + w_{r_i} w_{s_i}) − ∏_i w_{r_i} w_{s_i}`. -/
theorem tensorGram_even {d : ℕ} (r s : Fin d → ℕ) :
    tensorGram (evenMode r) (evenMode s)
      = (∏ i, (evenDiag (r i) * (if r i = s i then 1 else 0) + evenW (r i) * evenW (s i)))
        - ∏ i, evenW (r i) * evenW (s i) := by
  classical
  rw [tensorGram_eq_prod_sub_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hcoe : ((evenMode r i : ℕ+) : ℝ) = 2 * ((r i : ℝ) + 1) := by
    have h : ((evenMode r i : ℕ+) : ℕ) = 2 * (r i + 1) := evenMode_coe r i
    rw [show ((evenMode r i : ℕ+) : ℝ) = (((evenMode r i : ℕ+) : ℕ) : ℝ) from rfl, h]
    push_cast
    ring
  have hlam : (1 / (π ^ 2 * ((evenMode r i : ℕ+) : ℝ) ^ 2)) = evenDiag (r i) := by
    rw [hcoe]
    unfold evenDiag lambda1
    push_cast
    rw [mul_pow]
    ring
  have hif : ((if (evenMode r i : ℕ+) = evenMode s i then (1 : ℝ) else 0)
      = if r i = s i then 1 else 0) := by
    by_cases h : r i = s i
    · have hk : (evenMode r i : ℕ+) = evenMode s i := (evenMode_eq_iff r s i).mpr h
      rw [ite_eq_left hk, ite_eq_left h]
    · have hk : (evenMode r i : ℕ+) ≠ evenMode s i :=
        fun hh => h ((evenMode_eq_iff r s i).mp hh)
      rw [ite_eq_right hk, ite_eq_right h]
  rw [hlam, hif]
  rfl

end SteinGate
