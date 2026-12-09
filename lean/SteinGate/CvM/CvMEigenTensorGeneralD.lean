/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The General-`d` Odd-Multi-Index Karhunen–Loève Tensor Eigenfunction Theorem

This file closes the general-`d` sector of Limitation 2 ("exact Karhunen–Loève eigen-basis
closed forms for `d ≥ 3`") flagged in `CvMEigenbasisD1.lean` and `CvMCornerMeasureFubini.lean`:
for every multi-index `k : Fin d → ℕ+` with all `(k i : ℕ)` odd, the tensor product
`cvmEigTensor k (c,x) = ∏ᵢ cvmEig1 (cᵢ) (kᵢ) (xᵢ)` is a genuine eigenfunction of the CvM
covariance operator `cvmIntegralOperator (cvmIndexMeasure d)` with eigenvalue exactly
`tensorEigenval d k` (`cvmEigTensor_eigen_eq`), matching the eigenvalue formula already stated
in the manuscript.

Additionally, this file proves the closed form for the cross-moment when `k` is even:
`crossMoment k = −√2/(kπ)` (`crossMoment_even_closed_form`), which is the key input
to the secular equation for the even-index eigenvalues.

## Proof strategy

1. **Algebraic inclusion-exclusion.** `crossFactorPair c c' t s = cvmCov1 c c' t s +
   cornerCdf1 c t * cornerCdf1 c' s` decomposes each coordinate factor of `crossPairProb` into a
   "centered" (`cvmCov1`) and a "mean" (`cornerCdf1 ⊗ cornerCdf1`) part. Expanding the
   `d`-fold product via Mathlib's `Finset.prod_add` (the `∏(fᵢ+gᵢ) = Σ_S ∏_{i∈S}fᵢ ∏_{i∉S}gᵢ`
   inclusion-exclusion identity) and subtracting the mean-of-means term `cornerCdf j * cornerCdf l`
   — which is exactly the `S = ∅` summand — gives `CvMCov j l = Σ_{S ≠ ∅} sumTerm j l S`
   (`CvMCov_eq_sum`).
2. **Fubini/product-measure decoupling.** `cvmIndexMeasure_integral_prod_eq_prod` factors
   `∫ (∏ᵢ g(cᵢ,xᵢ)) dν_d` into `∏ᵢ (single-coordinate average)`, combining the discrete corner
   decoupling from `CvMCornerMeasureFubini.lean` with Mathlib's `integral_fintype_prod_volume_eq_prod`
   (the continuous half) via ordinary two-factor Fubini (`MeasureTheory.integral_prod`).
3. **Per-`S` evaluation.** For each `S ⊆ Fin d`, `∫ sumTerm j l S · cvmEigTensor k l dν_d(l)`
   factors (via step 2) into a product over `i ∈ S` of the `d=1` eigen-identity value
   (`cvmEig1_eigen_eq`, giving `tensorEigenval`-per-coordinate) and a product over `i ∉ S` of the
   cross-moment `crossMoment (k i)`.
4. **The parity gate.** `crossMoment k = 0` exactly when `k` is odd (`crossMoment_eq_zero_of_odd`)
   — this is the same obstruction documented in `CvMEigenbasisD1.lean`. Given all `k i` odd, every
   `S ≠ Fin d` (whose complement is nonempty) has at least one vanishing cross-moment factor, so
   its integral is `0`; only `S = Fin d` survives, giving `tensorEigenval d k * cvmEigTensor k j`.

## Even-index closed form

For even `k ≥ 1`, the cross-moment has the closed form `m_k = −√2/(kπ)`
(`crossMoment_even_closed_form`), proved by factoring `√2` out of each
corner integral via `intervalIntegral.integral_const_mul`, then applying
`id_integral_eq` and `oneSub_integral_eq` from `CvMEigenbasisD1.lean`.

This closed form is the key input to the secular equation
`1 + Σ_{j even} m_j²/(μ − λ_j) = 0` whose roots are the even-index
eigenvalues of the uncentered operator `S₁ = T₁ + P₁⊗P₁`.

## What remains open for `d ≥ 3`

This theorem is restricted to multi-indices with **every** coordinate odd. The even-index sectors
(where some `k i` is even) genuinely require a different, more complicated eigenfunction — the
naive tensor ansatz provably fails there (nonzero cross-moment), and no construction for those
sectors exists yet. A complete `d ≥ 3` Karhunen–Loève basis therefore still needs the even-index
case resolved; this file supplies the (now closed) odd-index sublattice only.
-/
import Mathlib
import SteinGate.CvM.CvMEigenbasisD1
import SteinGate.CvM.CvMCornerMeasureFubini
import SteinGate.CvM.CvMLimitSpectral
import SteinGate.CvM.CvMEigenvalueBounds
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily

namespace SteinGate

open MeasureTheory Real intervalIntegral SteinGate

/-! ## Algebraic inclusion-exclusion decomposition -/

lemma crossFactorPair_eq_cvmCov1_add (c c' : Bool) (t s : ℝ) :
    crossFactorPair c c' t s = cvmCov1 c c' t s + cornerCdf1 c t * cornerCdf1 c' s := by
  unfold cvmCov1
  ring

lemma crossPairProb_eq_prod_add {d : ℕ} (j l : CvMIndex d) :
    crossPairProb j.1 l.1 j.pt l.pt =
      ∏ i, (cvmCov1 (j.1 i) (l.1 i) (j.pt i) (l.pt i) +
        cornerCdf1 (j.1 i) (j.pt i) * cornerCdf1 (l.1 i) (l.pt i)) := by
  unfold crossPairProb
  apply Finset.prod_congr rfl
  intro i _
  exact crossFactorPair_eq_cvmCov1_add (j.1 i) (l.1 i) (j.pt i) (l.pt i)

lemma cornerCdf_eq_prod_cornerCdf1 {d : ℕ} (c : Corner d) (x : Fin d → ℝ) :
    cornerCdf c x = ∏ i, cornerCdf1 (c i) (x i) := by
  unfold cornerCdf cornerCdf1
  rfl

/-- The per-`Finset (Fin d)` summand in the inclusion-exclusion expansion of `crossPairProb`. -/
noncomputable def sumTerm {d : ℕ} (j l : CvMIndex d) (t : Finset (Fin d)) : ℝ :=
  (∏ i ∈ t, cvmCov1 (j.1 i) (l.1 i) (j.pt i) (l.pt i)) *
    ∏ i ∈ (Finset.univ \ t), cornerCdf1 (j.1 i) (j.pt i) * cornerCdf1 (l.1 i) (l.pt i)

lemma crossPairProb_eq_sum {d : ℕ} (j l : CvMIndex d) :
    crossPairProb j.1 l.1 j.pt l.pt = ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset, sumTerm j l t := by
  rw [crossPairProb_eq_prod_add]
  exact Finset.prod_add _ _ _

lemma sumTerm_empty {d : ℕ} (j l : CvMIndex d) :
    sumTerm j l ∅ = cornerCdf j.1 j.pt * cornerCdf l.1 l.pt := by
  unfold sumTerm
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
  rw [cornerCdf_eq_prod_cornerCdf1 j.1 j.pt, cornerCdf_eq_prod_cornerCdf1 l.1 l.pt,
    ← Finset.prod_mul_distrib]

/-- `CvMCov j l = Σ_{S ≠ ∅} sumTerm j l S`: the `S = ∅` term of the inclusion-exclusion expansion
of `crossPairProb` is exactly `cornerCdf j * cornerCdf l`, canceling the subtracted mean term in
`CvMCov`'s definition. -/
lemma CvMCov_eq_sum {d : ℕ} (j l : CvMIndex d) :
    CvMCov j l = ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, sumTerm j l t := by
  unfold CvMCov
  rw [crossPairProb_eq_sum, ← sumTerm_empty j l]
  have hmem : (∅ : Finset (Fin d)) ∈ (Finset.univ : Finset (Fin d)).powerset :=
    Finset.empty_mem_powerset _
  have hsplit := Finset.sum_erase_add ((Finset.univ : Finset (Fin d)).powerset) (sumTerm j l) hmem
  linarith [hsplit]

/-! ## Fubini / product-measure decoupling -/

/-- The measure on `CvMIndex d = Corner d × (Fin d → Set.Icc 0 1)` used throughout this file:
the discrete uniform measure over corners (`cornerMeasure d`) times the continuous product
`volume`. Reverse-engineered from `CvMCornerMeasureFubini.lean`'s own module docstring, which
states this formula explicitly (`cvmIndexMeasure d = (cornerMeasure d).prod volume`) but never
supplied the actual definition. -/
noncomputable def cvmIndexMeasure (d : ℕ) : Measure (CvMIndex d) :=
  (cornerMeasure d).prod volume

noncomputable instance instTopologicalSpaceCvMIndex (d : ℕ) : TopologicalSpace (CvMIndex d) :=
  inferInstanceAs (TopologicalSpace (Corner d × (Fin d → Set.Icc (0:ℝ) 1)))

instance instCompactSpaceCvMIndex (d : ℕ) : CompactSpace (CvMIndex d) :=
  inferInstanceAs (CompactSpace (Corner d × (Fin d → Set.Icc (0:ℝ) 1)))

instance cornerMeasure.instIsProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (cornerMeasure d) := by
  unfold cornerMeasure
  constructor
  rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul]
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)]

instance cvmIndexMeasure.instIsProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (cvmIndexMeasure d) :=
  Measure.prod.instIsProbabilityMeasure (cornerMeasure d) volume

instance cvmIndexMeasure.instIsFiniteMeasureOnCompacts (d : ℕ) :
    IsFiniteMeasureOnCompacts (cvmIndexMeasure d) :=
  isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mp inferInstance

/-- **The general-`d` Fubini/product-measure decoupling for `cvmIndexMeasure d`.** Combines the
discrete corner decoupling (`cornerMeasure_integral_prod_eq_prod`, `CvMCornerMeasureFubini.lean`)
with Mathlib's continuous Pi-measure Fubini theorem (`integral_fintype_prod_volume_eq_prod`) via
ordinary two-factor Fubini for `cvmIndexMeasure d`'s own `Measure.prod` structure. -/
lemma cvmIndexMeasure_integral_prod_eq_prod {d : ℕ} (g : Fin d → Bool → ℝ → ℝ)
    (hg : ∀ i (c : Bool), Continuous (g i c)) :
    ∫ l : CvMIndex d, (∏ i, g i (l.1 i) (l.pt i)) ∂(cvmIndexMeasure d) =
      ∏ i, (((∫ y in (0:ℝ)..1, g i false y) + (∫ y in (0:ℝ)..1, g i true y)) / 2) := by
  show ∫ l : Corner d × (Fin d → Set.Icc (0:ℝ) 1), (∏ i, g i (l.1 i) (l.2 i : ℝ)) ∂
      ((cornerMeasure d).prod volume) =
      ∏ i, (((∫ y in (0:ℝ)..1, g i false y) + (∫ y in (0:ℝ)..1, g i true y)) / 2)
  have hcont : Continuous (fun l : Corner d × (Fin d → Set.Icc (0:ℝ) 1) =>
      ∏ i, g i (l.1 i) (l.2 i : ℝ)) := by
    apply continuous_finsetProd
    intro i _
    rw [continuous_prod_of_discrete_left (α := Corner d)]
    intro c
    exact (hg i (c i)).comp (continuous_subtype_val.comp (continuous_apply i))
  have hinteg : Integrable (fun l : Corner d × (Fin d → Set.Icc (0:ℝ) 1) =>
      ∏ i, g i (l.1 i) (l.2 i : ℝ)) ((cornerMeasure d).prod volume) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hinteg]
  have hinner : ∀ c : Corner d,
      (∫ x : Fin d → Set.Icc (0:ℝ) 1, ∏ i, g i (c i) (x i : ℝ)) =
        ∏ i, ∫ y : Set.Icc (0:ℝ) 1, g i (c i) (y : ℝ) :=
    fun c => integral_fintype_prod_volume_eq_prod (fun i (y : Set.Icc (0:ℝ) 1) => g i (c i) (y:ℝ))
  simp_rw [hinner]
  have hbridge : ∀ i (c : Bool), (∫ y : Set.Icc (0:ℝ) 1, g i c (y:ℝ)) =
      ∫ y in (0:ℝ)..1, g i c y := by
    intro i c
    rw [integral_subtype measurableSet_Icc]
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [← integral_Icc_eq_integral_Ioc]
  have hcorner : ∀ c : Corner d, (∏ i, ∫ y : Set.Icc (0:ℝ) 1, g i (c i) (y:ℝ)) =
      ∏ i, (fun b => ∫ y in (0:ℝ)..1, g i b y) (c i) := by
    intro c
    apply Finset.prod_congr rfl
    intro i _
    exact hbridge i (c i)
  simp_rw [hcorner]
  exact cornerMeasure_integral_prod_eq_prod (fun i b => ∫ y in (0:ℝ)..1, g i b y)

/-! ## The tensor eigenfunction and cross-moment -/

/-- The general-`d` tensor eigenfunction candidate. -/
noncomputable def cvmEigTensor {d : ℕ} (k : Fin d → ℕ) (l : CvMIndex d) : ℝ :=
  ∏ i, cvmEig1 (l.1 i) (k i) (l.pt i)

/-- The cross-moment `m_k = ∫ cornerCdf1(c,x) cvmEig1(c,k,x) dν₁(c,x)`. Zero exactly when `k` is
odd — the parity obstruction that gates the tensor eigenfunction theorem. -/
noncomputable def crossMoment (k : ℕ) : ℝ :=
  ((∫ y in (0:ℝ)..1, cornerCdf1 false y * cvmEig1 false k y) +
    (∫ y in (0:ℝ)..1, cornerCdf1 true y * cvmEig1 true k y)) / 2

lemma crossMoment_eq_zero_of_odd {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) : crossMoment k = 0 := by
  unfold crossMoment cornerCdf1 cvmEig1
  have h1 : (∫ y in (0:ℝ)..1, y * (1 * Real.sqrt 2 * sin ((k:ℝ) * π * y))) =
      Real.sqrt 2 * ∫ y in (0:ℝ)..1, y * sin ((k:ℝ)*π*y) := by
    rw [← intervalIntegral.integral_const_mul]; apply integral_congr; intro y _; ring
  have h2 : (∫ y in (0:ℝ)..1, (1 - y) * ((-1) * Real.sqrt 2 * sin ((k:ℝ) * π * y))) =
      -Real.sqrt 2 * ∫ y in (0:ℝ)..1, (1 - y) * sin ((k:ℝ)*π*y) := by
    rw [← intervalIntegral.integral_const_mul]; apply integral_congr; intro y _; ring
  simp only [ite_eq_right (Bool.false_ne_true), ite_eq_left]
  rw [h1, h2, id_integral_eq k hk, oneSub_integral_eq k hk]
  obtain ⟨m, hm⟩ := hodd
  have hpow : (-1:ℝ)^(k+1) = 1 := by
    rw [hm]
    have he : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [he, pow_mul]
    norm_num
  rw [hpow]
  ring

/-- `crossMoment 0 = 0`: mode `j = 0` gives `sin (0·π·y) = 0` identically, so both
integrands (and hence both integrals) vanish. Needed alongside
`crossMoment_eq_zero_of_odd` to know the `j = 0` term of `secularFunction`'s `∑' j : ℕ`
also vanishes (the parity gate only covers `1 ≤ k`). -/
@[simp] lemma crossMoment_zero : crossMoment 0 = 0 := by
  unfold crossMoment cornerCdf1 cvmEig1
  norm_num

/-- Closed form for the cross-moment when `k` is even:
`m_k = −√2/(kπ)`. -/
theorem crossMoment_even_closed_form {k : ℕ} (hk : 1 ≤ k) (h_even : Even k) : crossMoment k = -Real.sqrt 2 / ((k : ℝ) * π) := by
  rcases h_even with ⟨m, hm⟩
  -- k = 2*m
  have h_int1 : (∫ y in (0:ℝ)..1, y * sin ((k : ℝ) * π * y)) = (-1 : ℝ) ^ (k + 1) / ((k : ℝ) * π) :=
    id_integral_eq k hk
  have h_int2 : (∫ y in (0:ℝ)..1, (1 - y) * sin ((k : ℝ) * π * y)) = 1 / ((k : ℝ) * π) :=
    oneSub_integral_eq k hk
  unfold crossMoment cornerCdf1 cvmEig1
  simp only [ite_eq_right (Bool.false_ne_true), ite_eq_left]
  rw [show (∫ y in (0:ℝ)..1, y * (1 * Real.sqrt 2 * sin ((k : ℝ) * π * y))) =
        Real.sqrt 2 * (∫ y in (0:ℝ)..1, y * sin ((k : ℝ) * π * y)) from
      by rw [← intervalIntegral.integral_const_mul]; apply integral_congr; intro y _; ring,
    show (∫ y in (0:ℝ)..1, (1 - y) * ((-1 : ℝ) * Real.sqrt 2 * sin ((k : ℝ) * π * y))) =
        (-Real.sqrt 2) * (∫ y in (0:ℝ)..1, (1 - y) * sin ((k : ℝ) * π * y)) from
      by rw [← intervalIntegral.integral_const_mul]; apply integral_congr; intro y _; ring]
  rw [h_int1, h_int2]
  have h_pow : (-1 : ℝ) ^ (k + 1) = -1 := by
    rw [hm]
    norm_num
  rw [h_pow]
  ring

/-- The per-coordinate function used to decouple `sumTerm j l t * cvmEigTensor k l`: for `i ∈ t`,
the "eigen" factor; for `i ∉ t`, the "cross-moment" factor. -/
noncomputable def gFun {d : ℕ} (j : CvMIndex d) (k : Fin d → ℕ) (t : Finset (Fin d))
    (i : Fin d) (c : Bool) (x : ℝ) : ℝ :=
  if i ∈ t then cvmCov1 (j.1 i) c (j.pt i) x * cvmEig1 c (k i) x
  else cornerCdf1 (j.1 i) (j.pt i) * cornerCdf1 c x * cvmEig1 c (k i) x

lemma prod_ite_mem_eq {d : ℕ} (t : Finset (Fin d)) (A B : Fin d → ℝ) :
    (∏ i, if i ∈ t then A i else B i) = (∏ i ∈ t, A i) * ∏ i ∈ tᶜ, B i := by
  classical
  rw [← Finset.prod_mul_prod_compl t (fun i => if i ∈ t then A i else B i)]
  congr 1
  · apply Finset.prod_congr rfl; intro i hi; rw [ite_eq_left hi]
  · apply Finset.prod_congr rfl; intro i hi; rw [Finset.mem_compl] at hi; rw [ite_eq_right hi]

lemma sumTerm_mul_eigTensor_eq_prod {d : ℕ} (j : CvMIndex d) (k : Fin d → ℕ) (t : Finset (Fin d))
    (l : CvMIndex d) :
    sumTerm j l t * cvmEigTensor k l = ∏ i, gFun j k t i (l.1 i) (l.pt i) := by
  classical
  unfold gFun
  rw [prod_ite_mem_eq]
  unfold sumTerm cvmEigTensor
  rw [← Finset.prod_mul_prod_compl t (fun i => cvmEig1 (l.1 i) (k i) (l.pt i))]
  have heq : (Finset.univ \ t) = tᶜ := by ext i; simp
  rw [heq]
  rw [show (∏ i ∈ t, cvmCov1 (j.1 i) (l.1 i) (j.pt i) (l.pt i)) *
        (∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * cornerCdf1 (l.1 i) (l.pt i))
        * ((∏ i ∈ t, cvmEig1 (l.1 i) (k i) (l.pt i)) * ∏ i ∈ tᶜ, cvmEig1 (l.1 i) (k i) (l.pt i))
      = ((∏ i ∈ t, cvmCov1 (j.1 i) (l.1 i) (j.pt i) (l.pt i)) *
          (∏ i ∈ t, cvmEig1 (l.1 i) (k i) (l.pt i))) *
        ((∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * cornerCdf1 (l.1 i) (l.pt i)) *
          (∏ i ∈ tᶜ, cvmEig1 (l.1 i) (k i) (l.pt i))) from by ring]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- The per-`t` integral value, factored via `cvmIndexMeasure_integral_prod_eq_prod`. -/
lemma sumTerm_integral_eq {d : ℕ} (j : CvMIndex d) (k : Fin d → ℕ) (hk : ∀ i, 1 ≤ k i)
    (t : Finset (Fin d)) :
    ∫ l, sumTerm j l t * cvmEigTensor k l ∂(cvmIndexMeasure d) =
      (∏ i ∈ t, (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i)) *
        ∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i) := by
  classical
  have hcong : (fun l => sumTerm j l t * cvmEigTensor k l) =
      (fun l => ∏ i, gFun j k t i (l.1 i) (l.pt i)) := by
    funext l; exact sumTerm_mul_eigTensor_eq_prod j k t l
  rw [hcong]
  have hgcont : ∀ i (c : Bool), Continuous (gFun j k t i c) := by
    intro i c
    unfold gFun
    by_cases hi : i ∈ t
    · simp only [hi, ite_true]
      unfold cvmCov1 crossFactorPair cornerCdf1
      cases c <;> cases (j.1 i) <;> simp <;>
        (unfold cvmEig1; simp; fun_prop)
    · simp only [hi, ite_false]
      unfold cornerCdf1 cvmEig1
      cases c <;> cases (j.1 i) <;> simp <;> fun_prop
  rw [cvmIndexMeasure_integral_prod_eq_prod (gFun j k t) hgcont]
  have hfactor : ∀ i, (((∫ y in (0:ℝ)..1, gFun j k t i false y) +
      (∫ y in (0:ℝ)..1, gFun j k t i true y)) / 2) =
      if i ∈ t then (1 / (π ^ 2 * (k i : ℝ) ^ 2)) * cvmEig1 (j.1 i) (k i) (j.pt i)
      else cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i) := by
    intro i
    unfold gFun
    by_cases hi : i ∈ t
    · simp only [hi, ite_true]
      have := cvmEig1_eigen_eq (k i) (hk i) (j.1 i) (j.pt_mem i)
      linarith [this]
    · simp only [hi, ite_false]
      unfold crossMoment
      have heq : ∀ c y, cornerCdf1 (j.1 i) (j.pt i) * cornerCdf1 c y * cvmEig1 c (k i) y =
          cornerCdf1 (j.1 i) (j.pt i) * (cornerCdf1 c y * cvmEig1 c (k i) y) := fun c y => by ring
      simp_rw [heq]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
  simp_rw [hfactor]
  exact prod_ite_mem_eq t _ _

/-- Every non-`univ` term vanishes, given all `k i` odd. -/
lemma sumTerm_integral_eq_zero {d : ℕ} (j : CvMIndex d) (k : Fin d → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hodd : ∀ i, Odd (k i)) (t : Finset (Fin d)) (ht : t ≠ Finset.univ) :
    ∫ l, sumTerm j l t * cvmEigTensor k l ∂(cvmIndexMeasure d) = 0 := by
  classical
  rw [sumTerm_integral_eq j k hk t]
  have htc : tᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hcontra
    exact ht ((Finset.compl_eq_empty_iff t).mp hcontra)
  obtain ⟨i0, hi0⟩ := htc
  have hzero : (∏ i ∈ tᶜ, cornerCdf1 (j.1 i) (j.pt i) * crossMoment (k i)) = 0 := by
    apply Finset.prod_eq_zero hi0
    rw [crossMoment_eq_zero_of_odd (hk i0) (hodd i0)]
    ring
  rw [hzero]
  ring

/-- The `univ` term equals `tensorEigenval d k * cvmEigTensor k j`. -/
lemma sumTerm_integral_univ_eq {d : ℕ} (j : CvMIndex d) (k : Fin d → ℕ+) :
    ∫ l, sumTerm j l Finset.univ * cvmEigTensor (fun i => (k i : ℕ)) l ∂(cvmIndexMeasure d) =
      tensorEigenval d k * cvmEigTensor (fun i => (k i : ℕ)) j := by
  have hk : ∀ i, 1 ≤ (k i : ℕ) := fun i => (k i).pos
  rw [sumTerm_integral_eq j (fun i => (k i : ℕ)) hk Finset.univ]
  simp only [Finset.compl_univ, Finset.prod_empty, mul_one]
  unfold tensorEigenval cvmEigTensor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

lemma sumTerm_mul_eigTensor_integrable {d : ℕ} (j : CvMIndex d) (k : Fin d → ℕ) (t : Finset (Fin d)) :
    Integrable (fun l => sumTerm j l t * cvmEigTensor k l) (cvmIndexMeasure d) := by
  classical
  have hcong : (fun l => sumTerm j l t * cvmEigTensor k l) =
      (fun l => ∏ i, gFun j k t i (l.1 i) (l.pt i)) := by
    funext l; exact sumTerm_mul_eigTensor_eq_prod j k t l
  rw [hcong]
  show Integrable (fun l : Corner d × (Fin d → Set.Icc (0:ℝ) 1) =>
      ∏ i, gFun j k t i (l.1 i) (l.2 i : ℝ)) ((cornerMeasure d).prod volume)
  have hgcont : ∀ i (c : Bool), Continuous (gFun j k t i c) := by
    intro i c
    unfold gFun
    by_cases hi : i ∈ t
    · simp only [hi, ite_true]
      unfold cvmCov1 crossFactorPair cornerCdf1
      cases c <;> cases (j.1 i) <;> simp <;>
        (unfold cvmEig1; simp; fun_prop)
    · simp only [hi, ite_false]
      unfold cornerCdf1 cvmEig1
      cases c <;> cases (j.1 i) <;> simp <;> fun_prop
  have hcont : Continuous (fun l : Corner d × (Fin d → Set.Icc (0:ℝ) 1) =>
      ∏ i, gFun j k t i (l.1 i) (l.2 i : ℝ)) := by
    apply continuous_finsetProd
    intro i _
    rw [continuous_prod_of_discrete_left (α := Corner d)]
    intro c
    exact (hgcont i (c i)).comp (continuous_subtype_val.comp (continuous_apply i))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The general-`d` odd-multi-index Karhunen--Loève tensor eigenfunction theorem.** For every
`k : Fin d → ℕ+` with all `(k i : ℕ)` odd, and `d ≥ 1`, the tensor function `cvmEigTensor k` is a
genuine eigenfunction of the CvM covariance operator on `CvMIndex d`, with eigenvalue exactly
`tensorEigenval d k`. This closes Limitation 2's general-`d` odd-index sector — see the module
docstring for what remains open (the even-index sectors). -/
theorem cvmEigTensor_eigen_eq {d : ℕ} (hd : 1 ≤ d) (k : Fin d → ℕ+)
    (hodd : ∀ i, Odd (k i : ℕ)) (j : CvMIndex d) :
    cvmIntegralOperator (cvmIndexMeasure d) (cvmEigTensor (fun i => (k i : ℕ))) j =
      tensorEigenval d k * cvmEigTensor (fun i => (k i : ℕ)) j := by
  classical
  have hk : ∀ i, 1 ≤ (k i : ℕ) := fun i => (k i).pos
  unfold cvmIntegralOperator
  have hcongr : (fun l => CvMCov j l * cvmEigTensor (fun i => (k i : ℕ)) l) =
      (fun l => ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        sumTerm j l t * cvmEigTensor (fun i => (k i : ℕ)) l) := by
    funext l
    rw [CvMCov_eq_sum, Finset.sum_mul]
  rw [hcongr]
  rw [integral_finsetSum _ (fun t _ => sumTerm_mul_eigTensor_integrable j _ t)]
  have hne : Finset.univ ≠ (∅ : Finset (Fin d)) := by
    have : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr
      ⟨⟨0, hd⟩⟩
    exact this.ne_empty
  have hmem : (Finset.univ : Finset (Fin d)) ∈
      (Finset.univ : Finset (Fin d)).powerset.erase ∅ := by
    rw [Finset.mem_erase]
    exact ⟨hne, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hzero : ∑ t ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).erase Finset.univ,
      ∫ l, sumTerm j l t * cvmEigTensor (fun i => (k i : ℕ)) l ∂(cvmIndexMeasure d) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_erase, Finset.mem_erase] at ht
    exact sumTerm_integral_eq_zero j _ hk hodd t ht.1
  rw [hzero, add_zero]
  exact sumTerm_integral_univ_eq j k

end SteinGate
