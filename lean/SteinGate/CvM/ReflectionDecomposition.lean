/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Reflection-group decomposition of the limit covariance operator `T_d`

The library's limit operator is `cvmIntegralOperator (cvmIndexMeasure d)`, the integral operator
on `L²(ν_d)`, `ν_d = (uniform on corners) ⊗ Leb`, with kernel `CvMCov`.  This file formalises the
thesis theorem "Decomposition" (sections (a), (b)) for exactly this operator.

* Reflections.  `reflQ c : Q → Q` (`Q = [0,1]^d`) reflects the coordinates with `c k = true`;
  it is a measure-preserving involution (`measurePreserving_reflQ`).
* Kernel in reflected coordinates (`CvMCov_refl`):
    `K_d((c, r_c y), (c', r_{c'} y')) = Π_k p_{(c ⊕ c')_k}(y_k, y'_k) - Π y_k · Π y'_k`,
  with `p_0 = min`, `p_1 = (· + · - 1)^+` (`pb`).
* Characters (`chi s c = Π_{k : s k} (-1)^{c k}`): multiplicativity, orthogonality
  (`chi_orthogonal_sum`), completeness (`sum_chi_mul`) and the two character sums used in
  the proof (`sum_chi_pb`, `sum_chi`).
* (a) `integral_decomp`: for `f(c,x) = φ_c(r_c x)`, `∫ f dν_d = 2^{-d} Σ_c ∫ φ_c` (unitary
  equivalence with `L²(Q)^𝒞`); `liftChar_orthogonal`: the subspaces
  `H_s = {(c,x) ↦ χ_s(c) ψ(r_c x)}` are mutually orthogonal and each map `ψ ↦ f_{s,ψ}` is an
  isometry; `decompose_pointwise`: every function on the index set is the sum of its `H_s`
  components.
* (b) `cvmOperator_liftChar`: `T_d f_{s,ψ} = f_{s, S_s ψ - 1[s=+] ⟨u^{⊗d},ψ⟩ u^{⊗d}}`, where
  `S_s` has kernel `Π_k ½ (p_0 + σ_k p_1)(y_k, y'_k)` (the tensor product of the one-dimensional
  operators `S_±`) and `u(y) = Π y_k`.  Hence every `H_s` is invariant and `T_d|_{H_s}` acts as
  `S_s` (for `s ≠ (+,…,+)`) or `S_+^{⊗d} - ⟨u^{⊗d},·⟩ u^{⊗d}` (for `s = (+,…,+)`).

Scope: bounded measurable `ψ` (so all integrals are finite); the Hilbert-space completion
(`L²`) is not set up here. Part (c), the spectra of `S_±`, is in `SectorEigenpairs.lean`.
-/
import Mathlib
import SteinGate.CvM.CvMEigenTensorGeneralD

open MeasureTheory SteinGate

namespace SteinGate

variable {d : ℕ}

/-- The cube `Q = [0,1]^d`, as the second factor of `CvMIndex d`. -/
abbrev Qd (d : ℕ) := Fin d → Set.Icc (0 : ℝ) 1

/-! ### Reflections -/

noncomputable def reflI (b : Bool) (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if b then unitInterval.symm t else t

lemma coe_reflI (b : Bool) (t : Set.Icc (0 : ℝ) 1) :
    ((reflI b t : Set.Icc (0 : ℝ) 1) : ℝ) = if b then 1 - (t : ℝ) else (t : ℝ) := by
  unfold reflI
  cases b
  · simp
  · simp [unitInterval.coe_symm_eq]

lemma reflI_involutive (b : Bool) : Function.Involutive (reflI b) := by
  intro t
  apply Subtype.ext
  rw [coe_reflI, coe_reflI]
  cases b <;> simp

lemma measurable_reflI (b : Bool) : Measurable (reflI b) := by
  unfold reflI
  cases b
  · exact measurable_id
  · exact unitInterval.measurable_symm

lemma measurePreserving_reflI (b : Bool) : MeasurePreserving (reflI b) volume volume := by
  cases b
  · have : reflI false = id := by funext t; simp [reflI]
    rw [this]; exact MeasurePreserving.id volume
  · exact unitInterval.measurePreserving_symm

noncomputable def reflQ (c : Corner d) (y : Qd d) : Qd d := fun k => reflI (c k) (y k)

lemma coe_reflQ (c : Corner d) (y : Qd d) (k : Fin d) :
    ((reflQ c y k : Set.Icc (0 : ℝ) 1) : ℝ) = if c k then 1 - (y k : ℝ) else (y k : ℝ) :=
  coe_reflI _ _

lemma reflQ_involutive (c : Corner d) : Function.Involutive (reflQ c) :=
  fun y => funext fun k => reflI_involutive (c k) (y k)

lemma measurable_reflQ (c : Corner d) : Measurable (reflQ c) :=
  Measurable.of_eval fun k => (measurable_reflI (c k)).comp (measurable_pi_apply k)

lemma measurePreserving_reflQ (c : Corner d) :
    MeasurePreserving (reflQ c) (volume : Measure (Qd d)) volume :=
  measurePreserving_pi (fun _ => (volume : Measure (Set.Icc (0 : ℝ) 1)))
    (fun _ => (volume : Measure (Set.Icc (0 : ℝ) 1))) (fun k => measurePreserving_reflI (c k))

noncomputable def reflEquiv (c : Corner d) : Qd d ≃ᵐ Qd d where
  toEquiv := (reflQ_involutive c).toPerm _
  measurable_toFun := measurable_reflQ c
  measurable_invFun := measurable_reflQ c

lemma integral_reflQ (c : Corner d) (g : Qd d → ℝ) :
    ∫ y, g (reflQ c y) = ∫ y, g y :=
  MeasurePreserving.integral_comp (measurePreserving_reflQ c) (reflEquiv c).measurableEmbedding g

/-! ### Kernel in reflected coordinates -/

/-- The two coordinate overlaps: `p_0 = min`, `p_1 = (t + s - 1)^+`. -/
noncomputable def pb (b : Bool) (t s : ℝ) : ℝ := if b then max 0 (t + s - 1) else min t s

lemma pb_false (t s : ℝ) : pb false t s = min t s := rfl
lemma pb_true (t s : ℝ) : pb true t s = max 0 (t + s - 1) := rfl

lemma crossFactorPair_refl (a b : Bool) (t s : ℝ) :
    crossFactorPair a b (if a then 1 - t else t) (if b then 1 - s else s) = pb (xor a b) t s := by
  cases a <;> cases b
  · show crossFactorPair false false t s = pb false t s
    simp [crossFactorPair, pb]
  · show crossFactorPair false true t (1 - s) = pb true t s
    simp only [crossFactorPair, pb_true]
    simp only [Bool.false_eq_true, ite_false]
    congr 1; ring
  · show crossFactorPair true false (1 - t) s = pb true t s
    simp only [crossFactorPair, pb_true]
    simp only [Bool.true_eq_false, ite_false, ite_true]
    congr 1; ring
  · show crossFactorPair true true (1 - t) (1 - s) = pb false t s
    simp only [crossFactorPair, pb_false]
    simp only [ite_true]
    rw [max_sub_sub_left]; ring

lemma CvMCov_refl (c c' : Corner d) (y y' : Qd d) :
    CvMCov ((c, reflQ c y) : CvMIndex d) ((c', reflQ c' y') : CvMIndex d)
      = ∏ k, pb (xor (c k) (c' k)) (y k) (y' k) - (∏ k, (y k : ℝ)) * ∏ k, (y' k : ℝ) := by
  unfold CvMCov crossPairProb cornerCdf
  have hpt : ∀ (c : Corner d) (y : Qd d) (k : Fin d),
      (CvMIndex.pt ((c, reflQ c y) : CvMIndex d)) k = if c k then 1 - (y k : ℝ) else (y k : ℝ) :=
    fun c y k => coe_reflQ c y k
  have h1 : ∀ k : Fin d, crossFactorPair (c k) (c' k)
      (CvMIndex.pt ((c, reflQ c y) : CvMIndex d) k) (CvMIndex.pt ((c', reflQ c' y') : CvMIndex d) k)
      = pb (xor (c k) (c' k)) (y k) (y' k) := by
    intro k
    rw [hpt, hpt]
    exact crossFactorPair_refl _ _ _ _
  have h2 : ∀ (c : Corner d) (y : Qd d), (∏ k : Fin d, if c k then 1 - CvMIndex.pt ((c, reflQ c y) : CvMIndex d) k
      else CvMIndex.pt ((c, reflQ c y) : CvMIndex d) k) = ∏ k, (y k : ℝ) := by
    intro c y
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [hpt]
    cases c k <;> simp
  show (∏ k : Fin d, crossFactorPair (c k) (c' k) (CvMIndex.pt ((c, reflQ c y) : CvMIndex d) k)
      (CvMIndex.pt ((c', reflQ c' y') : CvMIndex d) k)) -
      (∏ k : Fin d, if c k then 1 - CvMIndex.pt ((c, reflQ c y) : CvMIndex d) k
        else CvMIndex.pt ((c, reflQ c y) : CvMIndex d) k) *
      (∏ k : Fin d, if c' k then 1 - CvMIndex.pt ((c', reflQ c' y') : CvMIndex d) k
        else CvMIndex.pt ((c', reflQ c' y') : CvMIndex d) k) = _
  rw [Finset.prod_congr rfl (fun k _ => h1 k), h2 c y, h2 c' y']

/-! ### Characters of `(ℤ/2)^d` -/

/-- `χ_s(c) = Π_{k : s k = true} (-1)^{c k}` (`s k = true` means the sign `−` in coordinate `k`). -/
def chi (s c : Corner d) : ℝ := ∏ k, (if s k && c k then (-1 : ℝ) else 1)

/-- `σ_k = -1` if `s k` (sign `−`) and `+1` otherwise. -/
def cornerSgn (s : Corner d) (k : Fin d) : ℝ := if s k then -1 else 1

lemma sum_corner_prod (f : Fin d → Bool → ℝ) :
    ∑ c : Corner d, ∏ k, f k (c k) = ∏ k, (f k true + f k false) := by
  have := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at this
  simp only [Fintype.sum_bool] at this
  rw [← this]

lemma chi_xor_right (s c c' : Corner d) :
    chi s (fun k => xor (c k) (c' k)) = chi s c * chi s c' := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  cases hs : s k <;> cases hc : c k <;> cases hc' : c' k <;> simp [hs, hc, hc']

lemma chi_self (s c : Corner d) : chi s c * chi s c = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  cases hs : s k <;> cases hc : c k <;> simp

lemma chi_symm (s c : Corner d) : chi s c = chi c s := by
  unfold chi
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [Bool.and_comm]

lemma chi_xor_left (s s' c : Corner d) :
    chi (fun k => xor (s k) (s' k)) c = chi s c * chi s' c := by
  rw [chi_symm, chi_xor_right, chi_symm s c, chi_symm s' c]

lemma sum_chi (s : Corner d) : ∑ b : Corner d, chi s b = if (∀ k, s k = false) then 2 ^ d else 0 := by
  unfold chi
  rw [sum_corner_prod (fun k β => if s k && β then (-1 : ℝ) else 1)]
  by_cases h : ∀ k, s k = false
  · rw [if_pos h]
    have : ∀ k : Fin d, ((if s k && true then (-1 : ℝ) else 1) + (if s k && false then (-1 : ℝ) else 1)) = 2 := by
      intro k; rw [h k]; norm_num
    rw [Finset.prod_congr rfl (fun k _ => this k)]
    simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨k0, hk0⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
    have : s k0 = true := by simpa using hk0
    rw [this]; norm_num

lemma sum_chi_left (c : Corner d) : ∑ s : Corner d, chi s c = if (∀ k, c k = false) then 2 ^ d else 0 := by
  simp_rw [chi_symm _ c]
  exact sum_chi c

lemma xor_eq_false_iff (s s' : Corner d) : (∀ k, xor (s k) (s' k) = false) ↔ s = s' := by
  constructor
  · intro h; funext k; have := h k; cases hs : s k <;> cases hs' : s' k <;> simp_all
  · intro h k; rw [h]; simp

/-- Orthogonality of characters: `2^{-d} Σ_c χ_s(c) χ_{s'}(c) = 1[s = s']`. -/
lemma chi_orthogonal_sum (s s' : Corner d) :
    (1 / (2 : ℝ) ^ d) * ∑ c : Corner d, chi s c * chi s' c = if s = s' then 1 else 0 := by
  have h : ∀ c : Corner d, chi s c * chi s' c = chi (fun k => xor (s k) (s' k)) c :=
    fun c => (chi_xor_left s s' c).symm
  simp_rw [h]
  rw [sum_chi]
  by_cases hss : s = s'
  · have : ∀ k, xor (s k) (s' k) = false := (xor_eq_false_iff s s').2 hss
    rw [if_pos this, if_pos hss]
    field_simp
  · have : ¬ ∀ k, xor (s k) (s' k) = false := fun h' => hss ((xor_eq_false_iff s s').1 h')
    rw [if_neg this, if_neg hss]; simp

/-- Completeness of characters: `Σ_s χ_s(c) χ_s(c') = 2^d 1[c = c']`. -/
lemma sum_chi_mul (c c' : Corner d) :
    ∑ s : Corner d, chi s c * chi s c' = if c = c' then 2 ^ d else 0 := by
  have h : ∀ s : Corner d, chi s c * chi s c' = chi s (fun k => xor (c k) (c' k)) := by
    intro s; rw [← chi_xor_right]
  simp_rw [h]
  rw [sum_chi_left]
  by_cases hcc : c = c'
  · have : ∀ k, xor (c k) (c' k) = false := (xor_eq_false_iff c c').2 hcc
    simp only [this, implies_true, if_true]; rw [if_pos hcc]
  · have : ¬ ∀ k, xor (c k) (c' k) = false := fun h' => hcc ((xor_eq_false_iff c c').1 h')
    rw [if_neg this, if_neg hcc]

/-! ### The sector operators -/

/-- Tensor-product kernel `Π_k ½ (p_0 + σ_k p_1)(y_k, y'_k)` of `S_s = ⊗_k S_{s_k}`. -/
noncomputable def Ks (s : Corner d) (y y' : Qd d) : ℝ :=
  ∏ k, ((1 / 2) * (pb false (y k) (y' k) + cornerSgn s k * pb true (y k) (y' k)))

/-- `u^{⊗d}(y) = Π_k y_k`. -/
noncomputable def uvec (y : Qd d) : ℝ := ∏ k, (y k : ℝ)

/-- The action of `T_d` on the sector `H_s` (in the variable `ψ`):
`S_s ψ - 1[s = (+,…,+)] ⟨u^{⊗d}, ψ⟩ u^{⊗d}`. -/
noncomputable def Sop (s : Corner d) (ψ : Qd d → ℝ) (y : Qd d) : ℝ :=
  (∫ y', Ks s y y' * ψ y') - (if (∀ k, s k = false) then uvec y * ∫ y', uvec y' * ψ y' else 0)

/-- The element of `H_s` with profile `ψ`: `(c, x) ↦ χ_s(c) ψ(r_c x)`. -/
noncomputable def liftChar (s : Corner d) (ψ : Qd d → ℝ) (l : CvMIndex d) : ℝ :=
  chi s l.1 * ψ (reflQ l.1 l.2)

lemma sum_chi_pb (s : Corner d) (t u : Qd d) :
    (1 / (2 : ℝ) ^ d) * ∑ b : Corner d, chi s b * ∏ k, pb (b k) (t k) (u k) = Ks s t u := by
  unfold chi Ks
  have h1 : ∀ b : Corner d, (∏ k, (if s k && b k then (-1 : ℝ) else 1)) * ∏ k, pb (b k) (t k) (u k)
      = ∏ k, ((if s k && b k then (-1 : ℝ) else 1) * pb (b k) (t k) (u k)) := by
    intro b; rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [sum_corner_prod (fun k β => (if s k && β then (-1 : ℝ) else 1) * pb β (t k) (u k))]
  have h2 : ∀ k : Fin d, ((if s k && true then (-1 : ℝ) else 1) * pb true (t k) (u k)
      + (if s k && false then (-1 : ℝ) else 1) * pb false (t k) (u k))
      = 2 * ((1 / 2) * (pb false (t k) (u k) + cornerSgn s k * pb true (t k) (u k))) := by
    intro k; unfold cornerSgn; cases s k <;> simp <;> ring
  rw [Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp

/-! ### Measurability and bounds -/

lemma continuous_coe_Qd (k : Fin d) : Continuous (fun y : Qd d => (y k : ℝ)) :=
  continuous_subtype_val.comp (continuous_apply k)

lemma pb_mem (b : Bool) {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pb b t s ∧ pb b t s ≤ 1 := by
  cases b
  · simp only [pb, Bool.false_eq_true, ite_false]
    exact ⟨le_min ht.1 hs.1, (min_le_left _ _).trans ht.2⟩
  · simp only [pb, ite_true]
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2, hs.2])⟩

lemma continuous_Ks (s : Corner d) (y : Qd d) : Continuous (fun y' : Qd d => Ks s y y') := by
  unfold Ks
  simp only [pb_false, pb_true]
  refine continuous_finsetProd _ (fun k _ => ?_)
  have := continuous_coe_Qd (d := d) k
  fun_prop

lemma continuous_uvec : Continuous (fun y : Qd d => uvec y) := by
  unfold uvec
  exact continuous_finsetProd _ (fun k _ => continuous_coe_Qd k)

lemma abs_Ks_le (s : Corner d) (y y' : Qd d) : |Ks s y y'| ≤ 1 := by
  unfold Ks
  rw [← Real.norm_eq_abs, norm_prod]
  refine Finset.prod_le_one₀ (fun k _ => norm_nonneg _) (fun k _ => ?_)
  have h0 := pb_mem false (y k).2 (y' k).2
  have h1 := pb_mem true (y k).2 (y' k).2
  rw [Real.norm_eq_abs, abs_le]
  unfold cornerSgn
  cases s k <;> simp <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma abs_uvec_le (y : Qd d) : |uvec y| ≤ 1 := by
  unfold uvec
  rw [← Real.norm_eq_abs, norm_prod]
  refine Finset.prod_le_one₀ (fun k _ => norm_nonneg _) (fun k _ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (y k).2.1]
  exact (y k).2.2

lemma abs_chi_le (s c : Corner d) : |chi s c| ≤ 1 := by
  unfold chi
  rw [← Real.norm_eq_abs, norm_prod]
  refine Finset.prod_le_one₀ (fun k _ => norm_nonneg _) (fun k _ => ?_)
  split_ifs <;> simp

lemma integrable_cont_mul (g : Qd d → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ y, |g y| ≤ M)
    (ψ : Qd d → ℝ) (hψ : Measurable ψ) (C : ℝ) (hb : ∀ y, |ψ y| ≤ C) :
    Integrable (fun y => g y * ψ y) (volume : Measure (Qd d)) := by
  refine Integrable.of_bound (hg.measurable.mul hψ).aestronglyMeasurable (M * C) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM y) (hb y) (abs_nonneg _) ((abs_nonneg _).trans (hM y))


/-! ### (a) The decomposition -/

/-- Fubini for `ν_d = (uniform on corners) ⊗ Leb`: average over corners of the slice integrals. -/
lemma integral_cvmIndex (F : CvMIndex d → ℝ) (hF : Integrable F (cvmIndexMeasure d)) :
    ∫ l, F l ∂(cvmIndexMeasure d) = (1 / (2 : ℝ) ^ d) * ∑ c : Corner d, ∫ x : Qd d, F (c, x) := by
  have h : ∫ l, F l ∂(cvmIndexMeasure d)
      = ∫ l : Corner d × Qd d, F l ∂((cornerMeasure d).prod (volume : Measure (Qd d))) := rfl
  rw [h, integral_prod (fun l : Corner d × Qd d => F l) hF, cornerMeasure_integral_eq, card_corner]
  push_cast
  rw [one_div]

theorem integral_decomp (φ : Corner d → Qd d → ℝ) (hφ : ∀ c, Measurable (φ c)) (C : ℝ)
    (hb : ∀ c y, |φ c y| ≤ C) :
    ∫ l : CvMIndex d, φ l.1 (reflQ l.1 l.2) ∂(cvmIndexMeasure d)
      = (1 / (2 : ℝ) ^ d) * ∑ c, ∫ y, φ c y := by
  have hmeas : Measurable (fun l : CvMIndex d => φ l.1 (reflQ l.1 l.2)) :=
    measurable_from_prod_countable_right
      (f := fun l : Corner d × Qd d => φ l.1 (reflQ l.1 l.2))
      (fun c => (hφ c).comp (measurable_reflQ c))
  have hint : Integrable (fun l : CvMIndex d => φ l.1 (reflQ l.1 l.2)) (cvmIndexMeasure d) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
    filter_upwards with l
    rw [Real.norm_eq_abs]
    exact hb _ _
  have hc : ∀ c : Corner d, ∫ x : Qd d, φ c (reflQ c x) = ∫ y, φ c y :=
    fun c => integral_reflQ c (φ c)
  rw [integral_cvmIndex _ hint]
  simp_rw [hc]

theorem liftChar_orthogonal (s s' : Corner d) (ψ ψ' : Qd d → ℝ) (hψ : Measurable ψ)
    (hψ' : Measurable ψ') (C C' : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |ψ y| ≤ C) (hb' : ∀ y, |ψ' y| ≤ C') :
    ∫ l, liftChar s ψ l * liftChar s' ψ' l ∂(cvmIndexMeasure d)
      = if s = s' then ∫ y, ψ y * ψ' y else 0 := by
  have h : ∫ l, liftChar s ψ l * liftChar s' ψ' l ∂(cvmIndexMeasure d)
      = (1 / (2 : ℝ) ^ d) * ∑ c, ∫ y, (chi s c * ψ y) * (chi s' c * ψ' y) :=
    integral_decomp (fun c y => (chi s c * ψ y) * (chi s' c * ψ' y))
      (fun c => (measurable_const.mul hψ).mul (measurable_const.mul hψ')) (C * C')
      (fun c y => by
        rw [abs_mul, abs_mul, abs_mul]
        have h1 := abs_chi_le s c
        have h2 := abs_chi_le s' c
        have h3 := hb y
        have h4 := hb' y
        have : 0 ≤ C' := (abs_nonneg _).trans h4
        calc |chi s c| * |ψ y| * (|chi s' c| * |ψ' y|) ≤ (1 * C) * (1 * C') :=
            mul_le_mul (mul_le_mul h1 h3 (abs_nonneg _) zero_le_one)
              (mul_le_mul h2 h4 (abs_nonneg _) zero_le_one) (by positivity) (by positivity)
          _ = C * C' := by ring)
  rw [h]
  have h2 : ∀ c : Corner d, ∫ y, (chi s c * ψ y) * (chi s' c * ψ' y)
      = (chi s c * chi s' c) * ∫ y, ψ y * ψ' y := by
    intro c
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only; ring
  simp_rw [h2]
  rw [← Finset.sum_mul, ← mul_assoc, chi_orthogonal_sum s s']
  split_ifs <;> simp

noncomputable def psiComp (s : Corner d) (f : CvMIndex d → ℝ) (y : Qd d) : ℝ :=
  (1 / (2 : ℝ) ^ d) * ∑ c', chi s c' * f (c', reflQ c' y)

/-- Every function on the index set is the sum of its sector components. -/
theorem decompose_pointwise (f : CvMIndex d → ℝ) (l : CvMIndex d) :
    f l = ∑ s : Corner d, liftChar s (psiComp s f) l := by
  unfold liftChar psiComp
  have h1 : ∀ s : Corner d, chi s l.1 * ((1 / (2 : ℝ) ^ d) *
      ∑ c', chi s c' * f (c', reflQ c' (reflQ l.1 l.2)))
      = (1 / (2 : ℝ) ^ d) * ∑ c', (chi s l.1 * chi s c') * f (c', reflQ c' (reflQ l.1 l.2)) := by
    intro s
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c' _ => by ring)
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_chi_mul]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [reflQ_involutive]
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp
  rfl

/-! ### (b) The action of `T_d` on the sectors -/

lemma continuous_crossFactorPair (a b : Bool) (t : ℝ) : Continuous (crossFactorPair a b t) := by
  unfold crossFactorPair
  split_ifs <;> fun_prop

lemma continuous_CvMCov_right (j : CvMIndex d) (c' : Corner d) :
    Continuous (fun x' : Qd d => CvMCov j ((c', x') : CvMIndex d)) := by
  unfold CvMCov crossPairProb cornerCdf
  refine Continuous.sub ?_ (continuous_const.mul ?_)
  · refine continuous_finsetProd Finset.univ
      (f := fun k (x' : Qd d) => crossFactorPair (j.1 k) (c' k) (j.pt k) (x' k : ℝ))
      (fun k _ => ?_)
    exact (continuous_crossFactorPair _ _ _).comp (continuous_coe_Qd k)
  · show Continuous (fun x' : Qd d => ∏ k : Fin d, (if c' k then 1 - (x' k : ℝ) else (x' k : ℝ)))
    refine continuous_finsetProd _ (fun k _ => ?_)
    by_cases h : c' k = true
    · simp only [h, ite_true]; exact continuous_const.sub (continuous_coe_Qd k)
    · simp only [h, ite_false]; exact continuous_coe_Qd k

lemma reflQ_reflQ (c : Corner d) (y : Qd d) : reflQ c (reflQ c y) = y := reflQ_involutive c y

lemma abs_CvMCov_le (j l : CvMIndex d) : |CvMCov j l| ≤ 1 := by
  have key : ∀ (c c' : Corner d) (y y' : Qd d),
      |CvMCov ((c, reflQ c y) : CvMIndex d) ((c', reflQ c' y') : CvMIndex d)| ≤ 1 := by
    intro c c' y y'
    rw [CvMCov_refl]
    have hK0 : 0 ≤ ∏ k, pb (xor (c k) (c' k)) (y k) (y' k) :=
      Finset.prod_nonneg (fun k _ => (pb_mem _ (y k).2 (y' k).2).1)
    have hK1 : ∏ k, pb (xor (c k) (c' k)) (y k) (y' k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => (pb_mem _ (y k).2 (y' k).2).1)
        (fun k _ => (pb_mem _ (y k).2 (y' k).2).2)
    have hy0 : 0 ≤ ∏ k, (y k : ℝ) := Finset.prod_nonneg (fun k _ => (y k).2.1)
    have hy1 : ∏ k, (y k : ℝ) ≤ 1 := Finset.prod_le_one₀ (fun k _ => (y k).2.1) (fun k _ => (y k).2.2)
    have hy0' : 0 ≤ ∏ k, (y' k : ℝ) := Finset.prod_nonneg (fun k _ => (y' k).2.1)
    have hy1' : ∏ k, (y' k : ℝ) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => (y' k).2.1) (fun k _ => (y' k).2.2)
    have hU0 : 0 ≤ (∏ k, (y k : ℝ)) * ∏ k, (y' k : ℝ) := mul_nonneg hy0 hy0'
    have hU1 : (∏ k, (y k : ℝ)) * ∏ k, (y' k : ℝ) ≤ 1 := mul_le_one₀ hy1 hy0' hy1'
    rw [abs_le]
    constructor <;> linarith
  have := key j.1 l.1 (reflQ j.1 j.2) (reflQ l.1 l.2)
  rw [reflQ_reflQ, reflQ_reflQ] at this
  exact this

lemma chi_eq_mul (s c c' : Corner d) :
    chi s c' = chi s c * chi s (fun k => xor (c k) (c' k)) := by
  rw [chi_xor_right, ← mul_assoc, chi_self, one_mul]

noncomputable def xorEquiv (c : Corner d) : Corner d ≃ Corner d :=
  (show Function.Involutive (fun c' : Corner d => (fun k => xor (c k) (c' k) : Corner d)) from
    fun c' => funext fun k => by
      show xor (c k) (xor (c k) (c' k)) = c' k
      cases hck : c k <;> cases hc' : c' k <;> simp [hck, hc']).toPerm _

lemma pointwise_char_sum (s c : Corner d) (y y' : Qd d) (p : ℝ) :
    (1 / (2 : ℝ) ^ d) * ∑ c' : Corner d,
        ((∏ k, pb (xor (c k) (c' k)) (y k) (y' k)) - uvec y * uvec y') * chi s c' * p
      = chi s c * ((Ks s y y' * p) - (if (∀ k, s k = false) then uvec y * (uvec y' * p) else 0)) := by
  have h1 : ∑ c' : Corner d,
        ((∏ k, pb (xor (c k) (c' k)) (y k) (y' k)) - uvec y * uvec y') * chi s c' * p
      = ∑ b : Corner d,
        ((∏ k, pb (b k) (y k) (y' k)) - uvec y * uvec y') * (chi s c * chi s b) * p := by
    refine Fintype.sum_equiv (xorEquiv c) _ _ (fun c' => ?_)
    show _ = ((∏ k, pb (xor (c k) (c' k)) (y k) (y' k)) - uvec y * uvec y') *
      (chi s c * chi s (fun k => xor (c k) (c' k))) * p
    rw [← chi_eq_mul]
  rw [h1]
  have h2 : ∑ b : Corner d,
        ((∏ k, pb (b k) (y k) (y' k)) - uvec y * uvec y') * (chi s c * chi s b) * p
      = chi s c * p * ((∑ b, chi s b * ∏ k, pb (b k) (y k) (y' k))
          - uvec y * uvec y' * ∑ b, chi s b) := by
    rw [show (∑ b, chi s b * ∏ k, pb (b k) (y k) (y' k)) - uvec y * uvec y' * ∑ b, chi s b
        = ∑ b, (chi s b * ∏ k, pb (b k) (y k) (y' k) - uvec y * uvec y' * chi s b) by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  rw [h2]
  have hA : (1 / (2 : ℝ) ^ d) * ∑ b, chi s b * ∏ k, pb (b k) (y k) (y' k) = Ks s y y' :=
    sum_chi_pb s y y'
  have hB : (1 / (2 : ℝ) ^ d) * ∑ b, chi s b = if (∀ k, s k = false) then 1 else 0 := by
    rw [sum_chi]
    have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
    split_ifs
    · field_simp
    · simp
  have hexp : (1 / (2 : ℝ) ^ d) * (chi s c * p * ((∑ b, chi s b * ∏ k, pb (b k) (y k) (y' k))
          - uvec y * uvec y' * ∑ b, chi s b))
      = chi s c * p * ((1 / (2 : ℝ) ^ d) * (∑ b, chi s b * ∏ k, pb (b k) (y k) (y' k))
          - uvec y * uvec y' * ((1 / (2 : ℝ) ^ d) * ∑ b, chi s b)) := by ring
  rw [hexp, hA, hB]
  split_ifs <;> ring

/-- **(b) Action of `T_d` on the sector `H_s`.**  For bounded measurable `ψ`,
`T_d f_{s,ψ} = f_{s, S_s ψ - 1[s = (+,…,+)] ⟨u^{⊗d}, ψ⟩ u^{⊗d}}`. -/
theorem cvmOperator_liftChar (s : Corner d) (ψ : Qd d → ℝ) (hψ : Measurable ψ) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ y, |ψ y| ≤ C) :
    cvmIntegralOperator (cvmIndexMeasure d) (liftChar s ψ) = liftChar s (Sop s ψ) := by
  suffices H : ∀ (c : Corner d) (y : Qd d),
      cvmIntegralOperator (cvmIndexMeasure d) (liftChar s ψ) ((c, reflQ c y) : CvMIndex d)
        = liftChar s (Sop s ψ) ((c, reflQ c y) : CvMIndex d) by
    funext j
    have := H j.1 (reflQ j.1 j.2)
    rw [reflQ_reflQ] at this
    exact this
  intro c y
  set K : CvMIndex d → ℝ := fun l => CvMCov ((c, reflQ c y) : CvMIndex d) l * liftChar s ψ l with hK
  have hKmeas : Measurable K := by
    refine measurable_from_prod_countable_right (f := fun l : Corner d × Qd d => K l) (fun c' => ?_)
    have hcov := (continuous_CvMCov_right ((c, reflQ c y) : CvMIndex d) c').measurable
    have hlift : Measurable (fun x' : Qd d => liftChar s ψ ((c', x') : CvMIndex d)) := by
      show Measurable (fun x' : Qd d => chi s c' * ψ (reflQ c' x'))
      exact measurable_const.mul (hψ.comp (measurable_reflQ c'))
    exact hcov.mul hlift
  have hKint : Integrable K (cvmIndexMeasure d) := by
    refine Integrable.of_bound hKmeas.aestronglyMeasurable C ?_
    filter_upwards with l
    rw [Real.norm_eq_abs]
    simp only [hK, liftChar]
    rw [abs_mul, abs_mul]
    calc |CvMCov ((c, reflQ c y) : CvMIndex d) l| * (|chi s l.1| * |ψ (reflQ l.1 l.2)|)
        ≤ 1 * (1 * C) :=
          mul_le_mul (abs_CvMCov_le _ _)
            (mul_le_mul (abs_chi_le _ _) (hb _) (abs_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = C := by ring
  -- the integrand of the sector operator, in the reflected variable
  set G : Corner d → Qd d → ℝ := fun c' y' =>
    ((∏ k, pb (xor (c k) (c' k)) (y k) (y' k)) - uvec y * uvec y') * chi s c' with hG
  have hGcont : ∀ c', Continuous (G c') := by
    intro c'
    have hKp : Continuous (fun y' : Qd d => ∏ k, pb (xor (c k) (c' k)) (y k) (y' k)) := by
      refine continuous_finsetProd _ (fun k _ => ?_)
      have := continuous_coe_Qd (d := d) k
      cases hh : xor (c k) (c' k) <;> simp only [pb_false, pb_true] <;> fun_prop
    have := continuous_uvec (d := d)
    simp only [hG]
    fun_prop
  have hGbd : ∀ c' y', |G c' y'| ≤ 2 := by
    intro c' y'
    simp only [hG]
    rw [abs_mul]
    have h1 := abs_chi_le s c'
    have hK0 : 0 ≤ ∏ k, pb (xor (c k) (c' k)) (y k) (y' k) :=
      Finset.prod_nonneg (fun k _ => (pb_mem _ (y k).2 (y' k).2).1)
    have hK1 : ∏ k, pb (xor (c k) (c' k)) (y k) (y' k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => (pb_mem _ (y k).2 (y' k).2).1)
        (fun k _ => (pb_mem _ (y k).2 (y' k).2).2)
    have hu := abs_uvec_le y
    have hu' := abs_uvec_le y'
    have h2 : |(∏ k, pb (xor (c k) (c' k)) (y k) (y' k)) - uvec y * uvec y'| ≤ 2 := by
      rw [abs_le] at hu hu' ⊢
      have : |uvec y * uvec y'| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (abs_le.2 hu) (abs_nonneg _) (abs_le.2 hu')
      rw [abs_le] at this
      constructor <;> nlinarith [this.1, this.2]
    calc |(∏ k, pb (xor (c k) (c' k)) (y k) (y' k)) - uvec y * uvec y'| * |chi s c'|
        ≤ 2 * 1 := mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
      _ = 2 := by ring
  have hGint : ∀ c', Integrable (fun y' => G c' y' * ψ y') (volume : Measure (Qd d)) :=
    fun c' => integrable_cont_mul (G c') (hGcont c') 2 (hGbd c') ψ hψ C hb
  unfold cvmIntegralOperator
  have hKform : ∫ l, CvMCov ((c, reflQ c y) : CvMIndex d) l * liftChar s ψ l ∂(cvmIndexMeasure d)
      = ∫ l, K l ∂(cvmIndexMeasure d) := rfl
  rw [hKform]
  rw [integral_cvmIndex K hKint]
  have hc' : ∀ c' : Corner d, ∫ x', K (c', x') = ∫ y', G c' y' * ψ y' := by
    intro c'
    rw [← integral_reflQ c' (fun x' => K (c', x'))]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y' => ?_))
    simp only [hK, hG, liftChar]
    rw [CvMCov_refl, reflQ_reflQ]
    unfold uvec
    ring
  simp_rw [hc']
  rw [← integral_finsetSum _ (fun c' _ => hGint c'), ← integral_const_mul]
  have hpt : ∀ y' : Qd d, (1 / (2 : ℝ) ^ d) * ∑ c', G c' y' * ψ y'
      = chi s c * ((Ks s y y' * ψ y') - (if (∀ k, s k = false)
          then uvec y * (uvec y' * ψ y') else 0)) := by
    intro y'
    rw [← pointwise_char_sum s c y y' (ψ y')]
  simp_rw [hpt]
  rw [integral_const_mul]
  show chi s c * ∫ y', ((Ks s y y' * ψ y') - (if (∀ k, s k = false)
          then uvec y * (uvec y' * ψ y') else 0)) = chi s c * Sop s ψ (reflQ c (reflQ c y))
  rw [reflQ_reflQ]
  congr 1
  unfold Sop
  have hKsint : Integrable (fun y' => Ks s y y' * ψ y') (volume : Measure (Qd d)) :=
    integrable_cont_mul (fun y' => Ks s y y') (continuous_Ks s y) 1 (abs_Ks_le s y) ψ hψ C hb
  by_cases hs : (∀ k, s k = false)
  · simp only [if_pos hs]
    have hui : Integrable (fun y' => uvec y' * ψ y') (volume : Measure (Qd d)) :=
      integrable_cont_mul (fun y' => uvec y') continuous_uvec 1 abs_uvec_le ψ hψ C hb
    rw [integral_sub hKsint (hui.const_mul _), integral_const_mul]
  · simp only [if_neg hs, sub_zero]

end SteinGate

open SteinGate in
#print axioms CvMCov_refl
open SteinGate in
#print axioms chi_orthogonal_sum
open SteinGate in
#print axioms sum_chi_mul
open SteinGate in
#print axioms integral_decomp
open SteinGate in
#print axioms liftChar_orthogonal
open SteinGate in
#print axioms decompose_pointwise
open SteinGate in
#print axioms cvmOperator_liftChar
