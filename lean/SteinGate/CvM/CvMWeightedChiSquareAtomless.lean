/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Atomlessness of the weighted chi-square null law

**Plan-id:** general-*d* origin-invariant CvM dependency ledger. Closes the atomlessness
prerequisite for `CvMCriticalValue.lean`'s quantile machinery: the null law `cvmNullLaw d`
(the pushforward of `cvmLimitProcess d` along `cvmWeightedChiSquare`) has `NullSingletonClass`.

## Route

1. **`cvmKLIndex_nonempty`-backed head/remainder split.** Fix `p₀ := (cvmKLIndex_nonempty
   hd).some` (never exposed as a public `[Nonempty (CvMKLIndex ...)]` test hypothesis).
   `cvmChiSquareHead := λ_{p₀} Z_{p₀}²`, `cvmChiSquareRemainder := Σ'_{p ≠ p₀} λ_p Z_p²`.
   `cvmWeightedChiSquare_eq_head_add_remainder` splits the full tsum via the a.e.
   `summable_cvmLimitHatKLStdCoord_sq_ae` fact plus a generic single-term tsum split.
2. **Independence** (`cvmChiSquareHead_indep_remainder`), via the sigma-algebra route: the
   independent family of coordinate-generated sigma-algebras from `iIndepFun.iIndep`,
   `indep_iSup_of_disjoint` to separate `{p₀}` from its complement, measurability of the
   remainder's tsum with respect to the complement's supremum, and weakening down to the
   head/remainder functions themselves.
3. **Atomlessness of the head's law**: `Z_{p₀} ~ N(0,1)` has `NullSingletonClass`
   (`nullSingletonClass_gaussianReal`, nonzero variance); every fiber of `x ↦ λ_{p₀}x²` has
   at most two points, so the pushforward law of the head is still atomless.
4. **Atomlessness of the null law**: `IndepFun.map_add_eq_map_conv_map` identifies the law of
   `head + remainder` with the convolution of their laws; convolution with an atomless
   measure is atomless (generic lemma, proved from the convolution's own definition).
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.CvM.CvMKLNonempty
import SteinGate.CvM.CvMKLWeightedChiSquare
import SteinGate.CvM.CvMKLIndependence

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {d : ℕ}

/-! ## The weighted chi-square statistic -/

/-- **The weighted chi-square null statistic** `Q_d(G) = Σ'_p λ_p Z_p(G)²`. -/
noncomputable def cvmWeightedChiSquare (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (G : CvMIndex d → ℝ) : ℝ :=
  ∑' p : CvMKLIndex (cvmIndexMeasure d),
    eigVal (cvmIndexMeasure d) p * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2

/-! ## The head/remainder split -/

/-- **The distinguished odd-mode index**, never exposed as a public `Nonempty` hypothesis. -/
noncomputable def cvmP0 (hd : 1 ≤ d) : CvMKLIndex (cvmIndexMeasure d) :=
  (cvmKLIndex_nonempty hd).some

/-- **The head term**: `λ_{p₀} Z_{p₀}²`. -/
noncomputable def cvmChiSquareHead (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (G : CvMIndex d → ℝ) : ℝ :=
  eigVal (cvmIndexMeasure d) (cvmP0 hd)
    * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) (cvmP0 hd) G ^ 2

/-- **The remainder term**: `Σ'_{p ≠ p₀} λ_p Z_p²`, over the complement subtype
`↥({cvmP0 hd}ᶜ)` (matching the split-lemma's natural subtype form). -/
noncomputable def cvmChiSquareRemainder (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (G : CvMIndex d → ℝ) : ℝ :=
  ∑' p : ↥(({cvmP0 hd} : Set (CvMKLIndex (cvmIndexMeasure d)))ᶜ),
    eigVal (cvmIndexMeasure d) (p : CvMKLIndex (cvmIndexMeasure d))
      * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) (p : CvMKLIndex (cvmIndexMeasure d)) G ^ 2

/-- **A single-term tsum split**, for any summable `f`. -/
private theorem tsum_eq_single_add_tsum_compl {ι : Type*} (f : ι → ℝ) (hf : Summable f) (p0 : ι) :
    ∑' p, f p = f p0 + ∑' p : ↥(({p0} : Set ι)ᶜ), f p := by
  classical
  have h1 : HasSum (fun p => if p = p0 then f p0 else 0) (f p0) := hasSum_ite_eq p0 (f p0)
  set g : ι → ℝ := fun p => if p = p0 then (0 : ℝ) else f p with hgdef
  have hg_supp : Function.support g ⊆ ({p0} : Set ι)ᶜ := by
    intro p hp
    simp only [hgdef, Function.mem_support] at hp
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hcon
    apply hp
    simp [hcon]
  have hg_summable : Summable g := by
    have heq : g = f - (fun p => if p = p0 then f p0 else 0) := by
      funext p; by_cases h : p = p0 <;> simp [hgdef, h]
    rw [heq]
    exact hf.sub h1.summable
  have h3 : HasSum (fun p : ↥(({p0} : Set ι)ᶜ) => g (p : ι)) (∑' p, g p) :=
    (hasSum_subtype_iff_of_support_subset hg_supp).mpr hg_summable.hasSum
  have hg_eq : (fun p : ↥(({p0} : Set ι)ᶜ) => g (p : ι))
      = (fun p : ↥(({p0} : Set ι)ᶜ) => f p) := by
    funext p
    have hp := p.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hp
    simp [hgdef, hp]
  rw [hg_eq] at h3
  have hbridge : (∑' p : ↥(({p0} : Set ι)ᶜ), f p) = ∑' p, g p := h3.tsum_eq
  have h5 := h1.add hg_summable.hasSum
  have heq2 : (fun p => (if p = p0 then f p0 else 0) + g p) = f := by
    funext p; by_cases h : p = p0 <;> simp [hgdef, h]
  rw [heq2] at h5
  rw [hbridge]
  exact h5.tsum_eq

/-- **The head/remainder split**, almost surely. -/
theorem cvmWeightedChiSquare_eq_head_add_remainder (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d),
      cvmWeightedChiSquare hd G = cvmChiSquareHead hd G + cvmChiSquareRemainder hd G := by
  filter_upwards [summable_cvmLimitHatKLStdCoord_sq_ae (cvmIndexMeasure d) (hd := hd)] with G hG
  exact tsum_eq_single_add_tsum_compl
    (fun p => eigVal (cvmIndexMeasure d) p * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
    hG (cvmP0 hd)

/-! ## Independence of the head and the remainder -/

/-- **The head and the remainder are independent.** Via the sigma-algebra route: the
independent family of coordinate-generated sigma-algebras (`iIndepFun.iIndep`),
`indep_iSup_of_disjoint` to separate `{p₀}` from its complement, measurability of the
remainder's tsum with respect to the complement's supremum (`Measurable.tsum`), and
weakening (`indep_of_indep_of_le`) down to the head/remainder functions themselves. -/
theorem cvmChiSquareHead_indep_remainder (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    IndepFun (cvmChiSquareHead hd) (cvmChiSquareRemainder hd) (cvmLimitProcess d) := by
  classical
  set μ := cvmIndexMeasure d
  set p0 := cvmP0 hd
  set Z : CvMKLIndex μ → (CvMIndex d → ℝ) → ℝ := fun p => cvmLimitHatKLStdCoord μ (hd := hd) p
    with hZdef
  have hmeasZ : ∀ p, Measurable (Z p) := fun p => measurable_cvmLimitHatKLStdCoord μ (hd := hd) p
  set m : CvMKLIndex μ → MeasurableSpace (CvMIndex d → ℝ) :=
    fun p => MeasurableSpace.comap (Z p) inferInstance with hmdef
  have h_le : ∀ p, m p ≤ (inferInstance : MeasurableSpace (CvMIndex d → ℝ)) := fun p =>
    (hmeasZ p).comap_le
  have hiIndep : iIndep m (cvmLimitProcess d) :=
    (cvmLimitHatKLStdCoord_iIndepFun μ (hd := hd)).iIndep
  have hdisj : Disjoint ({p0} : Set (CvMKLIndex μ)) ({p0} : Set (CvMKLIndex μ))ᶜ :=
    disjoint_compl_right
  have hindep_sup := indep_iSup_of_disjoint h_le hiIndep hdisj
  -- The head is measurable w.r.t. `⨆ p ∈ {p0}, m p = m p0`.
  have hhead_meas : Measurable[⨆ p ∈ ({p0} : Set (CvMKLIndex μ)), m p] (cvmChiSquareHead hd) := by
    have hZ0 : Measurable[m p0] (Z p0) := by
      rw [hmdef]; exact fun s hs => ⟨s, hs, rfl⟩
    have hZ0' : Measurable[⨆ p ∈ ({p0} : Set (CvMKLIndex μ)), m p] (Z p0) :=
      hZ0.mono (le_biSup m (show p0 ∈ ({p0} : Set (CvMKLIndex μ)) from rfl)) le_rfl
    exact (measurable_const.mul (hZ0'.pow_const 2))
  -- The remainder is measurable w.r.t. `⨆ p ∈ {p0}ᶜ, m p`.
  have hrem_meas : Measurable[⨆ p ∈ ({p0} : Set (CvMKLIndex μ))ᶜ, m p]
      (cvmChiSquareRemainder hd) := by
    letI m' : MeasurableSpace (CvMIndex d → ℝ) := ⨆ p ∈ ({p0} : Set (CvMKLIndex μ))ᶜ, m p
    have hterm : ∀ p : ↥(({p0} : Set (CvMKLIndex μ))ᶜ),
        @Measurable _ _ m' _
          (fun G => eigVal μ (p : CvMKLIndex μ) * Z (p : CvMKLIndex μ) G ^ 2) := by
      intro p
      have hZp : Measurable[m (p : CvMKLIndex μ)] (Z (p : CvMKLIndex μ)) := by
        rw [hmdef]; exact fun s hs => ⟨s, hs, rfl⟩
      have hZp' : @Measurable _ _ m' _ (Z (p : CvMKLIndex μ)) :=
        hZp.mono (le_biSup m p.2) le_rfl
      exact measurable_const.mul (hZp'.pow_const 2)
    exact Measurable.tsum hterm
  have h31 : MeasurableSpace.comap (cvmChiSquareHead hd) inferInstance
      ≤ ⨆ p ∈ ({p0} : Set (CvMKLIndex μ)), m p := hhead_meas.comap_le
  have h42 : MeasurableSpace.comap (cvmChiSquareRemainder hd) inferInstance
      ≤ ⨆ p ∈ ({p0} : Set (CvMKLIndex μ))ᶜ, m p := hrem_meas.comap_le
  exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le hindep_sup h31 h42)

/-! ## Atomlessness -/

/-- **Pushforward of an atomless measure through `x ↦ c x²` (`c > 0`) is atomless.** Every
fiber has at most two points (`x = ±√(a/c)`), so its preimage-measure is a finite sum of
null singletons. -/
theorem nullSingletonClass_map_sq_mul {ν : Measure ℝ} [NullSingletonClass ν] {c : ℝ}
    (hc : 0 < c) : NullSingletonClass (Measure.map (fun x => c * x ^ 2) ν) := by
  constructor
  intro a
  have hsub : (fun x => c * x ^ 2) ⁻¹' {a} ⊆ {Real.sqrt (a / c), -Real.sqrt (a / c)} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hx2 : x ^ 2 = a / c := by field_simp; linarith [hx]
    have habs : |x| = Real.sqrt (a / c) := by rw [← hx2, Real.sqrt_sq_eq_abs]
    rcases (abs_eq (Real.sqrt_nonneg _)).mp habs with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hchain : (Measure.map (fun x => c * x ^ 2) ν) {a} ≤ 0 := by
    calc (Measure.map (fun x => c * x ^ 2) ν) {a}
        = ν ((fun x => c * x ^ 2) ⁻¹' {a}) :=
          Measure.map_apply (by fun_prop) (measurableSet_singleton a)
      _ ≤ ν {Real.sqrt (a / c), -Real.sqrt (a / c)} := measure_mono hsub
      _ ≤ ν {Real.sqrt (a / c)} + ν {-Real.sqrt (a / c)} := by
          rw [show ({Real.sqrt (a / c), -Real.sqrt (a / c)} : Set ℝ)
            = {Real.sqrt (a / c)} ∪ {-Real.sqrt (a / c)} from rfl]
          exact measure_union_le _ _
      _ = 0 := by simp
  exact nonpos_iff_eq_zero.mp hchain

/-- **The head's law is atomless.** -/
theorem nullSingletonClass_map_cvmChiSquareHead (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    NullSingletonClass ((cvmLimitProcess d).map (cvmChiSquareHead hd)) := by
  have hbase : NullSingletonClass ((cvmLimitProcess d).map
      (cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) (cvmP0 hd))) := by
    rw [cvmLimitHatKLStdCoord_map_eq_gaussianReal]
    exact nullSingletonClass_gaussianReal (by norm_num)
  have heq : (cvmLimitProcess d).map (cvmChiSquareHead hd)
      = Measure.map (fun x => eigVal (cvmIndexMeasure d) (cvmP0 hd) * x ^ 2)
          ((cvmLimitProcess d).map
            (cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) (cvmP0 hd))) := by
    unfold cvmChiSquareHead
    rw [Measure.map_map (by fun_prop)
      (measurable_cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) (cvmP0 hd))]
    rfl
  rw [heq]
  exact nullSingletonClass_map_sq_mul (eigVal_pos (cvmIndexMeasure d) (cvmP0 hd))

/-- **Convolution with an atomless measure is atomless.** -/
theorem nullSingletonClass_conv_of_right {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν] : NullSingletonClass (μ ∗ ν) := by
  constructor
  intro a
  have hind : Measurable (({a} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_singleton a)
  have hval : (μ ∗ ν) {a} = ∫⁻ z, ({a} : Set ℝ).indicator 1 z ∂(μ ∗ ν) := by
    rw [lintegral_indicator (measurableSet_singleton a)]; simp
  rw [hval, Measure.lintegral_conv hind]
  have hinner : ∀ x : ℝ, ∫⁻ y, ({a} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂ν = 0 := by
    intro x
    have heq : (fun y => ({a} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (x + y))
        = ({a - x} : Set ℝ).indicator 1 := by
      funext y
      by_cases h : y = a - x
      · simp [h, Set.indicator_apply]
      · have h1 : x + y ≠ a := by intro hcon; apply h; linarith
        simp [Set.indicator_apply, h, h1]
    rw [heq, lintegral_indicator (measurableSet_singleton _)]
    simp [measure_singleton]
  simp_rw [hinner]
  simp

/-- **The null law**: the pushforward of `cvmLimitProcess d` along `cvmWeightedChiSquare`. -/
noncomputable def cvmNullLaw (d : ℕ) (hd : 1 ≤ d) [Nonempty (CvMIndex d)] : Measure ℝ :=
  (cvmLimitProcess d).map (cvmWeightedChiSquare hd)

/-- **The headline: the null law is atomless.** -/
theorem cvmNullLaw_nullSingletonClass (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    NullSingletonClass (cvmNullLaw d hd) := by
  have hmeasH : Measurable (cvmChiSquareHead hd) := by
    unfold cvmChiSquareHead
    exact measurable_const.mul
      ((measurable_cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) (cvmP0 hd)).pow_const 2)
  have hmeasR : Measurable (cvmChiSquareRemainder hd) := by
    unfold cvmChiSquareRemainder
    exact Measurable.tsum (fun p => measurable_const.mul
      ((measurable_cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd)
        (p : CvMKLIndex (cvmIndexMeasure d))).pow_const 2))
  have hlaw_eq : cvmNullLaw d hd
      = (cvmLimitProcess d).map (cvmChiSquareHead hd)
          ∗ (cvmLimitProcess d).map (cvmChiSquareRemainder hd) := by
    unfold cvmNullLaw
    rw [Measure.map_congr (cvmWeightedChiSquare_eq_head_add_remainder hd)]
    rw [show (fun G => cvmChiSquareHead hd G + cvmChiSquareRemainder hd G)
        = (cvmChiSquareHead hd) + (cvmChiSquareRemainder hd) from rfl]
    exact (cvmChiSquareHead_indep_remainder hd).map_add_eq_map_conv_map hmeasH hmeasR
  rw [hlaw_eq]
  haveI := nullSingletonClass_map_cvmChiSquareHead hd
  haveI := Measure.isProbabilityMeasure_map (μ := cvmLimitProcess d) hmeasH.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := cvmLimitProcess d) hmeasR.aemeasurable
  rw [Measure.conv_comm]
  exact nullSingletonClass_conv_of_right

end SteinGate
