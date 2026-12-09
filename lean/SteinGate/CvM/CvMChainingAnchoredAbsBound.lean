/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Anchoring the abs-value telescoped bound at a fixed base point

Abs-value analog of `CvMChainingAnchoredBound.lean`'s `cvmChainingAnchoredBound`. Combines
`cvmChainingTelescopedAbsBound` with the absolute-value single-anchor maximal inequality
`radCvmProcessRel_finiteSup_abs_expectation_le` (`CvMChainingCoarseLevelBound.lean`) via the
cocycle identity and the triangle inequality — a single `abs_add_le` step, unlike the earlier
signed-bound combination attempt (`OPEN_OBLIGATIONS.md` Obligation #11) which hit a genuine
zero-witness obstruction trying to go the other way (deriving an abs bound *from* two signed
bounds via `expected_sup_abs_le_two_mul`). Building the abs-value bound natively from the ground
up (`AbsMaxSubGaussian.lean` onward) sidesteps that obstruction entirely: this combination step
needs only `p0 ∈ T0`, a mild hypothesis satisfied whenever `T0` is built to include the padding
point `p0` from the start (as `cvmChainingMultiLevelAbs` naturally does).
-/
import SteinGate.CvM.CvMChainingTelescopeAbsBound

open Finset SteinGate ProbabilityTheory MeasureTheory Real

/-- **The anchored telescoped bound, absolute-value version**: bounds the expected sup, over
`T0`, of `|radCvmProcessRel p0 (cvmChainIterate target j K)|` — the absolute distance from a
fixed anchor `p0 ∈ T0` to each `j`'s `K`-fold refinement — by the abs-value single-anchor bound
plus the abs-value telescoped sum. -/
theorem cvmChainingAnchoredAbsBound {d n : ℕ} (T : ℕ → Finset (CvMIndex d))
    (target : ℕ → CvMIndex d → CvMIndex d) (T0 : Finset (CvMIndex d)) (hT0 : T 0 = T0)
    (p0 : CvMIndex d) (hp0 : p0 ∈ T0) (hT02 : 2 ≤ T0.card) (K : ℕ) (ω : Fin n → (Fin d → ℝ))
    (hn : (0 : ℝ) < n)
    (hmem : ∀ k, k < K → ∀ j ∈ T k, target k j ∈ T (k + 1))
    (hTne : ∀ k, k < K → (T k).Nonempty)
    (hbound : ∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
          (fun j => |radCvmProcessRel j (target k j) ω r|) ∂(radSampleMeasure n)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (2 * (T k).card)) ) :
    ∫ r, T0.sup' (Finset.card_pos.mp (by omega))
        (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|) ∂(radSampleMeasure n)
      ≤ 4 * Real.sqrt (2 * Real.log T0.card) +
          ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (2 * (T k).card)) := by
  have hT0ne : T0.Nonempty := Finset.card_pos.mp (by omega)
  have hanchor := radCvmProcessRel_finiteSup_abs_expectation_le p0 ω hn T0 hp0 hT02
  have htel := cvmChainingTelescopedAbsBound T target T0 hT0 hT02 K ω hmem hTne hbound
  have hInt_anchor : Integrable (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel p0 j ω r|))
      (radSampleMeasure n) := radCvmProcessRel_finiteSup_abs_integrable p0 ω T0 hT0ne
  have hInt_tel : Integrable
      (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|))
      (radSampleMeasure n) := by
    have hmeas : Measurable
        (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)) := by
      convert Finset.measurable_sup' hT0ne
        (fun j _ => (radCvmProcessRel_meas_snd j (cvmChainIterate target j K) ω).abs) using 1
      funext r; simp only [Finset.sup'_apply]
    apply Integrable.of_mem_Icc 0 (2 * Real.sqrt n) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Set.mem_Icc]
    obtain ⟨j0, hj0⟩ := hT0ne
    constructor
    · exact le_trans (abs_nonneg _) (Finset.le_sup'_of_le _ hj0 (le_refl _))
    · apply Finset.sup'_le; intro j _
      exact radCvmProcessRel_bounded j (cvmChainIterate target j K) ω r
  have hInt_lhs : Integrable
      (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|))
      (radSampleMeasure n) := by
    have hmeas : Measurable
        (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)) := by
      convert Finset.measurable_sup' hT0ne
        (fun j _ => (radCvmProcessRel_meas_snd p0 (cvmChainIterate target j K) ω).abs) using 1
      funext r; simp only [Finset.sup'_apply]
    apply Integrable.of_mem_Icc 0 (2 * Real.sqrt n) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Set.mem_Icc]
    obtain ⟨j0, hj0⟩ := hT0ne
    constructor
    · exact le_trans (abs_nonneg _) (Finset.le_sup'_of_le _ hj0 (le_refl _))
    · apply Finset.sup'_le; intro j _
      exact radCvmProcessRel_bounded p0 (cvmChainIterate target j K) ω r
  have hpt : ∀ r, T0.sup' hT0ne (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)
      ≤ T0.sup' hT0ne (fun j => |radCvmProcessRel p0 j ω r|)
        + T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|) := by
    intro r
    apply Finset.sup'_le
    intro j hj
    have htri : |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|
        ≤ |radCvmProcessRel p0 j ω r| + |radCvmProcessRel j (cvmChainIterate target j K) ω r| := by
      rw [← radCvmProcessRel_cocycle p0 j (cvmChainIterate target j K) ω r]
      exact abs_add_le _ _
    refine htri.trans ?_
    gcongr
    · exact Finset.le_sup' (fun j => |radCvmProcessRel p0 j ω r|) hj
    · exact Finset.le_sup' (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|) hj
  calc ∫ r, T0.sup' hT0ne (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)
        ∂(radSampleMeasure n)
      ≤ ∫ r, (T0.sup' hT0ne (fun j => |radCvmProcessRel p0 j ω r|)
          + T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|))
          ∂(radSampleMeasure n) :=
        integral_mono hInt_lhs (hInt_anchor.add hInt_tel) hpt
    _ = ∫ r, T0.sup' hT0ne (fun j => |radCvmProcessRel p0 j ω r|) ∂(radSampleMeasure n)
        + ∫ r, T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)
            ∂(radSampleMeasure n) :=
        integral_add hInt_anchor hInt_tel
    _ ≤ 4 * Real.sqrt (2 * Real.log T0.card) +
          ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (2 * (T k).card)) := add_le_add hanchor htel
