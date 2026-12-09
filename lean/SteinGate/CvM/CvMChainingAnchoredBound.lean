import SteinGate.CvM.CvMChainingTelescopeMultiLevel
import SteinGate.CvM.CvMConditionalMaxInequality

/-!
# Anchoring the telescoped bound at a fixed base point

`cvmChainingTelescopedBound` bounds the expected sup, over `T0`, of the *signed* difference
`radCvmProcessRel j (cvmChainIterate target j K)` between each starting point `j ∈ T0` and its own
`K`-fold refinement. To connect this to a single fixed anchor `p0` (as needed to eventually reach
`E[sup_{j∈T0} |radCvmProcessRel p0 j|]`-style tail control), this file combines it with the
single-anchor maximal inequality `radCvmProcessRel_finiteSup_expectation_le`
(`CvMConditionalMaxInequality.lean`) via the cocycle identity, producing a bound on the expected
sup of `radCvmProcessRel p0 (cvmChainIterate target j K)` directly.
-/

open Finset SteinGate ProbabilityTheory MeasureTheory Real

/-- **The anchored telescoped bound**: combine `cvmChainingTelescopedBound` with the
single-anchor maximal inequality `radCvmProcessRel_finiteSup_expectation_le` (via the cocycle
identity) to bound the expected sup, over `T0`, of `radCvmProcessRel p0 (cvmChainIterate target j
K)` — the *signed* distance from a fixed anchor `p0` to each `j`'s `K`-fold refinement — by
the coarsest-level anchor bound plus the telescoped sum of per-level link bounds. -/
theorem cvmChainingAnchoredBound {d n : ℕ} (T : ℕ → Finset (CvMIndex d))
    (target : ℕ → CvMIndex d → CvMIndex d) (T0 : Finset (CvMIndex d)) (hT0 : T 0 = T0)
    (p0 : CvMIndex d) (hT02 : 2 ≤ T0.card) (K : ℕ) (ω : Fin n → (Fin d → ℝ))
    (hn : (0 : ℝ) < n)
    (hmem : ∀ k, k < K → ∀ j ∈ T k, target k j ∈ T (k + 1))
    (hTne : ∀ k, k < K → (T k).Nonempty)
    (hbound : ∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
          (fun j => radCvmProcessRel j (target k j) ω r) ∂(radSampleMeasure n)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (T k).card) ) :
    ∫ r, T0.sup' (Finset.card_pos.mp (by omega))
        (fun j => radCvmProcessRel p0 (cvmChainIterate target j K) ω r) ∂(radSampleMeasure n)
      ≤ 2 * Real.sqrt (2 * Real.log T0.card) +
          ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (T k).card) := by
  have hT0ne : T0.Nonempty := Finset.card_pos.mp (by omega)
  have hanchor := radCvmProcessRel_finiteSup_expectation_le p0 ω hn T0 hT02
  have htel := cvmChainingTelescopedBound T target T0 hT0 hT02 K ω hmem hTne hbound
  have hInt_anchor : Integrable (fun r => T0.sup' hT0ne (fun j => radCvmProcessRel p0 j ω r))
      (radSampleMeasure n) := radCvmProcessRel_finiteSup_pos_integrable p0 ω T0 hT0ne
  have hInt_tel : Integrable
      (fun r => T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r))
      (radSampleMeasure n) := by
    have hbdd : ∀ (a b : CvMIndex d) (r : Fin n → Bool), |radCvmProcessRel a b ω r| ≤ 2 * Real.sqrt n :=
      fun a b r => radCvmProcessRel_bounded a b ω r
    have hmeas : Measurable
        (fun r => T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r)) := by
      convert Finset.measurable_sup' hT0ne
        (fun j _ => radCvmProcessRel_meas_snd j (cvmChainIterate target j K) ω) using 1
      funext r; simp only [Finset.sup'_apply]
    apply Integrable.of_mem_Icc (-(2 * Real.sqrt n)) (2 * Real.sqrt n) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Set.mem_Icc]
    obtain ⟨j0, hj0⟩ := hT0ne
    constructor
    · apply Finset.le_sup'_of_le _ hj0
      linarith [abs_le.mp (hbdd j0 (cvmChainIterate target j0 K) r) |>.1]
    · apply Finset.sup'_le; intro j _
      linarith [abs_le.mp (hbdd j (cvmChainIterate target j K) r) |>.2]
  have hInt_lhs : Integrable
      (fun r => T0.sup' hT0ne (fun j => radCvmProcessRel p0 (cvmChainIterate target j K) ω r))
      (radSampleMeasure n) := by
    have hbdd : ∀ (a b : CvMIndex d) (r : Fin n → Bool), |radCvmProcessRel a b ω r| ≤ 2 * Real.sqrt n :=
      fun a b r => radCvmProcessRel_bounded a b ω r
    have hmeas : Measurable
        (fun r => T0.sup' hT0ne (fun j => radCvmProcessRel p0 (cvmChainIterate target j K) ω r)) := by
      convert Finset.measurable_sup' hT0ne
        (fun j _ => radCvmProcessRel_meas_snd p0 (cvmChainIterate target j K) ω) using 1
      funext r; simp only [Finset.sup'_apply]
    apply Integrable.of_mem_Icc (-(2 * Real.sqrt n)) (2 * Real.sqrt n) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Set.mem_Icc]
    obtain ⟨j0, hj0⟩ := hT0ne
    constructor
    · apply Finset.le_sup'_of_le _ hj0
      linarith [abs_le.mp (hbdd p0 (cvmChainIterate target j0 K) r) |>.1]
    · apply Finset.sup'_le; intro j _
      linarith [abs_le.mp (hbdd p0 (cvmChainIterate target j K) r) |>.2]
  have hpt : ∀ r, T0.sup' hT0ne (fun j => radCvmProcessRel p0 (cvmChainIterate target j K) ω r)
      ≤ T0.sup' hT0ne (fun j => radCvmProcessRel p0 j ω r)
        + T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r) := by
    intro r
    apply Finset.sup'_le
    intro j hj
    rw [← radCvmProcessRel_cocycle p0 j (cvmChainIterate target j K) ω r]
    gcongr
    · exact Finset.le_sup' (fun j => radCvmProcessRel p0 j ω r) hj
    · exact Finset.le_sup' (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r) hj
  calc ∫ r, T0.sup' hT0ne (fun j => radCvmProcessRel p0 (cvmChainIterate target j K) ω r)
        ∂(radSampleMeasure n)
      ≤ ∫ r, (T0.sup' hT0ne (fun j => radCvmProcessRel p0 j ω r)
          + T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r))
          ∂(radSampleMeasure n) :=
        integral_mono hInt_lhs (hInt_anchor.add hInt_tel) hpt
    _ = ∫ r, T0.sup' hT0ne (fun j => radCvmProcessRel p0 j ω r) ∂(radSampleMeasure n)
        + ∫ r, T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r)
            ∂(radSampleMeasure n) :=
        integral_add hInt_anchor hInt_tel
    _ ≤ 2 * Real.sqrt (2 * Real.log T0.card) +
          ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (T k).card) := add_le_add hanchor htel
