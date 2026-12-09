/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Telescoping the K-level abs-value chaining bounds into one cumulative bound

Abs-value analog of `CvMChainingTelescopeMultiLevel.lean`'s `cvmChainingTelescopedBound`, built on
`cvmChainingMultiLevelAbs`'s per-level abs-value bounds instead of the signed ones. The key
difference from the signed version: instead of the *exact* telescoping identity
`radCvmProcessRel_telescope` alone, the abs-value bound needs one extra step — the triangle
inequality `|Σ_k link_k| ≤ Σ_k |link_k|` — applied to that same identity. Everything else (the
"sup of sum ≤ sum of sups" combination via `Finset.sup'_sum_le_sum_sup'`, the integrability
argument via `radCvmProcessRel_bounded`) carries over unchanged.
-/
import SteinGate.CvM.CvMChainingMultiLevelAbs
import SteinGate.CvM.CvMChainingTelescopeMultiLevel
import SteinGate.CvM.CvMChainingAssembly
import SteinGate.CvM.CvMChainingCoarseLevelBound

open Finset SteinGate ProbabilityTheory MeasureTheory Real

/-- **The full telescoped bound, absolute-value version**: given a tracked sequence `T, target`
(as `cvmChainingMultiLevelAbs` produces) with abs-value per-level link bounds, the expected sup
over `T0 = T 0` of `|radCvmProcessRel j (cvmChainIterate target j K)|` is bounded by the sum of
the per-level abs-value link bounds. -/
theorem cvmChainingTelescopedAbsBound {d n : ℕ} (T : ℕ → Finset (CvMIndex d))
    (target : ℕ → CvMIndex d → CvMIndex d) (T0 : Finset (CvMIndex d)) (hT0 : T 0 = T0)
    (hT02 : 2 ≤ T0.card) (K : ℕ) (ω : Fin n → (Fin d → ℝ))
    (hmem : ∀ k, k < K → ∀ j ∈ T k, target k j ∈ T (k + 1))
    (hTne : ∀ k, k < K → (T k).Nonempty)
    (hbound : ∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
          (fun j => |radCvmProcessRel j (target k j) ω r|) ∂(radSampleMeasure n)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (2 * (T k).card)) ) :
    ∫ r, T0.sup' (Finset.card_pos.mp (by omega))
        (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|) ∂(radSampleMeasure n)
      ≤ ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
            Real.sqrt (2 * Real.log (2 * (T k).card)) := by
  have hT0ne : T0.Nonempty := Finset.card_pos.mp (by omega)
  have hjmem : ∀ j ∈ T0, ∀ k ≤ K, cvmChainIterate target j k ∈ T k := by
    intro j hj
    apply cvmChainIterate_mem T target K hmem
    rw [hT0]; exact hj
  set g : ℕ → CvMIndex d → (Fin n → Bool) → ℝ :=
    fun k j r => radCvmProcessRel (cvmChainIterate target j k) (cvmChainIterate target j (k + 1)) ω r
    with hgdef
  have hbdd : ∀ (a b : CvMIndex d) (r : Fin n → Bool), |radCvmProcessRel a b ω r| ≤ 2 * Real.sqrt n :=
    fun a b r => radCvmProcessRel_bounded a b ω r
  have hInt_T0sup : ∀ f : CvMIndex d → (Fin n → Bool) → ℝ,
      (∀ j ∈ T0, ∀ r, |f j r| ≤ 2 * Real.sqrt n) →
      (∀ j ∈ T0, Measurable (f j)) →
      Integrable (fun r => T0.sup' hT0ne (fun j => f j r)) (radSampleMeasure n) := by
    intro f hf hfmeas
    have hmeas : Measurable (fun r => T0.sup' hT0ne (fun j => f j r)) := by
      convert Finset.measurable_sup' hT0ne (fun j hj => hfmeas j hj) using 1
      funext r; simp only [Finset.sup'_apply]
    apply Integrable.of_mem_Icc (-(2 * Real.sqrt n)) (2 * Real.sqrt n) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Set.mem_Icc]
    obtain ⟨j0, hj0⟩ := hT0ne
    constructor
    · apply Finset.le_sup'_of_le _ hj0
      linarith [abs_le.mp (hf j0 hj0 r) |>.1]
    · apply Finset.sup'_le; intro j hj
      linarith [abs_le.mp (hf j hj r) |>.2]
  have hInt_Tksup : ∀ k (hk : k < K), Integrable
      (fun r => (T k).sup' (hTne k hk) (fun v => |radCvmProcessRel v (target k v) ω r|))
      (radSampleMeasure n) := by
    intro k hk
    obtain ⟨v0, hv0⟩ := hTne k hk
    have hmeas : Measurable
        (fun r => (T k).sup' (hTne k hk) (fun v => |radCvmProcessRel v (target k v) ω r|)) := by
      convert Finset.measurable_sup' (hTne k hk)
        (fun v _ => (radCvmProcessRel_meas_snd v (target k v) ω).abs) using 1
      funext r; simp only [Finset.sup'_apply]
    apply Integrable.of_mem_Icc 0 (2 * Real.sqrt n) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Set.mem_Icc]
    constructor
    · apply Finset.le_sup'_of_le _ hv0
      exact abs_nonneg _
    · apply Finset.sup'_le; intro v hv
      exact radCvmProcessRel_bounded v (target k v) ω r
  have hpt1 : ∀ r, T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)
      ≤ ∑ k ∈ Finset.range K, T0.sup' hT0ne (fun j => |g k j r|) := by
    intro r
    have htri : ∀ j, |radCvmProcessRel j (cvmChainIterate target j K) ω r|
        ≤ ∑ k ∈ Finset.range K, |g k j r| := by
      intro j
      rw [radCvmProcessRel_telescope target j ω r K]
      exact Finset.abs_sum_le_sum_abs _ _
    calc T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)
        ≤ T0.sup' hT0ne (fun j => ∑ k ∈ Finset.range K, |g k j r|) := by
          apply Finset.sup'_le; intro j hj
          exact le_trans (htri j) (Finset.le_sup' (fun j => ∑ k ∈ Finset.range K, |g k j r|) hj)
      _ ≤ ∑ k ∈ Finset.range K, T0.sup' hT0ne (fun j => |g k j r|) :=
          Finset.sup'_sum_le_sum_sup' T0 hT0ne K (fun k j => |g k j r|)
  have hInt_lhs : Integrable
      (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|))
      (radSampleMeasure n) :=
    hInt_T0sup (fun j r => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)
      (fun j _ r => by rw [abs_abs]; exact hbdd j (cvmChainIterate target j K) r)
      (fun j _ => (radCvmProcessRel_meas_snd j (cvmChainIterate target j K) ω).abs)
  have hInt_rhs1 : Integrable (fun r => ∑ k ∈ Finset.range K, T0.sup' hT0ne (fun j => |g k j r|))
      (radSampleMeasure n) := by
    apply integrable_finsetSum
    intro k _
    exact hInt_T0sup (fun j r => |g k j r|) (fun j _ r => by rw [abs_abs]; exact hbdd _ _ r)
      (fun j _ => (radCvmProcessRel_meas_snd (cvmChainIterate target j k) (cvmChainIterate target j (k+1)) ω).abs)
  have hstep2 : ∫ r, T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)
        ∂(radSampleMeasure n)
      ≤ ∑ k ∈ Finset.range K, ∫ r, T0.sup' hT0ne (fun j => |g k j r|) ∂(radSampleMeasure n) := by
    calc ∫ r, T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)
          ∂(radSampleMeasure n)
        ≤ ∫ r, ∑ k ∈ Finset.range K, T0.sup' hT0ne (fun j => |g k j r|) ∂(radSampleMeasure n) :=
          integral_mono hInt_lhs hInt_rhs1 hpt1
      _ = ∑ k ∈ Finset.range K, ∫ r, T0.sup' hT0ne (fun j => |g k j r|) ∂(radSampleMeasure n) :=
          integral_finsetSum _ (fun k _ => hInt_T0sup (fun j r => |g k j r|)
            (fun j _ r => by rw [abs_abs]; exact hbdd _ _ r)
            (fun j _ => (radCvmProcessRel_meas_snd (cvmChainIterate target j k)
              (cvmChainIterate target j (k+1)) ω).abs))
  refine hstep2.trans (Finset.sum_le_sum ?_)
  intro k hk
  have hklt : k < K := Finset.mem_range.mp hk
  have hpt3 : ∀ r, T0.sup' hT0ne (fun j => |g k j r|)
      ≤ (T k).sup' (hTne k hklt) (fun v => |radCvmProcessRel v (target k v) ω r|) := by
    intro r
    apply Finset.sup'_le
    intro j hj
    exact Finset.le_sup'_of_le _ (hjmem j hj k (le_of_lt hklt)) (le_refl _)
  calc ∫ r, T0.sup' hT0ne (fun j => |g k j r|) ∂(radSampleMeasure n)
      ≤ ∫ r, (T k).sup' (hTne k hklt) (fun v => |radCvmProcessRel v (target k v) ω r|)
          ∂(radSampleMeasure n) :=
        integral_mono (hInt_T0sup (fun j r => |g k j r|) (fun j _ r => by
          rw [abs_abs]; exact hbdd _ _ r)
          (fun j _ => (radCvmProcessRel_meas_snd (cvmChainIterate target j k)
            (cvmChainIterate target j (k+1)) ω).abs))
          (hInt_Tksup k hklt) hpt3
    _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (2 * (T k).card)) := hbound k hklt
