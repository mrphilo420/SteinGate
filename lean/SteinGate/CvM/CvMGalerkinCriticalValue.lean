/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The certified critical-value enclosure (Galerkin/Nystrom, Phase 5)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12 (certified
finite-rank spectral approximation), Phase 5. Phase 4 (`CvMGalerkinError.lean`) certified
the coupling failure probability `ρ_{K,η} := P(|Q_d − Q_{d,K}| ≥ η) ≤ 2√(d/4^K)/η`; this
file turns that coupling into a certified two-sided enclosure of the continuum critical
value `q_{d,α}` (`CvMCriticalValue.cvmCriticalValue`) between two *finite, Nystrom-law*
critical values `q_{K,β}`.

## Route

Deliberately avoids anti-concentration and avoids proving continuity of the finite law
`Q_{d,K}`'s cdf. The route is elementary set-inclusion plus the *already-established*
atomlessness of the continuum null law (`cvmNullLaw_nullSingletonClass`,
`CvMWeightedChiSquareAtomless.lean`) — no new continuity fact is proved here.

* **Coupling.** `{Q_d > q} ⊆ {Q_{d,K} > q-η} ∪ {|Q_d-Q_{d,K}|≥η}` and its mirror
  `{Q_{d,K} > q+η} ⊆ {Q_d > q} ∪ {|Q_d-Q_{d,K}|≥η}` are pure set inclusions (case-split on
  whether the shifted inequality holds), giving via subadditivity
  `P(Q_d>q) ≤ P(Q_{d,K}>q-η)+ρ` and `P(Q_{d,K}>q+η) ≤ P(Q_d>q)+ρ`.
* **The finite critical value** `q_{K,β} := cvmGalerkinCriticalValue d K β`, the level-`β`
  upper quantile of `Q_{d,K}`'s own law `cvmGalerkinLaw d K`, via the already-generic
  `CvMQuantileGrid.quantile` (no atomlessness hypothesis needed for its *definition* or its
  one-sided cdf bounds `quantile_cdf_ge`/`cdf_lt_of_lt_quantile`).
* **The enclosure.** The *upper* bound `q_{d,α} ≤ q_{K,α-ρ}+η` follows by exhibiting
  `q_{K,α-ρ}+η` as a member of `q_{d,α}`'s defining level set (`csInf_le`): the coupling
  plus the non-strict quantile bound `P(Q_{d,K}>q_{K,α-ρ}) ≤ α-ρ` gives
  `P(Q_d > q_{K,α-ρ}+η) ≤ α`. The *lower* bound `q_{K,α+ρ}-η ≤ q_{d,α}` follows by showing
  `q_{K,α+ρ}-η` is a *lower bound* of that level set (`le_csInf`): for any `x` strictly below
  it, the *strict* one-sided quantile bound `P(Q_{d,K}>x+η) > α+ρ` (from
  `cdf_lt_of_lt_quantile`, since `x+η` is strictly below `q_{K,α+ρ}`) combines with the
  coupling to force `P(Q_d>x) > α = P(Q_d>q_{d,α})`, which is impossible for `x` in the
  level set (monotonicity of the tail). This asymmetry — non-strict for the upper direction,
  strict for the lower — is exactly what lets the argument close *without* assuming the
  finite law is atomless or continuous.

## What this closes

* `cvmGalerkinLaw`, `cvmGalerkinCriticalValue` — the finite law of `Q_{d,K}` and its level-`β`
  upper critical value `q_{K,β}`.
* `cvmGalerkinLaw_real_Ioi_eq`, `cvmNullLaw_real_Ioi_eq` — bridges from pushforward-measure
  tail probabilities to the direct `(cvmLimitProcess d).real {ω | ...}` form the coupling
  argument uses.
* `cvmLimitProcess_real_limitQ_gt_le`, `cvmLimitProcess_real_galerkinQuadratic_gt_le` — the
  two coupling inequalities.
* **`cvmCriticalValue_mem_galerkinInterval`** — **the headline certified enclosure**
  `q_{K,α+ρ} - η ≤ q_{d,α} ≤ q_{K,α-ρ} + η`, for any `0 < ρ < min(α,1-α)` and any explicit
  bound `ρ` on the coupling failure probability (in particular, Phase 4's
  `2√(d/4^K)/η`).

## What remains open

Numerical certification (rational/interval enclosures for the entries of `B_K`, its
eigenvalues, and the tail probabilities defining `q_{K,β}`) is a separate, later layer —
`Matrix.eigenvalues` and `CvMQuantileGrid.quantile` are both noncomputable. This file
supplies the abstract enclosure certificate only.
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.CvM.CvMGalerkinError
import SteinGate.CvM.CvMCriticalValue
import SteinGate.CvM.CvMSpectralIdentification

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

variable {d : ℕ}

/-- **The finite law of `Q_{d,K}`**: the pushforward of `cvmLimitProcess d` along the
finite-rank Nystrom quadratic functional. -/
noncomputable def cvmGalerkinLaw (d K : ℕ) [Nonempty (CvMIndex d)] : Measure ℝ :=
  (cvmLimitProcess d).map (cvmGalerkinQuadratic (cvmIndexMeasure d) K)

instance cvmGalerkinLaw_isProbabilityMeasure (d K : ℕ) [Nonempty (CvMIndex d)] :
    IsProbabilityMeasure (cvmGalerkinLaw d K) :=
  Measure.isProbabilityMeasure_map
    (measurable_cvmGalerkinQuadratic (cvmIndexMeasure d) K).aemeasurable

/-- **The finite upper critical value** `q_{K,β}`: the level-`β` upper quantile of the
Galerkin/Nystrom statistic `Q_{d,K}`'s own law. -/
noncomputable def cvmGalerkinCriticalValue (d K : ℕ) [Nonempty (CvMIndex d)] (β : ℝ) : ℝ :=
  quantile (cvmGalerkinLaw d K) (1 - β)

theorem cvmGalerkinLaw_real_Ioi_eq [Nonempty (CvMIndex d)] (K : ℕ) (q : ℝ) :
    (cvmGalerkinLaw d K).real (Set.Ioi q)
      = (cvmLimitProcess d).real
          {ω : CvMIndex d → ℝ | q < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω} := by
  unfold cvmGalerkinLaw
  rw [map_measureReal_apply (measurable_cvmGalerkinQuadratic (cvmIndexMeasure d) K)
    measurableSet_Ioi]
  rfl

theorem cvmNullLaw_real_Ioi_eq {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (q : ℝ) :
    (cvmNullLaw d hd).real (Set.Ioi q)
      = (cvmLimitProcess d).real {ω : CvMIndex d → ℝ | q < cvmLimitQ (cvmIndexMeasure d) ω} := by
  have hcongr : (cvmLimitProcess d).map (cvmLimitQ (cvmIndexMeasure d)) = cvmNullLaw d hd := by
    unfold cvmNullLaw
    exact Measure.map_congr (cvmLimitQ_eq_weighted_chiSquare_ae hd)
  rw [← hcongr, map_measureReal_apply (measurable_cvmLimitQ (cvmIndexMeasure d)) measurableSet_Ioi]
  rfl

/-- **Upper coupling.** `P(Q_d > q) ≤ P(Q_{d,K} > q-η) + P(|Q_d-Q_{d,K}|≥η)`. -/
theorem cvmLimitProcess_real_limitQ_gt_le {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    (q η : ℝ) :
    (cvmLimitProcess d).real {ω : CvMIndex d → ℝ | q < cvmLimitQ (cvmIndexMeasure d) ω}
      ≤ (cvmLimitProcess d).real
          {ω : CvMIndex d → ℝ | q - η < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω}
        + (cvmLimitProcess d).real
          {ω : CvMIndex d → ℝ | η ≤ |cvmLimitQ (cvmIndexMeasure d) ω -
            cvmGalerkinQuadratic (cvmIndexMeasure d) K ω|} := by
  set μ := cvmIndexMeasure d
  have hsub : {ω : CvMIndex d → ℝ | q < cvmLimitQ μ ω}
      ⊆ {ω | q - η < cvmGalerkinQuadratic μ K ω} ∪
        {ω | η ≤ |cvmLimitQ μ ω - cvmGalerkinQuadratic μ K ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_cases h : q - η < cvmGalerkinQuadratic μ K ω
    · exact Or.inl h
    · refine Or.inr ?_
      push Not at h
      simp only [Set.mem_ofPred_eq]
      calc η ≤ cvmLimitQ μ ω - cvmGalerkinQuadratic μ K ω := by linarith
        _ ≤ |cvmLimitQ μ ω - cvmGalerkinQuadratic μ K ω| := le_abs_self _
  calc (cvmLimitProcess d).real {ω : CvMIndex d → ℝ | q < cvmLimitQ μ ω}
      ≤ (cvmLimitProcess d).real ({ω | q - η < cvmGalerkinQuadratic μ K ω} ∪
          {ω | η ≤ |cvmLimitQ μ ω - cvmGalerkinQuadratic μ K ω|}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _

/-- **Lower coupling.** `P(Q_{d,K} > q+η) ≤ P(Q_d > q) + P(|Q_d-Q_{d,K}|≥η)`. -/
theorem cvmLimitProcess_real_galerkinQuadratic_gt_le {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) (q η : ℝ) :
    (cvmLimitProcess d).real
        {ω : CvMIndex d → ℝ | q + η < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω}
      ≤ (cvmLimitProcess d).real {ω : CvMIndex d → ℝ | q < cvmLimitQ (cvmIndexMeasure d) ω}
        + (cvmLimitProcess d).real
          {ω : CvMIndex d → ℝ | η ≤ |cvmLimitQ (cvmIndexMeasure d) ω -
            cvmGalerkinQuadratic (cvmIndexMeasure d) K ω|} := by
  set μ := cvmIndexMeasure d
  have hsub : {ω : CvMIndex d → ℝ | q + η < cvmGalerkinQuadratic μ K ω}
      ⊆ {ω | q < cvmLimitQ μ ω} ∪
        {ω | η ≤ |cvmLimitQ μ ω - cvmGalerkinQuadratic μ K ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_cases h : q < cvmLimitQ μ ω
    · exact Or.inl h
    · refine Or.inr ?_
      push Not at h
      simp only [Set.mem_ofPred_eq]
      calc η ≤ cvmGalerkinQuadratic μ K ω - cvmLimitQ μ ω := by linarith
        _ ≤ |cvmLimitQ μ ω - cvmGalerkinQuadratic μ K ω| := by
            rw [abs_sub_comm]; exact le_abs_self _
  calc (cvmLimitProcess d).real {ω : CvMIndex d → ℝ | q + η < cvmGalerkinQuadratic μ K ω}
      ≤ (cvmLimitProcess d).real ({ω | q < cvmLimitQ μ ω} ∪
          {ω | η ≤ |cvmLimitQ μ ω - cvmGalerkinQuadratic μ K ω|}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _

theorem measureReal_Iic_add_Ioi_eq_one {ν : Measure ℝ} [IsProbabilityMeasure ν] (q : ℝ) :
    ν.real (Set.Iic q) + ν.real (Set.Ioi q) = 1 := by
  have hcompl : (Set.Iic q)ᶜ = Set.Ioi q := Set.compl_Iic
  rw [← hcompl, ← measureReal_union' disjoint_compl_right measurableSet_Iic]
  simp

/-- **The certified critical-value enclosure.** Whenever `0 < ρ < min(α, 1-α)`, where
`ρ` bounds the coupling failure probability `P(|Q_d-Q_{d,K}|≥η)`, the continuum critical
value `q_{d,α}` is sandwiched: `q_{K,α+ρ} - η ≤ q_{d,α} ≤ q_{K,α-ρ} + η`. Uses only the
coupling inequalities and the atomlessness of the CONTINUUM null law (already established);
no anti-concentration theorem or continuity of the finite law `Q_{d,K}` is needed. -/
theorem cvmCriticalValue_mem_galerkinInterval {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    {α η ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hρ0 : 0 < ρ)
    (hρα : ρ < min α (1 - α))
    (hρbound : (cvmLimitProcess d).real
        {ω : CvMIndex d → ℝ | η ≤ |cvmLimitQ (cvmIndexMeasure d) ω -
          cvmGalerkinQuadratic (cvmIndexMeasure d) K ω|} ≤ ρ) :
    cvmGalerkinCriticalValue d K (α + ρ) - η ≤ cvmCriticalValue d hd α
      ∧ cvmCriticalValue d hd α ≤ cvmGalerkinCriticalValue d K (α - ρ) + η := by
  set μ := cvmIndexMeasure d
  have hρα' : ρ < α := lt_of_lt_of_le hρα (min_le_left _ _)
  have hρ1α : ρ < 1 - α := lt_of_lt_of_le hρα (min_le_right _ _)
  set β1 := α - ρ with hβ1def
  set β2 := α + ρ with hβ2def
  have hβ1_0 : 0 < β1 := by rw [hβ1def]; linarith
  have hβ1_1 : β1 < 1 := by rw [hβ1def]; linarith
  have hβ2_0 : 0 < β2 := by rw [hβ2def]; linarith
  have hβ2_1 : β2 < 1 := by rw [hβ2def]; linarith
  set qK1 := cvmGalerkinCriticalValue d K β1 with hqK1def
  set qK2 := cvmGalerkinCriticalValue d K β2 with hqK2def
  set qd := cvmCriticalValue d hd α with hqddef
  set S : Set ℝ := {x : ℝ | (1 - α) ≤ cdf (cvmNullLaw d hd) x} with hSdef
  have hSne : S.Nonempty := levelSet_nonempty (by linarith : (0:ℝ) < 1 - α)
    (by linarith : (1:ℝ) - α < 1)
  have hSbdd : BddBelow S := levelSet_bddBelow (by linarith : (0:ℝ) < 1 - α)
  have hqd_eq : qd = sInf S := rfl
  constructor
  · -- Lower bound: qK2 - η ≤ qd
    apply le_csInf hSne
    intro x hxS
    by_contra hcon
    push Not at hcon
    -- hcon : x < qK2 - η
    have hxη : x + η < qK2 := by linarith
    have hcdfK : cdf (cvmGalerkinLaw d K) (x + η) < 1 - β2 :=
      cdf_lt_of_lt_quantile (u := 1 - β2) (by linarith) hxη
    have htailK : β2 < (cvmGalerkinLaw d K).real (Set.Ioi (x + η)) := by
      have hIic : (cvmGalerkinLaw d K).real (Set.Iic (x + η)) < 1 - β2 := by
        rwa [← cdf_eq_real (μ := cvmGalerkinLaw d K) (x + η)]
      have hsum := measureReal_Iic_add_Ioi_eq_one (ν := cvmGalerkinLaw d K) (x + η)
      linarith
    have htailK' : β2 < (cvmLimitProcess d).real
        {ω : CvMIndex d → ℝ | x + η < cvmGalerkinQuadratic μ K ω} := by
      rwa [cvmGalerkinLaw_real_Ioi_eq] at htailK
    have hcoup := cvmLimitProcess_real_galerkinQuadratic_gt_le (hd := hd) K x η
    have htail_d : α < (cvmLimitProcess d).real {ω : CvMIndex d → ℝ | x < cvmLimitQ μ ω} := by
      linarith
    have hcdf_d : cdf (cvmNullLaw d hd) x < 1 - α := by
      have hsum := measureReal_Iic_add_Ioi_eq_one (ν := cvmNullLaw d hd) x
      rw [cvmNullLaw_real_Ioi_eq] at hsum
      have := cdf_eq_real (μ := cvmNullLaw d hd) x
      linarith
    exact absurd hxS (not_le.mpr hcdf_d)
  · -- Upper bound: qd ≤ qK1 + η
    have hmemS : qK1 + η ∈ S := by
      have hcdfK : (1 - β1) ≤ cdf (cvmGalerkinLaw d K) qK1 :=
        quantile_cdf_ge (u := 1 - β1) (by linarith) (by linarith)
      have htailK : (cvmGalerkinLaw d K).real (Set.Ioi qK1) ≤ β1 := by
        have hIic : (1 - β1) ≤ (cvmGalerkinLaw d K).real (Set.Iic qK1) := by
          rwa [← cdf_eq_real (μ := cvmGalerkinLaw d K) qK1]
        have hsum := measureReal_Iic_add_Ioi_eq_one (ν := cvmGalerkinLaw d K) qK1
        linarith
      have htailK' : (cvmLimitProcess d).real
          {ω : CvMIndex d → ℝ | qK1 < cvmGalerkinQuadratic μ K ω} ≤ β1 := by
        rwa [cvmGalerkinLaw_real_Ioi_eq] at htailK
      have hcoup := cvmLimitProcess_real_limitQ_gt_le (hd := hd) K (qK1 + η) η
      have heq : qK1 + η - η = qK1 := by ring
      rw [heq] at hcoup
      have htail_d : (cvmLimitProcess d).real
          {ω : CvMIndex d → ℝ | qK1 + η < cvmLimitQ μ ω} ≤ α := by
        have := hcoup.trans (add_le_add htailK' hρbound)
        linarith
      show (1 - α) ≤ cdf (cvmNullLaw d hd) (qK1 + η)
      have hsum := measureReal_Iic_add_Ioi_eq_one (ν := cvmNullLaw d hd) (qK1 + η)
      rw [cvmNullLaw_real_Ioi_eq] at hsum
      have := cdf_eq_real (μ := cvmNullLaw d hd) (qK1 + η)
      linarith
    calc qd = sInf S := hqd_eq
      _ ≤ qK1 + η := csInf_le hSbdd hmemS

end SteinGate
