/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The anchored abs-value bound's tail probability, via Markov's inequality

`CvMChainingAnchoredAbsBound.lean`'s `cvmChainingAnchoredAbsBound` gives a genuine
two-sided *expected*-sup bound:
```
  E[sup_{j∈T0} |radCvmProcessRel p0 (cvmChainIterate target j K)|]
    ≤ 4√(2 log|T0|) + Σ_{k<K} √((1/2)^(k+1)+3((1/2)^(k+1))²)·√(2 log(2|T k|)).
```
The next step on the route to `cvmProcessRel_finiteSup_le_radCvmProcessRel`
(`CvMSymmetrizationBridge.lean`, Obligation #11) is a genuine *tail* bound on
`|radCvmProcessRel|`, not an expectation: the bridge consumes
`(cvmSampleMeasure d n).prod (radSampleMeasure n) {r | ∃ j ∈ J, t/4 < |radCvmProcessRel …|}`,
a probability, not an integral.

This file supplies that tail bound by a single ordinary (single-sided) Markov step on the
non-negative sup. Because the abs-value lift already produced a non-negative quantity, no
signed-mean / positive-part / two-sided Markov complication is needed — the obstruction
that blocked the earlier signed route (`CvMChainingSignFlip.lean`'s analysis: Markov on a
signed `Y` only controls `P(Y > t) ≤ E[Y⁺]/t`, needing a separate negated bound) does not
arise. The bound is:
```
  P(sup_{j∈T0} |radCvmProcessRel p0 (cvmChainIterate target j K)| > t)
    ≤ (4√(2 log|T0|) + Σ_{k<K} …) / t.
```

**What this does NOT do.** This is the Rademacher-conditional tail only. Feeding it into
`cvmProcessRel_finiteSup_le_radCvmProcessRel` still needs: (i) instantiating `T0` with an
exhaustion level from `CvMRatCvMIndexExhaustion.lean` (so the finite-`J` sup here becomes a
genuine approximation of the continuum sup); (ii) the continuum extension via
`CvMOscillationModulus.lean`'s countable-dense reduction (stated on `cvmProcessRel`, bridged
to `radCvmProcessRel` only through `cvmProcessRel_finiteSup_le_radCvmProcessRel` itself — so
this Markov step is a genuine prerequisite, not a post-hoc refinement); (iii) the `2^d`-corner
combination; and (iv) final wiring. None of those are attempted here.
-/
import Mathlib
import SteinGate.CvM.CvMChainingAnchoredAbsBound

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Real

/-- **The non-negative sup is measurable** — a finite `Finset.sup'` of measurable
abs-values, needed for the sup-tail event to be measurable (Markov's inequality consumes a
measurable set). -/
theorem radCvmProcessRel_anchoredAbsSup_measurable {d n : ℕ}
    (T0 : Finset (CvMIndex d)) (hT0ne : T0.Nonempty)
    (p0 : CvMIndex d) (target : ℕ → CvMIndex d → CvMIndex d) (K : ℕ)
    (ω : Fin n → (Fin d → ℝ)) :
    Measurable (fun r => T0.sup' hT0ne
      (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)) := by
  convert Finset.measurable_sup' hT0ne
    (fun j _ => (radCvmProcessRel_meas_snd p0 (cvmChainIterate target j K) ω).abs) using 1
  funext r; simp only [Finset.sup'_apply]

/-- **The anchored abs-value sup is integrable** — reused from the anchored bound's own
integrability argument (the sup is bounded by `2√n`, via `radCvmProcessRel_bounded`). -/
theorem radCvmProcessRel_anchoredAbsSup_integrable {d n : ℕ}
    (T0 : Finset (CvMIndex d)) (hT0ne : T0.Nonempty)
    (p0 : CvMIndex d) (target : ℕ → CvMIndex d → CvMIndex d) (K : ℕ)
    (ω : Fin n → (Fin d → ℝ)) :
    Integrable (fun r => T0.sup' hT0ne
      (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|))
      (radSampleMeasure n) := by
  have hmeas := radCvmProcessRel_anchoredAbsSup_measurable T0 hT0ne p0 target K ω
  apply Integrable.of_mem_Icc 0 (2 * Real.sqrt n) hmeas.aemeasurable
  refine Filter.Eventually.of_forall (fun r => ?_)
  rw [Set.mem_Icc]
  constructor
  · exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|) hT0ne.choose_spec)
  · apply Finset.sup'_le
    intro j _
    exact radCvmProcessRel_bounded p0 (cvmChainIterate target j K) ω r

/-- **The anchored abs-value tail bound, via Markov's inequality.** For any `t > 0`,
the probability that the anchored abs-value sup exceeds `t` is at most the expected-sup
bound from `cvmChainingAnchoredAbsBound` divided by `t`. This is the genuine two-sided
tail bound on `|radCvmProcessRel|` that `cvmProcessRel_finiteSup_le_radCvmProcessRel`
consumes — ordinary single-sided Markov suffices because the sup is already non-negative,
so no signed-mean / positive-part complication (the obstruction that blocked the earlier
signed route via `CvMChainingSignFlip.lean`) arises. -/
theorem cvmChainingAnchoredAbsTail {d n : ℕ} (T : ℕ → Finset (CvMIndex d))
    (target : ℕ → CvMIndex d → CvMIndex d) (T0 : Finset (CvMIndex d)) (hT0 : T 0 = T0)
    (p0 : CvMIndex d) (hp0 : p0 ∈ T0) (hT02 : 2 ≤ T0.card) (K : ℕ) (ω : Fin n → (Fin d → ℝ))
    (hn : (0 : ℝ) < n) (t : ℝ) (ht : 0 < t)
    (hmem : ∀ k, k < K → ∀ j ∈ T k, target k j ∈ T (k + 1))
    (hTne : ∀ k, k < K → (T k).Nonempty)
    (hbound : ∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
          (fun j => |radCvmProcessRel j (target k j) ω r|) ∂(radSampleMeasure n)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (2 * (T k).card)) ) :
    (radSampleMeasure n)
        {r | t < T0.sup' (Finset.card_pos.mp (by omega))
          (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)}
      ≤ ENNReal.ofReal
        ((4 * Real.sqrt (2 * Real.log T0.card) +
            ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * (T k).card))) / t) := by
  have hT0ne : T0.Nonempty := Finset.card_pos.mp (by omega)
  have hmeas : Measurable
      (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)) :=
    radCvmProcessRel_anchoredAbsSup_measurable T0 hT0ne p0 target K ω
  have hInt : Integrable
      (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|))
      (radSampleMeasure n) :=
    radCvmProcessRel_anchoredAbsSup_integrable T0 hT0ne p0 target K ω
  have hnn : 0 ≤ᵐ[radSampleMeasure n]
      (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)) := by
    refine Filter.Eventually.of_forall (fun r => ?_)
    exact le_trans (abs_nonneg _) (Finset.le_sup'
      (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|) hT0ne.choose_spec)
  -- Markov's inequality (Mathlib `mul_meas_ge_le_integral_of_nonneg`):
  -- `t * μ.real {r | t ≤ f r} ≤ ∫ f`, so `μ.real {r | t ≤ f r} ≤ (∫ f) / t`.
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := radSampleMeasure n) hnn hInt t
  have hExp : ∫ r, T0.sup' hT0ne
        (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|) ∂(radSampleMeasure n)
      ≤ 4 * Real.sqrt (2 * Real.log T0.card) +
          ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (2 * (T k).card)) :=
    cvmChainingAnchoredAbsBound T target T0 hT0 p0 hp0 hT02 K ω hn hmem hTne hbound
  -- The strict-tail set is a subset of the non-strict-tail set.
  have hsub : {r | t < T0.sup' hT0ne
        (fun j => abs (radCvmProcessRel p0 (cvmChainIterate target j K) ω r))}
      ⊆ {r | t ≤ T0.sup' hT0ne
        (fun j => abs (radCvmProcessRel p0 (cvmChainIterate target j K) ω r))} := by
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr ⊢
    exact le_of_lt hr
  -- `radSampleMeasure n` is a probability measure, hence finite, so
  -- `μ s = ENNReal.ofReal (μ.real s)` for any measurable `s` (`ofReal_measureReal`).
  have hprob : IsFiniteMeasure (radSampleMeasure n) := inferInstance
  have hmeasSet : MeasurableSet {r | t ≤ T0.sup' hT0ne
        (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)} :=
    hmeas measurableSet_Ici
  -- `radSampleMeasure n` is a probability measure, hence finite; `ofReal_measureReal`
  -- (with its `by finiteness` default for `μ s ≠ ∞`) converts `μ.real s` back to `μ s`.
  calc (radSampleMeasure n)
        {r | t < T0.sup' (Finset.card_pos.mp (by omega))
          (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)}
    ≤ (radSampleMeasure n) {r | t ≤ T0.sup' hT0ne
        (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)} :=
      measure_mono hsub
  _ = ENNReal.ofReal ((radSampleMeasure n).real {r | t ≤ T0.sup' hT0ne
        (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)}) := by
      exact (ofReal_measureReal (μ := radSampleMeasure n)
        (s := {r | t ≤ T0.sup' hT0ne
          (fun j => |radCvmProcessRel p0 (cvmChainIterate target j K) ω r|)})).symm
  _ ≤ ENNReal.ofReal
        ((4 * Real.sqrt (2 * Real.log T0.card) +
            ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * (T k).card))) / t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ ht]
        linarith [hmarkov, hExp]

end SteinGate
