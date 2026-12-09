/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The telescoped abs-value bound's tail probability, via Markov's inequality

`CvMChainingAnchoredAbsTail.lean` builds the Markov tail bound for the *anchored* sup (distance
to a fixed `p0`). This file builds the analogous tail bound for the *telescoped* sup (each
point's distance to *its own* `K`-fold refinement, no shared anchor) — `cvmChainingTelescopedAbsTail`.

**Why this is the piece the δ-ball assembly actually needs, not the anchored version.**
Attempting to route the δ-ball oscillation-modulus bound through `cvmProcessRel_finiteSup_le_
radCvmProcessRel` (`CvMSymmetrizationBridge.lean`) via a *fixed anchor* `p0` runs into a genuine
structural mismatch: that bridge needs a truly fixed (sample-independent) finite index set,
while any anchor-based construction that reaches out to two nearby points `j, j'` via a shared
intermediate point would need that intermediate point to be sample-dependent (built from the
grid, which depends on `ω`). The resolution: use the *pairwise* telescoping identity instead.
For `j, j'` that round to the *same* point at chaining depth `K` (exactly, via
`CvMCornerRoundConsistencySymm.lean`'s "no crossing ⟹ exact agreement" facts — not merely
close), `radCvmProcessRel j (chain_K j) - radCvmProcessRel j' (chain_K j')` (using `chain_K j =
chain_K j'`) directly bounds `|radCvmProcessRel j (chain_K j)| + |radCvmProcessRel j'
(chain_K j')|` — twice the *telescoped* sup this file's tail bound controls, with no anchor
point (hence no sample-dependence mismatch) anywhere in the argument.

**Honest scope.** This file supplies the tail bound alone. Combining it with the "no crossing"
consistency facts into an actual δ-ball oscillation-modulus theorem, and the subsequent
composition with `cvmProcessRel_finiteSup_le_radCvmProcessRel` to reach `cvmProcessRel` itself,
remain open.
-/
import Mathlib
import SteinGate.CvM.CvMChainingTelescopeAbsBound

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Real

theorem radCvmProcessRel_telescopedAbsSup_measurable {d n : ℕ}
    (T0 : Finset (CvMIndex d)) (hT0ne : T0.Nonempty)
    (target : ℕ → CvMIndex d → CvMIndex d) (K : ℕ)
    (ω : Fin n → (Fin d → ℝ)) :
    Measurable (fun r => T0.sup' hT0ne
      (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)) := by
  convert Finset.measurable_sup' hT0ne
    (fun j _ => (radCvmProcessRel_meas_snd j (cvmChainIterate target j K) ω).abs) using 1
  funext r; simp only [Finset.sup'_apply]

theorem radCvmProcessRel_telescopedAbsSup_integrable {d n : ℕ}
    (T0 : Finset (CvMIndex d)) (hT0ne : T0.Nonempty)
    (target : ℕ → CvMIndex d → CvMIndex d) (K : ℕ)
    (ω : Fin n → (Fin d → ℝ)) :
    Integrable (fun r => T0.sup' hT0ne
      (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|))
      (radSampleMeasure n) := by
  have hmeas := radCvmProcessRel_telescopedAbsSup_measurable T0 hT0ne target K ω
  apply Integrable.of_mem_Icc 0 (2 * Real.sqrt n) hmeas.aemeasurable
  refine Filter.Eventually.of_forall (fun r => ?_)
  rw [Set.mem_Icc]
  constructor
  · exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j =>
      |radCvmProcessRel j (cvmChainIterate target j K) ω r|) hT0ne.choose_spec)
  · apply Finset.sup'_le
    intro j _
    exact radCvmProcessRel_bounded j (cvmChainIterate target j K) ω r

/-- **The telescoped abs-value tail bound, via Markov's inequality.** The "no fixed anchor"
counterpart of `cvmChainingAnchoredAbsTail`: bounds the tail probability of the sup, over `T0`,
of `|radCvmProcessRel j (cvmChainIterate target j K)|` — each point's distance to *its own*
`K`-fold refinement, not distance to a shared anchor `p0`. -/
theorem cvmChainingTelescopedAbsTail {d n : ℕ} (T : ℕ → Finset (CvMIndex d))
    (target : ℕ → CvMIndex d → CvMIndex d) (T0 : Finset (CvMIndex d)) (hT0 : T 0 = T0)
    (hT02 : 2 ≤ T0.card) (K : ℕ) (ω : Fin n → (Fin d → ℝ)) (t : ℝ) (ht : 0 < t)
    (hmem : ∀ k, k < K → ∀ j ∈ T k, target k j ∈ T (k + 1))
    (hTne : ∀ k, k < K → (T k).Nonempty)
    (hbound : ∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
          (fun j => |radCvmProcessRel j (target k j) ω r|) ∂(radSampleMeasure n)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (2 * (T k).card)) ) :
    (radSampleMeasure n)
        {r | t < T0.sup' (Finset.card_pos.mp (by omega))
          (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)}
      ≤ ENNReal.ofReal
        ((∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * (T k).card))) / t) := by
  have hT0ne : T0.Nonempty := Finset.card_pos.mp (by omega)
  have hmeas : Measurable
      (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)) :=
    radCvmProcessRel_telescopedAbsSup_measurable T0 hT0ne target K ω
  have hInt : Integrable
      (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|))
      (radSampleMeasure n) :=
    radCvmProcessRel_telescopedAbsSup_integrable T0 hT0ne target K ω
  have hnn : 0 ≤ᵐ[radSampleMeasure n]
      (fun r => T0.sup' hT0ne (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)) := by
    refine Filter.Eventually.of_forall (fun r => ?_)
    exact le_trans (abs_nonneg _) (Finset.le_sup'
      (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|) hT0ne.choose_spec)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := radSampleMeasure n) hnn hInt t
  have hExp : ∫ r, T0.sup' hT0ne
        (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|) ∂(radSampleMeasure n)
      ≤ ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (2 * (T k).card)) :=
    cvmChainingTelescopedAbsBound T target T0 hT0 hT02 K ω hmem hTne hbound
  have hsub : {r | t < T0.sup' hT0ne
        (fun j => abs (radCvmProcessRel j (cvmChainIterate target j K) ω r))}
      ⊆ {r | t ≤ T0.sup' hT0ne
        (fun j => abs (radCvmProcessRel j (cvmChainIterate target j K) ω r))} := by
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr ⊢
    exact le_of_lt hr
  have hmeasSet : MeasurableSet {r | t ≤ T0.sup' hT0ne
        (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)} :=
    hmeas measurableSet_Ici
  calc (radSampleMeasure n)
        {r | t < T0.sup' (Finset.card_pos.mp (by omega))
          (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)}
    ≤ (radSampleMeasure n) {r | t ≤ T0.sup' hT0ne
        (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)} :=
      measure_mono hsub
  _ = ENNReal.ofReal ((radSampleMeasure n).real {r | t ≤ T0.sup' hT0ne
        (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)}) := by
      exact (ofReal_measureReal (μ := radSampleMeasure n)
        (s := {r | t ≤ T0.sup' hT0ne
          (fun j => |radCvmProcessRel j (cvmChainIterate target j K) ω r|)})).symm
  _ ≤ ENNReal.ofReal
        ((∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * (T k).card))) / t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ ht]
        linarith [hmarkov, hExp]

end SteinGate
