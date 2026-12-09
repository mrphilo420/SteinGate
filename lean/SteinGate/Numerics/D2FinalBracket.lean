/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-FINAL: the d=2 tail bracket `pLoFast ≤ P(S > 24) ≤ pHiFast`

Ledger item 12.21c, capstone.  `D2Convolution.d2_fold_bracket` brackets the CDF
of the weighted sum `S = Σ_j θ_j Z_j²` by the real folds of the exact cell
masses; `D2Transport` bounds those masses by the rational surrogates
`d2_pHiFun` / `d2_pLoFun`; `FoldMonotoneReal` transfers the bound to the folds;
`foldFhiQ_cast` / `foldFloQ_cast` identify the real and rational folds; and
`WeightedChiSqFastCertificate.pLoFast_le_pLo` / `pHi_le_pHiFast` close the
certificate side.  The complement identity `P(S > q) = 1 - P(S ≤ q)` is the
`measureReal_union'` computation already used in
`ConvolutionTailCertificate.verify_sound`.

## Numeric scale (honest note)

The bracket is **valid but vacuous on the 64-cell down-scaled pilot**.  The
per-cell upper surrogates `d2_pHiFun j` sum over the grid to 1.13–6.51 per term
(the rectangle-rule density bound is very loose for the wide first cells of the
small-θ terms), so `foldFhi 64 d2_pHiFun 32 ≈ 21746` and

```
d2_cert12.pLoFast  ≈ -21745.078...
d2_cert12Lo.pHiFast = 1 - 2.42e-38
```

Both are proved bounds on `P(S > 24)`, but neither is informative.  The
tightness is a property of the *input* cell bounds (`D2CellMassAnalytic`), not of
this chain: the designed pilot uses `N = 24000` cells of width `1/500`, whereas
the Lean development uses the 64-cell down-scaling of width `3/4`.  A useful
certificate needs either the finer grid or a tighter per-cell mass bound; the
proof below is independent of that choice.

## Roadmap

- ✔ `d2_S`, `d2_S_prob` — the total law is a probability measure.
- ✔ `d2_S_compl` — `P(S ≤ q) + P(S > q) = 1`.
- ✔ `d2_foldFhi_le`, `d2_foldFlo_le` — fold monotonicity at the transports.
- ✔ `d2_tail_bracket` — the two-sided real tail bracket at `q = 32·(3/4) = 24`.
- ✔ `d2_tail_bracket_24` — the same statement at `q = 24`.
-/
import SteinGate.Numerics.D2Transport
import SteinGate.Numerics.FoldMonotoneReal

open Matrix Polynomial MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open SteinGate

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace SteinGate

/-- The law of the total sum `S = Σ_j θ_j Z_j²` (as the fold of the twelve-term
law of `D2Convolution`). -/
noncomputable def d2_S : Measure ℝ :=
  (d2_terms.map Prod.fst).foldl sumLaw (Measure.dirac 0)

theorem d2_S_eq :
    d2_S = (d2_terms.map Prod.fst).foldl sumLaw (Measure.dirac 0) := rfl

theorem d2_S_prob : IsProbabilityMeasure d2_S := by
  rw [d2_S_eq]
  exact foldl_sumLaw_isProbabilityMeasure _ (by
    intro ν hν
    simp only [List.mem_map] at hν
    obtain ⟨t, ht, rfl⟩ := hν
    simp only [d2_terms, List.mem_ofFn] at ht
    obtain ⟨j, rfl⟩ := ht
    exact d2_mu_prob j) _ inferInstance

/-- **The complement identity at the grid point `q = k·(3/4)`.** -/
theorem d2_S_compl (k : ℕ) :
    d2_S.real (Set.Iic ((k : ℝ) * (3/4))) + d2_S.real (Set.Ioi ((k : ℝ) * (3/4))) = 1 := by
  haveI := d2_S_prob
  rw [← measureReal_union' (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Iic
    (measure_ne_top _ _) (measure_ne_top _ _), Set.Iic_union_Ioi]
  simp [Measure.real, measure_univ]

/-- The exact cell masses of the twelve terms, as an explicit list. -/
theorem d2_terms_snd :
    d2_terms.map Prod.snd
      = [d2_realMass 0, d2_realMass 1, d2_realMass 2, d2_realMass 3,
          d2_realMass 4, d2_realMass 5, d2_realMass 6, d2_realMass 7,
          d2_realMass 8, d2_realMass 9, d2_realMass 10, d2_realMass 11] := rfl

theorem d2_realMass_nonneg (j : Fin 12) (m : ℕ) : 0 ≤ d2_realMass j m := by
  simp [d2_realMass]

/-- The real fold of the exact cell masses is dominated by the real fold of the
upper surrogates. -/
theorem d2_foldFhi_le (k : ℕ) :
    foldFhi 64 (d2_terms.map Prod.snd) k
      ≤ foldFhi 64 (d2_cert12.trueTerms.map (fun p j => ((p j : ℚ) : ℝ))) k := by
  rw [d2_terms_snd]
  refine foldFhi_mono (N := 64) ?_ ?_ ?_ k
  · simp [d2_cert12]
  · intro i hi m
    have hi12 : i < 12 := by simpa using hi
    interval_cases i
    · simpa [d2_cert12] using d2_transport_hi_0 m
    · simpa [d2_cert12] using d2_transport_hi_1 m
    · simpa [d2_cert12] using d2_transport_hi_2 m
    · simpa [d2_cert12] using d2_transport_hi_3 m
    · simpa [d2_cert12] using d2_transport_hi_4 m
    · simpa [d2_cert12] using d2_transport_hi_5 m
    · simpa [d2_cert12] using d2_transport_hi_6 m
    · simpa [d2_cert12] using d2_transport_hi_7 m
    · simpa [d2_cert12] using d2_transport_hi_8 m
    · simpa [d2_cert12] using d2_transport_hi_9 m
    · simpa [d2_cert12] using d2_transport_hi_10 m
    · simpa [d2_cert12] using d2_transport_hi_11 m
  · intro i hi m
    have hi12 : i < 12 := by simpa using hi
    interval_cases i <;> exact d2_realMass_nonneg _ m

/-- The real fold of the lower surrogates is dominated by the real fold of the
exact cell masses. -/
theorem d2_foldFlo_le (k : ℕ) :
    foldFlo 64 (d2_cert12Lo.trueTerms.map (fun p j => ((p j : ℚ) : ℝ))) k
      ≤ foldFlo 64 (d2_terms.map Prod.snd) k := by
  rw [d2_terms_snd]
  refine foldFlo_mono (N := 64) ?_ ?_ ?_ k
  · simp [d2_cert12Lo]
  · intro i hi m
    have hi12 : i < 12 := by simpa [d2_cert12Lo] using hi
    interval_cases i
    · simpa [d2_cert12Lo] using d2_transport_lo_0 m
    · simpa [d2_cert12Lo] using d2_transport_lo_1 m
    · simpa [d2_cert12Lo] using d2_transport_lo_2 m
    · simpa [d2_cert12Lo] using d2_transport_lo_3 m
    · simpa [d2_cert12Lo] using d2_transport_lo_4 m
    · simpa [d2_cert12Lo] using d2_transport_lo_5 m
    · simpa [d2_cert12Lo] using d2_transport_lo_6 m
    · simpa [d2_cert12Lo] using d2_transport_lo_7 m
    · simpa [d2_cert12Lo] using d2_transport_lo_8 m
    · simpa [d2_cert12Lo] using d2_transport_lo_9 m
    · simpa [d2_cert12Lo] using d2_transport_lo_10 m
    · simpa [d2_cert12Lo] using d2_transport_lo_11 m
  · intro i hi m
    have hi12 : i < 12 := by simpa [d2_cert12Lo] using hi
    interval_cases i
    · simpa [d2_cert12Lo] using d2_pLoFun0_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun1_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun2_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun3_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun4_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun5_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun6_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun7_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun8_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun9_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun10_nonneg m
    · simpa [d2_cert12Lo] using d2_pLoFun11_nonneg m

/-- **The d=2 tail bracket at the grid point `q = 32·(3/4)`.** -/
theorem d2_tail_bracket :
    ((d2_cert12.pLoFast : ℚ) : ℝ)
        ≤ d2_S.real (Set.Ioi ((32 : ℝ) * (3/4)))
      ∧ d2_S.real (Set.Ioi ((32 : ℝ) * (3/4)))
        ≤ ((d2_cert12Lo.pHiFast : ℚ) : ℝ) := by
  have h32 : (32 : ℕ) < 64 := by norm_num
  have hfoldHi : (d2_terms.foldl (fun Fhi t k' => ∑ j ∈ Finset.range 64, t.2 j *
      (if j ≤ k' then Fhi (k' - j) else 0)) (fun _ => 1) 32)
      = foldFhi 64 (d2_terms.map Prod.snd) 32 := by
    simp only [foldFhi, List.foldl_map]
  have hfoldLo : (d2_terms.foldl (fun Flo t k' => ∑ j ∈ Finset.range 64, t.2 j *
      (if j + 1 ≤ k' then Flo (k' - j - 1) else 0)) (fun _ => 1) 32)
      = foldFlo 64 (d2_terms.map Prod.snd) 32 := by
    simp only [foldFlo, List.foldl_map]
  obtain ⟨hbLo, hbHi⟩ := d2_fold_bracket 32 h32
  rw [hfoldLo] at hbLo
  rw [hfoldHi] at hbHi
  have hmonoHi := d2_foldFhi_le 32
  have hmonoLo := d2_foldFlo_le 32
  have hcastHi := foldFhiQ_cast 64 d2_cert12.trueTerms 32
  have hcastLo := foldFloQ_cast 64 d2_cert12Lo.trueTerms 32
  have hcompl := d2_S_compl 32
  have hifHi : d2_S.real (Set.Iic ((32 : ℝ) * (3/4)))
      ≤ ((foldFhiQ 64 d2_cert12.trueTerms 32 : ℚ) : ℝ) := by
    rw [hcastHi]
    exact hbHi.trans hmonoHi
  have hifLo : foldFlo 64 (d2_cert12Lo.trueTerms.map (fun p j => ((p j : ℚ) : ℝ))) 32
      ≤ d2_S.real (Set.Iic ((32 : ℝ) * (3/4))) :=
    hmonoLo.trans hbLo
  have hplo : ((d2_cert12.pLoFast : ℚ) : ℝ)
      ≤ 1 - ((foldFhiQ 64 d2_cert12.trueTerms 32 : ℚ) : ℝ) := by
    exact_mod_cast WeightedChiSqFastCertificate.pLoFast_le_pLo d2_cert12 d2_cert12_wf
  have hphi : 1 - ((foldFloQ 64 d2_cert12Lo.trueTerms 32 : ℚ) : ℝ)
      ≤ ((d2_cert12Lo.pHiFast : ℚ) : ℝ) := by
    exact_mod_cast WeightedChiSqFastCertificate.pHi_le_pHiFast d2_cert12Lo d2_cert12Lo_wf
  have hfloQ : foldFlo 64 (d2_cert12Lo.trueTerms.map (fun p j => ((p j : ℚ) : ℝ))) 32
      = ((foldFloQ 64 d2_cert12Lo.trueTerms 32 : ℚ) : ℝ) := hcastLo.symm
  constructor
  · linarith
  · linarith

/-- **The d=2 tail bracket at `q = 24`.** -/
theorem d2_tail_bracket_24 :
    ((d2_cert12.pLoFast : ℚ) : ℝ) ≤ d2_S.real (Set.Ioi (24 : ℝ))
      ∧ d2_S.real (Set.Ioi (24 : ℝ)) ≤ ((d2_cert12Lo.pHiFast : ℚ) : ℝ) := by
  have h := d2_tail_bracket
  norm_num at h ⊢
  exact h

end SteinGate
