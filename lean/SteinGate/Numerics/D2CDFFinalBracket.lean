/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-CDFFINAL: the d=2 tail bracket from the certified CDF cell bounds

Ledger item 12.21c, the certificate rewire.  Mirrors `D2FinalBracket`'s chain,
but with the CDF certificate `d2_cdfCertHiAt` / `d2_cdfCertLoAt` in place of the
crude density-bound certificate:

```
pLoFast(k) ≤ P(S > k·3/4) ≤ pHiFast(k)
```

The monotonicity steps are `foldFhi_mono` / `foldFlo_mono` fed by the per-cell
transports of `D2CDFTransport`; the certificate side is
`pLoFast_le_pLo` / `pHi_le_pHiFast`.

## Roadmap

- ✔ `d2_cdf_foldFhi_le`, `d2_cdf_foldFlo_le` — the fold monotonicity.
- ✔ `d2_cdf_tail_bracket` — the two-sided bracket for every `k < 64`.
- ⏳ the head/tail assembly at a chosen informative `k`.
-/

import SteinGate.Numerics.D2CDFTransport
import SteinGate.Numerics.D2FinalBracket

open Matrix Polynomial MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open SteinGate

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace SteinGate

/-- The real fold of the exact cell masses is dominated by the real fold of the
CDF upper surrogates. -/
theorem d2_cdf_foldFhi_le (k : ℕ) :
    foldFhi 64 (d2_terms.map Prod.snd) k
      ≤ foldFhi 64 ((d2_cdfCertHiAt k).trueTerms.map (fun p j => ((p j : ℚ) : ℝ))) k := by
  rw [d2_terms_snd]
  refine foldFhi_mono (N := 64) ?_ ?_ ?_ k
  · simp [d2_cdfCertHiAt]
  · intro i hi m
    have hi12 : i < 12 := by simpa using hi
    interval_cases i
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_0 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_1 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_2 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_3 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_4 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_5 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_6 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_7 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_8 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_9 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_10 m
    · simpa [d2_cdfCertHiAt] using d2_cdf_transport_hi_11 m
  · intro i hi m
    have hi12 : i < 12 := by simpa using hi
    interval_cases i <;> exact d2_realMass_nonneg _ m

/-- The real fold of the CDF lower surrogates is dominated by the real fold of
the exact cell masses. -/
theorem d2_cdf_foldFlo_le (k : ℕ) :
    foldFlo 64 ((d2_cdfCertLoAt k).trueTerms.map (fun p j => ((p j : ℚ) : ℝ))) k
      ≤ foldFlo 64 (d2_terms.map Prod.snd) k := by
  rw [d2_terms_snd]
  refine foldFlo_mono (N := 64) ?_ ?_ ?_ k
  · simp [d2_cdfCertLoAt]
  · intro i hi m
    have hi12 : i < 12 := by simpa [d2_cdfCertLoAt] using hi
    interval_cases i
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_0 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_1 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_2 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_3 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_4 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_5 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_6 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_7 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_8 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_9 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_10 m
    · simpa [d2_cdfCertLoAt] using d2_cdf_transport_lo_11 m
  · intro i hi m
    have hi12 : i < 12 := by simpa [d2_cdfCertLoAt] using hi
    interval_cases i
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 0 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun0_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 1 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun1_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 2 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun2_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 3 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun3_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 4 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun4_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 5 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun5_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 6 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun6_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 7 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun7_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 8 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun8_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 9 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun9_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 10 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun10_nonneg m)
    · simpa [d2_cdfCertLoAt] using
        (show (0:ℝ) ≤ ((d2_cdfLoFun 11 m : ℚ) : ℝ) from
          by exact_mod_cast d2_cdfLoFun11_nonneg m)

/-- **The d=2 tail bracket from the certified CDF cells**, for every grid point
`q = k·(3/4)`, `k < 64`. -/
theorem d2_cdf_tail_bracket (k : ℕ) (hk : k < 64) :
    (((d2_cdfCertHiAt k).pLoFast : ℚ) : ℝ)
        ≤ d2_S.real (Set.Ioi ((k : ℝ) * (3/4)))
      ∧ d2_S.real (Set.Ioi ((k : ℝ) * (3/4)))
        ≤ (((d2_cdfCertLoAt k).pHiFast : ℚ) : ℝ) := by
  have hfoldHi : (d2_terms.foldl (fun Fhi t k' => ∑ j ∈ Finset.range 64, t.2 j *
      (if j ≤ k' then Fhi (k' - j) else 0)) (fun _ => 1) k)
      = foldFhi 64 (d2_terms.map Prod.snd) k := by
    simp only [foldFhi, List.foldl_map]
  have hfoldLo : (d2_terms.foldl (fun Flo t k' => ∑ j ∈ Finset.range 64, t.2 j *
      (if j + 1 ≤ k' then Flo (k' - j - 1) else 0)) (fun _ => 1) k)
      = foldFlo 64 (d2_terms.map Prod.snd) k := by
    simp only [foldFlo, List.foldl_map]
  obtain ⟨hbLo, hbHi⟩ := d2_fold_bracket k hk
  rw [hfoldLo] at hbLo
  rw [hfoldHi] at hbHi
  have hmonoHi := d2_cdf_foldFhi_le k
  have hmonoLo := d2_cdf_foldFlo_le k
  have hcastHi := foldFhiQ_cast 64 (d2_cdfCertHiAt k).trueTerms k
  have hcastLo := foldFloQ_cast 64 (d2_cdfCertLoAt k).trueTerms k
  have hcompl := d2_S_compl k
  have hifHi : d2_S.real (Set.Iic ((k : ℝ) * (3/4)))
      ≤ ((foldFhiQ 64 (d2_cdfCertHiAt k).trueTerms k : ℚ) : ℝ) := by
    rw [hcastHi]
    exact hbHi.trans hmonoHi
  have hifLo : foldFlo 64 ((d2_cdfCertLoAt k).trueTerms.map (fun p j => ((p j : ℚ) : ℝ))) k
      ≤ d2_S.real (Set.Iic ((k : ℝ) * (3/4))) :=
    hmonoLo.trans hbLo
  have hplo : (((d2_cdfCertHiAt k).pLoFast : ℚ) : ℝ)
      ≤ 1 - ((foldFhiQ 64 (d2_cdfCertHiAt k).trueTerms k : ℚ) : ℝ) := by
    exact_mod_cast WeightedChiSqFastCertificate.pLoFast_le_pLo _
      (d2_cdfCertHiAt_wf k hk)
  have hphi : 1 - ((foldFloQ 64 (d2_cdfCertLoAt k).trueTerms k : ℚ) : ℝ)
      ≤ (((d2_cdfCertLoAt k).pHiFast : ℚ) : ℝ) := by
    exact_mod_cast WeightedChiSqFastCertificate.pHi_le_pHiFast _
      (d2_cdfCertLoAt_wf k hk)
  have hfloQ : foldFlo 64 ((d2_cdfCertLoAt k).trueTerms.map (fun p j => ((p j : ℚ) : ℝ))) k
      = ((foldFloQ 64 (d2_cdfCertLoAt k).trueTerms k : ℚ) : ℝ) := hcastLo.symm
  constructor
  · linarith
  · linarith

/-- The bracket at `k = 32` (`q = 24`). -/
theorem d2_cdf_tail_bracket_32 :
    (((d2_cdfCertHiAt 32).pLoFast : ℚ) : ℝ)
        ≤ d2_S.real (Set.Ioi ((32 : ℝ) * (3/4)))
      ∧ d2_S.real (Set.Ioi ((32 : ℝ) * (3/4)))
        ≤ (((d2_cdfCertLoAt 32).pHiFast : ℚ) : ℝ) :=
  d2_cdf_tail_bracket 32 (by norm_num)

/-- The bracket at `k = 22` (`q = 16.5`), the narrowest non-vacuous grid point. -/
theorem d2_cdf_tail_bracket_22 :
    (((d2_cdfCertHiAt 22).pLoFast : ℚ) : ℝ)
        ≤ d2_S.real (Set.Ioi ((22 : ℝ) * (3/4)))
      ∧ d2_S.real (Set.Ioi ((22 : ℝ) * (3/4)))
        ≤ (((d2_cdfCertLoAt 22).pHiFast : ℚ) : ℝ) :=
  d2_cdf_tail_bracket 22 (by norm_num)

/-- The bracket at `k = 16` (`q = 12`). -/
theorem d2_cdf_tail_bracket_16 :
    (((d2_cdfCertHiAt 16).pLoFast : ℚ) : ℝ)
        ≤ d2_S.real (Set.Ioi ((16 : ℝ) * (3/4)))
      ∧ d2_S.real (Set.Ioi ((16 : ℝ) * (3/4)))
        ≤ (((d2_cdfCertLoAt 16).pHiFast : ℚ) : ℝ) :=
  d2_cdf_tail_bracket 16 (by norm_num)

/-- The bracket at `k = 8` (`q = 6`). -/
theorem d2_cdf_tail_bracket_8 :
    (((d2_cdfCertHiAt 8).pLoFast : ℚ) : ℝ)
        ≤ d2_S.real (Set.Ioi ((8 : ℝ) * (3/4)))
      ∧ d2_S.real (Set.Ioi ((8 : ℝ) * (3/4)))
        ≤ (((d2_cdfCertLoAt 8).pHiFast : ℚ) : ℝ) :=
  d2_cdf_tail_bracket 8 (by norm_num)

end SteinGate
