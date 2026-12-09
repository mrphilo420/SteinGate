/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Reindexing `cvmProcessRel`'s sum to match the infinite-sequence formula

Step 6 piece (ii), continued (`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`,
§3.5): `cvmProcessRel_eq_sub` (`CvMProcessRelSumFormula.lean`) sums over `Fin n` (native to
`cvmSampleMeasure d n`'s `ω : Fin n → (Fin d → ℝ)`), but
`tendsto_multivariateGaussian_edf_allCorners`'s own formula sums over `Finset.range n` (the
first `n` terms of an infinite sequence). This file reindexes via `i ↦ i.val`, and specializes
to `cvmProcessRel` precomposed with the `Fin n`-restriction of an infinite sequence — the shape
needed once `CvMSampleMeasureInfinitePiBridge.lean`'s law-equality is used to move from
`cvmSampleMeasure d n` to `Measure.infinitePi (fun _ : ℕ => cvmP d)`.
-/
import Mathlib
import SteinGate.CvM.CvMProcessRelSumFormula

namespace SteinGate

/-- **Reindex a `Fin n`-sum into a `Finset.range n`-sum**, via `i ↦ i.val`. -/
theorem sum_finRange_eq_sum_range {n : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ i : Fin n, f (i : ℕ)) = ∑ k ∈ Finset.range n, f k := by
  rw [Finset.sum_range fun k => f k]

/-- **`cvmProcessRel l0 n j`, precomposed with the `Fin n`-restriction of an infinite
sequence, equals the `Finset.range n`-summed raw formula.** -/
theorem cvmProcessRel_restrict_eq_sub {d n : ℕ} (l0 j : CvMIndex d)
    (ω' : ℕ → (Fin d → ℝ)) :
    cvmProcessRel l0 n j (fun i : Fin n => ω' (i : ℕ))
      = (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe j.1 (ω' k) j.pt then (1:ℝ) else 0) - cornerCdf j.1 j.pt))
        - (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
            ((if cornerLe l0.1 (ω' k) l0.pt then (1:ℝ) else 0) - cornerCdf l0.1 l0.pt)) := by
  rw [cvmProcessRel_eq_sub,
    sum_finRange_eq_sum_range (fun k => (if cornerLe j.1 (ω' k) j.pt then (1:ℝ) else 0) - cornerCdf j.1 j.pt),
    sum_finRange_eq_sum_range (fun k => (if cornerLe l0.1 (ω' k) l0.pt then (1:ℝ) else 0) - cornerCdf l0.1 l0.pt)]

end SteinGate
