/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The finite-net-restricted path, and its distance from the raw process

Step 3 of the outer-probability combinator theorem's proof strategy
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`, §3.5):
`cvmPath l0 n ω : CvMIndex d → ℝ` is the full raw path (measurable into the product
`MeasurableSpace` on `CvMIndex d → ℝ`, since each coordinate `cvmProcessRel l0 n j` is
measurable — `measurable_cvmPath`). `cvmPathNet l0 n m ω` is that same path precomposed with
the level-`m` dyadic rounding `fixedRound m` (`CvMFixedDyadicNet.lean`) — it depends on `ω`
only through the *finitely many* values `cvmProcessRel l0 n a ω`, `a ∈ fixedNet d m`, which is
exactly what lets step 6 of the strategy invoke the already-proven finite-dimensional
convergence (`tendsto_multivariateGaussian_edf_allCorners`) on it.

`abs_cvmPath_sub_cvmPathNet_le` is step 4: on the scale where the net mesh `√(d/m)` is below
the oscillation-modulus radius `δ`, the two paths agree pointwise up to
`cvmOscillationModulus l0 δ ω` — the quantity Step H's `cvmOscillationModulus_asymptoticEquicontinuity`
already bounds in outer probability. Combined with `outerExpectation_indicator`
(`CvMOuterExpectation.lean`), this is the bridge the combinator theorem's steps 4–5 need.
-/
import Mathlib
import SteinGate.CvM.CvMFixedDyadicNet
import SteinGate.CvM.CvMBernsteinIncrement
import SteinGate.CvM.CvMOscillationModulus

namespace SteinGate

/-- **The full raw path**, as a function of `ω`, for fixed `l0, n`. -/
noncomputable def cvmPath {d : ℕ} (l0 : CvMIndex d) (n : ℕ)
    (ω : Fin n → (Fin d → ℝ)) : CvMIndex d → ℝ :=
  fun j => cvmProcessRel l0 n j ω

theorem measurable_cvmPath {d : ℕ} (l0 : CvMIndex d) (n : ℕ) :
    Measurable (cvmPath l0 n) := by
  unfold cvmPath
  exact measurable_pi_iff.mpr (fun j => cvmProcessRel_meas l0 n j)

/-- **The finite-net-restricted path**: `cvmPath` precomposed with the level-`m` rounding
`fixedRound m`. Depends on `ω` only through the finitely many values
`cvmProcessRel l0 n a ω`, `a ∈ fixedNet d m`. -/
noncomputable def cvmPathNet {d : ℕ} (l0 : CvMIndex d) (n m : ℕ)
    (ω : Fin n → (Fin d → ℝ)) : CvMIndex d → ℝ :=
  cvmPath l0 n ω ∘ fixedRound m

theorem measurable_cvmPathNet {d : ℕ} (l0 : CvMIndex d) (n m : ℕ) :
    Measurable (cvmPathNet l0 n (d := d) m) := by
  unfold cvmPathNet cvmPath
  exact measurable_pi_iff.mpr (fun j => cvmProcessRel_meas l0 n (fixedRound m j))

/-- **The net-restriction error is controlled by the oscillation modulus**: for `m ≥ 1` and
`√(d/m) < δ` (so every net-rounding pair is within the oscillation modulus's own `δ` radius),
`cvmPathNet` and `cvmPath` agree pointwise up to `cvmOscillationModulus l0 δ ω`. -/
theorem abs_cvmPath_sub_cvmPathNet_le {d : ℕ} (l0 : CvMIndex d) (n m : ℕ) (hm : 0 < m)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : Real.sqrt ((d:ℝ) / m) < δ)
    (ω : Fin n → (Fin d → ℝ)) (j : CvMIndex d) :
    |cvmPath l0 n ω j - cvmPathNet l0 n m ω j| ≤ cvmOscillationModulus l0 δ hδ0 ω := by
  unfold cvmPath cvmPathNet Function.comp
  apply le_csSup (cvmOscillationModulus_bddAbove l0 δ hδ0 ω)
  refine ⟨j, fixedRound m j, ?_, rfl⟩
  exact lt_of_le_of_lt (fixedRound_cvmDist_le hm j) hδ

end SteinGate
