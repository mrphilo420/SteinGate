/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The a.s. continuous modification, defined explicitly

Packaging step for the Gaussian-chaining route
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7.2): `cvmLimitProcess_ae_cauchy` (`CvMLimitProcessAeCauchy.lean`) gives, for
`cvmLimitProcess d`-a.e. `G`, existence of the limit `lim_{K→∞} G (fixedRound (4^K) j)` for
every `j : CvMIndex d`. This file packages that existence into an explicit function
`cvmLimitHat`, using `Filter.limUnder` (junk-valued where the Cauchy property fails, which
only happens off an a.e.-null set).
-/
import Mathlib
import SteinGate.CvM.CvMLimitProcessAeCauchy

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- **The a.s. continuous modification, defined explicitly.** `cvmLimitHat G j` is the
limit of `G` along the dyadic-net roundings `fixedRound (4^K) j` as `K → ∞` (junk-valued,
via `Filter.limUnder`, when that limit doesn't exist). -/
noncomputable def cvmLimitHat {d : ℕ} (G : CvMIndex d → ℝ) (j : CvMIndex d) : ℝ :=
  limUnder atTop (fun K : ℕ => G (fixedRound (4 ^ K) j))

/-- **The defining convergence property**: a.e. `G`, for every `j`, the dyadic-net
roundings of `G` at `j` actually converge to `cvmLimitHat G j`. -/
theorem tendsto_cvmLimitHat {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d), ∀ j : CvMIndex d,
      Tendsto (fun K : ℕ => G (fixedRound (4 ^ K) j)) atTop (𝓝 (cvmLimitHat G j)) := by
  filter_upwards [cvmLimitProcess_ae_cauchy hd] with G hG j
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hG j))

end SteinGate
