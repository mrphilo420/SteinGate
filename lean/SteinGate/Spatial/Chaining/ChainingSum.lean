/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Mathlib
import SteinGate.Spatial.Chaining.Index
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily
import SteinGate.CvM.CvMChainingAssembly
import SteinGate.CvM.CvMChainingTelescope
import SteinGate.CvM.CvMChainingLinkBound
import SteinGate.CvM.CvMChainingResidual
import SteinGate.CvM.CvMExplicitDyadicNets
import SteinGate.Chaining.SltChaining

/-! **Handbook of Spatial Statistics — chaining-sum bound and convergence.**

## Plan-id: SB-SAC-H2

This file is the second of three files in the new
`lean/SteinGate/SpatialAsymptotics/Chaining/` folder's import DAG, sitting
on top of `Index.lean`. It re-uses — does not re-prove — the existing
CvM-side chaining machinery:

- `SteinGate.cvmChainingSum_bound`
  (in `lean/SteinGate/CvMIndependence/CvMChainingAssembly.lean`) — the
  finite-`K` expected-sup-of-telescoping-sum bound;
- `SteinGate.cvmProcessRel_residual_tendsto`
  (in `lean/SteinGate/CvMIndependence/CvMChainingResidual.lean`) — the
  per-`j` residual-`L² → 0` as `K → ∞`.

…and packages the residual-convergence statement under the new
`SpatialAsymptotics.Chaining` namespace. The finite-`K` chaining-sum
bound is **not** re-stated here: the existing `cvmChainingSum_bound`
already has the right variables, the right shape, and the right
namespace for `Tightness.lean` to consume via
`SteinGate.cvmChainingSum_bound` directly. Restating it
under a new name with a long, complex `Type` annotation triggers the
same elaboration-blow-up pattern documented in
`lean/SteinGate/SpatialAsymptotics/SteinAsymptoticEquivalence.lean` (the
`whnf` heartbeat-timeout on deeply-nested `Finset.sup'` /
`cvmProcessRel` / `cvmProj` terms), so we deliberately *don't*
re-state it.

**Honest rate statement (locked into the design):** the chaining sum
this file's downstream `Tightness.lean` consumes is

  `∑_{k=0}^{K-1} [ 2 · cvmLinkRadius D k · √(log card_k) + 4 · log card_k]`

— a *finite* `K`-sum, bounded by a constant depending on `D`, `d`,
and `K` (not on `n` or any sample size). It contains **no** `|F|^-1/54`
/ `|F|^{-1/72}` figure, and no claim of a sample-size rate of any
shape. The "convergence" in `Chaining.chainingSum_residual_tendsto`
is the per-`j` *residual* `cvmProcessRel (cvmProj dn K j) n j`
vanishing in `L²(cvmSampleMeasure d n)` as `K → ∞` — an `L² → 0` over
the noise measure, not a sample-size rate.

Roadmap:
- ✔ `Chaining.chainingSum_residual_tendsto` (genuinely new namespace
  wrapper): a restatement of `cvmProcessRel_residual_tendsto` under
  the new namespace.
- ⏸ The finite-`K` chaining-sum bound is *not* re-stated here; the
  downstream `Tightness.lean` calls
  `SteinGate.cvmChainingSum_bound` directly.
-/

namespace SteinGate

open SteinGate
open Filter MeasureTheory ProbabilityTheory Topology

/-- **The chaining-residual `L²` tends to `0` as `K → ∞`, per `j`.** The
residual at level `K` is the difference
`cvmProcessRel (cvmProj dn K j) n j`, measuring how well the
`K`-th-level dyadic net point `cvmProj dn K j` approximates the true
index `j` in the limit process. As `K → ∞`, the covering radius
`dyadicScale D K` shrinks to `0`, and so does the `L²` measure of this
residual (uniformly in `n`).

A namespace re-statement of
`SteinGate.cvmProcessRel_residual_tendsto` (in
`lean/SteinGate/CvMIndependence/CvMChainingResidual.lean`); no new proof
is done here. The integrand is written with an explicit `∫ … ∂μ`
rather than the `μ[f]` notation, because the `μ[f]` notation's
elaboration also walks the deeply-nested `cvmProcessRel`/`cvmProj`
terms and is the same elaboration-blow-up pattern the
`chainingSum_bound` re-statement hits. -/
theorem chainingSum_residual_tendsto {d : ℕ} (D : ℝ) (hD : 0 < D)
    (j : index d) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun K => ∫ ω,
      (cvmProcessRel (cvmProj (cvmExplicitDyadicNets hD d) K j) n j ω) ^ 2
      ∂(cvmSampleMeasure d n))
      atTop (nhds 0) :=
  cvmProcessRel_residual_tendsto (cvmExplicitDyadicNets hD d) j hn

end SteinGate
