/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The per-level chaining-link bound, with each level's *own* net cardinality

`CvMChainingAssembly.lean`'s `cvmChainingSum_bound` sums per-level Bernstein bounds over a
finite range `k < K`, but every summand's `log`-cardinality term uses the **same** final
net `dn.nets K` — a simplification that is fine for a fixed finite `K`, but that diverges
if summed as `K → ∞` (since `netCard K → ∞`). Genuine chaining across the full continuum
`CvMIndex d` (Obligation #11's open uniform-in-`j` residual-sup bound, see
`OPEN_OBLIGATIONS.md`) instead needs each level `k`'s link paired with **that level's own**
net cardinality: `card (dn.nets (k+1))`, not `card (dn.nets K)`.

This file proves exactly that one re-indexed per-level bound — step 1 of the corrected
roadmap. It reuses `CvMChainingLinkBound.lean`'s `cvmProcessRel_pair_max_bernstein_radius`
directly, with `T := dn.nets (k+1)`, `base := cvmProj dn k`, `target := id` (rather than
`CvMChainingAssembly.lean`'s `target := cvmProj dn (k+1)` over the *fixed* `T := dn.nets
K`), and `CvMChainingTelescope.lean`'s `cvmProj_dist_le` — which already holds for
*every* `j : CvMIndex d`, not just net members — for the needed distance bound, giving a
radius `dyadicScale D k` (tighter than `CvMChainingAssembly.lean`'s `cvmLinkRadius D k =
dyadicScale D k + dyadicScale D (k+1)`, since here the base point is compared to the raw
index `u` rather than to another projection).

**What this does NOT do.** This is a single building block, not the full residual bound.
Two further steps remain open (`OPEN_OBLIGATIONS.md` Obligation #11, steps 2–3): (a)
summability of `∑_k (2·dyadicScale D k·√(log card (dn.nets (k+1))) + 4·log card (dn.nets
(k+1)))`, which needs `netCard_le`'s growth rate compared against `dyadicScale`'s
geometric decay; and (b) lifting this *finite-net* bound (the sup here ranges over `dn.nets
(k+1)`, not the full continuum `CvMIndex d`) to a genuine continuum-indexed residual bound,
which needs the countable-dense-sequence/measurability apparatus flagged as a large
undertaking in `CvMChainingAssembly.lean`'s own header. This file only supplies the
per-level ingredient those two steps consume.
-/
import Mathlib
import SteinGate.CvM.CvMChainingTelescope
import SteinGate.CvM.CvMChainingLinkBound
import SteinGate.CvM.CvMChainingAssembly

namespace SteinGate

open MeasureTheory ProbabilityTheory Real SteinGate
open scoped Classical

/-- **The per-level chaining-link bound, with the level's own net cardinality.** For
`dn := cvmExplicitDyadicNets hD d` and any level `k`, the expected maximum over `dn.nets
(k+1)` of the single-link increment `cvmProcessRel (cvmProj dn k u) n u` is at most
`2·dyadicScale D k·√(log card (dn.nets (k+1))) + 4·log card (dn.nets (k+1))` — the
log-cardinality term uses **level `k+1`'s own** net, not a shared final level's. -/
theorem cvmChainingLevelBound_ownCard {d : ℕ} {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ)
    (hv_pos : 0 < ((cvmExplicitDyadicNets hD d).nets (k + 1)).sup'
      (cvmExplicitDyadicNets_nets_nonempty hD d (k + 1))
      (fun u => CvMCov u u - 2 * CvMCov u (cvmProj (cvmExplicitDyadicNets hD d) k u)
        + CvMCov (cvmProj (cvmExplicitDyadicNets hD d) k u) (cvmProj (cvmExplicitDyadicNets hD d) k u)))
    (hcard : 2 ≤ ((cvmExplicitDyadicNets hD d).nets (k + 1)).card) :
    ∫ ω, ((cvmExplicitDyadicNets hD d).nets (k + 1)).sup'
        (cvmExplicitDyadicNets_nets_nonempty hD d (k + 1))
        (fun u => cvmProcessRel (cvmProj (cvmExplicitDyadicNets hD d) k u) n u ω)
      ∂(cvmSampleMeasure d n)
      ≤ 2 * dyadicScale D k
          * Real.sqrt (Real.log ((cvmExplicitDyadicNets hD d).nets (k + 1)).card)
          + 4 * Real.log ((cvmExplicitDyadicNets hD d).nets (k + 1)).card := by
  set dn := cvmExplicitDyadicNets hD d with hdndef
  set netk1 := dn.nets (k + 1) with hnetk1def
  have hnetk1_ne : netk1.Nonempty := cvmExplicitDyadicNets_nets_nonempty hD d (k + 1)
  have hr : ∀ u ∈ netk1, cvmDist (id u) (cvmProj dn k u) ≤ dyadicScale D k := by
    intro u _
    exact cvmProj_dist_le dn k u
  exact cvmProcessRel_pair_max_bernstein_radius hn (cvmProj dn k) id hnetk1_ne hcard hv_pos hr

/-- **The `√n`-widened per-level chaining-link bound.** Same as `cvmChainingLevelBound_ownCard`,
but built on `cvmProcessRel_pair_max_bernstein_radius_widened` — the linear-term coefficient is
`4/√n` (shrinks with `n`) instead of the fixed `4`. Obligation #11's `K(n)`-coupling plan
(`OPEN_OBLIGATIONS.md`) needs this: summing this bound over `k = 0, …, K-1` for a `K` allowed
to grow with `n` (rather than a fixed `K`, or `K → ∞` for fixed `n`, which diverges — see the
un-widened `cvmChainingLevelBound_ownCard`'s summability failure) gives a total that can be
driven to `0` as `n → ∞` by choosing `K(n)` to grow slowly enough. -/
theorem cvmChainingLevelBound_ownCard_widened {d : ℕ} {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ)
    (hv_pos : 0 < ((cvmExplicitDyadicNets hD d).nets (k + 1)).sup'
      (cvmExplicitDyadicNets_nets_nonempty hD d (k + 1))
      (fun u => CvMCov u u - 2 * CvMCov u (cvmProj (cvmExplicitDyadicNets hD d) k u)
        + CvMCov (cvmProj (cvmExplicitDyadicNets hD d) k u) (cvmProj (cvmExplicitDyadicNets hD d) k u)))
    (hcard : 2 ≤ ((cvmExplicitDyadicNets hD d).nets (k + 1)).card) :
    ∫ ω, ((cvmExplicitDyadicNets hD d).nets (k + 1)).sup'
        (cvmExplicitDyadicNets_nets_nonempty hD d (k + 1))
        (fun u => cvmProcessRel (cvmProj (cvmExplicitDyadicNets hD d) k u) n u ω)
      ∂(cvmSampleMeasure d n)
      ≤ 2 * dyadicScale D k
          * Real.sqrt (Real.log ((cvmExplicitDyadicNets hD d).nets (k + 1)).card)
          + 4 * (n : ℝ).sqrt⁻¹ * Real.log ((cvmExplicitDyadicNets hD d).nets (k + 1)).card := by
  set dn := cvmExplicitDyadicNets hD d with hdndef
  set netk1 := dn.nets (k + 1) with hnetk1def
  have hnetk1_ne : netk1.Nonempty := cvmExplicitDyadicNets_nets_nonempty hD d (k + 1)
  have hr : ∀ u ∈ netk1, cvmDist (id u) (cvmProj dn k u) ≤ dyadicScale D k := by
    intro u _
    exact cvmProj_dist_le dn k u
  exact cvmProcessRel_pair_max_bernstein_radius_widened hn (cvmProj dn k) id hnetk1_ne hcard
    hv_pos hr

end SteinGate
