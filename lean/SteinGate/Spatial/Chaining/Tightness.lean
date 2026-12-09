/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Mathlib
import SteinGate.Spatial.Chaining.Index
import SteinGate.Spatial.Chaining.ChainingSum
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily
import SteinGate.CvM.CvMChainingAssembly
import SteinGate.CvM.CvMChainingTelescope
import SteinGate.CvM.CvMChainingLinkBound
import SteinGate.CvM.CvMChainingResidual
import SteinGate.CvM.CvMExplicitDyadicNets
import SteinGate.Chaining.SltChaining

/-! **Handbook of Spatial Statistics — `ℓ∞(I_d)` tightness of the empirical
process.**

## Plan-id: SB-SAC-H3

This file is the third and final file in the new
`lean/SteinGate/SpatialAsymptotics/Chaining/` folder's import DAG, sitting
on top of `Index.lean` and `ChainingSum.lean`. It assembles the two
prior files' ingredients into the *first half* of tightness-of-an-
empirical-process in `ℓ∞(I_d)`: the **uniform-in-`n` expected-sup
bound** over the `K`-th level dyadic net, plus the pointwise
triangle inequality that lets the bound be lifted to a sup over all
of `index d` (modulo a residual that vanishes in `K → ∞` per `j`).

**Honest scope statement (revised from the spec, after implementation).**

The design (the 2026-07-20 spec at
`docs/superpowers/specs/2026-07-20-spatial-asymptotics-chaining-design.md`)
described this file as proving *precompactness in `ℓ∞(I_d)`*. After
implementing against the actually-proved CvM-side lemmas, the
honest scope is narrower:

- ✔ The **uniform-in-`n` expected-sup bound over the `K`-th level net**
  is a namespace re-export of `cvmChainingSum_bound`. *This is genuinely
  new namespace plumbing, no new proof.*
- ✔ The **pointwise triangle inequality** `|f j| ≤ |f u| + |f j - f u|`
  is a generic real-analysis fact, but proved here for `f := cvmProcessRel`
  so the downstream `WeakConvergence.lean` (if built) can use it.
- ✘ The **uniform-in-`j` residual-sup bound** (i.e. `E[ sup_{j ∈ index d}
  |cvmProcessRel j n j - cvmProcessRel (cvmProj dn K j) n (cvmProj dn K j)| ] → 0`
  as `K → ∞`) is **not** proved in the existing CvM cluster. The existing
  `cvmProcessRel_residual_tendsto` is *per-`j`*, not uniform. A genuinely
  new argument (a covering argument, an `L^p` (`p > 2`) bound, or a
  chaining-of-residuals step) is required, and that is *not* in this
  file. This residual-sup bound is a *separate* design pass, not a
  follow-up commit to this one.
- ✘ The **full tightness-of-`ℓ∞(I_d)`** = (uniform-in-`n` expected-sup
  bound) + (uniform-in-`j` residual-sup → 0) + (finite-dimensional
  convergence). The first is in this file; the second is a separate
  design pass; the third is provided by `SteinGate.Lattice` (paper #4,
  closed) per direction, but assembling it into a `ℓ∞(I_d)`-valued
  statement is *also* a separate design pass. The optional
  `WeakConvergence.lean` mentioned in the design is therefore *not* built
  here — it would require both the residual-sup step and the assembly
  step, neither of which is currently in the tree.

**Honest rate statement (locked into the design):** the bound this file
exposes is

  `E[ sup_{u ∈ (cvmExplicitDyadicNets hD d).nets K} |cvmProcessRel u n ...| ] ≤ C(D, d, K)`

— a constant depending only on `D`, `d`, `K`, *not* on `n` or any
sample size. It contains **no** `|F|^{-1/54}` / `|F|^{-1/72}` figure,
and no claim of a sample-size rate of any shape.

Roadmap:
- ✔ `Chaining.tightness_uniformInN_bound` (genuinely new namespace
  wrapper): a namespace re-export of `cvmChainingSum_bound`.
- ✔ `Chaining.tightness_pointwise_triangle`: the pointwise triangle
  inequality for `cvmProcessRel` (genuinely new application of
  the `|·|` triangle inequality to the limit-process projection).
- ✘ The uniform-in-`j` residual-sup → 0 step is **not** in this file
  (see the honest scope statement above). It is recorded as a
  follow-up obligation in `OPEN_OBLIGATIONS.md` under Obligation #11.
-/

namespace SteinGate

open SteinGate
open Filter MeasureTheory ProbabilityTheory Topology Real

/-- **The uniform-in-`n` expected-sup bound, in the new namespace.**
The expected supremum, over the `K`-th level of the dyadic nets on
`index d`, of the chaining increments is at most the explicit
`K`-sum of the per-level Bernstein bounds.

A namespace re-export of
`SteinGate.cvmChainingSum_bound` (in
`lean/SteinGate/CvMIndependence/CvMChainingAssembly.lean`). The proof is
*not* re-done here; the existing proof is the assembly of
`CvMChainingTelescope.lean` + `CvMChainingLinkBound.lean` +
`CvMExplicitDyadicNets.lean`. The statement is in *tactic* mode
(via `by exact`) so the type-class resolution does not have to walk
the deeply-nested `Finset.sup'` / `cvmProcessRel` / `cvmProj` terms
twice (once for the signature, once for the body), avoiding the
`whnf` heartbeat-timeout pattern documented in
`SpatialAsymptotics/SteinAsymptoticEquivalence.lean`. -/
theorem tightness_uniformInN_bound {d : ℕ} (D : ℝ) (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n)
    (K : ℕ)
    (hv_pos : ∀ k < K,
      0 < ((cvmExplicitDyadicNets hD d).nets K).sup'
        (cvmExplicitDyadicNets_nets_nonempty hD d K)
        (fun u => CvMCov (cvmProj (cvmExplicitDyadicNets hD d) (k + 1) u)
            (cvmProj (cvmExplicitDyadicNets hD d) (k + 1) u)
          - 2 * CvMCov (cvmProj (cvmExplicitDyadicNets hD d) (k + 1) u)
              (cvmProj (cvmExplicitDyadicNets hD d) k u)
          + CvMCov (cvmProj (cvmExplicitDyadicNets hD d) k u)
              (cvmProj (cvmExplicitDyadicNets hD d) k u)))
    (hcard : 2 ≤ ((cvmExplicitDyadicNets hD d).nets K).card) :
    ∫ ω, ((cvmExplicitDyadicNets hD d).nets K).sup'
        (cvmExplicitDyadicNets_nets_nonempty hD d K)
        (fun u => ∑ k ∈ Finset.range K,
          cvmProcessRel (cvmProj (cvmExplicitDyadicNets hD d) k u) n
            (cvmProj (cvmExplicitDyadicNets hD d) (k + 1) u) ω)
      ∂(cvmSampleMeasure d n)
      ≤ ∑ k ∈ Finset.range K,
        (2 * cvmLinkRadius D k * Real.sqrt (Real.log ((cvmExplicitDyadicNets hD d).nets K).card)
          + 4 * Real.log ((cvmExplicitDyadicNets hD d).nets K).card) := by
  exact cvmChainingSum_bound hD hn K hv_pos hcard

/-- **The pointwise triangle inequality** for `cvmProcessRel`: for any
two indices `j, u : index d` and any sample `ω`,
`|cvmProcessRel j n j ω| ≤ |cvmProcessRel u n u ω| + |cvmProcessRel j n j ω
- cvmProcessRel u n u ω|`. The proof is `a = b + (a - b)` followed by
`abs_add_le`, the standard real-analysis triangle-inequality form.
Used by the optional downstream `WeakConvergence.lean` to lift the
per-`u` chaining-sum bound into a sup-over-`I_d` bound. -/
theorem tightness_pointwise_triangle {d : ℕ} (j u : index d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) :
    |cvmProcessRel j n j ω|
      ≤ |cvmProcessRel u n u ω|
        + |cvmProcessRel j n j ω - cvmProcessRel u n u ω| := by
  -- The pointwise triangle inequality `|a| ≤ |b| + |a - b|`. The
  -- standard proof is: `|a| = |b + (a - b)| ≤ |b| + |a - b|` (the
  -- first equality is `a = b + (a - b)`, the second is `abs_add_le`).
  --
  -- We use `add_sub_cancel` for the equality step rather than `ring`,
  -- because `ring`'s typeclass resolution can get stuck on the
  -- deeply-nested `cvmProcessRel`-return type when the proof is in a
  -- generic context. The `∀ a b : ℝ, a + (b - a) = b` form of
  -- `add_sub_cancel` (with the type `ℝ` made explicit) sidesteps the
  -- metavariable issue.
  have heq : (cvmProcessRel j n j ω : ℝ)
            = (cvmProcessRel u n u ω : ℝ)
              + ((cvmProcessRel j n j ω - cvmProcessRel u n u ω : ℝ)) :=
    (add_sub_cancel (cvmProcessRel u n u ω) (cvmProcessRel j n j ω)).symm
  -- `nth_rewrite 1` rewrites only the *first* occurrence of `a` in the
  -- goal (the LHS `|a|`). A plain `rw` would rewrite both occurrences
  -- (the LHS `|a|` *and* the `a` inside `|a - b|`), leaving the goal
  -- in a more complex form.
  nth_rewrite 1 [heq]
  exact abs_add_le (cvmProcessRel u n u ω : ℝ)
    (cvmProcessRel j n j ω - cvmProcessRel u n u ω : ℝ)

end SteinGate
