/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily
import SteinGate.CvM.CvMIndexMetric
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.CvMIndexDyadicNets
import SteinGate.CvM.CvMExplicitDyadicNets
import SteinGate.Chaining.SltChaining

/-! **Handbook of Spatial Statistics — chaining-tightness index, metric, and
metric-entropy bound.**

## Plan-id: SB-SAC-H1 (`SteinGate` – `Book` – `SpatialAsymptotics/Chaining`,
hypothesis H1)

This file is the bottom of the new `lean/SteinGate/SpatialAsymptotics/Chaining/`
folder's import DAG. It re-uses — does not redefine — the existing
`SteinGate.CvMIndex d` index type and its `cvmDist` pseudometric
(proved in `lean/SteinGate/CvMIndependence/CvMIndexMetric.lean`), and packages
them into a *naming-and-API layer* the new folder's downstream files
(`ChainingSum.lean`, `Tightness.lean`) consume.

The genuinely new Lean content is the **metric-entropy bound** at the shape
the chaining argument requires: at each dyadic level `k` of the existing
`cvmExplicitDyadicNets hD d` construction, the level-`k` net has
cardinality at most `2^d · (cvmDyadicNetSize D k d + 1)^d`, i.e. grows
*polynomially* (degree `d`) in `cvmDyadicNetSize D k d`, which in turn is
`O(2^{2k})` in `k`. The chaining argument downstream (`ChainingSum.lean`)
only uses the polynomial-degree shape together with the geometric decay of
`dyadicScale D k` in `k`; it does **not** need the precise constant in
front of `ε^{-d}`, so we leave the bound in the
`2^d · (cvmDyadicNetSize D k d + 1)^d` form that
`cvmExplicitDyadicNets_card_le` proves directly.

**Honest rate statement (locked into the design):** the output of the
metric-entropy bound is a *covering-number* bound — degree `d` polynomial
in `2^k`, hence degree `d` polynomial in `ε^{-1}`. It contains **no**
`|F|`-power rate, and in particular none of the lattice local-CLT rates
`|F|^{-1/54}` / `|F|^{-1/72}` (those are the rates of paper #4, governed
by the project's standing rate-exponent constraint; they do not apply
to the chaining-sum bound, which has a different shape entirely).

Roadmap:
- ✔ `Chaining.index`: type-aliased re-export of `CvMIndex d` under the new
  folder's namespace, so downstream files don't have to import the CvM
  cluster's `SteinGate.GeneralDCvM` namespace.
- ✔ `Chaining.idxDist`: re-export of `cvmDist` under the new namespace.
- ✔ `Chaining.netCard_le` (the genuinely new content): a one-step
  restatement of the existing `cvmExplicitDyadicNets_card_le` in the
  shape `card ≤ 2^d · (cvmDyadicNetSize D k d + 1)^d`, packaged as a
  fact about `Chaining.index d` rather than
  `SteinGate.CvMIndex d`.
-/

namespace SteinGate

open SteinGate

/-- The index set `I_d = CvMIndex d = Corner d × (Fin d → Set.Icc 0 1)`,
re-exported under the new `SpatialAsymptotics.Chaining` namespace so the
downstream `ChainingSum.lean` / `Tightness.lean` files don't have to
re-open the CvM cluster's namespace. -/
abbrev index (d : ℕ) : Type := SteinGate.CvMIndex d

/-- The pseudometric on `I_d` induced by the `L²` indicator-distance —
`cvmDist`, re-exported under the new namespace. The dimension `d` is
left implicit (matching `cvmDist`'s own implicit binder); a `PseudoMetricSpace`
instance on `index d` is available through the typeclass system from the
existing `SteinGate.instPseudoMetricSpaceCvMIndex` (since
`index d = CvMIndex d` as a type alias), so no new instance is declared here. -/
noncomputable abbrev idxDist {d : ℕ} (j l : index d) : ℝ :=
  SteinGate.cvmDist j l

/-- **The metric-entropy bound at dyadic level `k`.** The `k`-th level of
the explicit dyadic nets on `(index d, idxDist)` — i.e. the level at
which the covering radius is `dyadicScale D k = D · 2^{-k}` — has
cardinality at most `2^d · (cvmDyadicNetSize D k d + 1)^d`. The
`cvmDyadicNetSize D k d = ⌈d / (D · 2^{-k})²⌉₊ + 1` term grows like
`O(2^{2k})` in `k`, so the bound is *polynomial* (degree `d` in
`2^{2k} = ε_k^{-2}`) in the covering radius's reciprocal. The
chaining-sum bound (`ChainingSum.lean`) consumes only this
polynomial-in-`2^{2k}` shape, together with the geometric decay of
`dyadicScale D k` itself.

A trivial rewrite of the existing
`SteinGate.cvmExplicitDyadicNets_card_le`, but restated on
`Chaining.index d` rather than `CvMIndex d` so the downstream files in
this folder don't have to leave the `SpatialAsymptotics.Chaining`
namespace to apply it. -/
theorem netCard_le (d : ℕ) (D : ℝ) (hD : 0 < D) (k : ℕ) :
    ((cvmExplicitDyadicNets hD d).nets k).card
      ≤ 2 ^ d * (cvmDyadicNetSize D k d + 1) ^ d :=
  cvmExplicitDyadicNets_card_le hD d k

end SteinGate
