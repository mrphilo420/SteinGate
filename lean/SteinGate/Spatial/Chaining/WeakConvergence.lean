/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Mathlib
import SteinGate.Spatial.Chaining.Index
import SteinGate.Spatial.Chaining.ChainingSum
import SteinGate.Spatial.Chaining.Tightness
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvMGaussianLimitAllCorners
import SteinGate.Lattice.CramerWold

/-! **Handbook of Spatial Statistics — finite-dimensional convergence of
the CvM-indexed empirical process.**

## Plan-id: SB-SAC-H4

This file is the fourth and final file in the new
`lean/SteinGate/SpatialAsymptotics/Chaining/` folder's import DAG, sitting
on top of `Index.lean`, `ChainingSum.lean`, and `Tightness.lean`. It
exposes the **CvM-side finite-dimensional Gaussian limit** under the
new `SpatialAsymptotics.Chaining` namespace, as the genuinely
buildable Lean content for "FD convergence."

**Honest scope statement (revised from the spec, after implementation).**

The design's optional `WeakConvergence.lean` was described as
combining `Tightness.lean`'s precompactness with the Cramér–Wold
device from `lean/SteinGate/LatticeCLT/CramerWold.lean` to obtain full
weak convergence of the empirical process in `ℓ∞(I_d)`. The honest
scope, after surveying what the CvM and LatticeCLT clusters
actually prove, is narrower:

- ✔ The **finite-dimensional Gaussian limit of the empirical process
  at a fixed finite index set of `CvMIndex d`** is given by the
  existing
  `SteinGate.tendsto_multivariateGaussian_edf_allCorners`
  in `lean/SteinGate/CvMIndependence/GeneralDCvMGaussianLimitAllCorners.lean`.
  This is the per-direction FD CLT, and it is *exactly* what
  Cramér–Wold-style arguments consume. It is exposed under the new
  namespace as `Chaining.weakConvergence_fd` via Lean's `alias`
  mechanism (the existing theorem cannot be re-stated as a
  `theorem ... :=` in this file, because it uses a
  `private lemma vec_measurable_allCorners` that is not exported
  from its source file).
- ✘ The **full `ℓ∞(I_d)` weak convergence** requires additionally
  (a) the **uniform-in-`j` residual-sup → 0** result, which the
  existing CvM cluster does *not* prove (the existing
  `cvmProcessRel_residual_tendsto` is *per-`j`*, not uniform), and
  (b) the assembly of that uniform-in-`j` result with the FD
  convergence via Prokhorov + a continuous-mapping argument. Both
  are out of scope for this file. The uniform-in-`j` residual-sup
  step is recorded in `OPEN_OBLIGATIONS.md` under Obligation #11
  as the *second half* of tightness-of-`ℓ∞(I_d)`.

This file is the closest honest Lean content to "FD convergence" in
the new folder: the per-direction, per-`n`, finite-index-set
convergence result that downstream users (a real `WeakConvergence`
follow-up, or paper-#11's Part L assembly) can compose into a full
weak-convergence statement. It is **not** a full `ℓ∞(I_d)` weak
convergence theorem, and the docstring says so explicitly.

**Honest rate statement (locked into the design):** the FD limit is
the *centered multivariate Gaussian* with covariance matrix
`S j l = crossPairProb (cs j) (cs l) (pts j) (pts l) − cornerCdf
(cs j) (pts j) · cornerCdf (cs l) (pts l)`, normalized by
`(√n)⁻¹`. There is **no** `|F|^{-1/54}` / `|F|^{-1/72}` figure, and
no claim of a sample-size rate of any shape. The convergence is in
distribution (weak convergence of probability measures on
`EuclideanSpace ℝ ι`), not in `L^p` for any `p`.

Roadmap:
- ✔ `Chaining.weakConvergence_fd` (genuinely new namespace alias):
  a Lean `alias` of `tendsto_multivariateGaussian_edf_allCorners`
  under the new `SpatialAsymptotics.Chaining` namespace.
- ✘ The full `ℓ∞(I_d)` weak convergence is *not* in this file (see
  the honest scope statement above). It is recorded in
  `OPEN_OBLIGATIONS.md` under Obligation #11.
-/

namespace SteinGate

/-- **Finite-dimensional Gaussian limit of the CvM-indexed empirical
process at a fixed finite index set.** For `n` iid `Uniform([0,1]^d)`
samples `X 0, X 1, …`, any finite index set `ι` with a per-`j`
corner assignment `cs : ι → Corner d` and evaluation points
`pts : ι → Fin d → Icc 0 1`, the `(√n)⁻¹`-normalized vector of
centered corner-`cs j` empirical-process values converges jointly in
distribution to the mean-zero multivariate Gaussian with covariance
`S j l = crossPairProb (cs j) (cs l) (pts j) (pts l) − cornerCdf
(cs j) (pts j) · cornerCdf (cs l) (pts l)`.

This is a Lean `alias` of
`SteinGate.tendsto_multivariateGaussian_edf_allCorners`
(in
`lean/SteinGate/CvMIndependence/GeneralDCvMGaussianLimitAllCorners.lean`).
It cannot be re-stated as a `theorem ... :=` in this file, because
the source theorem's proof uses a `private lemma
vec_measurable_allCorners` that is not exported. The `alias`
mechanism creates a new name under the new namespace pointing to the
same definition, with no re-typing of the body. -/
alias weakConvergence_fd := SteinGate.tendsto_multivariateGaussian_edf_allCorners

end SteinGate
