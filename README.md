# SteinGate — Formalized Probability and Mathematical Statistics

**A Lean 4 / mathlib4 library for Stein's method, limit theorems, empirical
processes, and Cramér–von Mises inference.**

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-1f425f?style=flat-square&logo=lean&logoColor=white)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-fc4f59e-1f425f?style=flat-square)](https://github.com/leanprover-community/mathlib4)
[![Audit](https://img.shields.io/badge/axiom%20audit-standard%20three-2ea44f?style=flat-square)](verify/AxiomAudit.lean)
[![License](https://img.shields.io/badge/License-MIT-yellow?style=flat-square)](LICENSE)

SteinGate is a research-grade, machine-checked library of probability theory and
mathematical statistics. Its organizing question is how far the classical
analytical machinery behind normal approximation and goodness-of-fit testing can
be carried in a proof assistant without weakening the statements: Stein's method
and blocking, local central limit theorems on lattices, sharp empirical-process
inequalities, and the Cramér–von Mises (CvM) theory of spatial randomness and
independence.

Everything headline-level is checked by the Lean kernel. The live build and the
axiom audit — not a stored log — are the source of truth.

## What is formalized

### Stein's method and normal approximation

- The Gaussian characterization by a vanishing Stein defect.
- A Stein limit theorem that requires only a finite first absolute moment,
  strictly weaker than Bolthausen's bounded second moment, and needs no
  tightness or subsequence argument.
- The Stein-blocking identity and a master bound on the defect of a blocked sum,
  for an arbitrary finite index family.
- Föllmer's decay-of-entropy coupling: the direct countable estimate, the
  product-independent case, and the Chazottes martingale-difference route.
- A summable Künsch tilt for dependent fields, with the lattice/Dobrushin
  compositions and an exponential-decay estimate for the tilted sum.

### Limit theorems on lattices and dependent fields

- Lattice local central limit theorems under α-mixing, with the explicit rates
  $|F|^{-1/54}$ (route-matching) and $|F|^{-1/72}$ (optimized).
- The sharp i.i.d. rate $|F|^{-1}$ through Lee–Yang characteristic-function
  techniques.
- The Lee–Yang circle theorem for a finite ferromagnetic lattice gas, the arc
  condition and its generalized and cyclic-threshold forms, the 1D cycle and 2D
  torus instances, and the Rouché-free torus and cylinder corollaries.
- Cramér–Wold reduction, Berry–Esseen bounds, and the blocking/local-CLT chain
  used by the lattice results.

### Empirical processes and concentration

- The sharp one-sided DKW–Massart constant $\exp(-2n\varepsilon^2)$ for all
  $\varepsilon > 0$, via the forward-martingale route.
- The information-weighted DKW inequality, the Massart–Dudley level-crossing
  chain, Giné–Nickl bracketing entropy, and the Ossiander chaining apparatus.
- Rio's mixing-covariance inequality in full quantile form, with the Dobrushin
  and Künsch exponential-decay companions.
- Certified numerical infrastructure: an exact radix-2 NTT with a correctness
  proof, CRT reconstruction, rational congruence and inertia certificates, and
  certified Gaussian tail bounds.

### Cramér–von Mises inference

- The general-$d$ origin-invariant corner-averaged statistic
  $\bar\omega_d^2$, its exact $O(n^2d)$ computing formula, reflection
  invariance, and the exact $d=1$ and $d=2$ regressions.
- The Gaussian limit, the covariance operator and its spectral decomposition,
  the weighted-$\chi^2$ null law, and the trace
  $\sum_p \lambda_p = 2^{-d} - 3^{-d}$.
- The complete spatial-randomness test: measurable rejection region, exact
  asymptotic size, and fixed-alternative consistency.
- The bivariate independence CvM statistic: rank-count formula, uniform bound,
  rank invariance, null centering, and the sharp finite-sample grid sandwich.
- The spatial single-field lag-$t$ CvM chain: window statistic, linearization,
  variance, mesh oscillation, conditional tightness, and the weighted-$\chi^2$
  limit law, with every residual analytic input named explicitly.
- Exact finite-sample randomization tests for the candidate families:
  two-sample, $k$-sample, change-point, stationarity under toroidal shifts,
  conditional independence, and surface cover.
- Calibrated independence-copula goodness-of-fit and point-process intensity
  rules, with the intensity transfer stated under the correctly specified PIT
  law.

## Verification and trust

| | |
|---|---|
| Toolchain | `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`) |
| Mathlib | `fc4f59e` (pinned in `lake-manifest.json`) |
| Build | `lake build` |
| Audit | `scripts/verify.sh` |
| Axioms | `[propext, Classical.choice, Quot.sound]` for every audited headline |
| Admissions | no `sorry` in audited proofs; the audit is the authority |

`scripts/verify.sh` compiles the library and runs `#print axioms` on the
declarations registered in [`verify/AxiomAudit.lean`](verify/AxiomAudit.lean).
The audit currently covers more than 1,600 declarations; the live count is
whatever the command prints. A declaration that falls outside the standard
three axioms is a defect, not a variant.

The library also contains deliberately conditional results. When an analytic
input is not yet proved — a mixing maximal inequality, a two-sample Donsker
theorem, a modelling decision for a spectral law — it is stated as a named
hypothesis and the implication is proved. Those hypotheses are visible in the
module docstrings; they are not hidden inside `sorry`.

## Build from source

```bash
git clone https://github.com/mrphilo420/SteinGate.git
cd SteinGate

lake build                                    # the whole library
lake build SteinGate.Lattice.LatticeCLT       # one module
scripts/verify.sh                             # live build + axiom audit
scripts/verify.sh --build                     # build, then audit
```

The live `lake build` output is the only source of truth. On-disk `build.log`
files, if any, are stale by construction.

## Repository layout

```text
lean/SteinGate/                 the library, one namespace: SteinGate
lean/README.md                  the library map and topic-folder guide
lean/formalization.yaml         machine-readable catalogue of results
verify/AxiomAudit.lean          the declarations covered by the axiom audit
scripts/verify.sh               live build and audit runner
scripts/lean_index/             pinned API index for lemma search
lakefile.toml                   Lake package definition
lake-manifest.json              pinned dependency versions
lean-toolchain                  pinned Lean toolchain
```

The topic folders under `lean/SteinGate/` are thematic, not import-graph
components: `Lattice/`, `LeeYang/`, `CvM/`, `Spatial/`, `Chaining/`,
`EmpiricalProcess/`, `MassartDudley/`, `MassartMartingale/`, `GineNickl/`,
`RioMixingCovariance/`, `Coupling/`, `Caratheodory/`, `OrderStatistics/`,
`Bootstrap/`, `Numerics/`, and `BrownianMotion/`.

## Selected headlines

| Result | Declaration |
|---|---|
| Sharp one-sided DKW–Massart bound | `massart_theorem1_all_eps` |
| General-$d$ CSR test: size and consistency | `rejectCvM_asymptotic_size`, `rejectCvM_consistent_full` |
| Weighted-$\chi^2$ null law | `cvm_normStat_tendsto_infinitePi` |
| Exact trace $2^{-d}-3^{-d}$ | `tsum_eigVal_eq` |
| Tie-robust finite-group randomization test | `groupPermPValue_size_control_unconditional` |
| Two-sample / $k$-sample / change-point tests | `twoSamplePermTest_size_control`, `kSamplePermTest_size_control`, `changePointPermTest_size_control` |
| Stationarity / conditional-independence / surface tests | `stationarityPermTest_size_control`, `conditionalIndependencePermTest_size_control`, `surfacePermTest_size_control` |
| Independence-copula and intensity rules | `rejectCopulaIndependence_asymptotic_size`, `rejectIntensityCvM_asymptotic_size` |
| Spatial tightness assembly | `spatial_tightness_of_budget` |
| Summable Künsch tilt | `tsum_kunschTilt_ne_top` |

## Status and scope

SteinGate is a research library, not a claim of completeness. The formalized
core is stable and audited; several frontiers remain open and are recorded as
such in the module documentation. In particular, the spatial single-field
theory is assembled conditionally on named tightness and mixing inputs, the
general-`d` spectral description is complete only where its Galerkin and
finite-tensor certificates reach, and the candidate CvM families have exact
finite-sample randomization tests but not general asymptotic Donsker/KL laws.

If a result is not in the build, it is not claimed. The absence of a theorem is
part of the documentation.

## Citation

If you use SteinGate in academic work, please cite the repository:

```bibtex
@software{steinGate,
  author  = {Mandap, Marco},
  title   = {SteinGate: Formalized Probability and Mathematical Statistics},
  year    = {2026},
  url     = {https://github.com/mrphilo420/SteinGate},
  license = {MIT}
}
```

## License

MIT — see [`LICENSE`](LICENSE). Each source file carries its own copyright
header.

## Author

**Marco Mandap, PhD**
