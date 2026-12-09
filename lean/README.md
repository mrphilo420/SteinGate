# SteinGate

The library holds the `SteinGate` Lean modules in one project namespace, across topic folders. The
lake target is the directory itself (`globs = ["SteinGate.+"]`). There is no aggregator file, and
the glob is deliberate.

| | |
|---|---|
| Modules | one module per `.lean` file under `lean/SteinGate/` |
| Proof admissions | None (`sorry`-free; `scripts/verify.sh` is the authority) |
| Toolchain | `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`) |
| Build | `lake build` → exit 0 (live job count changes with edits) |
| Machine-readable catalogue | [`formalization.yaml`](formalization.yaml) — `formalization.yaml` v0.4: sources, main results, alignment |

Run the build from the repository root:

```bash
lake build                                            # the whole library
lake build SteinGate.Lattice.BerryEsseen              # one module
```

## Topic folders

File counts are the post-rename counts. `LeeYang/` is the paper-15 arc-condition cluster. The six
`LeeYang*.lean` files that carry the paper-2 characteristic-function bounds stay in `Lattice/`
because that is the paper they belong to.

| Folder | Files | What it contains | Feeds |
|---|---|---|---|
| `Lattice/` | 26 | The Stein-blocking and local-CLT chain. The mixing foundations are in `Frechet`, `RadialIntegral`, `Integrability`, `Variance`, `Mixing`, `CovarianceBound`, `FieldCovariance` and `KunschDecay`. `SteinCharacterization`, `SteinLimit` and `BlockingCLT` hold the Stein identity, the limit theorem and the blocking bound. The local-CLT side is `BerryEsseen`, `LatticeCLT`, `LatticeZd`, `BoundedFunctoriality`, `LatticeRate` and `OccupancyThinned`. `CramerWold`, `Davydov` and `LocalisedBlocking` are the supporting and exploratory modules. The six `LeeYang*.lean` files hold the characteristic-function magnitude bounds, the recentered endpoint, the i.i.d. instance and the per-site cubic. | Papers 1–7 |
| `CvM/` | 272 | The general-*d* Cramér–von Mises and complete-spatial-randomness machinery: the corner-averaged statistic `ω̄²_d` and its computing formulas, the exact `d=1` and `d=2` regressions, and the finite-dimensional Gaussian limit. The folder also holds the Karhunen–Loève chain and the quadratic limit, the covariance-operator and spectral material, the consistency and test modules, the Poisson-thinning and point-process modules, and the bivariate independence statistic. The cluster brief is maintained in the project's local notes. | Papers 9, 11, 12, 15 (shared `Spatial/` with 14) |
| `Spatial/` | 43 | The spatial-randomization strand: the toroidal-shift bootstrap and its atomlessness cluster, block-permutation tests, the approximate-group and finite-group randomization modules, the Handbook of Spatial Statistics material — Ch. 6 asymptotics (`SteinAsymptoticEquivalence`, `BLUP`, `MeasureEquivalence`) and the §18.7.1 independence-of-components benchmark and reindexing invariance (`IndependenceOfComponents`), and the finite-ground-space nearest-neighbour identity (18.16) (`NearestNeighbourIndependence`) — and the `Chaining/` subfolder with the ℓ∞(I_d) index, chaining-sum, tightness and weak-convergence modules. | Papers 11, 12, 16 |
| `Chaining/` | 10 | Metric entropy, Dudley chaining, covering numbers and the `Slt*` files ported from the upstream SLT project. `SltTDudley.lean` keeps its `TDudley` namespace because it extends a Mathlib API. | Feeds paper 10 and the empirical-process strand |
| `LeeYang/` | 280 | The Lee–Yang cluster: the circle theorem for a finite ferromagnetic lattice gas, the Ising occupancy law and its factorization, the arc condition and its generalized and cyclic-threshold forms, the 1D cycle and 2D torus instances, the positive-root count for the 2×(n+1) torus, the Rouché-free torus and cylinder arc corollaries, the mixed cubic envelope, and the fixed-end certificate files. | Paper 13 |
| `Coupling/` | 7 | Föllmer's decay-of-entropy coupling: the bridge to the published covariance estimate, the countable and product-independent cases, the Chazottes martingale-difference route, and the countable-dependence reduction for uncountable products. | Feeds paper 7 |
| `Caratheodory/` | 7 | Carathéodory theory for ODEs on measures: the conditions and the solution predicate, maximal extension, Gronwall uniqueness, continuity of the solution map, linear systems, absolute continuity under the fundamental theorem of calculus, and the generalized Picard iteration with the Peano existence theorem. | Paper 10 |
| `MassartMartingale/` | 13 | The full all-ε one-sided DKW–Massart route: the occupancy generating function (M1), the indicator-filtration box conditional expectation (M2 core), the joint-box conditional expectation (M2B), the joint-atom conditional expectation (M2C), the bit filtration and the multiplicative process (M2D), the set-integral identity plus the martingale property (M2E), the expectation and Doob bound (M3), the relaxed optimisation with its inner infimum (M5), the binary Pinsker inequality (M6a), the quasiconvexity/quasiconcavity shape lemmas (M4), the counting-event bridge (M6b), the Sion exchange (M6c, `exists_lam_massartG_lt`), and the final assembly (M6d: `massart_counting_bound`, the level bridge, `massart_pi_bound`) for the Reeve/Le Boudec martingale proof. The theorem itself is `MassartDudley/MassartTheorem1.lean: massart_theorem1_all_eps`. | Paper 8 / Massart strand |
| `MassartDudley/` | 23 | The route to Massart's sharp DKW constant: Smirnov's propositions 1.35 and 1.36 with their assembly, the hitting-region volume computation, the Stirling and binomial bounds, the Efron–Stein bounded-difference and Romano–Wolf subsampling companions. | Feeds the empirical-process strand |
| `EmpiricalProcess/` | 5 | The DKW inequality and its gridding, the information-weighted Bretagnolle–DKW bound, the bracketing-entropy hypothesis interface with the Donsker and Glivenko–Cantelli wrappers, and the mixing Glivenko–Cantelli. | Paper 8 |
| `OrderStatistics/` | 3 | Rank-ordering machinery: sorting-permutation uniformity, order-statistic density bounds, and simplex volumes. | Feeds paper 16 |
| `Bootstrap/` | 8 | The truncated bootstrap statistic strand: the eigenvalues `λ_j = 1/j`, the truncated sum and its corrected variance, the L² limit and almost-sure consistency, the Borel–Cantelli step, Gaussian moments, and the classical Karhunen–Loève Brownian-bridge spectrum. | Feeds paper 8 |
| `Numerics/` | 19 | Certified numerics: the exact radix-2 NTT and its correctness proof, CRT reconstruction and exact convolution, the histogram assembly, rational congruence and Hermitian-inertia certificates, certified rational exponential and square-root bounds, the Gaussian interval-mass checker, and the weighted chi-square tail bounds. | Feeds papers 11 and 17 |
| `BrownianMotion/` | 1 | Covering numbers for Brownian paths. | Feeds paper 11 |
| `GineNickl/` | 32 | The Giné–Nickl empirical-process entropy thread and the Ossiander bracketing chain, with the concrete instances, the symmetrization and outer-probability companions, the measurable envelope, Jensen's logarithm, the Ottaviani–Lévy maximal inequality, and the genuine iid sample for the normalized empirical process. | Paper 8 |
| `RioMixingCovariance/` | 9 | Rio's mixing-covariance inequality in its full quantile form, the Dobrushin and Künsch exponential-decay-of-correlations modules, the i.i.d. instance, the infill-increasing-domain CLT interface, and the lattice shell counting and block-separation lemmas. | Feeds paper 7 |

`GineNickl/` and `RioMixingCovariance/` are the two folders the rename table in
The local refactor plan does not cover them. They keep their
current names. The other seven names in that table are applied.

### The one top-level module

`Compatibility.lean` is the compat shim for the v4.36 API. It was `_MeasureCompat.lean`. The
leading underscore suggested a private module, but the shim is public. The folders that touch the
changed measure-theory API import it.

## Import structure

The folders are thematic, not import-graph components: about 100 import edges cross between them.
The edges, counted as `import SteinGate.*` lines per pair, are:

| From | To | Edges |
|---|---|---|
| `CvM/` | `Lattice/` | 33 |
| `Spatial/` | `CvM/` | 29 |
| `RioMixingCovariance/` | `Lattice/` | 22 |
| `CvM/` | `Compatibility.lean` | 11 |
| `CvM/` | `GineNickl/` | 9 |
| `CvM/` | `Chaining/` | 6 |
| `MassartDudley/` | `OrderStatistics/` | 5 |
| `Spatial/` | `Lattice/` | 4 |
| `Bootstrap/` | `Lattice/` | 3 |
| `CvM/` | `EmpiricalProcess/` | 3 |
| `Coupling/` | `Lattice/` | 3 |
| `Lattice/` | `Compatibility.lean` | 3 |
| `LeeYang/` | `Lattice/` | 3 |
| `Spatial/` | `Chaining/` | 3 |
| `Spatial/Chaining/` (the nested subfolder) | inside itself | 6 |
| `CvM/` | `OrderStatistics/`, `MassartDudley/`, `Numerics/`, `Bootstrap/` | 1 each |
| `Chaining/`, `EmpiricalProcess/`, `Numerics/`, `RioMixingCovariance/`, `Spatial/` | `Compatibility.lean` | 1 each |
| `Coupling/` ↔ `RioMixingCovariance/` | each other | 2 each |
| `EmpiricalProcess/` | `Bootstrap/`, `Lattice/` | 1 each |
| `GineNickl/` ↔ `RioMixingCovariance/` | each other | 1 each |
| `MassartDudley/` | `Lattice/` | 2 |
| `Spatial/` | `OrderStatistics/` | 1 |

The local carving plan draws the 21-module chain of Component A, the
spine of papers #1–#7. In reading order the chain runs
`Frechet`/`RadialIntegral` → `Integrability` → `Mixing` → `CovarianceBound` → `FieldCovariance`
→ `KunschDecay`, and `SteinCharacterization` → `SteinLimit` → `BlockingCLT` → `LatticeCLT` →
`LatticeZd`, with `BerryEsseen`, `LatticeRate` and `OccupancyThinned` hanging off the blocking
bound and `BoundedFunctoriality` closing the chain.

Two modules put their declarations in a Mathlib namespace rather than in `SteinGate`:
`CvM/KolmogorovExtension.lean` and `CvM/KolmogorovExtensionRegularContent.lean` extend
`MeasureTheory.projectiveLimit`, and `Chaining/SltTDudley.lean` extends `TDudley.IsSubsetENet`.
Those are the only exceptions, because Mathlib's own lemmas look for the declarations under those
names.

## Adding a module

1. Copy the local Lean module template and follow it. The
   docstring header gives the topic, a positioning paragraph and a roadmap of sub-lemmas marked
   `✔` formalized, `✗` deliberately not formalized, `⏳` pending or `🔄` in progress.
2. Put the file in the topic folder its content belongs to. New files do not create new folders.
3. Declare everything in `namespace SteinGate`, and nowhere else. The project sub-namespaces were
   flattened. A declaration that needs a Mathlib namespace is the exception case, documented in the
   refactor plan.
4. Import upstream modules in DAG order. `import Mathlib` is the default. Do not slim it.
5. Verify with `lake build`. The live build output is the source of truth; on-disk `build.log`
   files are stale.
6. Record the new declarations in the relevant paper's `evidence_map.md`, and in
   [`formalization.yaml`](formalization.yaml) if a paper reports them.

The walkthrough of the five phases is in
the local proof-doctor skill describes the header convention, the zero-`sorry` discipline and the
live-build verification protocol, together with a worked example of adding a lemma.

A module that does not compile against the pinned toolchain does not stay under `lean/SteinGate/`: the
lake target globs the whole directory, so one broken file fails the library. Move it to
the local `docs/unported/` directory with a note, as happened with `LevyIncrement.lean`.
