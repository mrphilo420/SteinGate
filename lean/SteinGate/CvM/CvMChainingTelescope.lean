/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The chaining decomposition: telescoping `cvmProcessRel` across dyadic levels

`CvMIndexDyadicNets.lean` (component (b)) and `CvMBernsteinRadius.lean` (the geometry/
Bernstein reconciliation) are the two prerequisites `evidence_map.md` names for a genuine
multi-level chaining assembly (component (c), the single largest remaining item toward
tightness). This file supplies the *combinatorial/algebraic core* of that assembly: the
pointwise identity decomposing `cvmProcessRel l0 n j` — the finite-`n` empirical-process
value at `j` relative to base point `l0` — into a sum of increments along a chain of
successive dyadic-net approximations to `j`, plus a residual term.

**Two ingredients, composed.**
1. **The cocycle identity** (`cvmProcessRel_cocycle`): `cvmProcessRel` is additive across
   any intermediate base point, `cvmProcessRel l0 n j = cvmProcessRel l0 n m +
   cvmProcessRel m n j`, since `cvmIncrement j l0 = cvmIncrement j m + cvmIncrement m l0`
   pointwise (the corner-CDF and indicator terms at `m` cancel algebraically — pure `ring`,
   no probability content). This holds for *any* `m`, not just points on a specific chain.
2. **The projection maps** (`cvmProj dn k j`): using a `DyadicNets` instance `dn` on
   `Set.univ : Set (CvMIndex d)` (`CvMIndexDyadicNets.lean`'s
   `nonempty_dyadicNets_cvmIndex`), `cvmProj dn k j` is *some* point of `dn.nets k` within
   `dyadicScale D k` of `j` (via `SltChaining.lean`'s `chaining_approximation`, using
   classical choice — the standard, unavoidable non-constructive step in any chaining
   argument). `cvmProj_succ_dist_le` bounds consecutive-level projections' mutual distance
   by `dyadicScale D k + dyadicScale D (k+1)` via the triangle inequality through `j`.

**The main result** (`cvmProcessRel_chain_decomp`): for any `K`,
```
cvmProcessRel l0 n j ω
  = cvmProcessRel l0 n (cvmProj dn 0 j) ω
  + ∑_{k<K} cvmProcessRel (cvmProj dn k j) n (cvmProj dn (k+1) j) ω
  + cvmProcessRel (cvmProj dn K j) n j ω
```
— the exact chaining decomposition a Dudley/Bernstein-style bound is built on: the middle
sum's terms are each a single "chaining step" between two nearby net points (bounded, via
`cvmProj_succ_dist_le` and `cvmProcessRel_max_bernstein_radius`, by a Bernstein-type
maximal inequality at that level's scale), and the residual term vanishes as `K → ∞` since
`dyadicScale D K → 0`.

**What this does NOT do.** This is the algebraic skeleton only. Turning it into an actual
expectation bound on `E[sup_j (X_n(j) − X_n(l0))]` still needs: (i) a uniform-in-level
cardinality bound on `dn.nets k` (`SltChaining.lean`'s `GoodDyadicNets`, not `dn`'s plain
`DyadicNets`, since a maximal inequality's `log|S|` term needs an actual `S`, not a
pointwise chain); (ii) summing `cvmProcessRel_max_bernstein_radius` applied at each level
over the *finite* set of chaining links actually used (grouping the per-`j` chains by their
shared net points, not one link per `j`); and (iii) an a.s./`L¹` convergence argument for
the residual as `K → ∞`, which needs the sup to be over the actual (possibly infinite)
index set of interest, not a single fixed `j`. None of that is attempted here.
-/
import Mathlib
import SteinGate.CvM.CvMBernsteinRadius

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-! ## The cocycle identity -/

/-- **`cvmIncrement`'s cocycle identity**: the corner-`m`-relative terms cancel exactly,
pointwise, for any intermediate index `m` — pure algebra (`ring`), no probability content. -/
theorem cvmIncrement_cocycle {d : ℕ} (j m l : CvMIndex d) (a : Fin d → ℝ) :
    cvmIncrement j l a = cvmIncrement j m a + cvmIncrement m l a := by
  unfold cvmIncrement
  ring

/-- **`cvmProcessRel`'s cocycle identity.** The finite-`n` normalized process, relative to
base point `l0`, is additive across any intermediate index `m`. -/
theorem cvmProcessRel_cocycle {d : ℕ} (l0 m j : CvMIndex d) (n : ℕ)
    (ω : Fin n → (Fin d → ℝ)) :
    cvmProcessRel l0 n j ω = cvmProcessRel l0 n m ω + cvmProcessRel m n j ω := by
  unfold cvmProcessRel
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cvmIncrement_cocycle j m l0 (ω i)]
  ring

/-- **`cvmProcessRel` vanishes at its own base point.** -/
theorem cvmProcessRel_self {d : ℕ} (l0 : CvMIndex d) (n : ℕ)
    (ω : Fin n → (Fin d → ℝ)) : cvmProcessRel l0 n l0 ω = 0 := by
  unfold cvmProcessRel cvmIncrement
  simp

/-! ## The dyadic-level projection maps -/

/-- **The level-`k` dyadic projection of `j`**: some point of `dn.nets k` within
`dyadicScale D k` of `j`, obtained via classical choice from `chaining_approximation`. -/
noncomputable def cvmProj {d : ℕ} {D : ℝ} (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D)
    (k : ℕ) (j : CvMIndex d) : CvMIndex d :=
  (chaining_approximation dn (Set.mem_univ j) k).choose

theorem cvmProj_mem {d : ℕ} {D : ℝ} (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D)
    (k : ℕ) (j : CvMIndex d) : cvmProj dn k j ∈ dn.nets k :=
  (chaining_approximation dn (Set.mem_univ j) k).choose_spec.1

theorem cvmProj_dist_le {d : ℕ} {D : ℝ} (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D)
    (k : ℕ) (j : CvMIndex d) : cvmDist j (cvmProj dn k j) ≤ dyadicScale D k :=
  (chaining_approximation dn (Set.mem_univ j) k).choose_spec.2

/-- **Consecutive-level projections are close to each other**, via the triangle inequality
through `j`: `cvmDist (cvmProj dn k j) (cvmProj dn (k+1) j) ≤ dyadicScale D k +
dyadicScale D (k+1)`. -/
theorem cvmProj_succ_dist_le {d : ℕ} {D : ℝ} (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D)
    (k : ℕ) (j : CvMIndex d) :
    cvmDist (cvmProj dn k j) (cvmProj dn (k + 1) j) ≤ dyadicScale D k + dyadicScale D (k + 1) := by
  have h1 : cvmDist (cvmProj dn k j) j ≤ dyadicScale D k := by
    rw [cvmDist_comm]; exact cvmProj_dist_le dn k j
  have h2 : cvmDist j (cvmProj dn (k + 1) j) ≤ dyadicScale D (k + 1) := cvmProj_dist_le dn (k + 1) j
  calc cvmDist (cvmProj dn k j) (cvmProj dn (k + 1) j)
      ≤ cvmDist (cvmProj dn k j) j + cvmDist j (cvmProj dn (k + 1) j) := cvmDist_triangle _ _ _
    _ ≤ dyadicScale D k + dyadicScale D (k + 1) := by linarith

/-! ## The telescoping chain decomposition -/

/-- **The telescoping identity**, by induction on `K`: `cvmProcessRel` at the level-`0`
projection of `j`, relative to `j` itself, equals the sum of successive-level chaining
increments plus the level-`K` residual. -/
theorem cvmProcessRel_telescope {d : ℕ} {D : ℝ} (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D)
    (n : ℕ) (j : CvMIndex d) (ω : Fin n → (Fin d → ℝ)) (K : ℕ) :
    cvmProcessRel (cvmProj dn 0 j) n j ω =
      (∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k j) n (cvmProj dn (k + 1) j) ω)
        + cvmProcessRel (cvmProj dn K j) n j ω := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, add_assoc, ih]
    congr 1
    exact cvmProcessRel_cocycle (cvmProj dn K j) (cvmProj dn (K + 1) j) j n ω

/-- **The main chaining decomposition.** For any base point `l0`, any index `j`, and any
number of levels `K`, `cvmProcessRel l0 n j` splits into: the process value at the level-`0`
projection of `j`, a telescoping sum of successive-level chaining increments, and the
level-`K` residual `cvmProcessRel (cvmProj dn K j) n j` (which `→ 0` in `cvmDist`-radius as
`K → ∞`, since `dyadicScale D K = D · 2^{-K} → 0`). -/
theorem cvmProcessRel_chain_decomp {d : ℕ} {D : ℝ} (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D)
    (l0 : CvMIndex d) (n : ℕ) (j : CvMIndex d) (ω : Fin n → (Fin d → ℝ)) (K : ℕ) :
    cvmProcessRel l0 n j ω =
      cvmProcessRel l0 n (cvmProj dn 0 j) ω
        + (∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k j) n (cvmProj dn (k + 1) j) ω)
        + cvmProcessRel (cvmProj dn K j) n j ω := by
  rw [cvmProcessRel_cocycle l0 (cvmProj dn 0 j) j n ω, cvmProcessRel_telescope dn n j ω K]
  ring

end SteinGate
