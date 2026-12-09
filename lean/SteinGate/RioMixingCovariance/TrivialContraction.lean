/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# M2c residual: a concrete `DobrushinContraction` instance + a discharged `hgeom`

**Main result.** *Construct a genuine, concrete `DobrushinContraction Plane` term — the "trivial
coupling" instance `γ ≡ 0`, matching the fully-independent (product-measure) case — and discharge
`expDecayMixing_dependent_lattice`'s geometric-compatibility hypothesis `hgeom` concretely for
`A := {0}` against this instance.*

`LatticeShellCounting.lean` closed the tail-summability half of the infinite-`B` residual, but
left three named-hypothesis inputs to `expDecayMixing_dependent_lattice`: a `DobrushinContraction`
`h`, a `FoellmerCovarianceHypothesis` `hfoellmer`, and a geometric-compatibility hypothesis
`hgeom`. This file discharges the first and third concretely.

## The trivial coupling instance

`trivialDobrushinContraction` sets `γ ≡ 0` (no coupling between distinct sites — the coefficient
kernel Künsch/Dobrushin's uniqueness condition controls is identically zero) and `d :=` the
genuine Euclidean distance on `Plane`, with contraction constant `beta := 0` (the smallest
possible, since there is no coupling to bound). This is not a vacuous or degenerate choice in
the bad sense: it is *exactly* the Dobrushin-contraction data that corresponds to actual
probabilistic independence between sites, so it is the natural counterpart, on the
`DobrushinContraction` side, to a genuine product (iid) Gibbs measure.

**Key fact proved here** (`Dsum_trivial`): for this instance, Föllmer's resolvent
`D = Σ_n Cⁿ` collapses to the **identity kernel** `D i j = if i = j then 1 else 0`. This is
because `Cpow γ (n+1)` involves a factor of `γ`, so it vanishes identically for `n ≥ 0` once
`γ ≡ 0`, leaving only the `n = 0` (identity) term of the Neumann series. This matches the
expected structure: for independent sites, Föllmer's covariance estimate should reduce to a
per-site (diagonal-only) bound, since there is no cross-site coupling to propagate.

## The geometric-compatibility discharge

`hgeom_trivial_origin` discharges `expDecayMixing_dependent_lattice`'s `hgeom` for the simplest
nontrivial choice `A := {0}` (a single reference site, the origin): the claim reduces to the
standard norm inequality `‖k‖_∞ ≤ ‖k‖_2` (the `L∞` coordinate distance of any point is at most
its Euclidean norm), proved directly from `EuclideanSpace`'s norm formula.

## What remains (unchanged in kind)

`FoellmerCovarianceHypothesis` — Föllmer's Lemma 2.3 itself — is **not** discharged here, even
for this trivial-coupling case. Doing so would require proving the actual covariance estimate
for a genuine (possibly uncountable-index) product measure on `ConfigSpace = Plane → ℝ`: with
`D` collapsed to the identity kernel, the claim reduces to the elementary independent-coordinates
bound `|Cov_μ(f, g)| ≤ (1/4) Σ'ᵢ oscAtᵢ(f) · oscAtᵢ(g)` (an Efron–Stein/bounded-differences-type
inequality) — but proving this rigorously for `ConfigSpace`'s actual (possibly uncountable)
product measure needs genuine infinite-dimensional probability machinery this project has not
built (in particular, handling that a measurable function of an uncountable product typically
depends on only countably many coordinates, plus a martingale-difference or similar decomposition
of the covariance over that countable set). This is a substantially different and larger
undertaking than the finite-configuration-space proof of Föllmer's Lemma 2.3/Theorem 2.4/Theorem
1.5 already completed in `FoellmerEstimate.lean` (which works only for finite `ι, S`), and is left
as the genuinely open residual — the same status Föllmer's hypothesis has everywhere else in
this development.
-/
import Mathlib
import SteinGate.Lattice.Integrability
import SteinGate.Lattice.KunschDecay
import SteinGate.RioMixingCovariance.DobrushinDecay
import SteinGate.RioMixingCovariance.LatticeShellCounting

namespace SteinGate

open MeasureTheory
open scoped ENNReal

/-- **The trivial ("no coupling") Dobrushin contraction**: `γ ≡ 0`, `d :=` genuine Euclidean
distance on `Plane`, `beta := 0`. Represents the fully-independent case (matching a genuine
product measure) — the Neumann series `D = Σ Cⁿ` collapses to the identity kernel, since every
power `Cᵖᵒʷ (n+1)` vanishes identically once `γ ≡ 0`. -/
noncomputable def trivialDobrushinContraction : DobrushinContraction Plane where
  γ := fun _ _ => 0
  γ_nonneg := fun _ _ => le_refl 0
  d := fun a b => dist a b
  d_nonneg := fun _ _ => dist_nonneg
  d_comm := fun a b => dist_comm a b
  lam := 1
  lam_pos := one_pos
  beta := 0
  beta_lt_one := one_pos
  summable_weighted := fun _ => by simp
  weighted_dobrushin := fun _ => by simp

/-- **`trivialDobrushinContraction.d` satisfies the triangle inequality**, being the genuine
Euclidean distance. -/
theorem trivialDobrushinContraction_dtri (a b c : Plane) :
    trivialDobrushinContraction.d a c ≤ trivialDobrushinContraction.d a b
      + trivialDobrushinContraction.d b c :=
  dist_triangle a b c

/-- **`trivialDobrushinContraction.d` vanishes on the diagonal**. -/
theorem trivialDobrushinContraction_dself (a : Plane) : trivialDobrushinContraction.d a a = 0 :=
  dist_self a

/-- **`Dsum` collapses to the identity kernel for the trivial contraction**: since `γ ≡ 0`, every
`Cpow` power beyond the base case (`n = 0`) vanishes, so `D i j = if i = j then 1 else 0`. -/
theorem Dsum_trivial (i j : Plane) :
    Dsum (fun a b => ENNReal.ofReal (trivialDobrushinContraction.γ a b)) i j
      = if i = j then 1 else 0 := by
  have hzero : ∀ n : ℕ, ∀ i j : Plane,
      0 < n → Cpow (fun a b => ENNReal.ofReal (trivialDobrushinContraction.γ a b)) n i j = 0 := by
    intro n
    induction n with
    | zero => intro i j h; omega
    | succ m _ =>
      intro i j _
      show ∑' k, Cpow (fun a b => ENNReal.ofReal (trivialDobrushinContraction.γ a b)) m i k
          * ENNReal.ofReal (trivialDobrushinContraction.γ k j) = 0
      simp [trivialDobrushinContraction]
  unfold Dsum
  rw [tsum_eq_single 0]
  · simp [Cpow]
  · intro n hn
    exact hzero n i j (Nat.pos_of_ne_zero hn)

/-- **The geometric-compatibility hypothesis, discharged for `A := {0}`**: the origin is the
unique member of `A`, and the `L∞` coordinate distance of any point is at most its Euclidean
norm — the standard norm inequality `‖·‖_∞ ≤ ‖·‖_2`. -/
theorem hgeom_trivial_origin :
    ∀ k ∈ Set.range latticeEmbed, ∀ i ∈ ({0} : Set Plane),
      latticeCoordDist k ≤ trivialDobrushinContraction.d i k := by
  intro k _ i hi
  simp only [Set.mem_singleton_iff] at hi
  subst hi
  show latticeCoordDist k ≤ dist (0 : Plane) k
  rw [dist_eq_norm, zero_sub, norm_neg]
  unfold latticeCoordDist
  have h0 : |(EuclideanSpace.equiv (Fin 2) ℝ) k 0| ≤ ‖k‖ := by
    rw [EuclideanSpace.norm_eq k]
    calc |(EuclideanSpace.equiv (Fin 2) ℝ) k 0|
        = Real.sqrt (((EuclideanSpace.equiv (Fin 2) ℝ) k 0) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (∑ i, ‖(EuclideanSpace.equiv (Fin 2) ℝ) k i‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hmem : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ _
          calc ((EuclideanSpace.equiv (Fin 2) ℝ) k 0) ^ 2
              = ‖(EuclideanSpace.equiv (Fin 2) ℝ) k 0‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
            _ ≤ ∑ i, ‖(EuclideanSpace.equiv (Fin 2) ℝ) k i‖ ^ 2 :=
                Finset.single_le_sum (f := fun i => ‖(EuclideanSpace.equiv (Fin 2) ℝ) k i‖ ^ 2)
                  (fun i _ => sq_nonneg _) hmem
  have h1 : |(EuclideanSpace.equiv (Fin 2) ℝ) k 1| ≤ ‖k‖ := by
    rw [EuclideanSpace.norm_eq k]
    calc |(EuclideanSpace.equiv (Fin 2) ℝ) k 1|
        = Real.sqrt (((EuclideanSpace.equiv (Fin 2) ℝ) k 1) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (∑ i, ‖(EuclideanSpace.equiv (Fin 2) ℝ) k i‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hmem : (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ _
          calc ((EuclideanSpace.equiv (Fin 2) ℝ) k 1) ^ 2
              = ‖(EuclideanSpace.equiv (Fin 2) ℝ) k 1‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
            _ ≤ ∑ i, ‖(EuclideanSpace.equiv (Fin 2) ℝ) k i‖ ^ 2 :=
                Finset.single_le_sum (f := fun i => ‖(EuclideanSpace.equiv (Fin 2) ℝ) k i‖ ^ 2)
                  (fun i _ => sq_nonneg _) hmem
  exact max_le h0 h1

end SteinGate
