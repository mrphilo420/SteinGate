/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# General-d Cramér–von Mises computing formula, full statistic (paper #11, Part V)

**Purpose.** `GeneralDCvMGeneralCorner.lean` (Part IV) closes the O(n²)
computing formula `cvmAtCorner_computing_formula` for the corner-oriented
Cramér–von Mises functional `cvmAtCorner c X`, at *every* corner `c`
individually. `GeneralDCvM.lean` (Part II) defines the actual paper-eligible
statistic `omegaBarSqD X`, Zimmerman's (1993) full `2^d`-corner-orbit
average of `cvmAtCorner · X` (`zimmermanAvg`, from
`CornerSymmetrization.lean`). This file assembles the per-corner computing
formula into a computing formula for `omegaBarSqD` itself — the O(n²) form
that a paper implementation would actually evaluate.

**Proof route.** Purely finite-sum algebra, no new integration theory.
Unfolding `omegaBarSqD` and `zimmermanAvg` reduces the goal to

  `(∑ c : Corner d, cvmAtCorner c X) / 2^d = ...`,

and substituting `cvmAtCorner_computing_formula` at every corner turns the
numerator into a sum, over corners, of a linear combination of three pieces:
a double sum of `pairFactorGen`, a single sum of `crossFactorGen`, and the
constant `(1/3)^d`. Each piece is handled separately:

* the `pairFactorGen` piece: pulling the constant `1/n²` out of the
  corner-sum (`Finset.mul_sum`) and commuting the corner-sum inward past the
  two sample-index sums (`Finset.sum_comm`, applied twice) turns
  `∑ c, ∑ i, ∑ j, pairFactorGen c (Xᵢ) (Xⱼ)` into
  `∑ i, ∑ j, ∑ c, pairFactorGen c (Xᵢ) (Xⱼ)` — i.e. the corner-sum ends up
  *innermost*, which is exactly the numerator of `pairFactorAvg (Xᵢ) (Xⱼ)`;
* the `crossFactorGen` piece: the same pattern, one sum-swap instead of two;
* the constant piece: `∑ c : Corner d, (1/3)^d = 2^d · (1/3)^d`
  (`Finset.sum_const` plus `Fintype.card (Corner d) = 2^d`, the same
  cardinality fact used throughout `CornerSymmetrization.lean`), which
  cancels the `/ 2^d` outside exactly, leaving `(1/3)^d` unchanged.

Dividing the reassembled numerator by `2^d` and distributing over the sum/
difference (`Finset.sum_div`) then matches the definitions of
`pairFactorAvg` and `crossFactorAvg` termwise by `rfl`.

**Main result.** `omegaBarSqD_computing_formula`: for `n` sample points in
the unit cube (any dimension `d`, including `d = 0`),

  `omegaBarSqD X = (1/n²) ΣΣᵢⱼ pairFactorAvg (Xᵢ) (Xⱼ)
                    - (2/n) Σᵢ crossFactorAvg (Xᵢ) + (1/3)^d`,

where `pairFactorAvg a b = (∑ c : Corner d, pairFactorGen c a b) / 2^d` and
`crossFactorAvg a = (∑ c : Corner d, crossFactorGen c a) / 2^d` are the
corner-orbit averages of the per-corner factors from
`GeneralDCvMGeneralCorner.lean`. This is the fully assembled O(n²) computing
formula for the general-d origin-invariant Cramér–von Mises statistic
`omegaBarSqD` itself — the paper-eligible closed form that Part II left
open . -/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.GeneralDCvMGeneralCorner

open MeasureTheory intervalIntegral SteinGate

namespace SteinGate

/-- Corner-orbit average of `pairFactorGen`: the mean, over all `2^d`
    corners, of the per-corner pairwise factor `pairFactorGen c a b`. This is
    the pairwise-factor ingredient of `omegaBarSqD`'s computing formula,
    obtained by averaging `cvmAtCorner_computing_formula`'s per-corner
    `pairFactorGen` over the corner orbit via `zimmermanAvg`'s `/2^d`
    normalization. -/
noncomputable def pairFactorAvg {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  (∑ c : Corner d, pairFactorGen c a b) / 2 ^ d

/-- Corner-orbit average of `crossFactorGen`: the mean, over all `2^d`
    corners, of the per-corner cross factor `crossFactorGen c a`. The
    single-point-factor ingredient of `omegaBarSqD`'s computing formula,
    analogous to `pairFactorAvg` above. -/
noncomputable def crossFactorAvg {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  (∑ c : Corner d, crossFactorGen c a) / 2 ^ d

/-- **The diagonal pair-average is the universal constant `1/2^d`.**
Corollary of `pairFactorGen_diag`: summing `∏ k, (if c k then a k else 1-a
k)` over all `2^d` corners is a "sum over all sign choices of a product"
(`Fintype.prod_sum`), which telescopes to `∏ k, (a k + (1 - a k)) = 1`
independent of `a`. Consequence: `pairFactorAvg`'s contribution to
`omegaBarSqD X` (at `i = j`, a repeated-point / self-pairing term) carries
**no information about `X`** — the entire `X`-dependence of a diagonal term
in `omegaBarSqD`'s computing formula sum comes from `crossFactorAvg` alone.
Relevant to the toroidal shift bootstrap's `hAtomless` obstruction (see
`ToroidalShiftBootstrap.lean`): for `n = 1`, `omegaBarSqD` reduces via this
identity to `1/2^d - 2 · crossFactorAvg (X 0) + (1/3)^d`, a genuine
polynomial in `X 0` (no `max`, hence no piecewise kink) — the natural first
case to analyze for non-degeneracy, since `crossFactorGen` (unlike
`pairFactorGen`) never involves `max` at all. -/
theorem pairFactorAvg_diag {d : ℕ} (a : Fin d → ℝ) :
    pairFactorAvg a a = 1 / 2 ^ d := by
  unfold pairFactorAvg
  have hsum : ∑ c : Corner d, pairFactorGen c a a = 1 := by
    have heq : ∀ c : Corner d, pairFactorGen c a a
        = ∏ k : Fin d, (fun (b : Bool) => if b then a k else 1 - a k) (c k) := by
      intro c
      rw [pairFactorGen_diag]
    simp_rw [heq]
    rw [← Fintype.prod_sum (fun (k : Fin d) (b : Bool) => if b then a k else 1 - a k)]
    simp
  rw [hsum]

/-- **General-d computing formula, full statistic.** For `n` sample points
    in the unit cube and any dimension `d`, the general-d origin-
    invariant Cramér–von Mises statistic `omegaBarSqD` (Zimmerman's 1993
    full `2^d`-corner-orbit average, generalized to arbitrary `d`) admits a
    finite `O(n²)` computing formula in terms of the corner-orbit-averaged
    pairwise and single-point factors `pairFactorAvg`, `crossFactorAvg`.
    Assembled purely by finite-sum algebra from
    `cvmAtCorner_computing_formula` (`GeneralDCvMGeneralCorner.lean`),
    averaged over all `2^d` corners via `zimmermanAvg`'s definition. This is
    the fully assembled computing formula for the actual paper-eligible
    statistic, completing the chain Part II (`omegaBarSqD` definition) →
    Part III (base-corner formula) → Part IV (every-corner formula) → Part V
    (this file, the full-statistic formula). -/
theorem omegaBarSqD_computing_formula {d n : ℕ} (X : Fin n → Fin d → ℝ)
    (hX : InCube X) :
    omegaBarSqD X
      = (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n, pairFactorAvg (X i) (X j)
        - (2 / (n:ℝ)) * ∑ i : Fin n, crossFactorAvg (X i)
        + ((1:ℝ)/3) ^ d := by
  unfold omegaBarSqD zimmermanAvg
  have hcorner : ∀ c : Corner d, cvmAtCorner c X
      = (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n, pairFactorGen c (X i) (X j)
        - (2 / (n:ℝ)) * ∑ i : Fin n, crossFactorGen c (X i)
        + ((1:ℝ)/3) ^ d := fun c => cvmAtCorner_computing_formula c X hX
  simp_rw [hcorner]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcard : Fintype.card (Corner d) = 2 ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have h2dpos : (0:ℝ) < 2 ^ d := by positivity
  -- term 1: the pairwise-factor sum, corner-sum commuted innermost
  have hterm1 : (∑ c : Corner d, (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
        pairFactorGen c (X i) (X j))
      = (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n, ∑ c : Corner d,
          pairFactorGen c (X i) (X j) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  -- term 2: the single-point cross-factor sum, corner-sum commuted innermost
  have hterm2 : (∑ c : Corner d, (2 / (n:ℝ)) * ∑ i : Fin n, crossFactorGen c (X i))
      = (2 / (n:ℝ)) * ∑ i : Fin n, ∑ c : Corner d, crossFactorGen c (X i) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  -- term 3: the constant (1/3)^d summed over the 2^d corners
  have hterm3 : (∑ _c : Corner d, ((1:ℝ)/3) ^ d) = (2:ℝ)^d * ((1:ℝ)/3)^d := by
    rw [Finset.sum_const, Finset.card_univ, hcard]
    simp [nsmul_eq_mul]
  rw [hterm1, hterm2, hterm3]
  rw [add_div, sub_div]
  congr 1
  congr 1
  · -- (1/n²) · ΣΣΣ pairFactorGen / 2^d = (1/n²) · ΣΣ pairFactorAvg
    rw [mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  · -- (2/n) · ΣΣ crossFactorGen / 2^d = (2/n) · Σ crossFactorAvg
    rw [mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  · -- 2^d · (1/3)^d / 2^d = (1/3)^d
    field_simp

end SteinGate
