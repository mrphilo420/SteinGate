/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The unconstrained (both-sides) rational-lifting theorem

`CvMRationalApprox.lean::cvmProcessRel_le_of_ratPoint_le` lifts an upper bound from
rational-coordinate *targets* to the continuum, but keeps the *base point* `l0` fixed and
arbitrary (not itself required rational). For the chaining residual
`cvmProcessRel (cvmProj dn K j) n j` — whose base point *varies with `j`* — that is not
enough: even though `cvmProj dn K j` happens to be rational (a dyadic-net grid point,
`i/N` form), the fixed-`l0` theorem alone does not let both the base point and the target
range freely over the continuum at once. This file removes that constraint: **if a bound
`M` holds for `cvmProcessRel` at every pair of rational-coordinate points, it holds for
every pair of continuum points.**

**Derivation.** `cvmProcessRel` is antisymmetric in its two `CvMIndex d` arguments
(`cvmProcessRel_antisymm`, from `cvmIncrement`'s antisymmetry — immediate from the
definition). Combined with `CvMRationalApprox.lean`'s existing one-sided approximation
(`exists_ratPoint_cvmProcessRel_approx`), applied *twice* — once directly to move the
target, once via antisymmetry to move the base point — gives a genuine two-sided
approximation (`exists_ratPoint_cvmProcessRel_approx2`): any pair of continuum points is
within `2·√n·d·δ` of *some* rational-coordinate pair, for any `δ > 0`. The same
contradiction argument `cvmProcessRel_le_of_ratPoint_le` uses then lifts the bound.
-/
import Mathlib
import SteinGate.CvM.CvMRationalApprox

open SteinGate

namespace SteinGate

open Set

/-- **`cvmIncrement` is antisymmetric.** -/
theorem cvmIncrement_antisymm {d : ℕ} (j l : CvMIndex d) (a : Fin d → ℝ) :
    cvmIncrement l j a = - cvmIncrement j l a := by
  unfold cvmIncrement
  ring

/-- **`cvmProcessRel` is antisymmetric in its two `CvMIndex d` arguments.** -/
theorem cvmProcessRel_antisymm {d : ℕ} (l0 j : CvMIndex d) (n : ℕ)
    (ω : Fin n → (Fin d → ℝ)) :
    cvmProcessRel j n l0 ω = - cvmProcessRel l0 n j ω := by
  unfold cvmProcessRel
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  apply congrArg
  apply Finset.sum_congr rfl
  intro i _
  exact cvmIncrement_antisymm j l0 (ω i)

/-- **The two-sided quantitative rational approximation.** Both the base point and the
target can be simultaneously replaced by nearby rational-coordinate points, within
`2·√n·d·δ` in `cvmProcessRel`, for any `δ > 0`. -/
theorem exists_ratPoint_cvmProcessRel_approx2 {d n : ℕ} (c1 c2 : Corner d)
    (pt1 pt2 : Fin d → Icc (0:ℝ) 1) (ω : Fin n → (Fin d → ℝ))
    (hω : ∀ i k, ω i k ∈ Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (q1 : Fin d → ℚ) (hq1 : ∀ k, (q1 k : ℝ) ∈ Icc (0:ℝ) 1)
      (q2 : Fin d → ℚ) (hq2 : ∀ k, (q2 k : ℝ) ∈ Icc (0:ℝ) 1),
      |cvmProcessRel (c1, ratPoint q1 hq1) n (c2, ratPoint q2 hq2) ω
          - cvmProcessRel (c1, pt1) n (c2, pt2) ω|
        ≤ 2 * (n : ℝ).sqrt * d * δ := by
  -- Step 1: move the target `pt2` to a nearby rational `q2`, base point `(c1, pt1)` fixed.
  obtain ⟨q2, hq2, happrox2⟩ :=
    exists_ratPoint_cvmProcessRel_approx (c1, pt1) c2 pt2 ω hω δ hδ
  -- Step 2: move the base point `pt1` to a nearby rational `q1`, via antisymmetry with the
  -- now-fixed target `(c2, ratPoint q2 hq2)`.
  obtain ⟨q1, hq1, happrox1⟩ :=
    exists_ratPoint_cvmProcessRel_approx (c2, ratPoint q2 hq2) c1 pt1 ω hω δ hδ
  refine ⟨q1, hq1, q2, hq2, ?_⟩
  have hstep1 : cvmProcessRel (c1, pt1) n (c2, ratPoint q2 hq2) ω
      = - cvmProcessRel (c2, ratPoint q2 hq2) n (c1, pt1) ω :=
    cvmProcessRel_antisymm (c2, ratPoint q2 hq2) (c1, pt1) n ω
  have hstep2 : cvmProcessRel (c1, ratPoint q1 hq1) n (c2, ratPoint q2 hq2) ω
      = - cvmProcessRel (c2, ratPoint q2 hq2) n (c1, ratPoint q1 hq1) ω :=
    cvmProcessRel_antisymm (c2, ratPoint q2 hq2) (c1, ratPoint q1 hq1) n ω
  have htri : |cvmProcessRel (c1, ratPoint q1 hq1) n (c2, ratPoint q2 hq2) ω
        - cvmProcessRel (c1, pt1) n (c2, pt2) ω|
      ≤ |cvmProcessRel (c1, ratPoint q1 hq1) n (c2, ratPoint q2 hq2) ω
          - cvmProcessRel (c1, pt1) n (c2, ratPoint q2 hq2) ω|
        + |cvmProcessRel (c1, pt1) n (c2, ratPoint q2 hq2) ω
          - cvmProcessRel (c1, pt1) n (c2, pt2) ω| := abs_sub_le _ _ _
  refine htri.trans ?_
  have hbound1 : |cvmProcessRel (c1, ratPoint q1 hq1) n (c2, ratPoint q2 hq2) ω
        - cvmProcessRel (c1, pt1) n (c2, ratPoint q2 hq2) ω|
      ≤ (n : ℝ).sqrt * d * δ := by
    have heq : cvmProcessRel (c1, ratPoint q1 hq1) n (c2, ratPoint q2 hq2) ω
        - cvmProcessRel (c1, pt1) n (c2, ratPoint q2 hq2) ω
        = cvmProcessRel (c2, ratPoint q2 hq2) n (c1, pt1) ω
          - cvmProcessRel (c2, ratPoint q2 hq2) n (c1, ratPoint q1 hq1) ω := by
      rw [hstep1, hstep2]; ring
    rw [heq, abs_sub_comm]
    exact happrox1
  have hbound2 : |cvmProcessRel (c1, pt1) n (c2, ratPoint q2 hq2) ω
        - cvmProcessRel (c1, pt1) n (c2, pt2) ω| ≤ (n : ℝ).sqrt * d * δ := happrox2
  linarith [hbound1, hbound2]

/-- **The unconstrained (both-sides) rational-lifting theorem.** If a bound `M` holds for
`cvmProcessRel` at every pair of rational-coordinate points, it holds at every pair of
continuum points. Removes `cvmProcessRel_le_of_ratPoint_le`'s restriction that the base
point be fixed and given — exactly the generalization the chaining residual (whose base
point `cvmProj dn K j` varies with the target `j`) needs. -/
theorem cvmProcessRel_le_of_ratPoint_le_unconstrained {d n : ℕ} (c1 c2 : Corner d)
    (pt1 pt2 : Fin d → Icc (0:ℝ) 1) (ω : Fin n → (Fin d → ℝ))
    (hω : ∀ i k, ω i k ∈ Icc (0:ℝ) 1) (M : ℝ)
    (hM : ∀ (q1 : Fin d → ℚ) (hq1 : ∀ k, (q1 k : ℝ) ∈ Icc (0:ℝ) 1)
      (q2 : Fin d → ℚ) (hq2 : ∀ k, (q2 k : ℝ) ∈ Icc (0:ℝ) 1),
      cvmProcessRel (c1, ratPoint q1 hq1) n (c2, ratPoint q2 hq2) ω ≤ M) :
    cvmProcessRel (c1, pt1) n (c2, pt2) ω ≤ M := by
  by_contra hcon
  push Not at hcon
  set ε := cvmProcessRel (c1, pt1) n (c2, pt2) ω - M with hεdef
  have hε_pos : 0 < ε := by linarith
  set C := 2 * (n : ℝ).sqrt * (d : ℝ) with hCdef
  have hC_nonneg : 0 ≤ C := by positivity
  set δ := ε / (2 * (C + 1)) with hδdef
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨q1, hq1, q2, hq2, happrox⟩ :=
    exists_ratPoint_cvmProcessRel_approx2 c1 c2 pt1 pt2 ω hω δ hδ_pos
  have hCδ_lt : C * δ < ε := by
    have h2C1 : (0:ℝ) < 2 * (C + 1) := by positivity
    have heq : C * δ = (C * ε) / (2 * (C + 1)) := by rw [hδdef]; ring
    rw [heq, div_lt_iff₀ h2C1]
    nlinarith [hε_pos, hC_nonneg]
  have hq_le_M : cvmProcessRel (c1, ratPoint q1 hq1) n (c2, ratPoint q2 hq2) ω ≤ M :=
    hM q1 hq1 q2 hq2
  have habs := abs_le.mp happrox
  have hstep : cvmProcessRel (c1, pt1) n (c2, pt2) ω
      ≤ cvmProcessRel (c1, ratPoint q1 hq1) n (c2, ratPoint q2 hq2) ω + C * δ := by
    have := habs.1
    rw [hCdef]
    linarith
  linarith

end SteinGate
