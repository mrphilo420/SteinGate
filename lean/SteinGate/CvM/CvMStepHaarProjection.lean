/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The step-Haar cell-average orthogonal projection (item 12.22)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.22.

**What this is, precisely.** `cvmLimitApproxLp K` (`CvMLimitApproxLp.lean`) is a
*nearest-neighbor (Voronoi-cell) sampling* operator: `cvmLimitApprox K G j = G(fixedRound (4^K) j)`.
It is **not** the orthogonal projection onto the level-`K` step subspace spanned by the
`indicatorConstLp`s of the fibers `S_{K,a} = {j : fixedRound (4^K) j = a}`. This file builds the
*genuine* orthogonal projection: for `f` in the ambient Hilbert space `Lp ℝ 2 μ`,
`P_K f := Σ_a (⟪1_{S_{K,a}}, f⟫ / ν(S_{K,a})) • 1_{S_{K,a}}` — the cell-average coefficient, not
the nearest-net-point sample `G(a)`.

**Route.** The basis vectors `e_a := indicatorConstLp 2 (measurableSet_fixedRound_eq (4^K) a)
(measure_ne_top μ _) (1:ℝ)` are pairwise orthogonal (disjoint fibers, `cvmStepBasis_inner`), with
`⟪e_a,e_a⟫ = cvmGalerkinWeight μ K a` (already-proven Nystrom cell weight, `CvMGalerkinFiniteRank.lean`).
Division by zero in `ℝ` is junk-valued `0`, so the coefficient formula `cvmStepCoeff` needs no
case split on empty cells: when `ν(S_{K,a}) = 0`, `e_a = 0` in `Lp` (its squared norm is the
weight), so that cell's contribution vanishes regardless of the coefficient's (irrelevant, `0/0`)
value. This sidesteps building a formal `Submodule` + `[CompleteSpace K]` instance and invoking
mathlib's abstract `Submodule.orthogonalProjectionOnto` API — the finite orthogonal basis already
available (`cvmLimitApproxCombine`, `L2.real_inner_indicatorConstLp_one_indicatorConstLp_one`) gives
the standard finite-dimensional "projection via orthogonal basis" formula directly.

**What this file proves (Required-object layer):**
  ✔ `cvmStepCoeff` — the cell-average coefficient functional, linear and continuous in `f`
    (`cvmStepCoeff_add`, `cvmStepCoeff_smul`, `cvmStepCoeff_continuous`)
  ✔ `cvmStepProjection : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` — the bundled bounded linear operator `P_K`
  ✔ `cvmStepProjection_mem_range` — `P_K f` is (definitionally) a step function
  ✔ `cvmStepProjection_combine` — **identity on the step subspace**: `P_K (combine c) = combine c`
  ✔ `cvmStepProjection_idem` — `P_K ∘ P_K = P_K`
  ✔ `cvmStepProjection_self_adjoint` — `⟪P_K f, g⟫ = ⟪f, P_K g⟫`
  ✔ `cvmStepProjection_normal_eq` — the **normal equations**: `⟪f - P_K f, s⟫ = 0` for every
    step function `s`, hence `P_K` is the genuine orthogonal projection onto the step subspace.

**Random-process layer:**
  ✔ `aestronglyMeasurable_cvmStepProjection_cvmLimitHatLp` — `G ↦ P_K (cvmLimitHatLp μ G)` is
    `AEStronglyMeasurable`, a short corollary of `aestronglyMeasurable_cvmLimitHatLp`
    (`CvMLimitHatLpMeasurable.lean`) composed with `P_K`'s continuity — no measurability rebuilt
    from scratch.

**Deferred to a follow-up (documented, not started this file):** identifying the joint law of the
normalized cell coordinates `X_A = ⟪Ĝ, e_A⟫` as Gaussian with the exact double-cell-integral
covariance `C_{AB} = (ν(A)ν(B))^{-1/2} ∬_{A×B} CvMCov dν dν`, and the concrete `d=2, J=3` (`256`
cells, `256×256` rational covariance matrix, `256×32` rational head basis) numeric instantiation.
Each is comparable in scope to this file's foundational layer on its own; closing them here risked
an incorrect rushed construction. Resume once this foundational layer is checkpointed.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinFiniteRank
import SteinGate.CvM.CvMLimitHatLpMeasurable

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- The level-`K` step basis vector at cell `a`: the unit indicator of the fiber
`S_{K,a} = {j : fixedRound (4^K) j = a}`. -/
noncomputable def cvmStepBasis (K : ℕ) (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    Lp ℝ 2 μ :=
  indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d)) (measure_ne_top μ _)
    (1 : ℝ)

/-- **The step basis is pairwise orthogonal, with self-inner-product the Nystrom cell weight.** -/
theorem cvmStepBasis_inner (K : ℕ) (a b : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    ⟪cvmStepBasis μ K a, cvmStepBasis μ K b⟫_ℝ =
      if a = b then cvmGalerkinWeight μ K (a : CvMIndex d) else 0 := by
  unfold cvmStepBasis
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  by_cases hab : a = b
  · subst hab
    simp [cvmGalerkinWeight, Set.inter_self]
  · rw [ite_eq_right hab]
    have hdisj : {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)} ∩
        {j : CvMIndex d | fixedRound (4 ^ K) j = (b : CvMIndex d)} = ∅ := by
      ext j
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      exact hab (Subtype.ext (h1 ▸ h2))
    rw [hdisj]
    simp

/-- **A zero-weight cell's basis vector is the zero element of `Lp`.** -/
theorem cvmStepBasis_eq_zero_of_weight_zero (K : ℕ) (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
    (h : cvmGalerkinWeight μ K (a : CvMIndex d) = 0) : cvmStepBasis μ K a = 0 := by
  rw [← norm_eq_zero (E := Lp ℝ 2 μ)]
  have hsq : ‖cvmStepBasis μ K a‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, cvmStepBasis_inner, ite_eq_left rfl, h]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq

/-- **The cell-average coefficient functional**: `⟪e_a, f⟫ / ν(S_{K,a})`, the exact cell integral
`(∫_A f dν) / ν(A)` (via `L2.inner_indicatorConstLp_one`), not a grid-point kernel evaluation.
Division-by-zero junk-valuing makes empty cells harmless: see the file docstring. -/
noncomputable def cvmStepCoeff (K : ℕ) (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
    (f : Lp ℝ 2 μ) : ℝ :=
  ⟪cvmStepBasis μ K a, f⟫_ℝ / cvmGalerkinWeight μ K (a : CvMIndex d)

theorem cvmStepCoeff_add (K : ℕ) (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
    (f g : Lp ℝ 2 μ) :
    cvmStepCoeff μ K a (f + g) = cvmStepCoeff μ K a f + cvmStepCoeff μ K a g := by
  unfold cvmStepCoeff
  rw [inner_add_right, add_div]

theorem cvmStepCoeff_smul (K : ℕ) (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) (r : ℝ)
    (f : Lp ℝ 2 μ) : cvmStepCoeff μ K a (r • f) = r * cvmStepCoeff μ K a f := by
  unfold cvmStepCoeff
  rw [inner_smul_right, mul_div_assoc]

theorem cvmStepCoeff_continuous (K : ℕ) (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    Continuous (cvmStepCoeff μ K a) := by
  unfold cvmStepCoeff
  exact (continuous_const.inner continuous_id).div_const _

/-- `cvmLimitApproxCombine` unfolds definitionally to the sum of scalar multiples of the step
basis vectors (`cvmStepBasis` is `indicatorConstLp` under a name). -/
theorem cvmLimitApproxCombine_eq_sum_stepBasis (K : ℕ)
    (c : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ) :
    cvmLimitApproxCombine μ K c = ∑ b : (fixedNet d (4 ^ K) : Finset (CvMIndex d)), c b • cvmStepBasis μ K b :=
  rfl

/-- **`⟪e_a, combine c⟫ = c(a) · ν(S_{K,a})`** — the basis expansion of a step function's inner
product against a single basis vector, via `cvmStepBasis_inner`'s orthogonality. -/
theorem cvmStepBasis_inner_combine (K : ℕ) (c : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)
    (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    ⟪cvmStepBasis μ K a, cvmLimitApproxCombine μ K c⟫_ℝ =
      c a * cvmGalerkinWeight μ K (a : CvMIndex d) := by
  rw [cvmLimitApproxCombine_eq_sum_stepBasis, inner_sum]
  have : ∀ b : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
      ⟪cvmStepBasis μ K a, c b • cvmStepBasis μ K b⟫_ℝ =
        if a = b then c a * cvmGalerkinWeight μ K (a : CvMIndex d) else 0 := by
    intro b
    rw [real_inner_smul_right, cvmStepBasis_inner]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  rw [Finset.sum_congr rfl (fun b _ => this b)]
  simp

/-- **The key identity**: the projected coefficient of a step function `combine c`, scaled by the
cell weight, equals `c(a)` scaled by the same weight — division-free, so it holds unconditionally
(including at zero-weight cells). -/
theorem cvmStepCoeff_combine_weight (K : ℕ) (c : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)
    (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    cvmGalerkinWeight μ K (a : CvMIndex d) * cvmStepCoeff μ K a (cvmLimitApproxCombine μ K c) =
      cvmGalerkinWeight μ K (a : CvMIndex d) * c a := by
  unfold cvmStepCoeff
  rw [cvmStepBasis_inner_combine]
  by_cases hw : cvmGalerkinWeight μ K (a : CvMIndex d) = 0
  · simp [hw]
  · rw [mul_div_cancel₀ _ hw]
    ring

/-- **Termwise identity**: `coeff(combine c)(a) • e_a = c(a) • e_a`, for every cell `a`. At
nonzero weight this follows from `cvmStepCoeff_combine_weight` by cancelling the weight; at zero
weight both sides are `0` since `e_a = 0` (`cvmStepBasis_eq_zero_of_weight_zero`). -/
theorem cvmStepCoeff_combine_smul (K : ℕ) (c : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)
    (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    cvmStepCoeff μ K a (cvmLimitApproxCombine μ K c) • cvmStepBasis μ K a = c a • cvmStepBasis μ K a := by
  by_cases hw : cvmGalerkinWeight μ K (a : CvMIndex d) = 0
  · rw [cvmStepBasis_eq_zero_of_weight_zero μ K a hw, smul_zero, smul_zero]
  · have h := cvmStepCoeff_combine_weight μ K c a
    have heq : cvmStepCoeff μ K a (cvmLimitApproxCombine μ K c) = c a :=
      mul_left_cancel₀ hw h
    rw [heq]

/-- **The bounded linear operator `P_K : H_d → H_d`.** Composition of the (continuous, linear)
coefficient functionals with the (continuous, linear) finite combination map. -/
noncomputable def cvmStepProjection (K : ℕ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ where
  toFun f := cvmLimitApproxCombine μ K (fun a => cvmStepCoeff μ K a f)
  map_add' f g := by
    simp only [cvmLimitApproxCombine]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => by rw [cvmStepCoeff_add, add_smul])
  map_smul' r f := by
    simp only [cvmLimitApproxCombine, RingHom.id_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun a _ => by rw [cvmStepCoeff_smul, smul_smul])
  cont := by
    apply Continuous.comp (continuous_cvmLimitApproxCombine μ K)
    exact continuous_pi (fun a => cvmStepCoeff_continuous μ K a)

theorem cvmStepProjection_apply (K : ℕ) (f : Lp ℝ 2 μ) :
    cvmStepProjection μ K f = cvmLimitApproxCombine μ K (fun a => cvmStepCoeff μ K a f) := rfl

/-- **`P_K f` belongs to the step subspace**: it is, by construction, a finite combination of
the level-`K` step basis vectors. -/
theorem cvmStepProjection_mem_range (K : ℕ) (f : Lp ℝ 2 μ) :
    ∃ c : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ,
      cvmStepProjection μ K f = cvmLimitApproxCombine μ K c :=
  ⟨_, cvmStepProjection_apply μ K f⟩

/-- **`P_K` is the identity on the step subspace.** -/
theorem cvmStepProjection_combine (K : ℕ) (c : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ) :
    cvmStepProjection μ K (cvmLimitApproxCombine μ K c) = cvmLimitApproxCombine μ K c := by
  rw [cvmStepProjection_apply]
  unfold cvmLimitApproxCombine
  exact Finset.sum_congr rfl (fun a _ => cvmStepCoeff_combine_smul μ K c a)

/-- **`P_K² = P_K`.** Direct corollary of identity-on-subspace, since `P_K f` is itself a step
function (`cvmStepProjection_apply`). -/
theorem cvmStepProjection_idem (K : ℕ) (f : Lp ℝ 2 μ) :
    cvmStepProjection μ K (cvmStepProjection μ K f) = cvmStepProjection μ K f := by
  rw [cvmStepProjection_apply μ K f]
  exact cvmStepProjection_combine μ K _

/-- **`⟪e_a, f⟫ = coeff(f)(a) · ν(S_{K,a})`**, unconditionally: at nonzero weight the division in
`cvmStepCoeff` cancels; at zero weight `e_a = 0` collapses both sides to `0`. -/
theorem cvmStepBasis_inner_eq (K : ℕ) (a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
    (f : Lp ℝ 2 μ) :
    ⟪cvmStepBasis μ K a, f⟫_ℝ = cvmStepCoeff μ K a f * cvmGalerkinWeight μ K (a : CvMIndex d) := by
  by_cases hw : cvmGalerkinWeight μ K (a : CvMIndex d) = 0
  · rw [cvmStepBasis_eq_zero_of_weight_zero μ K a hw, inner_zero_left, hw, mul_zero]
  · unfold cvmStepCoeff
    rw [div_mul_cancel₀ _ hw]

/-- **`P_K` is self-adjoint.** -/
theorem cvmStepProjection_self_adjoint (K : ℕ) (f g : Lp ℝ 2 μ) :
    ⟪cvmStepProjection μ K f, g⟫_ℝ = ⟪f, cvmStepProjection μ K g⟫_ℝ := by
  rw [cvmStepProjection_apply, cvmStepProjection_apply, cvmLimitApproxCombine_eq_sum_stepBasis,
    cvmLimitApproxCombine_eq_sum_stepBasis, sum_inner, inner_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [real_inner_smul_left, real_inner_smul_right, cvmStepBasis_inner_eq,
    real_inner_comm (cvmStepBasis μ K a) f, cvmStepBasis_inner_eq]
  ring

/-- **The normal equations**: `⟪f - P_K f, s⟫ = 0` for every step function `s = combine c`.
Together with `cvmStepProjection_mem_range`, `cvmStepProjection_combine`, and
`cvmStepProjection_idem`, this certifies `P_K` as the genuine orthogonal projection onto the
level-`K` step subspace. -/
theorem cvmStepProjection_normal_eq (K : ℕ) (f : Lp ℝ 2 μ)
    (c : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ) :
    ⟪f - cvmStepProjection μ K f, cvmLimitApproxCombine μ K c⟫_ℝ = 0 := by
  rw [inner_sub_left, cvmStepProjection_self_adjoint μ K f, cvmStepProjection_combine]
  ring

/-- **The step subspace `P_K` projects onto is the same one `cvmLimitApproxLp K` samples from**
(both are `Set.range (cvmLimitApproxCombine μ K)`) — only the coefficients differ: cell averages
here, nearest-neighbor samples there. -/
theorem cvmStepProjection_range_eq_cvmLimitApproxLp_range (K : ℕ) :
    Set.range (cvmStepProjection μ K) = Set.range (cvmLimitApproxCombine μ K) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, rfl⟩
    exact ⟨_, (cvmStepProjection_apply μ K f).symm⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, cvmStepProjection_combine μ K c⟩

/-- **Random-process layer: `G ↦ P_K (cvmLimitHatLp μ G)` is `AEStronglyMeasurable`.** A short
corollary of `aestronglyMeasurable_cvmLimitHatLp` composed with `P_K`'s continuity — no
coefficient measurability is rebuilt from scratch. -/
theorem aestronglyMeasurable_cvmStepProjection_cvmLimitHatLp {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) :
    AEStronglyMeasurable (fun G => cvmStepProjection μ K (cvmLimitHatLp μ G)) (cvmLimitProcess d) :=
  (cvmStepProjection μ K).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd))

end SteinGate
