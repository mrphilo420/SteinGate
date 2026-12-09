/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Exact finite-rank quadratic functional (Galerkin/Nystrom, Phase 1)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12 (certified
finite-rank spectral approximation). This is the shortest reliable route to certified
numerical critical values: certify the *finite quadratic law* `Q_{d,K}` and its error
against `Q_d` first, rather than chasing convergence of individual continuum eigenvalues
or solving the symbolic even/mixed spectrum.

**What this is, precisely.** `cvmLimitApprox K G j := G (fixedRound (4^K) j)`
(`CvMLimitHatJointMeasurable.lean`) is a *dyadic finite-rank/Nystrom approximation*: it
samples `G` at the finitely many level-`K` net points `fixedNet d (4^K)` and extends by
nearest-neighbor rounding. **This is not an orthogonal Ritz projection** onto a
finite-dimensional subspace of eigenfunctions — it is a nearest-point (Voronoi-cell)
sampling operator, already packaged as an `Lp ℝ 2 μ`-valued map `cvmLimitApproxLp K`
(`CvMLimitApproxLp.lean`). Phase 3 (`CvMGalerkinDiagonalization.lean`) is what turns *this*
finite-rank object into a genuine weighted chi-square law via a finite Hermitian
diagonalization; nothing here claims optimality of the approximation, only that it is
*exact* as a finite quadratic form and *certifiably close* to `Q_d` (Phase 4).

**Route.** The level-`K` net partitions `CvMIndex d` into disjoint fibers
`S_{K,a} := {j : fixedRound (4^K) j = a}` for `a ∈ fixedNet d (4^K)`
(`measurableSet_fixedRound_eq`). Writing `cvmLimitApproxLp K G` as the `Lp`-sum of
`G(a) • 1_{S_{K,a}}` (`cvmLimitApproxCombine`, already built), the fibers' disjointness
makes the summands pairwise `L²`-orthogonal (`L2.real_inner_indicatorConstLp_one_indicatorConstLp_one`
vanishes on disjoint sets), so the squared `L²` norm is *exactly* the Pythagorean sum
`Σ_a G(a)² · ν_d(S_{K,a})` — no normalization of zero-weight cells is needed; they simply
contribute a zero term (and, after Phase 3's diagonalization, a zero eigenvalue).
-/
import Mathlib
import SteinGate.CvM.CvMLimitApproxLp

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **The Nystrom cell weight**: the `ν_d`-mass of the fiber of the level-`K` rounding map
over the net point `a`, i.e. `w_{K,a} = ν_d\{j : r_K(j) = a\}`. -/
noncomputable def cvmGalerkinWeight (K : ℕ) (a : CvMIndex d) : ℝ :=
  μ.real {j : CvMIndex d | fixedRound (4 ^ K) j = a}

theorem cvmGalerkinWeight_nonneg (K : ℕ) (a : CvMIndex d) : 0 ≤ cvmGalerkinWeight μ K a :=
  measureReal_nonneg

theorem cvmGalerkinWeight_le_one (K : ℕ) (a : CvMIndex d) : cvmGalerkinWeight μ K a ≤ 1 :=
  measureReal_le_one

/-- **The finite-rank (Nystrom) quadratic functional** at dyadic level `K`:
`Q_{d,K}(G) = Σ_{a ∈ J_K} w_{K,a} · G(a)²`. -/
noncomputable def cvmGalerkinQuadratic (K : ℕ) (G : CvMIndex d → ℝ) : ℝ :=
  ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
    cvmGalerkinWeight μ K (a : CvMIndex d) * G (a : CvMIndex d) ^ 2

theorem cvmGalerkinQuadratic_nonneg (K : ℕ) (G : CvMIndex d → ℝ) :
    0 ≤ cvmGalerkinQuadratic μ K G :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (cvmGalerkinWeight_nonneg μ K _) (sq_nonneg _))

/-- Pythagorean expansion, for an arbitrary sub-`Finset` `s` of the level-`K` net: the
squared `L²` norm of a finite sum of scalar multiples of pairwise-disjoint-support unit
indicators is the sum of the squared norms, since the fibers of `fixedRound (4^K)` over
distinct net points are disjoint. -/
private theorem norm_sq_sum_indicator_aux (K : ℕ)
    (c : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ)
    (s : Finset (fixedNet d (4 ^ K) : Finset (CvMIndex d))) :
    ‖∑ a ∈ s, c a • indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
        (measure_ne_top μ _) (1 : ℝ)‖ ^ 2
      = ∑ a ∈ s, c a ^ 2 * μ.real {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)} := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    set ea := indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
      (measure_ne_top μ _) (1 : ℝ) with headef
    set rest := ∑ b ∈ s, c b • indicatorConstLp 2
      (measurableSet_fixedRound_eq (4 ^ K) (b : CvMIndex d)) (measure_ne_top μ _) (1 : ℝ)
      with hrestdef
    have hdisj : ∀ b ∈ s, {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}
        ∩ {j : CvMIndex d | fixedRound (4 ^ K) j = (b : CvMIndex d)} = ∅ := by
      intro b hb
      ext j
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      exact ha (by rw [show a = b from Subtype.ext (h1 ▸ h2)]; exact hb)
    have hinner_zero : (⟪c a • ea, rest⟫_ℝ) = 0 := by
      rw [inner_smul_left, hrestdef, inner_sum]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro b hb
      rw [inner_smul_right, headef,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, hdisj b hb]
      simp
    have hnorm_a : ‖c a • ea‖ ^ 2
        = c a ^ 2 * μ.real {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)} := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq, headef,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Set.inter_self]
    rw [norm_add_sq_real, hinner_zero, mul_zero, add_zero, hnorm_a, ih]

/-- **`‖A_K(G)‖² = Q_{d,K}(G)` exactly.** The dyadic finite-rank approximant's squared
`L²(ν_d)` norm is exactly the finite-rank quadratic functional -- no approximation, no
normalization side condition. -/
theorem cvmLimitApproxLp_norm_sq_eq_galerkinQuadratic (K : ℕ) (G : CvMIndex d → ℝ) :
    ‖cvmLimitApproxLp μ K G‖ ^ 2 = cvmGalerkinQuadratic μ K G := by
  unfold cvmLimitApproxLp cvmLimitApproxCombine cvmGalerkinQuadratic cvmGalerkinWeight
  rw [norm_sq_sum_indicator_aux]
  exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)

theorem measurable_cvmGalerkinQuadratic (K : ℕ) :
    Measurable (cvmGalerkinQuadratic μ K) := by
  unfold cvmGalerkinQuadratic
  exact Finset.univ.measurable_sum (fun a _ =>
    measurable_const.mul ((measurable_pi_apply (a : CvMIndex d)).pow_const 2))

/-- **Integrability of `Q_{d,K}` under the KL limit law** `cvmLimitProcess d`. The finite
sum of `w_{K,a} · G(a)²` is integrable since each coordinate evaluation of the limit
process has finite second moment (`cvmLimitProcess_memLp_eval`). -/
theorem integrable_cvmGalerkinQuadratic {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ) :
    Integrable (cvmGalerkinQuadratic μ K) (cvmLimitProcess d) := by
  unfold cvmGalerkinQuadratic
  apply integrable_finsetSum
  intro a _
  exact ((cvmLimitProcess_memLp_eval (a : CvMIndex d)).integrable_sq).const_mul _

end SteinGate
