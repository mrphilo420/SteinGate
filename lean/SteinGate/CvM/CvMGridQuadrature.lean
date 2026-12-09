/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Grid quadrature: the fixed dyadic net as an exact cubature rule for `cvmIndexMeasure d`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, WP4's grid/clip-refinement
limit — infrastructure layer 1 of 2 (before `CvMQuadraticLimit.lean`'s assembly).

**Route.** Rather than computing cube-cell volumes explicitly, define the grid weight at a
net point `a ∈ fixedNet d m` as the measure of its own rounding fiber:
`w_m(a) = ν_d {j : fixedRound m j = a}` (`cvmGridWeight`). Since `fixedRound m` always lands
in `fixedNet d m` (`fixedRound_mem_fixedNet`), these fibers partition `CvMIndex d` exactly, so
`w_m` is a genuine probability weighting (`cvmGridWeight_sum_eq_one`) and the pushforward
integral of any function through the rounding is *exactly* the finite weighted sum
(`cvmClippedIntegral_round_eq_clippedQuadraticFunctional`) — no approximation, an identity.

The deterministic grid bound (`cvmClippedIntegral_grid_error_le`) is new but short: clipping
is `1`-Lipschitz, so `clipTo M` squared is `2M`-Lipschitz
(`|clipTo M x ^ 2 - clipTo M y ^ 2| ≤ 2M|x - y|`, reusing `clipTo_lipschitz`), giving
`|∫ clip_M(f)² dν_d − Q_{m,M}(f)| ≤ 2M·η` whenever `sup_j |f j - f (fixedRound m j)| ≤ η` —
sharper than the ledger's original `2Mη + η²` guess, and with **no** `‖f‖∞ ≤ M` hypothesis
needed on either side.
-/
import Mathlib
import SteinGate.CvM.CvMFixedDyadicNet
import SteinGate.CvM.CvMLimitHatJointMeasurable
import SteinGate.CvM.CvMRadonPushforward
import SteinGate.CvM.CvMEigenTensorGeneralD

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter

variable {d : ℕ}

/-! ## The grid weight -/

/-- **The grid weight at a net point**: the `ν_d`-measure of its own `fixedRound m` fiber. -/
noncomputable def cvmGridWeight (m : ℕ) (a : CvMIndex d) : ℝ :=
  ((cvmIndexMeasure d) {j : CvMIndex d | fixedRound m j = a}).toReal

theorem cvmGridWeight_nonneg (m : ℕ) (a : CvMIndex d) : 0 ≤ cvmGridWeight m a :=
  ENNReal.toReal_nonneg

/-- **The fibers over `fixedNet d m` partition `CvMIndex d`** (every point rounds into the
net, `fixedRound_mem_fixedNet`), so the grid weights sum to `1`. -/
theorem cvmGridWeight_sum_eq_one (m : ℕ) :
    ∑ a ∈ fixedNet d m, cvmGridWeight m a = 1 := by
  unfold cvmGridWeight
  have hdisj : (↑(fixedNet d m) : Set (CvMIndex d)).PairwiseDisjoint
      (fun a => {j : CvMIndex d | fixedRound m j = a}) := by
    intro a _ b _ hab
    simp only [Function.onFun, Set.disjoint_left, Set.mem_ofPred_eq]
    intro j haj hbj
    exact hab (haj.symm.trans hbj)
  have hUnion : (⋃ a ∈ fixedNet d m, {j : CvMIndex d | fixedRound m j = a}) = Set.univ := by
    ext j
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fixedRound m j, fixedRound_mem_fixedNet m j, rfl⟩
  have hmeas := measure_biUnion_finset (μ := cvmIndexMeasure d) hdisj
    (fun a _ => measurableSet_fixedRound_eq m a)
  rw [hUnion, measure_univ] at hmeas
  have htoreal : (∑ a ∈ fixedNet d m,
      (cvmIndexMeasure d) {j : CvMIndex d | fixedRound m j = a}).toReal
      = ∑ a ∈ fixedNet d m, ((cvmIndexMeasure d) {j : CvMIndex d | fixedRound m j = a}).toReal :=
    ENNReal.toReal_sum (fun a _ => measure_ne_top _ _)
  rw [← htoreal, ← hmeas]
  simp

/-! ## The quadrature identity -/

/-- **The finite-partition pointwise decomposition**: the (clipped, squared) pullback along
`fixedRound m` is exactly a sum of indicator functions over the net's rounding fibers. -/
private theorem clipTo_sq_round_eq_sum_indicator (m : ℕ) (M : ℝ) (f : CvMIndex d → ℝ)
    (j : CvMIndex d) :
    (clipTo M (f (fixedRound m j))) ^ 2
      = ∑ a ∈ fixedNet d m,
          ({j' : CvMIndex d | fixedRound m j' = a}.indicator
            (fun _ => (clipTo M (f a)) ^ 2) j) := by
  rw [Finset.sum_eq_single (fixedRound m j)]
  · exact (Set.indicator_of_mem rfl (fun _ : CvMIndex d => (clipTo M (f (fixedRound m j))) ^ 2)).symm
  · intro a _ hne
    rw [Set.indicator_of_notMem (fun (h : fixedRound m j = a) => hne h.symm)]
  · exact fun hnotmem => absurd (fixedRound_mem_fixedNet m j) hnotmem

/-- **The exact cubature identity**: the `ν_d`-integral of the clipped square pulled back
through `fixedRound m` equals the finite weighted sum `Q_{m,M}(f) =
`clippedQuadraticFunctional (fixedNet d m) (cvmGridWeight m) M f`. No approximation — an
identity, since `fixedRound m`'s fibers over `fixedNet d m` partition `CvMIndex d` exactly. -/
theorem cvmClippedIntegral_round_eq_clippedQuadraticFunctional (m : ℕ) (M : ℝ)
    (f : CvMIndex d → ℝ) :
    ∫ j, (clipTo M (f (fixedRound m j))) ^ 2 ∂(cvmIndexMeasure d)
      = clippedQuadraticFunctional (fixedNet d m) (cvmGridWeight m) M f := by
  unfold clippedQuadraticFunctional cvmGridWeight
  simp_rw [clipTo_sq_round_eq_sum_indicator m M f]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_indicator_const _ (measurableSet_fixedRound_eq m a)]
    simp [Measure.real, smul_eq_mul]
  · intro a _
    exact (integrable_const ((clipTo M (f a)) ^ 2)).indicator (measurableSet_fixedRound_eq m a)

/-! ## The deterministic grid error bound -/

/-- **`clipTo M` squared is `2M`-Lipschitz.** -/
theorem abs_clipTo_sq_sub_le {M : ℝ} (hM : 0 ≤ M) (x y : ℝ) :
    |clipTo M x ^ 2 - clipTo M y ^ 2| ≤ 2 * M * |x - y| := by
  have hrw : clipTo M x ^ 2 - clipTo M y ^ 2
      = (clipTo M x - clipTo M y) * (clipTo M x + clipTo M y) := by ring
  rw [hrw, abs_mul]
  have hadd : |clipTo M x + clipTo M y| ≤ 2 * M :=
    calc |clipTo M x + clipTo M y| ≤ |clipTo M x| + |clipTo M y| := abs_add_le _ _
      _ ≤ M + M := add_le_add (abs_clipTo_le hM x) (abs_clipTo_le hM y)
      _ = 2 * M := by ring
  calc |clipTo M x - clipTo M y| * |clipTo M x + clipTo M y|
      ≤ |x - y| * (2 * M) := mul_le_mul (clipTo_lipschitz M x y) hadd (abs_nonneg _) (abs_nonneg _)
    _ = 2 * M * |x - y| := by ring

/-- **The deterministic grid error bound**: if `f`'s oscillation across the level-`m`
rounding is uniformly at most `η`, the clipped `ν_d`-integral and its grid quadrature agree
up to `2Mη` — sharper than the ledger's original `2Mη + η²` guess, and unconditionally (no
`‖f‖∞ ≤ M` hypothesis on either side). -/
theorem cvmClippedIntegral_grid_error_le (m : ℕ) (M η : ℝ) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (f : CvMIndex d → ℝ) (hf : Measurable f)
    (hosc : ∀ j, |f j - f (fixedRound m j)| ≤ η) :
    |∫ j, (clipTo M (f j)) ^ 2 ∂(cvmIndexMeasure d)
        - clippedQuadraticFunctional (fixedNet d m) (cvmGridWeight m) M f| ≤ 2 * M * η := by
  rw [← cvmClippedIntegral_round_eq_clippedQuadraticFunctional]
  have hclip_cont : Continuous (clipTo M) := by unfold clipTo; fun_prop
  have hmeas1 : Measurable (fun j : CvMIndex d => (clipTo M (f j)) ^ 2) :=
    (hclip_cont.measurable.comp hf).pow_const 2
  have hmeas2 : Measurable (fun j : CvMIndex d => (clipTo M (f (fixedRound m j))) ^ 2) :=
    (hclip_cont.measurable.comp (hf.comp (measurable_fixedRound m))).pow_const 2
  have hf1 : Integrable (fun j => (clipTo M (f j)) ^ 2) (cvmIndexMeasure d) :=
    (MemLp.of_bound (p := 2) hmeas1.aestronglyMeasurable
      (M ^ 2) (Filter.Eventually.of_forall (fun j => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (clipTo M (f j))]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_clipTo_le hM (f j)) 2))).integrable (by norm_num)
  have hf2 : Integrable (fun j => (clipTo M (f (fixedRound m j))) ^ 2) (cvmIndexMeasure d) :=
    (MemLp.of_bound (p := 2) hmeas2.aestronglyMeasurable
      (M ^ 2) (Filter.Eventually.of_forall (fun j => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
          ← sq_abs (clipTo M (f (fixedRound m j)))]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_clipTo_le hM (f (fixedRound m j))) 2))).integrable
      (by norm_num)
  rw [← integral_sub hf1 hf2]
  calc |∫ j, ((clipTo M (f j)) ^ 2 - (clipTo M (f (fixedRound m j))) ^ 2) ∂(cvmIndexMeasure d)|
      = ‖∫ j, ((clipTo M (f j)) ^ 2 - (clipTo M (f (fixedRound m j))) ^ 2) ∂(cvmIndexMeasure d)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ j, ‖(clipTo M (f j)) ^ 2 - (clipTo M (f (fixedRound m j))) ^ 2‖ ∂(cvmIndexMeasure d) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _j : CvMIndex d, 2 * M * η ∂(cvmIndexMeasure d) := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun j => abs_nonneg _))
          (integrable_const _)
        filter_upwards with j
        exact (abs_clipTo_sq_sub_le hM (f j) (f (fixedRound m j))).trans
          (by have := hosc j; nlinarith)
    _ = 2 * M * η := by rw [integral_const]; simp

end SteinGate
