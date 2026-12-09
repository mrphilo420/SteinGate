/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The exact finite-statistic quadratic identity: `n·ω̄²_{n,d} = ‖cvmRawPathLp‖²_{L²}`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, the raw-statistic
half of item 7 ("reach the statistic"). Connects the finite-`n` empirical
statistic `omegaBarSqD` (`GeneralDCvM.lean`, defined by direct integration over the unit
cube) to the raw process `cvmRawPath` (`CvMRawProcess.lean`) packaged as an `L²
(cvmIndexMeasure d)` element — the object the KL/Gaussian machinery this session built is
actually stated for.

**This is not the `O(n²)` computing-formula problem** (`GeneralDCvM.lean`'s deliberately
deferred warning): no expansion of `(edf - cornerCdf)²`, no Fubini-through-`Measure.pi`
one-dimensional integral evaluation, and no KL-basis projection are needed. The quadratic
identity only has to recognize the *same* squared discrepancy under two equivalent cube
parameterizations — the raw process is *by definition* built from the same
`cvmInd`/`cornerCdf` ingredients `cvmAtCorner` integrates.

## Route

1. **`cubeCoe`, `measurePreserving_cubeCoe`, `integral_cubeCoe`** — the *only* genuine
   measure-bookkeeping step, and it is generic (does not inspect the integrand): the
   canonical `(Fin d → Set.Icc 0 1) → (Fin d → ℝ)` coercion pushes `volume` (the
   registered `unitInterval`/`Subtype.measureSpace` measure, lifted coordinatewise via
   `measurePreserving_pi`) to `volume.restrict (unitCube d)`, using the one-coordinate fact
   `map_comap_subtype_coe measurableSet_Icc` and `unitCube_restrict_eq_pi`.
2. **`sum_cvmInd_eq_card_filter`** — `∑ᵢ cvmInd j (Xᵢ) = #{i : Xᵢ ≼_c x}`, via
   `Finset.sum_boole` and unfolding `cvmInd`/`edf`.
3. **`cvmRawProcess_sq_eq`** — the pointwise squared identity `cvmRawProcess(n,j,X)² =
   n·(F_{n,c}(x) - F_c(x))²`, via `∑ᵢ(Iᵢ - F_c) = n(F_{n,c} - F_c)` and `(√n⁻¹)² = n⁻¹`.
4. **`cvmRawPath_memLp`, `cvmRawPathLp`, `cvmRawPathLp_coeFn`** — package the raw path as an
   honest `Lp ℝ 2 (cvmIndexMeasure d)` element, mirroring `CvMKLSummabilityFull.lean`'s
   `cvmFeatureLp` construction exactly (measurability from `measurable_cvmRawPath`,
   boundedness from the finite sum of `cvmFeature_abs_le_one`-bounded features).
5. **`integral_cvmRawProcess_sq_eq_n_mul_omegaBarSqD`**, **`n_mul_omegaBarSqD_eq_cvmRawPathLp_norm_sq`**
   — integrate the pointwise identity over corners × cube points (`integral_prod`,
   `cornerMeasure_integral_eq`, `card_corner`, `integral_cubeCoe`) to get the function-level
   statement, then transfer to the packaged `Lp` norm via the standard
   `‖·‖² = ∫(·)²` identity. The integrand itself is never touched beyond substitution.

## What this closes

* **`n_mul_omegaBarSqD_eq_cvmRawPathLp_norm_sq`** — **the headline result**:
  `n·ω̄²_{n,d}(X) = ‖cvmRawPathLp n X‖²_{L²(cvmIndexMeasure d)}`.

## What remains open

The limit-side degenerate-anchor audit for raw outer weak convergence, the grid/clipping
three-limit argument (`CvMQuadraticLimit.lean`), and combining with the weighted
chi-square identity are separate, not-yet-started steps.
-/
import Mathlib
import SteinGate.CvM.CvMRawProcess
import SteinGate.CvM.CvMCoreMeasure
import SteinGate.CvM.CvMEigenTensorGeneralD
import SteinGate.CvM.CvMCovOperatorPositive

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter SteinGate

/-! ## Step 1: bridge the two cube representations -/

/-- **The canonical `(Fin d → Set.Icc 0 1) → (Fin d → ℝ)` identification.** -/
def cubeCoe {d : ℕ} (a : Fin d → Set.Icc (0 : ℝ) 1) : Fin d → ℝ := fun k => (a k : ℝ)

/-- **`cubeCoe` pushes `volume` forward to `volume.restrict (unitCube d)`.** The only
genuine measure-bookkeeping step: lift the one-coordinate subtype-coercion
measure-preserving fact (`map_comap_subtype_coe`, the fact behind `integral_subtype`)
coordinatewise via `measurePreserving_pi`, then rewrite along `unitCube_restrict_eq_pi`. -/
theorem measurePreserving_cubeCoe (d : ℕ) :
    MeasurePreserving (cubeCoe (d := d)) volume (volume.restrict (unitCube d)) := by
  rw [unitCube_restrict_eq_pi]
  exact measurePreserving_pi (fun _ : Fin d => (volume : Measure (Set.Icc (0 : ℝ) 1)))
    (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    (fun _ => ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Icc volume⟩)

/-- **The corresponding integral identity.** -/
theorem integral_cubeCoe (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) :
    ∫ a, f (cubeCoe a) = ∫ x in unitCube d, f x := by
  rw [← (measurePreserving_cubeCoe d).map_eq]
  exact (integral_map (measurePreserving_cubeCoe d).measurable.aemeasurable
    hf.aestronglyMeasurable).symm

/-! ## Step 2: relate EDF counts to `cvmInd` -/

/-- **The EDF count, as a sum of `cvmInd`.** -/
theorem sum_cvmInd_eq_card_filter {d n : ℕ} (j : CvMIndex d) (X : Fin n → Fin d → ℝ) :
    ∑ i, cvmInd j (X i) = ((Finset.univ.filter (fun i => cornerLe j.1 (X i) j.pt)).card : ℝ) := by
  unfold cvmInd
  exact Finset.sum_boole _ _

/-! ## Step 3: the pointwise squared identity -/

/-- **`cvmRawProcess(n,j,X)² = n·(F_{n,c}(x) - F_c(x))²`.** -/
theorem cvmRawProcess_sq_eq {d n : ℕ} (j : CvMIndex d) (X : Fin n → Fin d → ℝ) :
    cvmRawProcess n j X ^ 2 = (n : ℝ) * (edf j.1 X j.pt - cornerCdf j.1 j.pt) ^ 2 := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [cvmRawProcess]
  · have hsum : ∑ i, (cvmInd j (X i) - cornerCdf j.1 j.pt) =
        (n : ℝ) * (edf j.1 X j.pt - cornerCdf j.1 j.pt) := by
      rw [Finset.sum_sub_distrib, sum_cvmInd_eq_card_filter, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      unfold edf
      have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
    unfold cvmRawProcess
    rw [hsum, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), mul_pow]
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp

/-! ## Step 4: package the raw path in `L²` -/

/-- **`cvmRawPath n X` is in `L²(cvmIndexMeasure d)`.** Bounded by `√n`: measurability from
`measurable_cvmRawPath`, boundedness from the finite sum of `cvmFeature_abs_le_one`-bounded
features. -/
theorem measurable_cvmRawProcess_apply {d : ℕ} (n : ℕ) (X : Fin n → Fin d → ℝ) :
    Measurable (fun j : CvMIndex d => cvmRawProcess n j X) := by
  unfold cvmRawProcess
  refine measurable_const.mul
    (Finset.measurable_sum Finset.univ
      (f := fun (i : Fin n) (j : CvMIndex d) => cvmInd j (X i) - cornerCdf j.1 j.pt)
      fun i _ => Measurable.sub ?_ ?_)
  · exact measurable_cvmInd_joint.comp (measurable_const.prodMk measurable_id)
  · exact measurable_cornerCdf_apply

theorem cvmRawPath_memLp {d : ℕ} (n : ℕ) (X : Fin n → Fin d → ℝ) :
    MemLp (cvmRawPath n X) 2 (cvmIndexMeasure d) := by
  refine MemLp.of_bound (measurable_cvmRawProcess_apply n X).aestronglyMeasurable (Real.sqrt n)
    (Filter.Eventually.of_forall fun j => ?_)
  rw [Real.norm_eq_abs]
  show |cvmRawProcess n j X| ≤ Real.sqrt n
  unfold cvmRawProcess
  have hbound : |Real.sqrt (n : ℝ)⁻¹ * ∑ i, (cvmInd j (X i) - cornerCdf j.1 j.pt)| ≤
      Real.sqrt (n : ℝ)⁻¹ * (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
      (Real.sqrt_nonneg _)
    calc ∑ i : Fin n, |cvmInd j (X i) - cornerCdf j.1 j.pt|
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => cvmFeature_abs_le_one j (X i))
      _ = (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine hbound.trans (le_of_eq ?_)
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn]
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc Real.sqrt (n : ℝ)⁻¹ * (n : ℝ)
        = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) := by rw [Real.sqrt_inv]
      _ = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Real.mul_self_sqrt hnpos.le]
      _ = Real.sqrt (n : ℝ) := by field_simp

/-- **The raw path, as an honest `Lp` element.** -/
noncomputable def cvmRawPathLp {d : ℕ} (n : ℕ) (X : Fin n → Fin d → ℝ) :
    Lp ℝ (2 : ENNReal) (cvmIndexMeasure d) :=
  (cvmRawPath_memLp n X).toLp

theorem cvmRawPathLp_coeFn {d : ℕ} (n : ℕ) (X : Fin n → Fin d → ℝ) :
    (cvmRawPathLp n X : CvMIndex d → ℝ) =ᵐ[cvmIndexMeasure d] cvmRawPath n X :=
  (cvmRawPath_memLp n X).coeFn_toLp

/-! ## Step 5: integrate over corners and cube points -/

/-- **Measurability of `cornerLe c a` in its second (evaluation-point) argument**, for a fixed
sample `a` — the reverse of `cornerLe_indicator_measurable`'s fixed-`pt`/varying-`a` convention,
needed here because `edf` fixes the samples and varies the evaluation point. -/
theorem measurableSet_cornerLe_snd {d : ℕ} (c : Corner d) (a : Fin d → ℝ) :
    MeasurableSet {x : Fin d → ℝ | cornerLe c a x} := by
  have heq : {x : Fin d → ℝ | cornerLe c a x}
      = Set.pi Set.univ (fun k => if c k then Set.Iic (a k) else Set.Ici (a k)) := by
    ext x
    unfold cornerLe
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h k
      have hk := h k
      by_cases hck : c k
      · simpa [hck, Set.mem_Iic] using hk
      · simpa [hck, Set.mem_Ici] using hk
    · intro h k
      have hk := h k
      by_cases hck : c k
      · simpa [hck, Set.mem_Iic] using hk
      · simpa [hck, Set.mem_Ici] using hk
  rw [heq]
  refine MeasurableSet.pi Set.countable_univ (fun k _ => ?_)
  by_cases hck : c k
  · simp only [hck, ite_true]; exact measurableSet_Iic
  · simp only [hck, ite_false]; exact measurableSet_Ici

/-- **`edf c X` is measurable as a function of the (unrestricted) evaluation point.** -/
theorem measurable_edf {d n : ℕ} (c : Corner d) (X : Fin n → Fin d → ℝ) :
    Measurable (fun x : Fin d → ℝ => edf c X x) := by
  unfold edf
  have hcard : Measurable (fun x : Fin d → ℝ =>
      ((Finset.univ.filter (fun i => cornerLe c (X i) x)).card : ℝ)) := by
    have hrw : ∀ x : Fin d → ℝ, ((Finset.univ.filter (fun i => cornerLe c (X i) x)).card : ℝ) =
        ∑ i : Fin n, (if cornerLe c (X i) x then (1 : ℝ) else 0) := fun x => by
      rw [Finset.sum_boole]
    simp_rw [hrw]
    exact Finset.univ.measurable_sum (fun i _ =>
      Measurable.ite (measurableSet_cornerLe_snd c (X i)) measurable_const measurable_const)
  exact hcard.div_const _

/-- **`cornerCdf c` is measurable as a function of the (unrestricted) evaluation point.** -/
theorem measurable_cornerCdf {d : ℕ} (c : Corner d) :
    Measurable (fun x : Fin d → ℝ => cornerCdf c x) := by
  unfold cornerCdf
  refine Finset.univ.measurable_prod (fun k _ => ?_)
  by_cases hck : c k
  · simp only [hck, ite_true]; exact measurable_const.sub (measurable_pi_apply k)
  · simp only [hck, ite_false]; exact measurable_pi_apply k

/-- **The function-level quadratic identity.** -/
theorem integral_cvmRawProcess_sq_eq_n_mul_omegaBarSqD {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    ∫ j, cvmRawProcess n j X ^ 2 ∂(cvmIndexMeasure d) = (n : ℝ) * omegaBarSqD X := by
  have hmemLp := cvmRawPath_memLp n X
  have hint : Integrable (fun j : CvMIndex d => cvmRawProcess n j X ^ 2) (cvmIndexMeasure d) :=
    hmemLp.integrable_sq
  have hint' : Integrable (fun p : Corner d × (Fin d → Set.Icc (0 : ℝ) 1) =>
      cvmRawProcess n p X ^ 2) ((cornerMeasure d).prod volume) := hint
  rw [show (∫ j, cvmRawProcess n j X ^ 2 ∂(cvmIndexMeasure d)) =
      ∫ p : Corner d × (Fin d → Set.Icc (0 : ℝ) 1), cvmRawProcess n p X ^ 2 ∂
        ((cornerMeasure d).prod volume) from rfl,
    integral_prod _ hint']
  have hstep : ∀ c : Corner d, ∫ a, cvmRawProcess n (c, a) X ^ 2 ∂volume =
      (n : ℝ) * cvmAtCorner c X := by
    intro c
    have hf : Measurable (fun x : Fin d → ℝ => (edf c X x - cornerCdf c x) ^ 2) :=
      ((measurable_edf c X).sub (measurable_cornerCdf c)).pow_const 2
    have heq : (fun a : Fin d → Set.Icc (0 : ℝ) 1 => cvmRawProcess n (c, a) X ^ 2) =
        fun a => (n : ℝ) * (edf c X (cubeCoe a) - cornerCdf c (cubeCoe a)) ^ 2 := by
      funext a
      exact cvmRawProcess_sq_eq (c, a) X
    rw [heq, integral_const_mul, integral_cubeCoe d _ hf]
    rfl
  rw [show (fun c : Corner d => ∫ a, cvmRawProcess n (c, a) X ^ 2 ∂volume) =
      fun c => (n : ℝ) * cvmAtCorner c X from funext hstep]
  rw [integral_const_mul, cornerMeasure_integral_eq, card_corner]
  unfold omegaBarSqD zimmermanAvg
  push_cast
  ring

/-- **The headline result: `n·ω̄²_{n,d} = ‖cvmRawPathLp‖²_{L²}`.** -/
theorem n_mul_omegaBarSqD_eq_cvmRawPathLp_norm_sq {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    (n : ℝ) * omegaBarSqD X = ‖cvmRawPathLp n X‖ ^ 2 := by
  rw [← integral_cvmRawProcess_sq_eq_n_mul_omegaBarSqD]
  have hnormsq : ‖cvmRawPathLp n X‖ ^ 2 = ∫ j, (cvmRawPathLp n X j : ℝ) ^ 2 ∂(cvmIndexMeasure d) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun j => ?_)
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  rw [hnormsq]
  refine integral_congr_ae ?_
  filter_upwards [cvmRawPathLp_coeFn n X] with j hj
  rw [hj]
  rfl

end SteinGate
