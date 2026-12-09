/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The local cgf bound for the CvM empirical-process increment

Connects the general Bernstein-chaining machinery (`lean/SteinGate/BernsteinMaximal.lean`,
`lean/SteinGate/BennettLocalCgf.lean`) to paper #11's actual object: for `j, l : CvMIndex d`,
the increment of the finite-`n` normalized empirical CvM process,
`X_n(j) − X_n(l) = n^{-1/2}·∑ᵢ ((cvmInd j (Xᵢ) − cvmInd l (Xᵢ)) − (cornerCdf j − cornerCdf
l))`, is a normalized iid sum of centered terms bounded by `2`, so
`local_cgf_bound_of_iid_bounded_centered_sum` applies directly, giving a genuinely
variance-scaled — `CvMCov j j − 2·CvMCov j l + CvMCov l l` — local quadratic cgf bound,
uniformly in `n`. This is the concrete "local CGF instance" `evidence_map.md` (Part Q)
flagged as still needed before `expected_max_bernstein` can be applied to the real process.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily
import SteinGate.CvM.BennettLocalCgf
import SteinGate.CvM.BernsteinMaximal

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Filter SteinGate
open SteinGate
open scoped ENNReal

/-- The centered per-sample increment between two corner-indicators: `(cvmInd j a − cvmInd
    l a) − (cornerCdf j.1 j.pt − cornerCdf l.1 l.pt)`, i.e. `cvmInd j − cvmInd l` recentered
    to have mean `0`. -/
noncomputable def cvmIncrement {d : ℕ} (j l : CvMIndex d) (a : Fin d → ℝ) : ℝ :=
  (cvmInd j a - cvmInd l a) - (cornerCdf j.1 j.pt - cornerCdf l.1 l.pt)

lemma cvmIncrement_meas {d : ℕ} (j l : CvMIndex d) : Measurable (cvmIncrement j l) :=
  ((cvmInd_meas j).sub (cvmInd_meas l)).sub_const _

/-- `cornerCdf c pt ∈ [0,1]` for `pt` in the unit cube — needed to bound `cvmIncrement`. -/
private lemma cornerCdf_mem_Icc {d : ℕ} (c : Corner d) (pt : Fin d → ℝ)
    (hpt : ∀ k, pt k ∈ Set.Icc (0 : ℝ) 1) : cornerCdf c pt ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cornerCdf
  constructor
  · apply Finset.prod_nonneg
    intro k _
    split_ifs with h
    · linarith [(hpt k).2]
    · linarith [(hpt k).1]
  · apply Finset.prod_le_one₀
    · intro k _; split_ifs with h
      · linarith [(hpt k).2]
      · linarith [(hpt k).1]
    · intro k _; split_ifs with h
      · linarith [(hpt k).1]
      · linarith [(hpt k).2]

/-- **`cvmIncrement` is bounded by `2`.** -/
theorem cvmIncrement_bounded {d : ℕ} (j l : CvMIndex d) (a : Fin d → ℝ) :
    |cvmIncrement j l a| ≤ 2 := by
  unfold cvmIncrement
  have h1 : |cvmInd j a - cvmInd l a| ≤ 1 := by
    rcases cvmInd_bdd j a with hj | hj <;> rcases cvmInd_bdd l a with hl | hl <;>
      simp [hj, hl]
  have h2 : |cornerCdf j.1 j.pt - cornerCdf l.1 l.pt| ≤ 1 := by
    have hj := cornerCdf_mem_Icc j.1 j.pt j.pt_mem
    have hl := cornerCdf_mem_Icc l.1 l.pt l.pt_mem
    rw [abs_le]; constructor <;> linarith [hj.1, hj.2, hl.1, hl.2]
  calc |(cvmInd j a - cvmInd l a) - (cornerCdf j.1 j.pt - cornerCdf l.1 l.pt)|
      ≤ |cvmInd j a - cvmInd l a| + |cornerCdf j.1 j.pt - cornerCdf l.1 l.pt| := abs_sub _ _
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

/-- **`cvmIncrement` is centered.** -/
theorem cvmIncrement_mean {d : ℕ} (j l : CvMIndex d) :
    (cvmP d)[cvmIncrement j l] = 0 := by
  have hj_int : Integrable (cvmInd j) (cvmP d) := (cvmInd_memLp j).integrable (by norm_num)
  have hl_int : Integrable (cvmInd l) (cvmP d) := (cvmInd_memLp l).integrable (by norm_num)
  have heq : cvmIncrement j l
      = (cvmInd j - cvmInd l) - (fun _ => cornerCdf j.1 j.pt - cornerCdf l.1 l.pt) := by
    funext a; simp only [cvmIncrement, Pi.sub_apply]
  rw [heq, integral_sub' (hj_int.sub hl_int) (integrable_const _), integral_sub' hj_int hl_int,
    cvmInd_mean j, cvmInd_mean l, integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]

/-- **`E[cvmIncrement²] = CvMCov j j − 2·CvMCov j l + CvMCov l l`.** The variance of the
    corner-indicator difference, matching `Var(cvmInd j − cvmInd l)` by bilinearity of
    covariance (`variance_fun_sub`) — the moment fact that lets
    `local_cgf_bound_of_iid_bounded_centered_sum` consume Part O's already-established
    `CvMCov` kernel directly as the local cgf bound's variance parameter. -/
theorem cvmIncrement_sq_mean {d : ℕ} (j l : CvMIndex d) :
    (cvmP d)[fun a => (cvmIncrement j l a) ^ 2] = CvMCov j j - 2 * CvMCov j l + CvMCov l l := by
  have hj_int : Integrable (cvmInd j) (cvmP d) := (cvmInd_memLp j).integrable (by norm_num)
  have hl_int : Integrable (cvmInd l) (cvmP d) := (cvmInd_memLp l).integrable (by norm_num)
  have heq : cvmIncrement j l
      = (cvmInd j - cvmInd l) - (fun _ => cornerCdf j.1 j.pt - cornerCdf l.1 l.pt) := by
    funext a; simp only [cvmIncrement, Pi.sub_apply]
  have hmean : (cvmP d)[cvmInd j - cvmInd l] = cornerCdf j.1 j.pt - cornerCdf l.1 l.pt := by
    rw [integral_sub' hj_int hl_int, cvmInd_mean j, cvmInd_mean l]
  have hvareq : Var[cvmInd j - cvmInd l; cvmP d]
      = (cvmP d)[fun a => (cvmIncrement j l a) ^ 2] := by
    rw [variance_eq_integral ((cvmInd_meas j).sub (cvmInd_meas l)).aemeasurable, hmean, heq]
    simp [Pi.sub_apply]
  rw [← hvareq, variance_sub (cvmInd_memLp j) (cvmInd_memLp l), cvmInd_cov j l]
  have hVarjj : Var[cvmInd j; cvmP d] = CvMCov j j := by
    rw [← covariance_self (cvmInd_meas j).aemeasurable]; exact cvmInd_cov j j
  have hVarll : Var[cvmInd l; cvmP d] = CvMCov l l := by
    rw [← covariance_self (cvmInd_meas l).aemeasurable]; exact cvmInd_cov l l
  rw [hVarjj, hVarll]

/-- The `n`-fold product sample space for `n` iid draws from `cvmP d` (Uniform on the unit
    cube), used to state the finite-`n` empirical CvM process increment. -/
noncomputable def cvmSampleMeasure (d n : ℕ) : Measure (Fin n → (Fin d → ℝ)) :=
  Measure.pi (fun _ : Fin n => cvmP d)

instance cvmSampleMeasure_isProbabilityMeasure (d n : ℕ) :
    IsProbabilityMeasure (cvmSampleMeasure d n) := by
  unfold cvmSampleMeasure; infer_instance

/-- **The local CGF instance**: the normalized finite-`n` empirical CvM process increment
    `X_n(j) − X_n(l) = n^{-1/2}·∑ᵢ (cvmIncrement j l (Xᵢ))` (for `X₁,…,Xₙ` iid `cvmP d`)
    satisfies the local quadratic cgf bound `cgf(·) t ≤ t²·(CvMCov j j − 2·CvMCov j l +
    CvMCov l l)` for `|t| ≤ 1/2` — variance-scaled by the actual limit covariance kernel from
    Part O, uniformly in `n`. This connects `local_cgf_bound_of_iid_bounded_centered_sum`
    (`BennettLocalCgf.lean`) to paper #11's real process via `iIndepFun_pi` (independence of
    coordinate projections under a product measure) and `integral_comp_eval` (pushing the
    mean/variance computation on `cvmP d` back through the product). -/
theorem cvmIncrement_local_cgf_bound {d : ℕ} (j l : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : |t| ≤ (2 : ℝ)⁻¹) :
    cgf (fun ω : Fin n → (Fin d → ℝ) => (n : ℝ)⁻¹.sqrt * ∑ i, cvmIncrement j l (ω i))
        (cvmSampleMeasure d n) t
      ≤ t ^ 2 * (CvMCov j j - 2 * CvMCov j l + CvMCov l l) := by
  have hmeas : ∀ i : Fin n, AEMeasurable (fun ω : Fin n → (Fin d → ℝ) => cvmIncrement j l (ω i))
      (cvmSampleMeasure d n) :=
    fun i => ((cvmIncrement_meas j l).comp (measurable_pi_apply i)).aemeasurable
  have hindep : iIndepFun (fun i (ω : Fin n → (Fin d → ℝ)) => cvmIncrement j l (ω i))
      (cvmSampleMeasure d n) :=
    iIndepFun_pi (μ := fun _ : Fin n => cvmP d) (X := fun _ : Fin n => cvmIncrement j l)
      (fun _ => (cvmIncrement_meas j l).aemeasurable)
  have hbound : ∀ i : Fin n, ∀ᵐ ω ∂(cvmSampleMeasure d n), |cvmIncrement j l (ω i)| ≤ 2 :=
    fun i => Filter.Eventually.of_forall (fun ω => cvmIncrement_bounded j l (ω i))
  have hcenter : ∀ i : Fin n, ∫ ω, cvmIncrement j l (ω i) ∂(cvmSampleMeasure d n) = 0 := by
    intro i
    rw [cvmSampleMeasure, integral_comp_eval (cvmIncrement_meas j l).aestronglyMeasurable,
      cvmIncrement_mean]
  have hvar : ∀ i : Fin n, ∫ ω, (cvmIncrement j l (ω i)) ^ 2 ∂(cvmSampleMeasure d n)
      = CvMCov j j - 2 * CvMCov j l + CvMCov l l := by
    intro i
    rw [cvmSampleMeasure,
      integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i)
        (f := fun a => (cvmIncrement j l a) ^ 2)
        ((cvmIncrement_meas j l).pow_const 2).aestronglyMeasurable,
      cvmIncrement_sq_mean]
  exact local_cgf_bound_of_iid_bounded_centered_sum hn (by norm_num) hmeas hindep hbound hcenter
    hvar ht

/-- **The `√n`-widened local cgf bound.** Same as `cvmIncrement_local_cgf_bound`, but built on
`local_cgf_bound_of_iid_bounded_centered_sum_widened` instead — valid on the much wider domain
`|t| ≤ √n/2` rather than the `n`-independent `|t| ≤ 1/2`. This is the mechanism
`OPEN_OBLIGATIONS.md` Obligation #11 identifies as the Lean-level counterpart of Ossiander
(1987)'s `n`-dependent chaining-depth truncation `k_n`: a maximal inequality built on this
domain lets chaining go to a level `K(n)` that grows with `n` rather than forcing `K → ∞` for
fixed `n` (which diverges — see `CvMChainingPerLevelBound.lean`). -/
theorem cvmIncrement_local_cgf_bound_widened {d : ℕ} (j l : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : |t| ≤ (n : ℝ).sqrt * (2 : ℝ)⁻¹) :
    cgf (fun ω : Fin n → (Fin d → ℝ) => (n : ℝ)⁻¹.sqrt * ∑ i, cvmIncrement j l (ω i))
        (cvmSampleMeasure d n) t
      ≤ t ^ 2 * (CvMCov j j - 2 * CvMCov j l + CvMCov l l) := by
  have hmeas : ∀ i : Fin n, AEMeasurable (fun ω : Fin n → (Fin d → ℝ) => cvmIncrement j l (ω i))
      (cvmSampleMeasure d n) :=
    fun i => ((cvmIncrement_meas j l).comp (measurable_pi_apply i)).aemeasurable
  have hindep : iIndepFun (fun i (ω : Fin n → (Fin d → ℝ)) => cvmIncrement j l (ω i))
      (cvmSampleMeasure d n) :=
    iIndepFun_pi (μ := fun _ : Fin n => cvmP d) (X := fun _ : Fin n => cvmIncrement j l)
      (fun _ => (cvmIncrement_meas j l).aemeasurable)
  have hbound : ∀ i : Fin n, ∀ᵐ ω ∂(cvmSampleMeasure d n), |cvmIncrement j l (ω i)| ≤ 2 :=
    fun i => Filter.Eventually.of_forall (fun ω => cvmIncrement_bounded j l (ω i))
  have hcenter : ∀ i : Fin n, ∫ ω, cvmIncrement j l (ω i) ∂(cvmSampleMeasure d n) = 0 := by
    intro i
    rw [cvmSampleMeasure, integral_comp_eval (cvmIncrement_meas j l).aestronglyMeasurable,
      cvmIncrement_mean]
  have hvar : ∀ i : Fin n, ∫ ω, (cvmIncrement j l (ω i)) ^ 2 ∂(cvmSampleMeasure d n)
      = CvMCov j j - 2 * CvMCov j l + CvMCov l l := by
    intro i
    rw [cvmSampleMeasure,
      integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i)
        (f := fun a => (cvmIncrement j l a) ^ 2)
        ((cvmIncrement_meas j l).pow_const 2).aestronglyMeasurable,
      cvmIncrement_sq_mean]
  exact local_cgf_bound_of_iid_bounded_centered_sum_widened hn (by norm_num) hmeas hindep hbound
    hcenter hvar ht

/-- The `n`-fold empirical-process increment relative to a fixed base point `l0`, as a
    function of `j` — the object a single dyadic-chaining level's maximal inequality is
    taken over. -/
noncomputable def cvmProcessRel {d : ℕ} (l0 : CvMIndex d) (n : ℕ) (j : CvMIndex d)
    (ω : Fin n → (Fin d → ℝ)) : ℝ :=
  (n : ℝ)⁻¹.sqrt * ∑ i, cvmIncrement j l0 (ω i)

lemma cvmProcessRel_meas {d : ℕ} (l0 : CvMIndex d) (n : ℕ) (j : CvMIndex d) :
    Measurable (cvmProcessRel l0 n j) :=
  (measurable_const.mul (Finset.univ.measurable_sum
    (fun i _ => (cvmIncrement_meas j l0).comp (measurable_pi_apply i))))

lemma cvmProcessRel_bounded {d : ℕ} (l0 : CvMIndex d) (n : ℕ) (j : CvMIndex d)
    (ω : Fin n → (Fin d → ℝ)) :
    cvmProcessRel l0 n j ω ∈ Set.Icc (-(2 * (n : ℝ).sqrt)) (2 * (n : ℝ).sqrt) := by
  unfold cvmProcessRel
  have hsum : |∑ i, cvmIncrement j l0 (ω i)| ≤ 2 * n := by
    calc |∑ i, cvmIncrement j l0 (ω i)| ≤ ∑ i, |cvmIncrement j l0 (ω i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum (fun i _ => cvmIncrement_bounded j l0 (ω i))
      _ = 2 * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hn_sqrt_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹.sqrt := Real.sqrt_nonneg _
  rw [Set.mem_Icc, ← abs_le]
  calc |(n : ℝ)⁻¹.sqrt * ∑ i, cvmIncrement j l0 (ω i)|
      = (n : ℝ)⁻¹.sqrt * |∑ i, cvmIncrement j l0 (ω i)| := by
        rw [abs_mul, abs_of_nonneg hn_sqrt_nonneg]
    _ ≤ (n : ℝ)⁻¹.sqrt * (2 * n) := by gcongr
    _ = 2 * ((n : ℝ)⁻¹.sqrt * n) := by ring
    _ = 2 * (n : ℝ).sqrt := by
        rcases Nat.eq_zero_or_pos n with hn0 | hn0
        · simp [hn0]
        · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn0
          congr 1
          rw [show (n : ℝ)⁻¹.sqrt * n = (n : ℝ)⁻¹.sqrt * (n : ℝ).sqrt * (n : ℝ).sqrt from by
                rw [mul_assoc, Real.mul_self_sqrt hn_pos.le],
            ← Real.sqrt_mul (by positivity), inv_mul_cancel₀ hn_pos.ne', Real.sqrt_one, one_mul]

/-- **A single dyadic-chaining level, Bernstein-based**: for a finite set `S` of corner-
    indices and a fixed base point `l0`, the expected maximum of the normalized process
    increments `X_n(j) − X_n(l0)` over `j ∈ S` obeys the classical two-regime Bernstein
    rate. This is exactly the shape `dudley_chaining_bound_core` produces for ONE net level
    (`(dn.nets K).sup' (fun u => X u ω − X t₀ ω)`) — the base case of chaining, not yet the
    full multi-level telescoping sum, which needs a metric + `DyadicNets` structure on
    `CvMIndex d` that does not exist yet (see `evidence_map.md` Part S). The variance
    non-degeneracy hypothesis `hv_pos` is assumed rather than derived. It is **false as
    stated**: two constant indicators at `pt = 0` (one full box, one null box) give zero
    variance with `S.card = 2` (`CvMBernsteinNondegeneracy.lean`, `hv_pos_false`). The
    corrected sufficient condition is `hv_pos_of_exists_variance_pos`: some `j ∈ S` has
    positive centred variance. The hypothesis has no consumer in the current capstones. -/
theorem cvmProcessRel_max_bernstein {d : ℕ} (l0 : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (CvMIndex d)} (hS : S.Nonempty) (hS_card : 2 ≤ S.card)
    (hv_pos : 0 < S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0)) :
    ∫ ω, S.sup' hS (fun j => cvmProcessRel l0 n j ω) ∂(cvmSampleMeasure d n) ≤
      2 * Real.sqrt (S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0)
          * Real.log S.card)
        + 4 * Real.log S.card := by
  set vmax : ℝ := S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) with hvmax_def
  have hX_meas : ∀ j ∈ S, Measurable (cvmProcessRel l0 n j) := fun j _ => cvmProcessRel_meas l0 n j
  have hX_int_basic : ∀ j ∈ S, Integrable (cvmProcessRel l0 n j) (cvmSampleMeasure d n) :=
    fun j _ => Integrable.of_mem_Icc _ _ (hX_meas j (by assumption)).aemeasurable
      (Filter.Eventually.of_forall (cvmProcessRel_bounded l0 n j))
  have hX_cgf : ∀ j ∈ S, ∀ t : ℝ, |t| ≤ (2 * 1 * 1)⁻¹ →
      cgf (cvmProcessRel l0 n j) (cvmSampleMeasure d n) t ≤ 1 * t ^ 2 * vmax := by
    intro j hj t ht
    have ht' : |t| ≤ (2 : ℝ)⁻¹ := by norm_num at ht ⊢; linarith
    have hbase := cvmIncrement_local_cgf_bound j l0 hn ht'
    have hle : CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0 ≤ vmax :=
      Finset.le_sup' (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) hj
    have : t ^ 2 * (CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) ≤ t ^ 2 * vmax := by
      gcongr
    calc cgf (cvmProcessRel l0 n j) (cvmSampleMeasure d n) t
        = cgf (fun ω => (n : ℝ)⁻¹.sqrt * ∑ i, cvmIncrement j l0 (ω i)) (cvmSampleMeasure d n) t :=
          rfl
      _ ≤ t ^ 2 * (CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) := hbase
      _ ≤ t ^ 2 * vmax := this
      _ = 1 * t ^ 2 * vmax := by ring
  have hX_int_exp : ∀ j ∈ S, ∀ t : ℝ, |t| ≤ (2 * 1 * 1)⁻¹ →
      Integrable (fun ω => Real.exp (t * cvmProcessRel l0 n j ω)) (cvmSampleMeasure d n) :=
    fun j _ t _ => integrable_exp_mul_of_mem_Icc (cvmProcessRel_meas l0 n j).aemeasurable
      (Filter.Eventually.of_forall (cvmProcessRel_bounded l0 n j))
  have := expected_max_bernstein (μ := cvmSampleMeasure d n) (X := cvmProcessRel l0 n)
    (C := 1) (v := vmax) (b := 1) one_pos hv_pos one_pos hS hS_card hX_meas hX_int_basic hX_cgf
    hX_int_exp
  simpa using this

end SteinGate
