/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The fixed-coordinate modification identity: `cvmLimitHat G j = G j` a.e.

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (the
`prop:hilbert-clt` gap; `preprints/13_dependence_robust_cvm/lean_support_index.md`). This
file closes item 1 of the finite step-5 packaging plan (per review) toward `Lp`-valued
Gaussian element `G`: for `cvmLimitProcess d`-a.e. `G`, `cvmLimitHat G j = G j` for every
fixed `j`, i.e. the a.s. continuous modification `cvmLimitHat` (`CvMLimitHat.lean`) really
is a modification of the raw coordinate process, not a different object.

## Route

Neither Borel–Cantelli nor a summable-variance-series argument is needed (both were tried
in-session and abandoned in favor of the following, per review). `X_K(G) := G (fixedRound
(4^K) j)` converges to two different candidate limits **in measure**, and uniqueness of
limits in measure identifies them:

1. `X_K → (fun G ↦ G j)` in measure, via Chebyshev
   (`ProbabilityTheory.meas_ge_le_variance_div_sq`): `Var[X_K − (fun G ↦ G j)]` is
   independently bounded (not assumed integrable — `cvmLimitProcess_memLp_eval` supplies
   genuine `MemLp` certificates) by `cvmDistSq (fixedRound (4^K) j) j ≤ d / 4^K → 0`
   (`fixedRound_cvmDistSq_le`, `CvMFixedDyadicNet.lean`).
2. `X_K → (fun G ↦ cvmLimitHat G j)` in measure, via
   `MeasureTheory.tendstoInMeasure_of_tendsto_ae` applied to the *existing* a.s.
   convergence `tendsto_cvmLimitHat` (`CvMLimitHat.lean`) — a.s. convergence on a
   finite-measure space always implies convergence in measure.
3. `MeasureTheory.tendstoInMeasure_ae_unique` identifies the two limits a.e.

## What this closes

* `cvmLimitProcess_covariance_eval` — `Cov[G(j), G(l); cvmLimitProcess d] = CvMCov(j,l)`
  for any two indices, generalizing the single-coordinate marginal-law derivation via the
  `IsProjectiveLimit` + `multivariateGaussian` machinery
  (`GeneralDCvMProcessProjectiveFamily.lean`) to two coordinates at once
  (`covariance_map_fun`, `covariance_eval_multivariateGaussian`).
* `cvmCov_diff_le_cvmDistSq` — `CvMCov(j,j) + CvMCov(l,l) − 2·CvMCov(j,l) ≤ cvmDistSq(j,l)`,
  a `Var[Z] ≤ E[Z²]` argument at the kernel (`cvmP d`) level, with
  `Z := cvmInd j − cvmInd l`.
* `cvmLimitProcess_integral_eval` — `E[G(j)] = 0` (mean zero), via
  `ContinuousLinearMap.integral_comp_comm` applied to the coordinate-projection
  functional `EuclideanSpace.proj` and `integral_id_multivariateGaussian`.
* `cvmLimitProcess_map_eval` — the marginal law of each coordinate is
  `gaussianReal 0 (CvMCov j j)`, via `measurePreserving_eval_multivariateGaussian`.
* `cvmLimitProcess_memLp_eval` — each coordinate `ω ↦ ω j` is genuinely `MemLp 2` under
  `cvmLimitProcess d` (pulled back along the measure-preserving marginal map from
  `gaussianReal`'s own `IsGaussian.memLp_two_id`) — the independent certificate this
  file's Chebyshev step needs, sidestepping the "Lean's integral defaults to `0` for
  non-integrable functions" caveat.
* `cvmLimitProcess_variance_diff_le_cvmDistSq` — lifts `cvmCov_diff_le_cvmDistSq` from the
  kernel to the actual process: `Var[G(a) − G(j)] ≤ cvmDistSq(a,j)`.
* `cvmLimitProcess_tendstoInMeasure_eval` — step 1 above, in full: `TendstoInMeasure
  (cvmLimitProcess d) (fun K G ↦ G (fixedRound (4^K) j)) atTop (fun G ↦ G j)`.
* **`cvmLimitHat_eq_eval`** — the headline result, steps 2–3 combined with the above:
  `∀ᵐ G ∂(cvmLimitProcess d), cvmLimitHat G j = G j`.

## What remains open

Items 2–5 of the packaging plan: the second moment `E[cvmLimitHatMeas(G,j)²] = CvMCov(j,j)`
(nearly free from `cvmLimitProcess_covariance_eval j j` combined with this file's
modification identity — `cvmLimitHatMeas` and `cvmLimitHat` already agree a.e., per
`CvMLimitHatJointMeasurable.lean`'s `cvmLimitHatMeas_eq_cvmLimitHat`); the Tonelli identity
`E[Q(G)] = ∫ CvMCov(j,j) dμ(j) ≤ 1` (via an `ℝ≥0∞`-valued functional
`cvmLimitQENNReal G := ∫⁻ j, ENNReal.ofReal (cvmLimitHatMeas G j ^ 2) ∂μ`, avoiding any
integrability assumption before Tonelli is applied); the consequent
`∀ᵐ G, MemLp (cvmLimitHatMeas G) 2 μ`; and the total `cvmLimitHatLp` packaging (zero off
the a.e.-good event) with its a.e. coefficient identity. Only afterward should the
existing real-valued `cvmLimitQ` (`CvMLimitHatJointMeasurable.lean`) be identified with the
genuine squared `L²`-norm.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily
import SteinGate.CvM.CvMFixedDyadicNet
import SteinGate.CvM.CvMLimitHat

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {d : ℕ}

/-- The joint covariance of two coordinates of `cvmLimitProcess d` is exactly `CvMCov`,
generalizing the single-coordinate marginal-law derivation. -/
theorem cvmLimitProcess_covariance_eval (j l : CvMIndex d) :
    cov[fun ω : CvMIndex d → ℝ => ω j, fun ω : CvMIndex d → ℝ => ω l; cvmLimitProcess d]
      = CvMCov j l := by
  set I : Finset (CvMIndex d) := {j, l} with hI
  have hjI : j ∈ I := by simp [hI]
  have hlI : l ∈ I := by simp [hI]
  have hIproj := isProjectiveLimit_cvmLimitProcess d I
  have hcov1 :
      cov[fun x : I → ℝ => x ⟨j, hjI⟩, fun x : I → ℝ => x ⟨l, hlI⟩;
          (cvmLimitProcess d).map I.restrict] =
      cov[fun ω : CvMIndex d → ℝ => ω j, fun ω : CvMIndex d → ℝ => ω l; cvmLimitProcess d] :=
    covariance_map_fun (measurable_pi_apply _).aestronglyMeasurable
      (measurable_pi_apply _).aestronglyMeasurable
      (Finset.measurable_restrict I).aemeasurable
  rw [← hcov1, hIproj]
  unfold projectiveFamily
  have hcov2 :
      cov[fun x : I → ℝ => x ⟨j, hjI⟩, fun x : I → ℝ => x ⟨l, hlI⟩;
          (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)).map
            (MeasurableEquiv.toLp 2 (I → ℝ)).symm] =
      cov[fun x : EuclideanSpace ℝ I => x ⟨j, hjI⟩, fun x : EuclideanSpace ℝ I => x ⟨l, hlI⟩;
          multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)] :=
    covariance_map_fun (measurable_pi_apply _).aestronglyMeasurable
      (measurable_pi_apply _).aestronglyMeasurable
      (MeasurableEquiv.measurable _).aemeasurable
  rw [hcov2, covariance_eval_multivariateGaussian (covMatrix_posSemidef I)]
  unfold covMatrix
  simp

/-- Kernel-level bound: `Var[cvmInd j − cvmInd l] ≤ E[(cvmInd j − cvmInd l)²] = cvmDistSq
j l`, i.e. `CvMCov(j,j) + CvMCov(l,l) − 2·CvMCov(j,l) ≤ cvmDistSq(j,l)`. -/
theorem cvmCov_diff_le_cvmDistSq (j l : CvMIndex d) :
    CvMCov j j + CvMCov l l - 2 * CvMCov j l ≤ cvmDistSq j l := by
  have hZ : MemLp (fun a => cvmInd j a - cvmInd l a) 2 (cvmP d) :=
    (cvmInd_memLp j).sub (cvmInd_memLp l)
  have hvar : Var[fun a => cvmInd j a - cvmInd l a; cvmP d] ≤ cvmDistSq j l := by
    rw [variance_eq_sub hZ]
    unfold cvmDistSq
    have hsq : (cvmP d)[(fun a => cvmInd j a - cvmInd l a) ^ 2]
        = ∫ a, (cvmInd j a - cvmInd l a) ^ 2 ∂(cvmP d) := by
      congr 1
    rw [hsq]
    nlinarith [sq_nonneg ((cvmP d)[fun a => cvmInd j a - cvmInd l a])]
  have hveq : Var[fun a => cvmInd j a - cvmInd l a; cvmP d]
      = CvMCov j j - 2 * CvMCov j l + CvMCov l l := by
    rw [variance_fun_sub (cvmInd_memLp j) (cvmInd_memLp l)]
    have h1 : Var[cvmInd j; cvmP d] = CvMCov j j := by
      rw [← cvmInd_cov j j]; exact (covariance_self (cvmInd_meas j).aemeasurable).symm
    have h2 : Var[cvmInd l; cvmP d] = CvMCov l l := by
      rw [← cvmInd_cov l l]; exact (covariance_self (cvmInd_meas l).aemeasurable).symm
    rw [h1, h2, cvmInd_cov j l]
  rw [hveq] at hvar
  linarith

/-- Each coordinate of `cvmLimitProcess d` has mean zero. -/
theorem cvmLimitProcess_integral_eval (j : CvMIndex d) :
    ∫ ω : CvMIndex d → ℝ, ω j ∂(cvmLimitProcess d) = 0 := by
  set I : Finset (CvMIndex d) := {j} with hI
  have hjI : j ∈ I := by simp [hI]
  have hIproj := isProjectiveLimit_cvmLimitProcess d I
  have h1 : ∫ x : I → ℝ, x ⟨j, hjI⟩ ∂((cvmLimitProcess d).map I.restrict) =
      ∫ ω : CvMIndex d → ℝ, ω j ∂(cvmLimitProcess d) :=
    integral_map (Finset.measurable_restrict I).aemeasurable
      (measurable_pi_apply _).aestronglyMeasurable
  rw [← h1, hIproj]
  unfold projectiveFamily
  have h2 : ∫ x : I → ℝ, x ⟨j, hjI⟩
      ∂((multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)).map
        (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
      ∫ y : EuclideanSpace ℝ I, y ⟨j, hjI⟩
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)) :=
    integral_map (MeasurableEquiv.measurable _).aemeasurable
      (measurable_pi_apply _).aestronglyMeasurable
  rw [h2]
  have heval := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := I) ⟨j, hjI⟩)
      (IsGaussian.integrable_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix I)))
  simp only [EuclideanSpace.coe_proj, id_eq] at heval
  rw [heval, integral_id_multivariateGaussian]
  simp

/-- The marginal law of each coordinate of `cvmLimitProcess d` is `gaussianReal 0
(CvMCov j j)`. -/
theorem cvmLimitProcess_map_eval (j : CvMIndex d) :
    (cvmLimitProcess d).map (fun ω => ω j) = gaussianReal 0 (CvMCov j j).toNNReal := by
  have hI := isProjectiveLimit_cvmLimitProcess d ({j} : Finset (CvMIndex d))
  have heval : (fun ω : CvMIndex d → ℝ => ω j) =
      (fun x : ({j} : Finset (CvMIndex d)) → ℝ => x ⟨j, Finset.mem_singleton_self j⟩) ∘
        ({j} : Finset (CvMIndex d)).restrict := by
    funext ω; rfl
  have hmm := Measure.map_map (μ := cvmLimitProcess d)
      (g := fun x : ({j} : Finset (CvMIndex d)) → ℝ => x ⟨j, Finset.mem_singleton_self j⟩)
      (f := ({j} : Finset (CvMIndex d)).restrict)
      (by fun_prop) (Finset.measurable_restrict _)
  rw [heval, ← hmm, hI]
  unfold projectiveFamily
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun x : ({j} : Finset (CvMIndex d)) → ℝ => x ⟨j, Finset.mem_singleton_self j⟩) ∘
      (MeasurableEquiv.toLp 2 (({j} : Finset (CvMIndex d)) → ℝ)).symm
      = fun y : EuclideanSpace ℝ ({j} : Finset (CvMIndex d)) =>
          y ⟨j, Finset.mem_singleton_self j⟩ := rfl
  rw [hcomp]
  have hmp := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ({j} : Finset (CvMIndex d))))
      (covMatrix_posSemidef ({j} : Finset (CvMIndex d)))
      (i := (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset (CvMIndex d))))).map_eq
  rw [hmp]
  congr 1

/-- Each coordinate `ω ↦ ω j` is genuinely `MemLp 2` under `cvmLimitProcess d` — an
independent certificate, not assumed. -/
theorem cvmLimitProcess_memLp_eval (j : CvMIndex d) :
    MemLp (fun ω : CvMIndex d → ℝ => ω j) 2 (cvmLimitProcess d) := by
  have hiff := memLp_map_measure_iff (p := 2) (μ := cvmLimitProcess d)
    (f := fun ω : CvMIndex d → ℝ => ω j) (g := id) aestronglyMeasurable_id
    (measurable_pi_apply j).aemeasurable
  rw [show (id ∘ (fun ω : CvMIndex d → ℝ => ω j)) = (fun ω : CvMIndex d → ℝ => ω j) from rfl]
    at hiff
  apply hiff.mp
  rw [cvmLimitProcess_map_eval]
  exact IsGaussian.memLp_two_id

variable [Nonempty (CvMIndex d)]

/-- Lifts `cvmCov_diff_le_cvmDistSq` from the kernel to the process:
`Var[G(a) − G(j)] ≤ cvmDistSq(a,j)`. -/
theorem cvmLimitProcess_variance_diff_le_cvmDistSq (a j : CvMIndex d) :
    Var[fun ω : CvMIndex d → ℝ => ω a - ω j; cvmLimitProcess d] ≤ cvmDistSq a j := by
  rw [variance_fun_sub (cvmLimitProcess_memLp_eval a) (cvmLimitProcess_memLp_eval j),
    show Var[fun ω : CvMIndex d → ℝ => ω a; cvmLimitProcess d] = CvMCov a a from
      (covariance_self (measurable_pi_apply a).aemeasurable).symm.trans
        (cvmLimitProcess_covariance_eval a a),
    show Var[fun ω : CvMIndex d → ℝ => ω j; cvmLimitProcess d] = CvMCov j j from
      (covariance_self (measurable_pi_apply j).aemeasurable).symm.trans
        (cvmLimitProcess_covariance_eval j j),
    cvmLimitProcess_covariance_eval]
  linarith [cvmCov_diff_le_cvmDistSq a j]

/-- **Step 1**: `X_K(G) := G (fixedRound (4^K) j)` converges to `fun G ↦ G j` in measure,
via Chebyshev's inequality applied to the independently-certified variance bound
`cvmLimitProcess_variance_diff_le_cvmDistSq` and the mesh bound
`fixedRound_cvmDistSq_le`. -/
theorem cvmLimitProcess_tendstoInMeasure_eval (j : CvMIndex d) :
    TendstoInMeasure (cvmLimitProcess d)
      (fun (K : ℕ) (G : CvMIndex d → ℝ) => G (fixedRound (4 ^ K) j)) atTop (fun G => G j) := by
  apply tendstoInMeasure_of_ne_top
  intro ε hε hεtop
  set c : ℝ := ε.toReal with hc
  have hcpos : 0 < c := by
    rw [hc]; exact ENNReal.toReal_pos hε.ne' hεtop
  have hbound : ∀ K : ℕ, (cvmLimitProcess d)
      {G : CvMIndex d → ℝ | ε ≤ edist (G (fixedRound (4 ^ K) j)) (G j)}
      ≤ ENNReal.ofReal
        (Var[fun G : CvMIndex d → ℝ => G (fixedRound (4 ^ K) j) - G j; cvmLimitProcess d]
          / c ^ 2) := by
    intro K
    have hmean0 : (cvmLimitProcess d)[fun ω : CvMIndex d → ℝ => ω (fixedRound (4 ^ K) j) - ω j]
        = 0 := by
      rw [integral_sub ((cvmLimitProcess_memLp_eval _).integrable (by norm_num))
        ((cvmLimitProcess_memLp_eval _).integrable (by norm_num)), cvmLimitProcess_integral_eval,
        cvmLimitProcess_integral_eval]
      ring
    have hcheb := meas_ge_le_variance_div_sq
      ((cvmLimitProcess_memLp_eval (fixedRound (4 ^ K) j)).sub (cvmLimitProcess_memLp_eval j))
      hcpos
    simp only [Pi.sub_apply] at hcheb
    simp only [hmean0, sub_zero] at hcheb
    refine le_trans (le_of_eq ?_) hcheb
    congr 1
    ext G
    simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq, hc]
    exact ENNReal.le_ofReal_iff_toReal_le hεtop (abs_nonneg _)
  have hvarK : ∀ K : ℕ,
      Var[fun G : CvMIndex d → ℝ => G (fixedRound (4 ^ K) j) - G j; cvmLimitProcess d]
        ≤ (d : ℝ) / 4 ^ K := by
    intro K
    calc Var[fun G : CvMIndex d → ℝ => G (fixedRound (4 ^ K) j) - G j; cvmLimitProcess d]
        ≤ cvmDistSq (fixedRound (4 ^ K) j) j :=
          cvmLimitProcess_variance_diff_le_cvmDistSq (fixedRound (4 ^ K) j) j
      _ = cvmDistSq j (fixedRound (4 ^ K) j) := cvmDistSq_comm _ _
      _ ≤ (d : ℝ) / 4 ^ K := by
          have := fixedRound_cvmDistSq_le (d := d) (by positivity : (0:ℕ) < 4 ^ K) j
          push_cast at this
          exact this
  have hratio_tendsto : Tendsto (fun K : ℕ => (d : ℝ) / 4 ^ K / c ^ 2) atTop (𝓝 0) := by
    have h4 : Tendsto (fun K : ℕ => (4 : ℝ)⁻¹ ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun K : ℕ => (d : ℝ) / 4 ^ K / c ^ 2)
        = fun K : ℕ => ((d : ℝ) / c ^ 2) * (4 : ℝ)⁻¹ ^ K := by
      funext K
      rw [inv_pow]
      field_simp
    rw [heq]
    simpa using h4.const_mul ((d : ℝ) / c ^ 2)
  have hvarratio : Tendsto (fun K : ℕ =>
      (Var[fun G : CvMIndex d → ℝ => G (fixedRound (4 ^ K) j) - G j; cvmLimitProcess d]) / c ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun K => div_nonneg (variance_nonneg _ _) (by positivity))
      (fun K => by gcongr; exact hvarK K) hratio_tendsto
  have hofReal_tendsto : Tendsto (fun K : ℕ => ENNReal.ofReal
      (Var[fun G : CvMIndex d → ℝ => G (fixedRound (4 ^ K) j) - G j; cvmLimitProcess d] / c ^ 2))
      atTop (𝓝 0) := by
    have hthis := (ENNReal.continuous_ofReal.tendsto 0).comp hvarratio
    rw [ENNReal.ofReal_zero] at hthis
    exact (tendsto_congr (fun K => rfl)).mp hthis
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal_tendsto
    (fun _ => zero_le) hbound

/-- **Item 1: the fixed-coordinate modification identity.** `cvmLimitHat G j = G j` for
`cvmLimitProcess d`-a.e. `G`. Two different limits of the same sequence
`K ↦ G (fixedRound (4^K) j)` — convergence in measure to `G j` (Chebyshev, no
integrability caveat: the variance bound is independently certified via
`cvmLimitProcess_memLp_eval`) and convergence in measure to `cvmLimitHat G j` (from the
existing a.s. convergence `tendsto_cvmLimitHat`) — are a.e. equal by uniqueness of limits
in measure. -/
theorem cvmLimitHat_eq_eval {hd : 1 ≤ d} (j : CvMIndex d) :
    ∀ᵐ G ∂(cvmLimitProcess d), cvmLimitHat G j = G j := by
  have h1 : TendstoInMeasure (cvmLimitProcess d)
      (fun (K : ℕ) (G : CvMIndex d → ℝ) => G (fixedRound (4 ^ K) j)) atTop
      (fun G => cvmLimitHat G j) :=
    tendstoInMeasure_of_tendsto_ae
      (fun K => (measurable_pi_apply (fixedRound (4 ^ K) j)).aestronglyMeasurable)
      ((tendsto_cvmLimitHat hd).mono (fun G h => h j))
  have h2 := cvmLimitProcess_tendstoInMeasure_eval j
  filter_upwards [tendstoInMeasure_ae_unique h2 h1] with G hG
  exact hG.symm

end SteinGate
