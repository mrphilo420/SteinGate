/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The generic covariance-operator identity `E[⟪Ĝ,f⟫⟪Ĝ,g⟫] = ⟪T_d f, g⟫`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the
Gaussian-KL-coordinates step (item 6b of `GeneralDCvMLedgerPlan.tex`). This file closes
6b: the covariance identity for the Gaussian KL coordinates
(`CvMLimitHatKLCoord.lean`), via the **direct Fubini route** rather than a finite-dyadic
approximation (the latter would need an additional, unestablished kernel-continuity /
Riemann-sum argument connecting point-evaluated covariances to cell-averaged ones — see
the discussion this file's development replaced).

## Route

Mirrors the two-Fubini-swap pattern already used to prove `cvmCovOperator`'s positivity
(`CvMCovOperatorPositive.lean`) and self-adjointness (`CvMCovOperatorSelfAdjoint.lean`),
but with one essential difference: those proofs dominate their double integrals by a
*deterministic* pointwise bound (`|cvmInd j a − cornerCdf j.1 j.pt| ≤ 1`). No such bound
exists for `cvmLimitHatMeas(ω,j)` — it is a genuine (unbounded) Gaussian value. The
domination here is instead **Cauchy–Schwarz on `Ω`** for each *fixed* `(j,l)`:
`E_ω|cvmLimitHatMeas(ω,j)·cvmLimitHatMeas(ω,l)| ≤ √(CvMCov(j,j))·√(CvMCov(l,l)) ≤ 1`
(`abs_integral_mul_le_sqrt_mul_sqrt`, `lean/SteinGate/CvMIndependence/
VarianceScaledMixingCovariance.lean`), then integrated against `|f(j)g(l)|` over `μ.prod
μ` (finite, Cauchy–Schwarz again, since `f, g ∈ L²(μ)` and `μ` is a probability measure).
The two-step domination (pointwise-in-`ω` for fixed `(j,l)`, then pointwise-in-`(j,l)`
after integrating out `ω`) is exactly what `integrable_prod_iff` is built to consume,
with the index pair `(j,l)` as the *outer* variable and `ω` as the *inner* one.

Throughout, the `cvmLimitHatLp` coefficient identity is only an a.e. equality
(`cvmLimitHatLp_coeFn_ae`), so every expansion below stays inside `integral_congr_ae` /
`filter_upwards` rather than seeking a pointwise identity.

## What this closes

* **`cvmLimitHatMeas_memLp_eval`** — for fixed `j`, `ω ↦ cvmLimitHatMeas ω j` is `MemLp 2`
  under `cvmLimitProcess d` (transported from `cvmLimitProcess_memLp_eval j` along the a.e.
  identity `cvmLimitHatMeas ω j = ω j`).
* **`integrable_abs_cvmLimitHatMeas_mul`** — for fixed `j, l`, `ω ↦ |cvmLimitHatMeas(ω,j)·
  cvmLimitHatMeas(ω,l)|` is integrable (`2|xy| ≤ x²+y²` domination against the two `MemLp
  2` facts above).
* **`integral_abs_cvmLimitHatMeas_mul_le_one`** — `E_ω|cvmLimitHatMeas(ω,j)·
  cvmLimitHatMeas(ω,l)| ≤ 1`, via `abs_integral_mul_le_sqrt_mul_sqrt` and `CvMCov_abs_le_one`.
* **`integrable_cvmLimitHatMeas_prod_mul`** — the joint-integrability lemma the Fubini swap
  needs, for arbitrary `f, g : Lp ℝ 2 μ`, isolated on its own as the hard step.
* **`cvmLimitHatCoord_cov_eq_inner`** — **the generic covariance-operator identity**:
  `E[⟪Ĝ,f⟫·⟪Ĝ,g⟫] = ⟪cvmCovOperator μ f, g⟫`, for arbitrary `f, g : Lp ℝ 2 μ`.
* **`cvmLimitHatKLCoord_cov_eq`** — the eigenvector specialization: `E[Z_m·Z_n] =
  eigVal μ m · δ_{mn}` (raw, unnormalized `Z_p := cvmLimitHatKLCoord μ p`), via the
  eigen-relation `eigVec_eigenvector_eq` and orthonormality `eigVec_orthonormal`.

## What remains open

Joint Gaussianity of `(Z_m)_m`, via `GaussianL2Limit.lean`'s scalar closure lemma applied
direction-by-direction to `⟪Ĝ, Σᵢ tᵢ eᵢ⟫` (a finite linear combination of eigenvectors,
hence a single scalar coordinate this file's machinery already covers) and the
Cramér–Wold device (`lean/SteinGate/LatticeCLT/CramerWold.lean`) to assemble the joint law from
all one-dimensional projections. Normalization and independence of the `Z_m` follow
mechanically from this covariance identity once that is done.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatKLCoord
import SteinGate.CvM.CvMCovOperatorSelfAdjoint
import SteinGate.CvM.VarianceScaledMixingCovariance

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

noncomputable local instance : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)

local instance : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩

/-- **Fixed-coordinate `MemLp 2`.** `ω ↦ cvmLimitHatMeas ω j` is `MemLp 2` under
`cvmLimitProcess d`, transported from `cvmLimitProcess_memLp_eval j` along the a.e.
identity `cvmLimitHatMeas ω j = ω j`. -/
theorem cvmLimitHatMeas_memLp_eval {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (j : CvMIndex d) :
    MemLp (fun ω : CvMIndex d → ℝ => cvmLimitHatMeas ω j) 2 (cvmLimitProcess d) := by
  have hae : (fun ω : CvMIndex d → ℝ => cvmLimitHatMeas ω j) =ᵐ[cvmLimitProcess d]
      fun ω => ω j := by
    filter_upwards [cvmLimitHatMeas_eq_cvmLimitHat (hd := hd), cvmLimitHat_eq_eval (hd := hd) j]
      with ω h1 h2
    rw [h1 j, h2]
  exact MemLp.ae_eq hae.symm (cvmLimitProcess_memLp_eval j)

/-- **Fixed-`j` measurability in `ω`.** `ω ↦ cvmLimitHatMeas ω j` is measurable, for fixed
`j` — the *other* currying of `cvmLimitHatMeas`'s joint measurability from
`cvmLimitHatMeas_measurable_eval` (which fixes `ω`, not `j`). Each dyadic approximant
`cvmLimitApprox K ω j = ω (fixedRound (4^K) j)` is a single coordinate evaluation at a
*fixed* point once `j, K` are fixed, so no finite-range expansion or `Measurable.comp`
currying is needed at all. -/
theorem measurable_eval_cvmLimitHatMeas (j : CvMIndex d) :
    Measurable (fun ω : CvMIndex d → ℝ => cvmLimitHatMeas ω j) := by
  unfold cvmLimitHatMeas
  exact Measurable.limsup (fun K => measurable_pi_apply (fixedRound (4 ^ K) j))

/-- **Fixed-`(j,l)` product integrability.** `ω ↦ |cvmLimitHatMeas(ω,j)·
cvmLimitHatMeas(ω,l)|` is integrable — `2|xy| ≤ x²+y²` domination against the two
squares, each integrable by `cvmLimitHatMeas_memLp_eval`. -/
theorem integrable_abs_cvmLimitHatMeas_mul {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (j l : CvMIndex d) :
    Integrable (fun ω : CvMIndex d → ℝ => |cvmLimitHatMeas ω j * cvmLimitHatMeas ω l|)
      (cvmLimitProcess d) := by
  have hj2 : Integrable (fun ω : CvMIndex d → ℝ => cvmLimitHatMeas ω j ^ 2) (cvmLimitProcess d) :=
    (cvmLimitHatMeas_memLp_eval (hd := hd) j).integrable_sq
  have hl2 : Integrable (fun ω : CvMIndex d → ℝ => cvmLimitHatMeas ω l ^ 2) (cvmLimitProcess d) :=
    (cvmLimitHatMeas_memLp_eval (hd := hd) l).integrable_sq
  have hmeas : AEStronglyMeasurable
      (fun ω : CvMIndex d → ℝ => |cvmLimitHatMeas ω j * cvmLimitHatMeas ω l|)
      (cvmLimitProcess d) :=
    (continuous_abs.measurable.comp
      ((measurable_eval_cvmLimitHatMeas j).mul (measurable_eval_cvmLimitHatMeas l))
      ).aestronglyMeasurable
  refine ((hj2.add hl2).const_mul (2⁻¹ : ℝ)).mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
  have hbound : 2 * |cvmLimitHatMeas ω j * cvmLimitHatMeas ω l| ≤
      cvmLimitHatMeas ω j ^ 2 + cvmLimitHatMeas ω l ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|cvmLimitHatMeas ω j| - |cvmLimitHatMeas ω l|),
      sq_abs (cvmLimitHatMeas ω j), sq_abs (cvmLimitHatMeas ω l)]
  simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
  linarith

/-- **The key expectation bound.** `E_ω|cvmLimitHatMeas(ω,j)·cvmLimitHatMeas(ω,l)| ≤ 1`, via
Cauchy–Schwarz (`abs_integral_mul_le_sqrt_mul_sqrt`) and the deterministic kernel bound
`CvMCov_abs_le_one`. -/
theorem integral_abs_cvmLimitHatMeas_mul_le_one {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (j l : CvMIndex d) :
    ∫ ω : CvMIndex d → ℝ, |cvmLimitHatMeas ω j * cvmLimitHatMeas ω l| ∂(cvmLimitProcess d) ≤ 1 := by
  have hj2 : Integrable (fun ω : CvMIndex d → ℝ => |cvmLimitHatMeas ω j| ^ 2) (cvmLimitProcess d) := by
    simpa [sq_abs] using (cvmLimitHatMeas_memLp_eval (hd := hd) j).integrable_sq
  have hl2 : Integrable (fun ω : CvMIndex d → ℝ => |cvmLimitHatMeas ω l| ^ 2) (cvmLimitProcess d) := by
    simpa [sq_abs] using (cvmLimitHatMeas_memLp_eval (hd := hd) l).integrable_sq
  have hjl : Integrable (fun ω : CvMIndex d → ℝ => |cvmLimitHatMeas ω j| * |cvmLimitHatMeas ω l|)
      (cvmLimitProcess d) := by
    simpa [abs_mul] using integrable_abs_cvmLimitHatMeas_mul (hd := hd) j l
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ := cvmLimitProcess d)
    (X := fun ω => |cvmLimitHatMeas ω j|) (Y := fun ω => |cvmLimitHatMeas ω l|) hj2 hl2 hjl
  have hnonneg : 0 ≤ ∫ ω, |cvmLimitHatMeas ω j| * |cvmLimitHatMeas ω l| ∂(cvmLimitProcess d) :=
    integral_nonneg (fun ω => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [abs_of_nonneg hnonneg] at hcs
  have heq : (fun ω : CvMIndex d → ℝ => |cvmLimitHatMeas ω j * cvmLimitHatMeas ω l|)
      = fun ω => |cvmLimitHatMeas ω j| * |cvmLimitHatMeas ω l| := by
    funext ω; rw [abs_mul]
  rw [heq]
  have hj1 : CvMCov j j ≤ 1 := (abs_le.mp (CvMCov_abs_le_one j j)).2
  have hl1 : CvMCov l l ≤ 1 := (abs_le.mp (CvMCov_abs_le_one l l)).2
  have hj0 : (0:ℝ) ≤ CvMCov j j := by
    have hcov := cvmLimitProcess_covariance_eval j j
    rw [covariance_self (measurable_pi_apply j).aemeasurable] at hcov
    rw [← hcov]; exact variance_nonneg _ _
  have hl0 : (0:ℝ) ≤ CvMCov l l := by
    have hcov := cvmLimitProcess_covariance_eval l l
    rw [covariance_self (measurable_pi_apply l).aemeasurable] at hcov
    rw [← hcov]; exact variance_nonneg _ _
  calc ∫ ω, |cvmLimitHatMeas ω j| * |cvmLimitHatMeas ω l| ∂(cvmLimitProcess d)
      ≤ Real.sqrt (∫ ω, |cvmLimitHatMeas ω j| ^ 2 ∂(cvmLimitProcess d)) *
        Real.sqrt (∫ ω, |cvmLimitHatMeas ω l| ^ 2 ∂(cvmLimitProcess d)) := hcs
    _ = Real.sqrt (CvMCov j j) * Real.sqrt (CvMCov l l) := by
        simp only [sq_abs]
        rw [cvmLimitHatMeas_sq_integral (hd := hd) j, cvmLimitHatMeas_sq_integral (hd := hd) l]
    _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
        mul_le_mul (Real.sqrt_le_sqrt hj1) (Real.sqrt_le_sqrt hl1)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 := by simp

/-- **Fixed-`(j,l)` genuine (non-abs) integrability.** `ω ↦ cvmLimitHatMeas(ω,j)·
cvmLimitHatMeas(ω,l)` is integrable, transferred from `integrable_abs_cvmLimitHatMeas_mul`
via `‖x‖ = |x|` on `ℝ`. -/
theorem integrable_cvmLimitHatMeas_mul {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (j l : CvMIndex d) :
    Integrable (fun ω : CvMIndex d → ℝ => cvmLimitHatMeas ω j * cvmLimitHatMeas ω l)
      (cvmLimitProcess d) := by
  refine (integrable_abs_cvmLimitHatMeas_mul (hd := hd) j l).mono'
    ((measurable_eval_cvmLimitHatMeas j).mul (measurable_eval_cvmLimitHatMeas l)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]

/-- Finite-range measurability of the level-`K` approximant at the *first* index
component of a nested product `q = (p, ω)`, `p : CvMIndex d × CvMIndex d`. Built directly
from the finite-range expansion (mirroring `measurable_cvmLimitApprox_uncurry`'s own
proof), *not* by composing that already-built lemma through `Measurable.comp`/
`Measurable.prodMk` — the latter route triggers the same deterministic `whnf`
elaboration timeout documented in `CvMLimitHatMemLp.lean`. -/
theorem measurable_cvmLimitApprox_uncurry_fst (K : ℕ) :
    Measurable (fun q : (CvMIndex d × CvMIndex d) × (CvMIndex d → ℝ) =>
      cvmLimitApprox K q.2 q.1.1) := by
  simp_rw [cvmLimitApprox_eq_sum]
  refine Finset.measurable_sum _ (fun a _ => ?_)
  apply Measurable.ite
  · exact (measurableSet_fixedRound_eq (4 ^ K) a).preimage (measurable_fst.comp measurable_fst)
  · exact (measurable_pi_apply a).comp measurable_snd
  · exact measurable_const

/-- The same, at the *second* index component. -/
theorem measurable_cvmLimitApprox_uncurry_snd (K : ℕ) :
    Measurable (fun q : (CvMIndex d × CvMIndex d) × (CvMIndex d → ℝ) =>
      cvmLimitApprox K q.2 q.1.2) := by
  simp_rw [cvmLimitApprox_eq_sum]
  refine Finset.measurable_sum _ (fun a _ => ?_)
  apply Measurable.ite
  · exact (measurableSet_fixedRound_eq (4 ^ K) a).preimage (measurable_snd.comp measurable_fst)
  · exact (measurable_pi_apply a).comp measurable_snd
  · exact measurable_const

/-- Joint measurability of `cvmLimitHatMeas` at the first index component of a nested
product, via `Measurable.limsup` on `measurable_cvmLimitApprox_uncurry_fst`. -/
theorem measurable_cvmLimitHatMeas_uncurry_fst :
    Measurable (fun q : (CvMIndex d × CvMIndex d) × (CvMIndex d → ℝ) =>
      cvmLimitHatMeas q.2 q.1.1) :=
  Measurable.limsup measurable_cvmLimitApprox_uncurry_fst

/-- The same, at the second index component. -/
theorem measurable_cvmLimitHatMeas_uncurry_snd :
    Measurable (fun q : (CvMIndex d × CvMIndex d) × (CvMIndex d → ℝ) =>
      cvmLimitHatMeas q.2 q.1.2) :=
  Measurable.limsup measurable_cvmLimitApprox_uncurry_snd

/-- **The joint-integrability lemma the Fubini swap needs.** For arbitrary `u, v : Lp ℝ 2
μ`, the triple product `cvmLimitHatMeas(ω,j)·cvmLimitHatMeas(ω,l)·u(j)·v(l)` is integrable
on the product space `(CvMIndex d × CvMIndex d) × Ω` (index pair outer, `ω` inner), via
`integrable_prod_iff`: for each fixed `(j,l)` the `ω`-slice is integrable
(`integrable_cvmLimitHatMeas_mul`, scaled by the constants `u(j), v(l)`), and the resulting
function of `(j,l)` is dominated by the tensor product `|u(j)|·|v(l)|`
(`integral_abs_cvmLimitHatMeas_mul_le_one` bounds the inner integral by `1`). -/
theorem integrable_cvmLimitHatMeas_prod_mul {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (u v : Lp ℝ 2 μ) :
    Integrable (fun q : (CvMIndex d × CvMIndex d) × (CvMIndex d → ℝ) =>
      cvmLimitHatMeas q.2 q.1.1 * cvmLimitHatMeas q.2 q.1.2 * (⇑u) q.1.1 * (⇑v) q.1.2)
      ((μ.prod μ).prod (cvmLimitProcess d)) := by
  have hjmeas1 := measurable_cvmLimitHatMeas_uncurry_fst (d := d)
  have hjmeas2 := measurable_cvmLimitHatMeas_uncurry_snd (d := d)
  have humeas0 : AEStronglyMeasurable (fun p : CvMIndex d × CvMIndex d => (⇑u) p.1) (μ.prod μ) :=
    (Lp.aestronglyMeasurable u).comp_fst
  have hvmeas0 : AEStronglyMeasurable (fun p : CvMIndex d × CvMIndex d => (⇑v) p.2) (μ.prod μ) :=
    (Lp.aestronglyMeasurable v).comp_snd
  have humeas : AEStronglyMeasurable
      (fun q : (CvMIndex d × CvMIndex d) × (CvMIndex d → ℝ) => (⇑u) q.1.1)
      ((μ.prod μ).prod (cvmLimitProcess d)) := humeas0.comp_fst
  have hvmeas : AEStronglyMeasurable
      (fun q : (CvMIndex d × CvMIndex d) × (CvMIndex d → ℝ) => (⇑v) q.1.2)
      ((μ.prod μ).prod (cvmLimitProcess d)) := hvmeas0.comp_fst
  have hFmeas : AEStronglyMeasurable (fun q : (CvMIndex d × CvMIndex d) × (CvMIndex d → ℝ) =>
      cvmLimitHatMeas q.2 q.1.1 * cvmLimitHatMeas q.2 q.1.2 * (⇑u) q.1.1 * (⇑v) q.1.2)
      ((μ.prod μ).prod (cvmLimitProcess d)) :=
    ((hjmeas1.mul hjmeas2).aestronglyMeasurable.mul humeas).mul hvmeas
  rw [integrable_prod_iff hFmeas]
  refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
  · have hcore : Integrable (fun ω : CvMIndex d → ℝ =>
        cvmLimitHatMeas ω p.1 * cvmLimitHatMeas ω p.2) (cvmLimitProcess d) :=
      integrable_cvmLimitHatMeas_mul (hd := hd) p.1 p.2
    have heq : (fun ω : CvMIndex d → ℝ =>
        cvmLimitHatMeas ω p.1 * cvmLimitHatMeas ω p.2 * (⇑u) p.1 * (⇑v) p.2) =
        fun ω => ((⇑u) p.1 * (⇑v) p.2) * (cvmLimitHatMeas ω p.1 * cvmLimitHatMeas ω p.2) := by
      funext ω; ring
    rw [heq]
    exact hcore.const_mul _
  · have hdom : Integrable (fun p : CvMIndex d × CvMIndex d => |(⇑u) p.1| * |(⇑v) p.2|) (μ.prod μ) :=
      (integrable_of_Lp2 μ u).abs.mul_prod (integrable_of_Lp2 μ v).abs
    refine hdom.mono' (hFmeas.norm.integral_prod_right') (Filter.Eventually.of_forall fun p => ?_)
    have hstep : ∫ ω : CvMIndex d → ℝ,
        ‖cvmLimitHatMeas ω p.1 * cvmLimitHatMeas ω p.2 * (⇑u) p.1 * (⇑v) p.2‖
          ∂(cvmLimitProcess d) =
        |(⇑u) p.1 * (⇑v) p.2| *
          ∫ ω, |cvmLimitHatMeas ω p.1 * cvmLimitHatMeas ω p.2| ∂(cvmLimitProcess d) := by
      simp_rw [Real.norm_eq_abs]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [abs_mul]
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun ω => norm_nonneg _)), hstep, abs_mul]
    calc |(⇑u) p.1| * |(⇑v) p.2| *
          ∫ ω, |cvmLimitHatMeas ω p.1 * cvmLimitHatMeas ω p.2| ∂(cvmLimitProcess d)
        ≤ |(⇑u) p.1| * |(⇑v) p.2| * 1 :=
          mul_le_mul_of_nonneg_left (integral_abs_cvmLimitHatMeas_mul_le_one (hd := hd) p.1 p.2)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |(⇑u) p.1| * |(⇑v) p.2| := by ring

/-- **The generic covariance-operator identity.** `E[⟪Ĝ,u⟫·⟪Ĝ,v⟫] = ⟪cvmCovOperator μ u,
v⟫`, for arbitrary `u, v : Lp ℝ 2 μ`. The double integral is built with `v` paired to the
*outer* index variable and `u` to the *inner* one, matching `cvmCovOperator`'s own
convention (`cvmIntegralOperator μ f j = ∫ l, CvMCov j l · f l ∂μ`, `f` inner) so the final
identification with `⟪T u, v⟫` needs no extra symmetry argument. -/
theorem cvmLimitHatCoord_cov_eq_inner {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (u v : Lp ℝ 2 μ) :
    ∫ ω : CvMIndex d → ℝ, ⟪cvmLimitHatLp μ ω, u⟫_ℝ * ⟪cvmLimitHatLp μ ω, v⟫_ℝ
      ∂(cvmLimitProcess d) = ⟪cvmCovOperator μ u, v⟫_ℝ := by
  have hcoe : ∀ᵐ ω ∂(cvmLimitProcess d),
      ⟪cvmLimitHatLp μ ω, u⟫_ℝ * ⟪cvmLimitHatLp μ ω, v⟫_ℝ =
        (∫ j, cvmLimitHatMeas ω j * (⇑u) j ∂μ) * ∫ l, cvmLimitHatMeas ω l * (⇑v) l ∂μ := by
    filter_upwards [cvmLimitHatLp_coeFn_ae μ (hd := hd)] with ω hω
    have hu : ⟪cvmLimitHatLp μ ω, u⟫_ℝ = ∫ j, cvmLimitHatMeas ω j * (⇑u) j ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae (hω.mono fun j hj => ?_)
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hj]
      ring
    have hv : ⟪cvmLimitHatLp μ ω, v⟫_ℝ = ∫ l, cvmLimitHatMeas ω l * (⇑v) l ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae (hω.mono fun l hl => ?_)
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hl]
      ring
    rw [hu, hv]
  have hprod : ∀ᵐ ω ∂(cvmLimitProcess d),
      ⟪cvmLimitHatLp μ ω, u⟫_ℝ * ⟪cvmLimitHatLp μ ω, v⟫_ℝ =
        ∫ p : CvMIndex d × CvMIndex d,
          (cvmLimitHatMeas ω p.1 * (⇑v) p.1) * (cvmLimitHatMeas ω p.2 * (⇑u) p.2) ∂(μ.prod μ) := by
    filter_upwards [hcoe] with ω hω
    rw [hω]
    exact (mul_comm _ _).trans (integral_prod_mul
      (fun j => cvmLimitHatMeas ω j * (⇑v) j) (fun l => cvmLimitHatMeas ω l * (⇑u) l)).symm
  rw [integral_congr_ae hprod]
  have hjoint0 := integrable_cvmLimitHatMeas_prod_mul (hd := hd) μ v u
  have heqf : (fun q : (CvMIndex d × CvMIndex d) × (CvMIndex d → ℝ) =>
      cvmLimitHatMeas q.2 q.1.1 * cvmLimitHatMeas q.2 q.1.2 * (⇑v) q.1.1 * (⇑u) q.1.2)
      = (fun q => (cvmLimitHatMeas q.2 q.1.1 * (⇑v) q.1.1) * (cvmLimitHatMeas q.2 q.1.2 * (⇑u) q.1.2)) := by
    funext q; ring
  rw [heqf] at hjoint0
  have hswap := integral_integral_swap
    (f := fun (p : CvMIndex d × CvMIndex d) (ω : CvMIndex d → ℝ) =>
      (cvmLimitHatMeas ω p.1 * (⇑v) p.1) * (cvmLimitHatMeas ω p.2 * (⇑u) p.2)) hjoint0
  rw [← hswap]
  have hinner : ∀ p : CvMIndex d × CvMIndex d,
      ∫ ω : CvMIndex d → ℝ,
        cvmLimitHatMeas ω p.1 * (⇑v) p.1 * (cvmLimitHatMeas ω p.2 * (⇑u) p.2) ∂(cvmLimitProcess d) =
        CvMCov p.1 p.2 * (⇑v) p.1 * (⇑u) p.2 := by
    intro p
    have heq : (fun ω : CvMIndex d → ℝ =>
        cvmLimitHatMeas ω p.1 * (⇑v) p.1 * (cvmLimitHatMeas ω p.2 * (⇑u) p.2)) =
        fun ω => ((⇑v) p.1 * (⇑u) p.2) * (cvmLimitHatMeas ω p.1 * cvmLimitHatMeas ω p.2) := by
      funext ω; ring
    rw [heq, integral_const_mul, cvmLimitHatMeas_cross_integral (hd := hd) p.1 p.2]
    ring
  rw [show (fun p : CvMIndex d × CvMIndex d =>
      ∫ ω : CvMIndex d → ℝ,
        cvmLimitHatMeas ω p.1 * (⇑v) p.1 * (cvmLimitHatMeas ω p.2 * (⇑u) p.2)
          ∂(cvmLimitProcess d)) = fun p => CvMCov p.1 p.2 * (⇑v) p.1 * (⇑u) p.2 from
    funext hinner]
  have hopeq : ⟪cvmCovOperator μ u, v⟫_ℝ =
      ∫ p : CvMIndex d × CvMIndex d, CvMCov p.1 p.2 * (⇑u) p.2 * (⇑v) p.1 ∂(μ.prod μ) := by
    have hcoefTu : (⇑(cvmCovOperator μ u) : CvMIndex d → ℝ) =ᵐ[μ] cvmIntegralOperator μ (⇑u) := by
      rw [cvmCovOperator_apply]
      exact (memLp_cvmIntegralOperator μ (Lp.aestronglyMeasurable u)
        (integrable_of_Lp2 μ u)).coeFn_toLp
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    calc ∫ j, (⇑v) j * (⇑(cvmCovOperator μ u)) j ∂μ
        = ∫ j, (⇑v) j * cvmIntegralOperator μ (⇑u) j ∂μ := by
          refine integral_congr_ae (hcoefTu.mono fun j hj => ?_)
          simp only [hj]
      _ = ∫ j, cvmIntegralOperator μ (⇑u) j * (⇑v) j ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun j => ?_)
          ring
      _ = ∫ j, (∫ l, CvMCov j l * (⇑u) l ∂μ) * (⇑v) j ∂μ := rfl
      _ = ∫ j, ∫ l, CvMCov j l * (⇑u) l * (⇑v) j ∂μ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun j => ?_)
          show (∫ l, CvMCov j l * (⇑u) l ∂μ) * (⇑v) j = ∫ l, CvMCov j l * (⇑u) l * (⇑v) j ∂μ
          rw [← integral_mul_const]
      _ = ∫ p : CvMIndex d × CvMIndex d, CvMCov p.1 p.2 * (⇑u) p.2 * (⇑v) p.1 ∂(μ.prod μ) :=
          (integral_prod _ (integrable_cvmCov_prod_mul μ u v)).symm
  rw [hopeq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  ring

/-- **The eigenvector specialization.** `E[Z_m·Z_n] = eigVal μ m · δ_{mn}`, for the raw
(unnormalized) Gaussian KL coordinates `Z_p := cvmLimitHatKLCoord μ p`. -/
theorem cvmLimitHatKLCoord_cov_eq {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (m n : CvMKLIndex μ) :
    ∫ ω : CvMIndex d → ℝ, cvmLimitHatKLCoord μ m ω * cvmLimitHatKLCoord μ n ω
      ∂(cvmLimitProcess d) = if m = n then eigVal μ m else 0 := by
  unfold cvmLimitHatKLCoord
  rw [cvmLimitHatCoord_cov_eq_inner μ (hd := hd) (eigVec μ m) (eigVec μ n),
    eigVec_eigenvector_eq μ m]
  rcases eq_or_ne m n with h | h
  · subst h
    simp [real_inner_smul_left, (eigVec_orthonormal μ).1 m]
  · simp only [h, ite_false]
    rw [real_inner_smul_left]
    have := (eigVec_orthonormal μ).2 h
    simp [this]

end SteinGate
