/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The `J`-marginal of `cvmLimitProcessRel d l0`

Part of step 6 of the outer-probability combinator theorem's proof strategy
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`, §3.5).
A `/deep-research` fact-check on the standard theory (Continuous Mapping Theorem, van der Vaart
1998 *Asymptotic Statistics* Thm 2.3) confirmed the planned route — extend the index set by
`l0`, apply `tendsto_multivariateGaussian_edf_allCorners`, transport through the linear
"difference" map — but also suggested a cleaner path for identifying the *limit* than manually
matching covariance formulas via `isGaussian_map`/`covarianceBilin`: since `cvmLimitProcessRel`
is *defined* as a pushforward of `cvmLimitProcess d`, and `cvmLimitProcess d`'s own
finite-dimensional marginals are already pinned down by `isProjectiveLimit_cvmLimitProcess`, the
`J`-marginal of `cvmLimitProcessRel d l0` can be identified with `projectiveFamily d (insert l0
J)` pushed through the same difference map by pure composition bookkeeping — no explicit
covariance-formula computation needed at all.
-/
import Mathlib
import SteinGate.CvM.CvMLimitProcessRel

namespace SteinGate

open MeasureTheory

/-- **The `J`-marginal of `cvmLimitProcessRel d l0` equals `projectiveFamily d (insert l0 J)`
pushed through the difference map.** Pure bookkeeping from `cvmLimitProcessRel`'s definition
and `isProjectiveLimit_cvmLimitProcess`, avoiding any need to compute explicit covariance
formulas: both sides reduce to the same composite pushforward of `cvmLimitProcess d`. -/
theorem cvmLimitProcessRel_map_restrict {d : ℕ} (l0 : CvMIndex d) (J : Finset (CvMIndex d)) :
    (cvmLimitProcessRel d l0).map (Finset.restrict J)
      = (projectiveFamily d (insert l0 J)).map
          (fun v : (↥(insert l0 J) → ℝ) => fun j : J =>
            v ⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩
              - v ⟨l0, Finset.mem_insert_self l0 J⟩) := by
  have hmeasDiffFull : Measurable (fun G : CvMIndex d → ℝ => fun j => G j - G l0) :=
    measurable_cvmLimitProcessRel_map l0
  have hmeasRestrictJ : Measurable (Finset.restrict J (π := fun _ : CvMIndex d => ℝ)) :=
    Finset.measurable_restrict J
  have hmeasRestrictIns : Measurable (Finset.restrict (insert l0 J) (π := fun _ : CvMIndex d => ℝ)) :=
    Finset.measurable_restrict (insert l0 J)
  have hmeasDiff : Measurable (fun v : (↥(insert l0 J) → ℝ) => fun j : J =>
      v ⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩ - v ⟨l0, Finset.mem_insert_self l0 J⟩) := by
    apply measurable_pi_iff.mpr
    intro j
    exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hLHS : (cvmLimitProcessRel d l0).map (Finset.restrict J)
      = (cvmLimitProcess d).map
          ((Finset.restrict J (π := fun _ : CvMIndex d => ℝ)) ∘
            (fun G : CvMIndex d → ℝ => fun j => G j - G l0)) := by
    unfold cvmLimitProcessRel
    rw [Measure.map_map hmeasRestrictJ hmeasDiffFull]
  have hRHS : (projectiveFamily d (insert l0 J)).map
        (fun v : (↥(insert l0 J) → ℝ) => fun j : J =>
          v ⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩
            - v ⟨l0, Finset.mem_insert_self l0 J⟩)
      = (cvmLimitProcess d).map
          ((fun v : (↥(insert l0 J) → ℝ) => fun j : J =>
              v ⟨(j : CvMIndex d), Finset.mem_insert_of_mem j.2⟩
                - v ⟨l0, Finset.mem_insert_self l0 J⟩) ∘
            (Finset.restrict (insert l0 J) (π := fun _ : CvMIndex d => ℝ))) := by
    rw [← Measure.map_map hmeasDiff hmeasRestrictIns]
    congr 1
    exact (isProjectiveLimit_cvmLimitProcess d (insert l0 J)).symm
  rw [hLHS, hRHS]
  congr 1

end SteinGate
