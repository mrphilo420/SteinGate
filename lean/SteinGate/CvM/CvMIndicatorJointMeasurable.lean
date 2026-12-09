/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP5 positivity prerequisite: joint measurability of `cvmInd`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 5
(`OPEN_OBLIGATIONS.md` Obligation #13). Isolated in its own module per the standing
instruction: this is the third joint-measurability construction the ledger has needed
(after `measurable_CvMCov` in `CvMCovOperatorMeasurable.lean`), this time of `(a, j) ↦
cvmInd j a` on `(Fin d → ℝ) × CvMIndex d` — the prerequisite for the positivity proof's
feature-function representation `CvMCov j l = ∫ φ_j(a) φ_l(a) d(cvmP d)(a)`.

## Why this one is simpler than `measurable_CvMCov`

`cvmInd j a = if cornerLe j.1 a j.pt then 1 else 0`, and `cornerLe c a x = ∀ k, if c k then
x k ≤ a k else a k ≤ x k` involves only a single, genuinely-varying corner (`j.1`) gating an
*order comparison* — no `min`/`max` branching the way `crossFactorPair` (behind `CvMCov`)
has for two independently-varying corners. This means the direct route — build
`MeasurableSet {(a,j) | cornerLe j.1 a j.pt}` as a finite intersection over coordinates
`k`, each coordinate's set built from `MeasurableSet.ite`-style case-splitting on the
measurable set `{(a,j) | j.1 k = true}` combined with an order-comparison `MeasurableSet`
(`measurableSet_le`) — works directly via `Measurable.ite`, without needing the
`measurable_from_prod_countable_right` finite-corner-slice trick that `measurable_CvMCov`
required to avoid `Measurable.ite`-on-a-varying-argument tangles.

## Roadmap
* `measurableSet_cornerLe_joint` — ✔ the underlying `MeasurableSet`, via a finite
  intersection over coordinates of `Set.union`/`Set.inter`/`Set.compl` combinations
* `measurable_cvmInd_joint` — ✔ the headline joint measurability of `cvmInd`
* `measurable_cornerCdf_apply` — ✔ `cornerCdf j.1 j.pt` is measurable in `j` (a much
  simpler, single-corner special case of the same `Measurable.ite` pattern)
* `measurable_cvmFeature_joint` — ✔ joint measurability of the centered feature
  `cvmInd j a − cornerCdf j.1 j.pt`, combining the two above — the direct input the
  positivity proof needs
-/
import Mathlib
import SteinGate.CvM.CvMCovOperatorMeasurable

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter

/-- The set `{(a, j) | cornerLe j.1 a j.pt}` is measurable: a finite intersection (over
coordinates `k : Fin d`) of sets built from `Measurable.ite`-style case-splitting on the
measurable set `{(a,j) | j.1 k = true}`, combined with an order-comparison `MeasurableSet`
(`measurableSet_le`) in each branch. -/
theorem measurableSet_cornerLe_joint {d : ℕ} :
    MeasurableSet {ap : (Fin d → ℝ) × CvMIndex d | cornerLe ap.2.1 ap.1 ap.2.pt} := by
  have heq : {ap : (Fin d → ℝ) × CvMIndex d | cornerLe ap.2.1 ap.1 ap.2.pt}
      = ⋂ k : Fin d,
          (({ap : (Fin d → ℝ) × CvMIndex d | ap.2.1 k = true} ∩
              {ap | ap.2.pt k ≤ ap.1 k}) ∪
            ({ap : (Fin d → ℝ) × CvMIndex d | ap.2.1 k = true}ᶜ ∩
              {ap | ap.1 k ≤ ap.2.pt k})) := by
    ext ap
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff]
    unfold cornerLe
    constructor
    · intro h k
      have hk := h k
      rcases hb : (ap.2.1 k) with _ | _
      · right
        simp only [hb, Bool.false_eq_true, ite_false] at hk
        exact ⟨by simp, hk⟩
      · left
        simp only [hb] at hk
        exact ⟨rfl, hk⟩
    · intro h k
      rcases hb : (ap.2.1 k) with _ | _
      · simp only [Bool.false_eq_true, ite_false]
        rcases h k with ⟨hk1, _⟩ | ⟨_, hk2⟩
        · simp [hb] at hk1
        · exact hk2
      · simp only
        rcases h k with ⟨_, hk2⟩ | ⟨hk1, _⟩
        · exact hk2
        · simp [hb] at hk1
  rw [heq]
  apply MeasurableSet.iInter
  intro k
  have h1 : Measurable (fun ap : (Fin d → ℝ) × CvMIndex d => ap.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have h2 : Measurable (fun ap : (Fin d → ℝ) × CvMIndex d => ap.2.pt k) :=
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have h3 : Measurable (fun ap : (Fin d → ℝ) × CvMIndex d => ap.2.1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hset : MeasurableSet {ap : (Fin d → ℝ) × CvMIndex d | ap.2.1 k = true} :=
    h3 (measurableSet_singleton true)
  exact (hset.inter (measurableSet_le h2 h1)).union (hset.compl.inter (measurableSet_le h1 h2))

/-- **Joint measurability of `cvmInd`** on `(Fin d → ℝ) × CvMIndex d`. -/
theorem measurable_cvmInd_joint {d : ℕ} :
    Measurable (fun ap : (Fin d → ℝ) × CvMIndex d => cvmInd ap.2 ap.1) := by
  unfold cvmInd
  exact Measurable.ite measurableSet_cornerLe_joint measurable_const measurable_const

/-- `cornerCdf j.1 j.pt` is measurable in `j`: a single-corner special case of the same
`Measurable.ite` pattern (no order comparison against a second varying point needed here,
just affine algebra in `j.pt`). -/
theorem measurable_cornerCdf_apply {d : ℕ} :
    Measurable (fun j : CvMIndex d => cornerCdf j.1 j.pt) := by
  unfold cornerCdf CvMIndex.pt
  apply Finset.univ.measurable_prod
  intro k _
  have hx : Measurable (fun j : CvMIndex d => (j.2 k : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)
  have hc : Measurable (fun j : CvMIndex d => j.1 k) := (measurable_pi_apply k).comp measurable_fst
  have hset : MeasurableSet {j : CvMIndex d | j.1 k = true} := hc (measurableSet_singleton true)
  exact Measurable.ite hset (measurable_const.sub hx) hx

/-- **Joint measurability of the centered feature** `cvmInd j a − cornerCdf j.1 j.pt` — the
direct input the positivity proof's feature-function representation of `CvMCov` needs. -/
theorem measurable_cvmFeature_joint {d : ℕ} :
    Measurable (fun ap : (Fin d → ℝ) × CvMIndex d => cvmInd ap.2 ap.1 - cornerCdf ap.2.1 ap.2.pt) :=
  measurable_cvmInd_joint.sub (measurable_cornerCdf_apply.comp measurable_snd)

end SteinGate

