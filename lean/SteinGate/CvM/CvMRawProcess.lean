/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP3: the raw (unrelativized) empirical CvM process, via the boundary-anchor shortcut

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 3
(`OPEN_OBLIGATIONS.md` Obligation #13).

**Closes:** the gap between the already-proven `l0`-relativized process `cvmProcessRel`
(`CvMBernsteinIncrement.lean`) — which only ever controls *differences*
`X_n(j) − X_n(l0)` — and the actual raw finite-`n` empirical CvM process
`X_n(j) = n^{-1/2}·∑ᵢ (cvmInd j (Xᵢ) − cornerCdf j.1 j.pt)` that the quadratic
statistic `T_{n,d} = n·ω̄²_d` is built from.

**The shortcut** (rather than reconstructing weak convergence for an unrelativized path
from scratch): anchor the relativization at
`lStar d := (c0 d, all-ones point)`, i.e. the corner-`c0` indicator evaluated at the point
`(1,…,1)`. On the unit cube every sample coordinate is `≤ 1`, so `cvmInd (lStar d) a = 1`
identically there, and `cornerCdf (c0 d) (all-ones) = 1` identically (no probability
needed for either fact) — so the *centered* term `cvmInd (lStar d) a − cornerCdf …` is
`0` for every cube point `a`, not merely almost every one. Consequently
`cvmProcessRel (lStar d) n j ω` — the object every already-proven weak-convergence /
tightness / quadratic-limit theorem in this tree is stated for, generically in `l0` — is
*exactly* the raw process `cvmRawProcess n j ω` whenever the sample `ω` lies in the cube
(`InCube ω`), and hence almost surely under `cvmSampleMeasure d n`
(`CvMOscillationModulus.lean`'s `cvmSampleMeasure_ae_mem_cube`). This reduces WP3 to the
anchor/bridge lemmas below, rather than a full parallel raw-path weak-convergence
development: any theorem already proved generically in `l0` (`outerWeakConvergence_pushforward`,
`cvm_clipped_quadratic_pushforward_weak_convergence`, `CvMRadonPushforward.lean`) applies
to the raw process for free by instantiating `l0 := lStar d` and rewriting along the
bridge identity.

## Roadmap
* `lStar` — ✔ the boundary anchor `(c0 d, all-ones)`
* `lStar_mem_fixedNet` — ✔ `lStar d ∈ fixedNet d (4 ^ 0)`, so `outerWeakConvergence_pushforward`-
  style theorems (which require `l0 ∈ fixedNet d (4 ^ k00)`) accept it directly
* `cornerCdf_c0_lStar_pt`, `cvmInd_lStar_eq_one_of_le_one` — ✔ the two deterministic
  cube-side facts
* `cvmRawProcess` — ✔ the raw process definition
* `cvmIncrement_lStar_eq_of_le_one`, `cvmProcessRel_lStar_eq_cvmRawProcess_of_inCube`,
  `cvmPath_lStar_eq_cvmRawPath_of_inCube` — ✔ the deterministic (not merely a.e.) bridge,
  conditional on `InCube ω`
* `cvmPath_lStar_eq_cvmRawPath_ae` — ✔ the a.s. version under `cvmSampleMeasure d n`
-/
import Mathlib
import SteinGate.CvM.CvMPathNet
import SteinGate.CvM.GeneralDCvMComputingFormula

namespace SteinGate

open MeasureTheory Filter

/-! ## The boundary anchor -/

/-- **The boundary anchor**: the corner-`c0` (all-"low") index evaluated at the point
`(1,…,1)`, realized as the level-`1` fixed-grid point so it is automatically a member of
`fixedNet d 1` (hence of `fixedNet d (4 ^ 0)`). -/
noncomputable def lStar (d : ℕ) : CvMIndex d :=
  (c0 d, fixedGridPoint 1 (fun _ => Fin.last 1))

lemma lStar_fst {d : ℕ} : (lStar d).1 = c0 d := rfl

/-- The anchor's evaluation point is identically `(1,…,1)`. -/
lemma lStar_pt_eq_one {d : ℕ} : (lStar d).pt = fun _ => (1 : ℝ) := by
  funext k
  simp [CvMIndex.pt, lStar, fixedGridPoint]

/-- The anchor is a genuine member of the level-`1` fixed dyadic net, so any theorem
requiring `l0 ∈ fixedNet d (4 ^ k00)` (e.g. `outerWeakConvergence_pushforward`,
`cvm_clipped_quadratic_pushforward_weak_convergence` in `CvMRadonPushforward.lean`)
accepts `l0 := lStar d` at `k00 := 0`. -/
theorem lStar_mem_fixedNet (d : ℕ) : lStar d ∈ fixedNet d (4 ^ 0) := by
  simp only [pow_zero]
  exact Finset.mem_image.mpr ⟨(c0 d, fun _ => Fin.last 1), Finset.mem_univ _, rfl⟩

/-! ## The two deterministic cube-side facts -/

/-- `cornerCdf` at the anchor's own corner/point is identically `1` — no probability
needed, since `c0 d` is all-`false` and every coordinate of the anchor point is `1`. -/
theorem cornerCdf_c0_lStar_pt {d : ℕ} : cornerCdf (c0 d) (lStar d).pt = 1 := by
  rw [lStar_pt_eq_one]
  simp [cornerCdf, c0]

/-- **The deterministic cube-side fact driving the whole shortcut**: for any point `a`
with every coordinate `≤ 1` (in particular, any point of the unit cube), the anchor's
indicator is identically `1` — not merely almost surely. -/
theorem cvmInd_lStar_eq_one_of_le_one {d : ℕ} {a : Fin d → ℝ} (ha : ∀ k, a k ≤ 1) :
    cvmInd (lStar d) a = 1 := by
  unfold cvmInd
  rw [ite_eq_left]
  intro k
  simp only [lStar_fst, c0]
  rw [lStar_pt_eq_one]
  exact ha k

/-! ## The raw process -/

/-- **The raw (unrelativized) finite-`n` empirical CvM process**:
`X_n(j) = n^{-1/2}·∑ᵢ (cvmInd j (Xᵢ) − cornerCdf j.1 j.pt)`. -/
noncomputable def cvmRawProcess {d : ℕ} (n : ℕ) (j : CvMIndex d)
    (ω : Fin n → (Fin d → ℝ)) : ℝ :=
  (n : ℝ)⁻¹.sqrt * ∑ i, (cvmInd j (ω i) - cornerCdf j.1 j.pt)

/-- **The full raw path**, matching `cvmPath`'s packaging convention. -/
noncomputable def cvmRawPath {d : ℕ} (n : ℕ) (ω : Fin n → (Fin d → ℝ)) : CvMIndex d → ℝ :=
  fun j => cvmRawProcess n j ω

theorem measurable_cvmRawPath {d : ℕ} (n : ℕ) : Measurable (cvmRawPath (d := d) n) := by
  unfold cvmRawPath cvmRawProcess
  exact measurable_pi_iff.mpr fun j =>
    measurable_const.mul (Finset.univ.measurable_sum
      (fun i _ => (cvmInd_meas j).comp (measurable_pi_apply i) |>.sub_const _))

/-! ## The bridge -/

/-- At the anchor, `cvmIncrement j (lStar d)` collapses to the raw centered term, for any
sample point with every coordinate `≤ 1`. -/
theorem cvmIncrement_lStar_eq_of_le_one {d : ℕ} (j : CvMIndex d) {a : Fin d → ℝ}
    (ha : ∀ k, a k ≤ 1) :
    cvmIncrement j (lStar d) a = cvmInd j a - cornerCdf j.1 j.pt := by
  unfold cvmIncrement
  rw [cvmInd_lStar_eq_one_of_le_one ha, lStar_fst, cornerCdf_c0_lStar_pt]
  ring

/-- **The process-level bridge**: on a sample confined to the unit cube, the
`lStar`-relativized process is *exactly* the raw process — a deterministic identity, not
merely an almost-sure one. -/
theorem cvmProcessRel_lStar_eq_cvmRawProcess_of_inCube {d n : ℕ} (j : CvMIndex d)
    {ω : Fin n → (Fin d → ℝ)} (hω : InCube ω) :
    cvmProcessRel (lStar d) n j ω = cvmRawProcess n j ω := by
  unfold cvmProcessRel cvmRawProcess
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact cvmIncrement_lStar_eq_of_le_one j (fun k => (hω i k).2)

/-- **The path-level bridge**: on a sample confined to the unit cube, `cvmPath (lStar d) n`
is exactly `cvmRawPath n` — so any theorem already proved for `cvmPath l0 n` generically in
`l0` (weak convergence, tightness, the clipped quadratic limit) transfers to the raw path
for free by instantiating `l0 := lStar d` and rewriting along this identity. -/
theorem cvmPath_lStar_eq_cvmRawPath_of_inCube {d n : ℕ} {ω : Fin n → (Fin d → ℝ)}
    (hω : InCube ω) :
    cvmPath (lStar d) n ω = cvmRawPath n ω := by
  funext j
  exact cvmProcessRel_lStar_eq_cvmRawProcess_of_inCube j hω

/-- **The a.s. version**, under the actual iid sample measure: since `cvmSampleMeasure d n`
is a.e. supported on the cube (`cvmSampleMeasure_ae_mem_cube`), `cvmPath (lStar d) n` and
`cvmRawPath n` agree `cvmSampleMeasure d n`-almost surely. -/
theorem cvmPath_lStar_eq_cvmRawPath_ae {d n : ℕ} :
    ∀ᵐ ω ∂(cvmSampleMeasure d n), cvmPath (lStar d) n ω = cvmRawPath n ω := by
  filter_upwards [cvmSampleMeasure_ae_mem_cube (d := d) (n := n)] with ω hω
  exact cvmPath_lStar_eq_cvmRawPath_of_inCube hω

end SteinGate
