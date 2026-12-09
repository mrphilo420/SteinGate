/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A same-corner Lipschitz bound for `cvmDist`, toward total boundedness

`CvMIndexMetric.lean` (Part T) builds the canonical `L²` pseudometric `cvmDist` on
`CvMIndex d`. `evidence_map.md`'s remaining gap toward a `DyadicNets` instance
(component (b)) needs `TotallyBounded (Set.univ : Set (CvMIndex d))`. This file supplies
the key analytic ingredient: a genuine Lipschitz bound, for two indices sharing the same
corner, between `cvmDist` and the `ℓ¹` distance of their evaluation points —
$$\mathrm{cvmDistSq}\,(c,x)\,(c,y) \le \sum_k |x_k - y_k|.$$
This is *not yet* total boundedness itself (that needs an explicit finite grid argument
using this bound, still open — see the closing scope note) but is the load-bearing
analytic fact that argument would rest on.

**The combinatorial core.** `cvmInd (c,x) a ≠ cvmInd (c,y) a` (the two corner-indicators
disagree at sample point `a`) can only happen if `a`'s value in *some* coordinate `k` lies
between `x_k` and `y_k` — contrapositively, if `a_k` avoids every `[x_k, y_k]` (or
`[y_k, x_k]`) interval, then whether `a` is "inside the corner-`c` box at `x`" and "inside
the corner-`c` box at `y`" agree exactly, since `a_k` sits on the same side of both
thresholds in every coordinate. This is genuinely elementary order theory (`not_between_iff`
below), not measure theory — the measure-theoretic content only enters once this pointwise
fact is integrated.

**The integration step.** Once bounded by `∑_k 𝟙\{a_k ∈ [[x_k,y_k]]\}` pointwise, integrating
termwise reduces to computing `∫ 𝟙\{a_k ∈ [[x_k,y_k]]\} d(cvmP d)` for a single coordinate —
a genuine *marginal* computation under the product structure of `cvmP d`, done via
`MeasureTheory.measurePreserving_eval` (the coordinate-projection `eval k` pushes `cvmP d`
forward to its 1-D marginal `volume.restrict (Icc 0 1)`) plus mathlib's own
`volume_real_interval : volume.real (uIcc a b) = |b - a|` — no need to re-derive the
box-measure computation `GeneralDCvMComputingFormula.lean`'s (private) bridge lemma did for
a different purpose.
-/
import Mathlib
import SteinGate.CvM.CvMIndexMetric

open SteinGate

namespace SteinGate

open MeasureTheory
open scoped Classical

/-! ## The elementary order-theoretic core -/

/-- `not_between_iff`'s only real content: if `a` avoids the closed interval between `x`
and `y`, it sits on the same side of both. Stated as a standalone helper to keep
`not_between_iff` itself a two-line case split. -/
private theorem not_uIcc_imp (a x y : ℝ) (h : a ∉ Set.uIcc x y) :
    a < min x y ∨ max x y < a := by
  rw [Set.uIcc, Set.mem_Icc] at h
  by_contra hc
  push Not at hc
  exact h hc

/-- **The key elementary fact.** If `a ∉ [[x, y]]` (the closed interval between `x` and
`y`), then `a` compares identically to `x` and to `y` in *both* directions: `a ≤ x ↔ a ≤ y`
and `x ≤ a ↔ y ≤ a`. -/
theorem not_between_iff {a x y : ℝ} (h : a ∉ Set.uIcc x y) :
    (a ≤ x ↔ a ≤ y) ∧ (x ≤ a ↔ y ≤ a) := by
  rcases not_uIcc_imp a x y h with h1 | h1
  · have hx : a < x := lt_of_lt_of_le h1 (min_le_left x y)
    have hy : a < y := lt_of_lt_of_le h1 (min_le_right x y)
    exact ⟨iff_of_true hx.le hy.le, iff_of_false (not_le.mpr hx) (not_le.mpr hy)⟩
  · have hx : x < a := lt_of_le_of_lt (le_max_left x y) h1
    have hy : y < a := lt_of_le_of_lt (le_max_right x y) h1
    exact ⟨iff_of_false (not_le.mpr hx) (not_le.mpr hy), iff_of_true hx.le hy.le⟩

/-- **If `a` avoids every coordinate's `[[x_k,y_k]]` interval, the two corner-boxes
membership tests agree.** The `Fin d`-indexed generalization of `not_between_iff`,
applied coordinatewise inside `cornerLe`'s per-coordinate `if`. -/
theorem cornerLe_eq_of_forall_not_between {d : ℕ} (c : Corner d) (a x y : Fin d → ℝ)
    (h : ∀ k, a k ∉ Set.uIcc (x k) (y k)) : cornerLe c a x ↔ cornerLe c a y := by
  unfold cornerLe
  apply forall_congr'
  intro k
  obtain ⟨hle, hge⟩ := not_between_iff (h k)
  by_cases hck : c k
  · simpa [hck] using hge
  · simpa [hck] using hle

/-! ## The pointwise pre-Lipschitz bound on `cvmInd` -/

/-- **The pointwise bound.** For two indices sharing the same corner, the squared
difference of their corner-indicators at any sample point `a` is bounded by the number of
coordinates in which `a` lies between the two evaluation points — in particular, bounded
by `1` whenever such a coordinate exists at all, and `0` otherwise. -/
theorem cvmInd_sub_sq_le_sum_between {d : ℕ} (j l : CvMIndex d) (hc : j.1 = l.1)
    (a : Fin d → ℝ) :
    (cvmInd j a - cvmInd l a) ^ 2
      ≤ ∑ k : Fin d, (if a k ∈ Set.uIcc (j.pt k) (l.pt k) then (1 : ℝ) else 0) := by
  by_cases hall : ∀ k, a k ∉ Set.uIcc (j.pt k) (l.pt k)
  · have heq : cornerLe j.1 a j.pt ↔ cornerLe l.1 a l.pt := by
      rw [hc]; exact cornerLe_eq_of_forall_not_between l.1 a j.pt l.pt hall
    have hzero : cvmInd j a = cvmInd l a := by
      unfold cvmInd
      simp only [heq]
    rw [hzero]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · push Not at hall
    obtain ⟨k0, hk0⟩ := hall
    have hb : (cvmInd j a - cvmInd l a) ^ 2 ≤ 1 := by
      rcases cvmInd_bdd j a with h1 | h1 <;> rcases cvmInd_bdd l a with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    calc (cvmInd j a - cvmInd l a) ^ 2
        ≤ 1 := hb
      _ = (if a k0 ∈ Set.uIcc (j.pt k0) (l.pt k0) then (1 : ℝ) else 0) := by simp [hk0]
      _ ≤ ∑ k : Fin d, (if a k ∈ Set.uIcc (j.pt k) (l.pt k) then (1 : ℝ) else 0) :=
          Finset.single_le_sum
            (f := fun k => if a k ∈ Set.uIcc (j.pt k) (l.pt k) then (1 : ℝ) else 0)
            (fun k _ => by positivity) (Finset.mem_univ k0)

/-! ## The marginal measure computation -/

noncomputable instance : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- `cvmP d` factors as a `Measure.pi` of per-coordinate restricted-Lebesgue marginals —
the same bridge `GeneralDCvMComputingFormula.lean`'s (file-private) `unitCube_restrict_eq_pi`
supplies for a different purpose; re-derived here rather than exposed from that file to
keep this file self-contained. -/
theorem cvmP_eq_pi (d : ℕ) :
    cvmP d = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  show (volume : Measure (Fin d → ℝ)).restrict (unitCube d) = _
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- **The marginal computation.** `cvmP d`'s pushforward under evaluation at a single
coordinate `k` is exactly the 1-D restricted-Lebesgue measure `volume.restrict (Icc 0 1)` —
`cvmP d`'s coordinates are iid `Uniform([0,1])`, and this is the "the marginal of a product
probability measure is the corresponding factor" fact, `measurePreserving_eval`. -/
theorem measurePreserving_eval_cvmP (d : ℕ) (k : Fin d) :
    MeasurePreserving (fun a : Fin d → ℝ => a k) (cvmP d)
      ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [cvmP_eq_pi]
  exact MeasureTheory.measurePreserving_eval _ k

/-- **`∫ 𝟙\{a_k ∈ [[x,y]]\} d(cvmP d) = |x - y|`**, for `x, y ∈ [0,1]` — the case actually
needed (`x = j.pt k`, `y = l.pt k` are always in `[0,1]`, `CvMIndex.pt_mem`), so that
`[[x,y]] ⊆ [0,1]` and the ambient marginal measure's implicit `[0,1]`-restriction is inert. -/
theorem integral_uIcc_indicator {d : ℕ} (k : Fin d) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ∫ a : Fin d → ℝ, (if a k ∈ Set.uIcc x y then (1 : ℝ) else 0) ∂(cvmP d) = |x - y| := by
  have hmeas : MeasurableSet (Set.uIcc x y) := measurableSet_uIcc
  have hind : (fun a : Fin d → ℝ => if a k ∈ Set.uIcc x y then (1 : ℝ) else 0)
      = (fun a : Fin d → ℝ => (Set.uIcc x y).indicator (fun _ => (1:ℝ)) (a k)) := by
    funext a; simp [Set.indicator_apply]
  rw [hind, ← MeasureTheory.integral_map (measurePreserving_eval_cvmP d k).aemeasurable
    (Measurable.indicator measurable_const hmeas).aestronglyMeasurable,
    (measurePreserving_eval_cvmP d k).map_eq]
  rw [MeasureTheory.integral_indicator hmeas, MeasureTheory.setIntegral_const, smul_eq_mul,
    mul_one]
  have hsub : Set.uIcc x y ⊆ Set.Icc (0:ℝ) 1 := Set.uIcc_subset_Icc hx hy
  have heq : ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)).real (Set.uIcc x y)
      = volume.real (Set.uIcc x y) := by
    unfold Measure.real
    rw [Measure.restrict_apply hmeas, Set.inter_eq_left.mpr hsub]
  rw [heq, Real.volume_real_interval, abs_sub_comm]

private theorem integrable_uIcc_indicator {d : ℕ} (k : Fin d) (x y : ℝ) :
    Integrable (fun a : Fin d → ℝ => if a k ∈ Set.uIcc x y then (1 : ℝ) else 0) (cvmP d) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (Measurable.ite ((measurableSet_uIcc).preimage (measurable_pi_apply k)) measurable_const
      measurable_const).aestronglyMeasurable
  filter_upwards with a
  split <;> simp

/-! ## The assembled Lipschitz bound -/

/-- **The Lipschitz bound itself.** For two indices sharing the same corner, the squared
`L²` pseudodistance is bounded by the `ℓ¹` distance of their evaluation points. Assembles
`cvmInd_sub_sq_le_sum_between` (the pointwise bound) with `integral_uIcc_indicator` (the
marginal measure computation), via `integral_mono` and `integral_finsetSum`. -/
theorem cvmDistSq_le_sum_of_same_corner {d : ℕ} (j l : CvMIndex d) (hc : j.1 = l.1) :
    cvmDistSq j l ≤ ∑ k : Fin d, |j.pt k - l.pt k| := by
  unfold cvmDistSq
  have hintegrable_rhs : Integrable (fun a : Fin d → ℝ =>
      ∑ k : Fin d, (if a k ∈ Set.uIcc (j.pt k) (l.pt k) then (1 : ℝ) else 0)) (cvmP d) :=
    integrable_finsetSum _ (fun k _ => integrable_uIcc_indicator k (j.pt k) (l.pt k))
  calc ∫ a, (cvmInd j a - cvmInd l a) ^ 2 ∂(cvmP d)
      ≤ ∫ a, ∑ k : Fin d, (if a k ∈ Set.uIcc (j.pt k) (l.pt k) then (1 : ℝ) else 0) ∂(cvmP d) :=
        integral_mono (cvmDistSq_integrable j l) hintegrable_rhs
          (fun a => cvmInd_sub_sq_le_sum_between j l hc a)
    _ = ∑ k : Fin d, ∫ a, (if a k ∈ Set.uIcc (j.pt k) (l.pt k) then (1 : ℝ) else 0) ∂(cvmP d) :=
        integral_finsetSum _ (fun k _ => integrable_uIcc_indicator k (j.pt k) (l.pt k))
    _ = ∑ k : Fin d, |j.pt k - l.pt k| :=
        Finset.sum_congr rfl (fun k _ => integral_uIcc_indicator k (j.pt_mem k) (l.pt_mem k))

/-- **`cvmDist` itself is Lipschitz for same-corner pairs**, via `√(∑ |xₖ-yₖ|) ≤ ∑ √|xₖ-yₖ|`
-style bookkeeping is not needed: `Real.sqrt_le_sqrt` applied directly to
`cvmDistSq_le_sum_of_same_corner` already gives the useful, if slightly less clean, bound
`cvmDist j l ≤ √(∑ₖ |xₖ-yₖ|)`. -/
theorem cvmDist_le_sqrt_sum_of_same_corner {d : ℕ} (j l : CvMIndex d) (hc : j.1 = l.1) :
    cvmDist j l ≤ Real.sqrt (∑ k : Fin d, |j.pt k - l.pt k|) :=
  Real.sqrt_le_sqrt (cvmDistSq_le_sum_of_same_corner j l hc)

/-! ## What this file does NOT do -/

/-!
Total boundedness of `(CvMIndex d, cvmDist)` — `evidence_map.md`'s actual component (b)
target, and the prerequisite for `SltChaining.lean`'s `exists_dyadicNets` — is **not**
established here. What remains: (1) an explicit finite `ε`-grid argument on
`Fin d → Set.Icc 0 1` (using `cvmDist_le_sqrt_sum_of_same_corner` to control same-corner
distances to grid points, choosing grid spacing `1/N` with `N` large enough that
`d/N ≤ ε²`); (2) since `Corner d` is finite (`2^d` elements), the finite union, over
corners, of same-corner grids is a finite `ε`-net for the whole of `CvMIndex d`; (3) cross-
corner distances need no separate bound in this argument — an `ε`-net only needs, for every
point, *some* net point within `ε`, and every point already has a same-corner grid point
within reach. This file supplies exactly the analytic ingredient (1) would consume; the
grid construction itself is left for a follow-up.
-/

/-! ## Cross-corner positive lower bound on `cvmDist` -/

/-- **`cvmDistSq` equals the measure of the set where the indicators differ.** Since
`cvmInd` is `{0,1}`-valued, `(cvmInd j - cvmInd l)² = |cvmInd j - cvmInd l|`, and the
integral of this `{0,1}`-valued function is the measure of the set where it's `1`. -/
theorem cvmDistSq_eq_measure_diff {d : ℕ} (j l : CvMIndex d) :
    cvmDistSq j l = ENNReal.toReal ((cvmP d) {a | cvmInd j a ≠ cvmInd l a}) := by
  unfold cvmDistSq
  have h_eq : ∀ a, (cvmInd j a - cvmInd l a) ^ 2 = if cvmInd j a ≠ cvmInd l a then (1 : ℝ) else 0 := by
    intro a
    by_cases h : cvmInd j a ≠ cvmInd l a
    · -- Indicators differ: (x - y)² = 1 since x, y ∈ {0,1} and x ≠ y
      rw [ite_eq_left h]
      rcases cvmInd_bdd j a with hj | hj <;> rcases cvmInd_bdd l a with hl | hl
      · exact absurd (by rw [hj, hl]) h
      · rw [hj, hl]; ring
      · rw [hj, hl]; ring
      · exact absurd (by rw [hj, hl]) h
    · -- Indicators equal: (x - y)² = 0
      rw [ite_eq_right h]
      push Not at h
      rw [← h]
      ring
  rw [show (fun a => (cvmInd j a - cvmInd l a) ^ 2) =
    (fun a => if cvmInd j a ≠ cvmInd l a then (1 : ℝ) else 0) from funext h_eq]
  -- Convert the if-then-else to Set.indicator form and use integral_indicator.
  have h_meas : MeasurableSet {a | cvmInd j a ≠ cvmInd l a} := by
    rw [measurableSet_setOfPred]
    exact Measurable.not (Measurable.eq (cvmInd_meas j) (cvmInd_meas l))
  rw [show (fun a => if cvmInd j a ≠ cvmInd l a then (1 : ℝ) else 0) =
    {a | cvmInd j a ≠ cvmInd l a}.indicator (fun _ => 1) from ?_]
  · rw [integral_indicator h_meas]
    simp [integral_const, smul_eq_mul, mul_one, Measure.real_def]
  · ext a
    simp [Set.indicator_apply]

/-- `cvmP d` factors as a product measure on `[0,1]^d`, matching Part O's (file-private)
`unitCube_restrict_eq_pi'` — re-derived here since that lemma is `private` to its file. -/
private lemma unitCube_restrict_eq_pi_lipschitz (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- **For different corners at interior evaluation points, `cvmDist` is strictly positive.**

**Honest scope — this needs interior points.** The naive statement (no hypothesis on
`j.pt`/`l.pt` beyond `Icc 0 1`-membership) is **false**: e.g. `d = 1`, `j = (false, 0)`,
`l = (true, 1)` have `j.1 ≠ l.1` but `cvmInd j = 0` a.e. and `cvmInd l = 0` a.e. (each
corner-box degenerates to a single boundary point, measure zero under `cvmP 1`), so
`cvmDist j l = 0`. The fix is the natural one for the downstream rational-grid use case:
require both evaluation points to be interior to the cube, `pt k ∈ Ioo 0 1` for every `k`.

**Proof idea.** Different corners `j.1 ≠ l.1` have a coordinate `k` where `j.1 k ≠ l.1 k`.
Build the explicit box `B` that is `j`'s own corner-box in every coordinate `m ≠ k`, and in
coordinate `k` is shrunk to the sub-interval strictly between `0`/`1` and
`min (j.pt k) (l.pt k)` / `max (j.pt k) (l.pt k)` (whichever side `j` sits on) — small enough
that `l`'s coordinate-`k` condition fails throughout. Since every `pt` value is interior,
every factor of this product box has strictly positive length, so `cvmP d B > 0`; and by
construction `cvmInd j ≡ 1` and `cvmInd l ≡ 0` on `B`, so `B ⊆ {a | cvmInd j a ≠ cvmInd l a}`,
giving `cvmDistSq j l ≥ (cvmP d B).toReal > 0` via `cvmDistSq_eq_measure_diff`.

This is the key lemma for the enlarged-radius upper bound: for `δ` smaller than the
minimum cross-corner `cvmDist` over an interior rational grid, the oscillation modulus is
purely same-corner, and the rational-corner lifting goes through with the Lipschitz
cushion. -/
theorem cvmDist_pos_of_corner_ne {d : ℕ} (j l : CvMIndex d) (hc : j.1 ≠ l.1)
    (hj : ∀ k, j.pt k ∈ Set.Ioo (0:ℝ) 1) (hl : ∀ k, l.pt k ∈ Set.Ioo (0:ℝ) 1) :
    0 < cvmDist j l := by
  unfold cvmDist
  refine Real.sqrt_pos.mpr ?_
  obtain ⟨k, hk⟩ : ∃ k, j.1 k ≠ l.1 k := by
    by_contra h; push Not at h; exact hc (funext h)
  set S : Fin d → Set ℝ := fun m =>
    if m = k then
      (if j.1 k then Set.Ioo (max (j.pt k) (l.pt k)) 1 else Set.Ioo 0 (min (j.pt k) (l.pt k)))
    else (if j.1 m then Set.Ici (j.pt m) else Set.Iic (j.pt m)) with hS
  have hSk : S k = if j.1 k then Set.Ioo (max (j.pt k) (l.pt k)) 1
      else Set.Ioo 0 (min (j.pt k) (l.pt k)) := by simp [hS]
  have hSm : ∀ m, m ≠ k → S m = if j.1 m then Set.Ici (j.pt m) else Set.Iic (j.pt m) := by
    intro m hm; simp [hS, hm]
  -- (1) B := Set.pi univ S has positive cvmP-measure: every per-coordinate factor is a
  -- nondegenerate interval since every `pt` value is interior.
  have hpos : 0 < (cvmP d) (Set.pi Set.univ S) := by
    unfold cvmP
    rw [unitCube_restrict_eq_pi_lipschitz, MeasureTheory.Measure.pi_pi]
    apply CanonicallyOrderedAdd.prod_pos.mpr
    intro m _
    by_cases hmk : m = k
    · rw [hmk, hSk]
      by_cases hjk : j.1 k
      · simp only [hjk, ite_true]
        rw [Measure.restrict_apply measurableSet_Ioo]
        have heq : Set.Ioo (max (j.pt k) (l.pt k)) 1 ∩ Set.Icc (0:ℝ) 1
            = Set.Ioo (max (j.pt k) (l.pt k)) 1 := by
          ext t; constructor
          · rintro ⟨ht, _⟩; exact ht
          · intro ht
            refine ⟨ht, ⟨?_, ht.2.le⟩⟩
            exact ((lt_of_lt_of_le (hj k).1 (le_max_left _ _)).trans ht.1).le
        rw [heq, Real.volume_Ioo]
        simp only [ENNReal.ofReal_pos]
        have := max_lt (hj k).2 (hl k).2
        linarith
      · simp only [Bool.not_eq_true] at hjk
        simp only [hjk, Bool.false_eq_true, ite_false]
        rw [Measure.restrict_apply measurableSet_Ioo]
        have heq : Set.Ioo (0:ℝ) (min (j.pt k) (l.pt k)) ∩ Set.Icc (0:ℝ) 1
            = Set.Ioo (0:ℝ) (min (j.pt k) (l.pt k)) := by
          ext t; constructor
          · rintro ⟨ht, _⟩; exact ht
          · intro ht
            refine ⟨ht, ⟨ht.1.le, ?_⟩⟩
            exact ht.2.le.trans ((min_le_left _ _).trans (hj k).2.le)
        rw [heq, Real.volume_Ioo]
        simp only [ENNReal.ofReal_pos]
        have := lt_min (hj k).1 (hl k).1
        linarith
    · rw [hSm m hmk]
      by_cases hjmc : j.1 m
      · simp only [hjmc, ite_true]
        rw [Measure.restrict_apply measurableSet_Ici]
        have heq : Set.Ici (j.pt m) ∩ Set.Icc (0:ℝ) 1 = Set.Icc (j.pt m) 1 := by
          ext t; constructor
          · rintro ⟨hta, ⟨_, ht1⟩⟩; exact ⟨hta, ht1⟩
          · rintro ⟨hat, ht1⟩; exact ⟨hat, ⟨(hj m).1.le.trans hat, ht1⟩⟩
        rw [heq, Real.volume_Icc]
        simp only [ENNReal.ofReal_pos]
        linarith [(hj m).2]
      · simp only [Bool.not_eq_true] at hjmc
        simp only [hjmc, Bool.false_eq_true, ite_false]
        rw [Measure.restrict_apply measurableSet_Iic]
        have heq : Set.Iic (j.pt m) ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 (j.pt m) := by
          ext t; constructor
          · rintro ⟨hta, ⟨h0, _⟩⟩; exact ⟨h0, hta⟩
          · rintro ⟨h0, hta⟩; exact ⟨hta, ⟨h0, hta.trans (hj m).2.le⟩⟩
        rw [heq, Real.volume_Icc]
        simp only [ENNReal.ofReal_pos]
        linarith [(hj m).1]
  -- (2) B ⊆ {a | cvmInd j a ≠ cvmInd l a}: by construction, j's corner condition holds
  -- throughout B, and l's coordinate-k condition fails throughout B.
  have hBsub : Set.pi Set.univ S ⊆ {a | cvmInd j a ≠ cvmInd l a} := by
    intro a ha
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at ha
    have hamk := ha k
    rw [hSk] at hamk
    have hj1 : cvmInd j a = 1 := by
      unfold cvmInd
      rw [ite_eq_left]
      intro m
      by_cases hmk : m = k
      · rw [hmk]
        by_cases hjk : j.1 k
        · simp only [hjk, ite_true] at hamk ⊢
          exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hamk.1)
        · simp only [Bool.not_eq_true] at hjk
          simp only [hjk] at hamk ⊢
          exact le_of_lt (lt_of_lt_of_le hamk.2 (min_le_left _ _))
      · have ham := ha m
        rw [hSm m hmk] at ham
        by_cases hjm : j.1 m
        · simpa [hjm] using ham
        · simp only [Bool.not_eq_true] at hjm
          simpa [hjm] using ham
    have hl0 : cvmInd l a = 0 := by
      unfold cvmInd
      rw [ite_eq_right]
      unfold cornerLe
      push Not
      refine ⟨k, ?_⟩
      by_cases hjk : j.1 k
      · have hlk : l.1 k = false := by
          by_contra hcon
          simp only [Bool.not_eq_false] at hcon
          exact hk (hjk.trans hcon.symm)
        simp only [hjk, ite_true] at hamk
        rw [hlk]
        simp only [Bool.false_eq_true, ite_false]
        have : l.pt k < a k := lt_of_le_of_lt (le_max_right _ _) hamk.1
        linarith
      · simp only [Bool.not_eq_true] at hjk
        have hlk : l.1 k = true := by
          by_contra hcon
          simp only [Bool.not_eq_true] at hcon
          exact hk (hjk.trans hcon.symm)
        simp only [hjk] at hamk
        rw [hlk]
        simp only [ite_true]
        have : a k < l.pt k := lt_of_lt_of_le hamk.2 (min_le_right _ _)
        linarith
    simp only [Set.mem_ofPred_eq, hj1, hl0]
    norm_num
  -- (3) Combine: cvmDistSq j l = toReal(measure of diff set) ≥ toReal(measure of B) > 0.
  rw [cvmDistSq_eq_measure_diff]
  have hmono : (cvmP d) (Set.pi Set.univ S) ≤ (cvmP d) {a | cvmInd j a ≠ cvmInd l a} :=
    measure_mono hBsub
  have hfin : (cvmP d) {a | cvmInd j a ≠ cvmInd l a} ≠ ⊤ :=
    (measure_lt_top (cvmP d) _).ne
  have hpos' : (0:ENNReal) < (cvmP d) {a | cvmInd j a ≠ cvmInd l a} :=
    lt_of_lt_of_le hpos hmono
  exact ENNReal.toReal_pos hpos'.ne' hfin

end SteinGate
