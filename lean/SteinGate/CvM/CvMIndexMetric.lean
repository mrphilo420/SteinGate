/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A canonical pseudometric on `CvMIndex d`

`evidence_map.md`'s "what Part S does NOT yet do" section flags, as component (a) of the
single largest remaining gap toward tightness (the multi-level Dudley/Bernstein chaining
assembly), that "a metric structure on `CvMIndex d` (none exists — the natural candidate is
`sup` or `L²` distance between corner-CDF points)" is needed before a `DyadicNets` instance
can even be stated. This file supplies exactly that — the first, self-contained slice of
that gap, not the `DyadicNets` instance or the telescoping assembly itself (both remain
open , see the closing scope note).

**The construction.** The canonical choice for a process-indexed chaining argument is the
process's own `L²` pseudometric: `d(j,l) := ‖cvmInd j − cvmInd l‖_{L²(cvmP d)}`, i.e. the
square root of `∫ (cvmInd j a − cvmInd l a)² ∂(cvmP d)`. This is *not* an arbitrary
Euclidean distance between evaluation points — it is the pseudometric under which the
process is genuinely `1`-Lipschitz by construction (`d(j,l) = ‖X_j − X_l‖_{L²}` is what a
Dudley chaining bound is stated *in terms of*), matching `CvMBernsteinIncrement.lean`'s
`cvmIncrement_sq_mean`-style variance bookkeeping in spirit, though this file works with
the *uncentered* second moment directly (no need for `cornerCdf`-recentering here) since
that is all the pseudometric axioms require.

**Why the triangle inequality is easy here, not a Minkowski/Cauchy–Schwarz argument.**
`cvmInd j a ∈ {0, 1}` for every `j, a` (`cvmInd_bdd`), so for any three `0/1`-valued reals
`x, y, z`, `(x − z)² = |x − z| ≤ |x − y| + |y − z| = (x − y)² + (y − z)²` (squares and
absolute values coincide on differences of `{0,1}`-valued reals, and `|·|` obeys the
ordinary triangle inequality). Integrating this *pointwise* inequality gives
`cvmDistSq j l ≤ cvmDistSq j k + cvmDistSq k l` for the squared distances directly — genuine
content, but elementary, avoiding any Minkowski-inequality machinery. The metric triangle
inequality `d(j,l) ≤ d(j,k) + d(k,l)` then follows from `√(a+b) ≤ √a + √b` (`sqrt_add_le`
below) applied to `a = cvmDistSq j k`, `b = cvmDistSq k l`, combined with monotonicity of
`√` on `cvmDistSq j l ≤ cvmDistSq j k + cvmDistSq k l`.

**What this does NOT do.** This is only component (a) of the three-part gap
`evidence_map.md` describes for full tightness: a `DyadicNets (CvMIndex d) cvmDist`
instance (a genuine covering-number/total-boundedness construction, component (b)) and the
transitive-projection/telescoping-sum machinery stitching chaining levels together
(component (c), `SltDudley.lean`'s `dudley_chaining_bound_core`, ~800 lines) are both still
open . Nor does this file connect `cvmDist` back to `CvMBernsteinIncrement.lean`'s
`CvMCov`-based variance bookkeeping (a short but separate reconciliation, since
`cvmDistSq`'s uncentered second moment and `cvmIncrement_sq_mean`'s centered variance
differ by `(cornerCdf j.pt − cornerCdf l.pt)²`) — left for whichever future session actually
builds the `DyadicNets` instance and needs that connection.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-! ## A general real-number fact: `√(a+b) ≤ √a + √b` -/

/-- **Subadditivity of `√` on the nonnegative reals.** Not assumed to exist verbatim in
this mathlib pin (not found under that name); proved directly by squaring both (nonnegative)
sides: `(√a+√b)² = a+b+2√a√b ≥ a+b`, so `√(a+b) ≤ √((√a+√b)²) = √a+√b`. -/
theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hab : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) :=
        Real.sqrt_le_sqrt hab
    _ = Real.sqrt a + Real.sqrt b := by
        rw [Real.sqrt_sq (by positivity)]

/-! ## The squared `L²` pseudodistance on `CvMIndex d` -/

/-- **The squared `L²` pseudodistance** between two indices: `∫ (cvmInd j − cvmInd l)² dP`,
the uncentered second moment of the difference of the two `{0,1}`-valued indicator
functions, under the `Uniform([0,1]^d)` measure `cvmP d`. -/
noncomputable def cvmDistSq {d : ℕ} (j l : CvMIndex d) : ℝ :=
  ∫ a, (cvmInd j a - cvmInd l a) ^ 2 ∂(cvmP d)

theorem cvmDistSq_integrable {d : ℕ} (j l : CvMIndex d) :
    Integrable (fun a => (cvmInd j a - cvmInd l a) ^ 2) (cvmP d) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (((cvmInd_meas j).sub (cvmInd_meas l)).pow_const 2).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.sub_apply]
  rcases cvmInd_bdd j a with hj | hj <;> rcases cvmInd_bdd l a with hl | hl <;>
    rw [hj, hl] <;> norm_num

theorem cvmDistSq_nonneg {d : ℕ} (j l : CvMIndex d) : 0 ≤ cvmDistSq j l :=
  integral_nonneg (fun _ => sq_nonneg _)

@[simp]
theorem cvmDistSq_self {d : ℕ} (j : CvMIndex d) : cvmDistSq j j = 0 := by
  unfold cvmDistSq
  simp

theorem cvmDistSq_comm {d : ℕ} (j l : CvMIndex d) : cvmDistSq j l = cvmDistSq l j := by
  unfold cvmDistSq
  congr 1
  funext a
  ring

/-- **The pointwise pre-triangle inequality**, the elementary `{0,1}`-valued fact this
whole construction hinges on: for any three indices `j, k, l` and any sample point `a`,
`(cvmInd j a − cvmInd l a)² ≤ (cvmInd j a − cvmInd k a)² + (cvmInd k a − cvmInd l a)²`.
Since each `cvmInd _ a ∈ {0,1}`, the difference of any two lies in `{-1,0,1}`, on which
`x² = |x|`; the claim then reduces to the ordinary triangle inequality for `|·|`
(`abs_sub_le`). -/
theorem cvmInd_sub_sq_triangle {d : ℕ} (j k l : CvMIndex d) (a : Fin d → ℝ) :
    (cvmInd j a - cvmInd l a) ^ 2
      ≤ (cvmInd j a - cvmInd k a) ^ 2 + (cvmInd k a - cvmInd l a) ^ 2 := by
  have hsq : ∀ x y : ℝ, x = 0 ∨ x = 1 → y = 0 ∨ y = 1 → (x - y) ^ 2 = |x - y| := by
    intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> norm_num
  rw [hsq _ _ (cvmInd_bdd j a) (cvmInd_bdd l a), hsq _ _ (cvmInd_bdd j a) (cvmInd_bdd k a),
    hsq _ _ (cvmInd_bdd k a) (cvmInd_bdd l a)]
  calc |cvmInd j a - cvmInd l a|
      = |(cvmInd j a - cvmInd k a) + (cvmInd k a - cvmInd l a)| := by ring_nf
    _ ≤ |cvmInd j a - cvmInd k a| + |cvmInd k a - cvmInd l a| := abs_add_le _ _

/-- **The squared-pseudodistance triangle inequality**, obtained by integrating
`cvmInd_sub_sq_triangle` over `cvmP d`. -/
theorem cvmDistSq_triangle {d : ℕ} (j k l : CvMIndex d) :
    cvmDistSq j l ≤ cvmDistSq j k + cvmDistSq k l := by
  unfold cvmDistSq
  rw [← integral_add (cvmDistSq_integrable j k) (cvmDistSq_integrable k l)]
  apply integral_mono (cvmDistSq_integrable j l)
    ((cvmDistSq_integrable j k).add (cvmDistSq_integrable k l))
  intro a
  exact cvmInd_sub_sq_triangle j k l a

/-! ## The pseudometric itself -/

/-- **The canonical `L²` pseudodistance** on `CvMIndex d`: `√(cvmDistSq j l)`. -/
noncomputable def cvmDist {d : ℕ} (j l : CvMIndex d) : ℝ := Real.sqrt (cvmDistSq j l)

theorem cvmDist_nonneg {d : ℕ} (j l : CvMIndex d) : 0 ≤ cvmDist j l := Real.sqrt_nonneg _

@[simp]
theorem cvmDist_self {d : ℕ} (j : CvMIndex d) : cvmDist j j = 0 := by
  unfold cvmDist; simp

theorem cvmDist_comm {d : ℕ} (j l : CvMIndex d) : cvmDist j l = cvmDist l j := by
  unfold cvmDist; rw [cvmDistSq_comm]

/-- **The triangle inequality for `cvmDist`.** Chains `cvmDistSq_triangle` (squared
distances) through `sqrt_add_le` and monotonicity of `√`. -/
theorem cvmDist_triangle {d : ℕ} (j k l : CvMIndex d) :
    cvmDist j l ≤ cvmDist j k + cvmDist k l := by
  unfold cvmDist
  calc Real.sqrt (cvmDistSq j l)
      ≤ Real.sqrt (cvmDistSq j k + cvmDistSq k l) :=
        Real.sqrt_le_sqrt (cvmDistSq_triangle j k l)
    _ ≤ Real.sqrt (cvmDistSq j k) + Real.sqrt (cvmDistSq k l) :=
        sqrt_add_le (cvmDistSq_nonneg j k) (cvmDistSq_nonneg k l)

/-- **`CvMIndex d` is a genuine pseudometric space** under `cvmDist` — the metric structure
`evidence_map.md` flags as missing before a `DyadicNets` instance can be stated. Packaged
directly from `cvmDist_self`/`cvmDist_comm`/`cvmDist_triangle`; `edist`, the induced
uniformity/topology, and the bornology are all left at their mathlib defaults (derived from
`dist` via `UniformSpace.ofDist`/`Bornology.ofDist`), the standard way to build a
`PseudoMetricSpace` instance from just the three core axioms. -/
noncomputable instance instPseudoMetricSpaceCvMIndex {d : ℕ} : PseudoMetricSpace (CvMIndex d) where
  dist := cvmDist
  dist_self := cvmDist_self
  dist_comm := cvmDist_comm
  dist_triangle := cvmDist_triangle

/-! ## Connecting `cvmDist` to `cornerCdf`

`OPEN_OBLIGATIONS.md` Obligation #11's chaining assembly needs `cvmOscillationModulus`'s own
`cvmDist`-based closeness criterion connected to `CvMCombinedGrid.lean`'s (empirical +
`cornerCdf`-based) grid-tolerance guarantee. This closes the *population* half of that
connection directly. -/

/-- **`cornerCdf`'s gap is controlled by `cvmDistSq`.** Since `cvmInd j − cvmInd l` takes values
in `{-1,0,1}` (both `cvmInd`s are `{0,1}`-valued), `|x| = x²` pointwise, so `|E[cvmInd j −
cvmInd l]| ≤ E[|cvmInd j − cvmInd l|] = E[(cvmInd j − cvmInd l)²] = cvmDistSq j l` — no
same-corner hypothesis needed. Consequently `cvmDist j l < δ` implies `|cornerCdf j.1 j.pt −
cornerCdf l.1 l.pt| < δ²`: the direct link between the population metric `cvmDist` and the
`cornerCdf`-gap half of the combined grid's tolerance guarantee. -/
theorem abs_cornerCdf_sub_le_cvmDistSq {d : ℕ} (j l : CvMIndex d) :
    |cornerCdf j.1 j.pt - cornerCdf l.1 l.pt| ≤ cvmDistSq j l := by
  have hj_int : Integrable (cvmInd j) (cvmP d) := (cvmInd_memLp j).integrable (by norm_num)
  have hl_int : Integrable (cvmInd l) (cvmP d) := (cvmInd_memLp l).integrable (by norm_num)
  have hmean_eq : cornerCdf j.1 j.pt - cornerCdf l.1 l.pt
      = ∫ a, (cvmInd j a - cvmInd l a) ∂(cvmP d) := by
    rw [integral_sub hj_int hl_int, cvmInd_mean j, cvmInd_mean l]
  rw [hmean_eq]
  have hjensen : |∫ a, (cvmInd j a - cvmInd l a) ∂(cvmP d)|
      ≤ ∫ a, |cvmInd j a - cvmInd l a| ∂(cvmP d) :=
    abs_integral_le_integral_abs
  refine hjensen.trans ?_
  have habs_eq_sq : ∀ a, |cvmInd j a - cvmInd l a| = (cvmInd j a - cvmInd l a) ^ 2 := by
    intro a
    rcases cvmInd_bdd j a with hj | hj <;> rcases cvmInd_bdd l a with hl | hl <;>
      rw [hj, hl] <;> norm_num
  simp_rw [habs_eq_sq]
  rfl

end SteinGate
