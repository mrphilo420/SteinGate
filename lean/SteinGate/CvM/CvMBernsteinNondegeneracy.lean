/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Non-degeneracy of the CvM limit covariance: the origin counterexample and the corrected condition

`CvMBernsteinIncrement.lean`'s `cvmProcessRel_max_bernstein` (and its `cvmDist`-radius
restatement in `CvMBernsteinRadius.lean`) assumes the generic non-degeneracy hypothesis

`hv_pos : 0 < S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0)`,

i.e. that the local variance bookkeeping is *somewhere* strictly positive on `S`. This file
checks that hypothesis against the actual kernel and records three facts.

✔ **The hypothesis is not automatic.** `hv_pos_false`: for `d ≥ 1` the base point
  `l0 = (all-false corner, origin)` together with the all-true corner at the origin gives a
  two-element `S` on which `hv_pos` fails. The mechanism is exact and purely combinatorial:
  at `pt = 0` every coordinate of `crossFactorPair` and of `cornerCdf` collapses, so *all*
  covariances at the origin vanish. Equivalently, in indicator language: the all-true
  indicator at the origin is a.e. `1` (`cvmInd_highZero_ae_eq_one`) and the all-false
  indicator at the origin is a.e. `0` (`cvmInd_lowZero_ae_eq_zero`), so both are degenerate
  and carry no variance. See the docstring of `hv_pos_false` for the exact closed forms.
  The counterexample needs `d ≥ 1`: for `d = 0` the index type `CvMIndex 0` is a
  subsingleton (`card_le_one_of_d_zero`), so no two-element `S` exists.

✔ **The corrected sufficient condition.** `hv_pos_of_exists_variance_pos`: `hv_pos` holds as
  soon as a *single* `j ∈ S` has strictly positive `CvMCov`-variance relative to `l0`. This is
  the sharp form: the sup is positive exactly when some member is (the sup of a finite set
  of reals is positive iff some member is). So any use site only has to exhibit one
  non-degenerate pair, never control the whole sup at once.

✔ **A box-level certificate.** `CvMCov_self_eq` computes the diagonal exactly,
  `CvMCov j j = p (1 - p)` with `p = cornerCdf j.1 j.pt`, so `CvMCov j j > 0` iff the corner
  box of `j` is a nonempty proper sub-box of the cube (`0 < p < 1`).
  `hv_pos_of_indicator_ae_const` then packages this: if `l0`'s indicator is a.e. constant
  (e.g. `l0` sits at the origin or on a full cube face) and `j`'s corner box has
  `0 < cornerCdf j.1 j.pt < 1`, the variance term of `j` against `l0` is strictly positive.

⏳ Not formalized: the general statement that *every* covariance at `pt = 0` vanishes, and
  the identification of `hv_pos` failures with "the whole index set is a.e.-degenerate
  relative to `l0`" (a.e.-constancy of every `cvmInd j - cvmInd l0`).
-/
import SteinGate.CvM.CvMBernsteinIncrement

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-! ### The origin indices and the vanishing of the covariance there -/

/-- The origin `(0, …, 0)` of the unit cube, as a point of the compact index factor
`Fin d → Set.Icc 0 1`. -/
def cvmPtZero (d : ℕ) : Fin d → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, le_refl 0, zero_le_one⟩

/-- The all-high corner (`true` in every coordinate) evaluated at the origin. Its indicator
is identically `1` on the cube, since `cornerLe c a 0` asks for `0 ≤ a k` in every coordinate
when every `c k` is `true`. -/
def cvmIdxHighZero (d : ℕ) : CvMIndex d := (fun _ => true, cvmPtZero d)

/-- The all-low corner (`false` in every coordinate) evaluated at the origin. Its indicator
is `1` only at the single point `a = 0` of the cube (and hence is `0` a.e. for `d ≥ 1`),
since `cornerLe c a 0` asks for `a k ≤ 0` in every coordinate when every `c k` is `false`. -/
def cvmIdxLowZero (d : ℕ) : CvMIndex d := (fun _ => false, cvmPtZero d)

@[simp] lemma cvmIdxHighZero_pt (d : ℕ) : (cvmIdxHighZero d).pt = fun _ => 0 := rfl

@[simp] lemma cvmIdxLowZero_pt (d : ℕ) : (cvmIdxLowZero d).pt = fun _ => 0 := rfl

/-- A product over `Fin d` of a function that vanishes somewhere is zero. -/
private lemma prod_fin_eq_zero_of_pos {d : ℕ} {f : Fin d → ℝ}
    (k : Fin d) (hk : f k = 0) : (∏ k : Fin d, f k) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ k) hk

/-- `cornerCdf` of the all-high corner at the origin is `1`: the corner box is the whole
cube. -/
@[simp] lemma cornerCdf_highZero (d : ℕ) :
    cornerCdf (fun _ : Fin d => true) (fun _ => (0 : ℝ)) = 1 := by
  simp [cornerCdf]

/-- `cornerCdf` of the all-low corner at the origin is `0` for `d ≥ 1`: the corner box is a
single point (the origin). -/
@[simp] lemma cornerCdf_lowZero {d : ℕ} (hd : 0 < d) :
    cornerCdf (fun _ : Fin d => false) (fun _ => (0 : ℝ)) = 0 := by
  simp only [cornerCdf, Bool.false_eq_true, ite_false]
  exact prod_fin_eq_zero_of_pos ⟨0, hd⟩ rfl

@[simp] lemma crossFactorPair_highZero_highZero :
    crossFactorPair true true (0 : ℝ) 0 = 1 := by
  norm_num [crossFactorPair]

@[simp] lemma crossFactorPair_lowZero_lowZero :
    crossFactorPair false false (0 : ℝ) 0 = 0 := by
  norm_num [crossFactorPair]

@[simp] lemma crossFactorPair_highZero_lowZero :
    crossFactorPair true false (0 : ℝ) 0 = 0 := by
  norm_num [crossFactorPair]

@[simp] lemma crossFactorPair_lowZero_highZero :
    crossFactorPair false true (0 : ℝ) 0 = 0 := by
  norm_num [crossFactorPair]

/-- `crossPairProb` of the all-high corner with itself at the origin is `1`: the indicator
is identically `1` on the cube. -/
@[simp] lemma crossPairProb_highZero_highZero (d : ℕ) :
    crossPairProb (fun _ : Fin d => true) (fun _ => true)
      (fun _ => (0 : ℝ)) (fun _ => 0) = 1 := by
  simp [crossPairProb]

/-- `crossPairProb` of the all-low corner with itself at the origin is `0` for `d ≥ 1`. -/
@[simp] lemma crossPairProb_lowZero_lowZero {d : ℕ} (hd : 0 < d) :
    crossPairProb (fun _ : Fin d => false) (fun _ => false)
      (fun _ => (0 : ℝ)) (fun _ => 0) = 0 := by
  simp only [crossPairProb]
  exact prod_fin_eq_zero_of_pos ⟨0, hd⟩ (by simp [crossFactorPair])

/-- `crossPairProb` of the all-high corner against the all-low corner at the origin is `0`
for `d ≥ 1`. -/
@[simp] lemma crossPairProb_highZero_lowZero {d : ℕ} (hd : 0 < d) :
    crossPairProb (fun _ : Fin d => true) (fun _ : Fin d => false)
      (fun _ => (0 : ℝ)) (fun _ => 0) = 0 := by
  simp only [crossPairProb]
  exact prod_fin_eq_zero_of_pos ⟨0, hd⟩ (by simp [crossFactorPair])

/-- **Every `CvMCov` entry at the origin vanishes: the all-high corner with itself.** -/
@[simp] lemma CvMCov_highZero_highZero (d : ℕ) :
    CvMCov (cvmIdxHighZero d) (cvmIdxHighZero d) = 0 := by
  unfold CvMCov
  rw [cvmIdxHighZero_pt]
  simp [cvmIdxHighZero]

/-- **Every `CvMCov` entry at the origin vanishes: the all-low corner with itself.** -/
@[simp] lemma CvMCov_lowZero_lowZero {d : ℕ} (hd : 0 < d) :
    CvMCov (cvmIdxLowZero d) (cvmIdxLowZero d) = 0 := by
  unfold CvMCov
  rw [cvmIdxLowZero_pt]
  simp [cvmIdxLowZero, hd]

/-- **Every `CvMCov` entry at the origin vanishes: the all-high corner against the all-low
corner.** -/
@[simp] lemma CvMCov_highZero_lowZero {d : ℕ} (hd : 0 < d) :
    CvMCov (cvmIdxHighZero d) (cvmIdxLowZero d) = 0 := by
  unfold CvMCov
  rw [cvmIdxHighZero_pt, cvmIdxLowZero_pt]
  simp [cvmIdxHighZero, cvmIdxLowZero, hd]

/-- The all-high corner's indicator at the origin is identically `1` on the cube (the condition
`cornerLe (fun _ => true) a 0` is `0 ≤ a k` for every `k`), hence is a.e. `1`. -/
lemma cvmInd_highZero_ae_eq_one (d : ℕ) :
    cvmInd (cvmIdxHighZero d) =ᵐ[cvmP d] fun _ => 1 := by
  have hae : ∀ᵐ a ∂(cvmP d), a ∈ unitCube d := by
    rw [cvmP]
    exact MeasureTheory.ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))
  filter_upwards [hae] with a ha
  have hpt : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1 := fun k => Set.mem_pi.mp ha k (Set.mem_univ k)
  have hcl : cornerLe (cvmIdxHighZero d).1 a (fun _ : Fin d => (0 : ℝ)) := by
    intro k
    simpa [cvmIdxHighZero, cvmPtZero] using (hpt k).1
  change (if cornerLe (cvmIdxHighZero d).1 a (cvmIdxHighZero d).pt then (1 : ℝ) else 0) = 1
  rw [cvmIdxHighZero_pt, ite_eq_left hcl]

/-- The all-low corner's indicator at the origin is a.e. `0` for `d ≥ 1` (its corner box is
the single point `a = 0`): its mean is `cornerCdf = 0` and it is pointwise nonnegative. -/
lemma cvmInd_lowZero_ae_eq_zero {d : ℕ} (hd : 0 < d) :
    cvmInd (cvmIdxLowZero d) =ᵐ[cvmP d] fun _ => 0 := by
  have hint : Integrable (cvmInd (cvmIdxLowZero d)) (cvmP d) :=
    (cvmInd_memLp _).integrable (by norm_num)
  have hmean : (cvmP d)[cvmInd (cvmIdxLowZero d)] = 0 := by
    rw [cvmInd_mean]
    rw [show (cvmIdxLowZero d).1 = fun _ : Fin d => false from rfl, cvmIdxLowZero_pt]
    exact cornerCdf_lowZero hd
  have hnonneg : 0 ≤ cvmInd (cvmIdxLowZero d) := fun a => by
    rcases cvmInd_bdd (cvmIdxLowZero d) a with h | h <;> simp [h]
  exact (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hmean

/-- The two origin indices are distinct as soon as `d ≥ 1`. -/
lemma cvmIdxHighZero_ne_lowZero {d : ℕ} (hd : 0 < d) :
    cvmIdxHighZero d ≠ cvmIdxLowZero d := by
  intro h
  have h' := congrArg (fun j : CvMIndex d => j.1 ⟨0, hd⟩) h
  simp [cvmIdxHighZero, cvmIdxLowZero] at h'

/-! ### Goal 1: the reviewer's counterexample, verified -/

/-- At `d = 0` the index type `CvMIndex 0 = Corner 0 × (Fin 0 → Set.Icc 0 1)` is a
subsingleton, so no finset of indices can have cardinality two. This is why
`hv_pos_false` needs the hypothesis `0 < d`: the empty-dimensional case cannot host a
two-point degeneracy (and `hv_pos` is vacuous there, since every index is the same). -/
theorem card_le_one_of_d_zero (S : Finset (CvMIndex 0)) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a b _ _
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- **`hv_pos` is false as stated.** For every `d ≥ 1` there are a base point `l0` and a
two-element `S` whose `CvMCov`-sup is `0`, so `0 < S.sup' hS (…)` fails.

The witness is `l0 = cvmIdxLowZero d` (all-low corner at the origin) and
`S = {cvmIdxHighZero d, cvmIdxLowZero d}`. At `pt = 0` the kernel degenerates exactly:

* `cornerCdf` of the all-high corner is `∏ k, (1 - 0) = 1` (the full cube);
* `cornerCdf` of a corner with a `false` coordinate is `∏ k, 0 = 0` for `d ≥ 1`;
* `crossFactorPair` at `(0, 0)` is `1 - max 0 0 = 1` on the `true`/`true` branch and
  `min 0 0 = 0` or `max 0 (0 - 0) = 0` on every other branch;

so all three of `CvMCov j j`, `CvMCov j l0`, `CvMCov l0 l0` vanish and the sup is `0`.
This is the closed-form counterpart of the reviewer's indicator picture: `cvmInd` of the
all-true origin index is a.e. `1` (`cvmInd_highZero_ae_eq_one`) and of the all-false origin
index is a.e. `0` (`cvmInd_lowZero_ae_eq_zero`), so neither carries variance.

There is no counterexample at `d = 0`: `CvMIndex 0 = Corner 0 × (Fin 0 → Set.Icc 0 1)` is a
subsingleton (`card_le_one_of_d_zero`), so `S.card = 2` is impossible and `hv_pos` is vacuous
there. -/
theorem hv_pos_false {d : ℕ} (hd : 0 < d) :
    ∃ (l0 : CvMIndex d) (S : Finset (CvMIndex d)) (hS : S.Nonempty),
      S.card = 2 ∧
        ¬ 0 < S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) := by
  refine ⟨cvmIdxLowZero d, {cvmIdxHighZero d, cvmIdxLowZero d}, ?_, ?_⟩
  · exact ⟨cvmIdxHighZero d, Finset.mem_insert_self _ _⟩
  · refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simpa using (cvmIdxHighZero_ne_lowZero hd))]
      simp
    · have hsup : ({cvmIdxHighZero d, cvmIdxLowZero d} : Finset (CvMIndex d)).sup'
          ⟨cvmIdxHighZero d, Finset.mem_insert_self _ _⟩
          (fun j => CvMCov j j - 2 * CvMCov j (cvmIdxLowZero d)
            + CvMCov (cvmIdxLowZero d) (cvmIdxLowZero d)) = 0 := by
        apply Finset.sup'_eq_of_forall
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp [hd]
        · simp [hd]
      rw [hsup]
      exact lt_irrefl 0

/-! ### Goal 2: the corrected sufficient condition -/

/-- **The corrected non-degeneracy condition.** `hv_pos` holds as soon as a *single* member
of `S` has strictly positive `CvMCov`-variance relative to the base point `l0`. This is the
sharp form of the hypothesis: a finite sup of reals is positive iff some member is positive,
so exhibiting one non-degenerate pair suffices at every use site. -/
theorem hv_pos_of_exists_variance_pos {d : ℕ} {l0 : CvMIndex d} {S : Finset (CvMIndex d)}
    (hS : S.Nonempty)
    (h : ∃ j ∈ S, 0 < CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) :
    0 < S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) := by
  obtain ⟨j, hjS, hjpos⟩ := h
  exact hjpos.trans_le (Finset.le_sup' (fun j => CvMCov j j - 2 * CvMCov j l0
    + CvMCov l0 l0) hjS)

/-! ### Goal 3: the box-level certificate -/

/-- **The diagonal of `CvMCov` is exactly Bernoulli variance.** Since `cvmInd j` takes only
the values `0` and `1`, its second moment equals its mean, and
`CvMCov j j = Var(cvmInd j) = p - p² = p (1 - p)` with `p = cornerCdf j.1 j.pt` the volume
of `j`'s corner box. In particular `CvMCov j j > 0` exactly when that box has volume strictly
between `0` and `1`. -/
theorem CvMCov_self_eq {d : ℕ} (j : CvMIndex d) :
    CvMCov j j = cornerCdf j.1 j.pt * (1 - cornerCdf j.1 j.pt) := by
  have hcov : CvMCov j j = Var[cvmInd j; cvmP d] := by
    rw [← covariance_self (cvmInd_meas j).aemeasurable, cvmInd_cov]
  have hsq : (cvmP d)[cvmInd j ^ 2] = (cvmP d)[cvmInd j] := by
    apply integral_congr_ae
    filter_upwards with a
    rw [Pi.pow_apply]
    rcases cvmInd_bdd j a with h | h <;> simp [h]
  rw [hcov, variance_eq_sub (cvmInd_memLp j), hsq, cvmInd_mean j]
  ring

/-- Covariance with an a.e. constant random variable is zero. -/
private lemma covariance_eq_zero_of_ae_eq_const_right {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {c : ℝ}
    (h : Y =ᵐ[μ] fun _ => c) : cov[X, Y; μ] = 0 := by
  have hY : μ[Y] = c := by
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]
  rw [covariance, hY]
  have hzero : (fun a => (X a - μ[X]) * (Y a - c)) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [h] with a ha
    rw [ha, sub_self, mul_zero]
  rw [integral_congr_ae hzero, integral_zero]

/-- **`CvMCov` against an a.e.-constant indicator vanishes.** -/
theorem CvMCov_eq_zero_of_ae_eq_const_right {d : ℕ} {j l : CvMIndex d} {c : ℝ}
    (h : cvmInd l =ᵐ[cvmP d] fun _ => c) : CvMCov j l = 0 := by
  rw [← cvmInd_cov j l]
  exact covariance_eq_zero_of_ae_eq_const_right h

/-- **A box-level sufficient condition for `hv_pos`.** If `l0`'s indicator is a.e. constant
(equivalently `l0`'s corner box is a.e. trivial: a full cube, an empty box, or a lower
dimensional face), then its covariance with anything and its own variance both vanish, and
the variance term of any `j` whose corner box has volume `p ∈ (0, 1)` reduces to the strictly
positive Bernoulli variance `p (1 - p)`. -/
theorem hv_pos_of_indicator_ae_const {d : ℕ} {l0 j : CvMIndex d} {c : ℝ}
    (hl0 : cvmInd l0 =ᵐ[cvmP d] fun _ => c)
    (hp0 : 0 < cornerCdf j.1 j.pt) (hp1 : cornerCdf j.1 j.pt < 1) :
    0 < CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0 := by
  have hjj : CvMCov j j = cornerCdf j.1 j.pt * (1 - cornerCdf j.1 j.pt) :=
    CvMCov_self_eq j
  have hjl : CvMCov j l0 = 0 := CvMCov_eq_zero_of_ae_eq_const_right hl0
  have hll : CvMCov l0 l0 = 0 := CvMCov_eq_zero_of_ae_eq_const_right hl0
  rw [hjj, hjl, hll]
  have : 0 < 1 - cornerCdf j.1 j.pt := by linarith
  nlinarith [mul_pos hp0 this]

/-- **The corrected non-degeneracy condition in box terms.** This is the form a chaining use
site can discharge directly: one member `j` of `S` whose corner box has volume strictly
between `0` and `1`, against a base point whose indicator is a.e. constant, already forces
`hv_pos` for the whole local variance sup. -/
theorem hv_pos_of_box {d : ℕ} {l0 : CvMIndex d} {S : Finset (CvMIndex d)} {c : ℝ}
    (hS : S.Nonempty) (hl0 : cvmInd l0 =ᵐ[cvmP d] fun _ => c)
    (hbox : ∃ j ∈ S, 0 < cornerCdf j.1 j.pt ∧ cornerCdf j.1 j.pt < 1) :
    0 < S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) := by
  obtain ⟨j, hjS, hp0, hp1⟩ := hbox
  exact hv_pos_of_exists_variance_pos hS
    ⟨j, hjS, hv_pos_of_indicator_ae_const hl0 hp0 hp1⟩

/-- **A concrete box-level certificate.** With the all-high corner at the origin as the base
point (whose indicator is a.e. `1`), any single `j ∈ S` whose corner box has volume strictly
between `0` and `1` forces `hv_pos`. This shows the corrected condition is satisfiable and
gives a directly checkable sufficient condition at a chaining use site. The same statement
holds with the all-low corner at the origin as base, via `cvmInd_lowZero_ae_eq_zero`. -/
theorem hv_pos_of_box_highZero {d : ℕ} {S : Finset (CvMIndex d)} (hS : S.Nonempty)
    (hbox : ∃ j ∈ S, 0 < cornerCdf j.1 j.pt ∧ cornerCdf j.1 j.pt < 1) :
    0 < S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j (cvmIdxHighZero d)
      + CvMCov (cvmIdxHighZero d) (cvmIdxHighZero d)) :=
  hv_pos_of_box hS (cvmInd_highZero_ae_eq_one d) hbox

end SteinGate
