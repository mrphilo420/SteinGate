/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Left-fixed cylinders: the analytic three-mode family (paper 19, Steps 0, 2, 4 of CONJ1)

This is the *analytic-family* part of the hypothesis `TwoModeWindow a0 δ` of
`LeeYangFixedEndLimitAssembly.lean` (the packaging `TwoModeData` of `LeeYangFixedEndLimitStep4.lean`).
Items (c), (d), (e) of `docs/notes_agent_fixed_end_proof/conj1/CONJ1.md`:

* (c) the three simple roots of the characteristic cubic continue analytically in `z`
  (`LeeYangFixedEndTwoModeFamilyRoot.exists_analytic_root`, inverse function theorem);
* (d) the Lagrange three-mode formula `q n = c1 λ1^n + c2 λ2^n + c3 λ3^n`,
  `c_j = A(λ_j)/P'(λ_j)` (`LeeYangFixedEndTwoModeFamilyLagrange.three_mode_formula`);
* (e) dominance by continuity: strict dominance `‖λ3‖ < ‖λ1‖, ‖λ2‖` at one base point `z0` yields
  `‖λ3‖ ≤ ratio · ‖λ_j‖` (`j = 1, 2`) with `ratio < 1` on a disc, the coefficients `c1, c2` stay
  nonzero there, and `R_n = (c3/c2)(λ3/λ2)^n` obeys `‖R_n‖ ≤ C ratio^n`.

## The interface (what the consuming agent plugs in)

Generic data (nothing about `Qleft` is used in this file):

* `e1 e2 e3 : ℂ → ℂ` analytic at `z0`: the coefficients of the characteristic cubic
  `Y^3 - e1 Y^2 + e2 Y - e3` (for the rotated cubic of paper 19 with `x = a^2`:
  `e1 z = x^2 + x + (z + z⁻¹)`, `e2 z = 1 - x^2 + x(1-x)(z + z⁻¹)`, `e3 z = x (1-x)^3`);
* `q : ℕ → ℂ → ℂ` with `q 0, q 1, q 2` analytic at `z0` and the recurrence
  `q (n+3) z = e1 z * q (n+2) z - e2 z * q (n+1) z + e3 z * q n z` for `z` near `z0`
  (for paper 19: `q n z = qrot a z n = Qleft a z (n+1) / z^(n+1)`; this is `qrot_rec`);
* three complex numbers `l1 l2 l3` (the base eigenvalues at `z0`).

Hypotheses ("finite facts" F2, F3 and the base-point dominance, to be supplied by the other agent):

* `l1 l2 l3` are pairwise distinct roots of the cubic at `z0` (F2: simple roots);
* `‖l3‖ < ‖l1‖` and `‖l3‖ < ‖l2‖` (strict dominance at the base point);
* the Lagrange coefficients of the two dominant modes are nonzero at `z0`:
  `lagC (e1 z0) (e2 z0) (q 0 z0) (q 1 z0) (q 2 z0) l1 l2 l3 ≠ 0` and the same with `l2 l1 l3`
  (F3: `A(λ_j) ≠ 0`; `lagC e1 e2 q0 q1 q2 a b c = A(a) / ((a-b)(a-c))` and `(a-b)(a-c) = P'(a)`,
  `cubicDeriv_of_roots`).

Conclusion (`exists_threeModeFamily`): a `ThreeModeFamily e1 e2 e3 q z0`, i.e. a radius `r > 0` and
functions `lam1 lam2 lam3 c1 c2 c3 : ℂ → ℂ`, differentiable (hence analytic) on `ball z0 r`, with

* `lam_j z0 = l_j`; `lam_j z` are pairwise distinct roots of the cubic at `z`;
* `q n z = c1 z * lam1 z ^ n + c2 z * lam2 z ^ n + c3 z * lam3 z ^ n` for all `n`, `z ∈ ball z0 r`;
* `c_j z = lagC ...` (the explicit Lagrange coefficients), `c1 z ≠ 0`, `c2 z ≠ 0`;
* `ratio ∈ [0,1)` with `‖lam3 z‖ ≤ ratio * ‖lam1 z‖`, `‖lam3 z‖ ≤ ratio * ‖lam2 z‖`
  and `lam1 z ≠ 0`, `lam2 z ≠ 0`;
* `‖c3 z / c2 z * (lam3 z / lam2 z) ^ n‖ ≤ C * ratio ^ n` for all `n`, `z ∈ ball z0 r`.

Hence, on the disc, `q n z = c2 z * lam2 z ^ n * (1 + (c1 z / c2 z) * (lam1 z / lam2 z) ^ n + R n z)`
with `R n z = c3 z / c2 z * (lam3 z / lam2 z)^n` (`ThreeModeFamily.decomp`).  The log branches
`ℓ = log (lam1/lam2)`, `k = log (c1/c2)` (so that `exp (n ℓ + k) = (c1/c2) (lam1/lam2)^n`)
are *not* constructed here; `ThreeModeFamily.exp_form` shows how they enter, and
`LeeYangFixedEndTwoModeFamilyWitness.lean` assembles a `TwoModeWitness` from them.

No `sorry`, no `native_decide`.
-/
import SteinGate.LeeYang.LeeYangFixedEndTwoModeFamilyLagrange

namespace SteinGate
namespace FixedEndCylinder
namespace TwoModeFamily

open Complex Filter Topology Metric

/-- **The analytic three-mode family** on a disc around `z0`. -/
structure ThreeModeFamily (e1 e2 e3 : ℂ → ℂ) (q : ℕ → ℂ → ℂ) (z0 : ℂ) where
  r : ℝ
  r_pos : 0 < r
  lam1 : ℂ → ℂ
  lam2 : ℂ → ℂ
  lam3 : ℂ → ℂ
  c1 : ℂ → ℂ
  c2 : ℂ → ℂ
  c3 : ℂ → ℂ
  ratio : ℝ
  C : ℝ
  ratio_nonneg : 0 ≤ ratio
  ratio_lt_one : ratio < 1
  lam1_diff : DifferentiableOn ℂ lam1 (ball z0 r)
  lam2_diff : DifferentiableOn ℂ lam2 (ball z0 r)
  lam3_diff : DifferentiableOn ℂ lam3 (ball z0 r)
  c1_diff : DifferentiableOn ℂ c1 (ball z0 r)
  c2_diff : DifferentiableOn ℂ c2 (ball z0 r)
  c3_diff : DifferentiableOn ℂ c3 (ball z0 r)
  root1 : ∀ z ∈ ball z0 r, cubic (e1 z) (e2 z) (e3 z) (lam1 z) = 0
  root2 : ∀ z ∈ ball z0 r, cubic (e1 z) (e2 z) (e3 z) (lam2 z) = 0
  root3 : ∀ z ∈ ball z0 r, cubic (e1 z) (e2 z) (e3 z) (lam3 z) = 0
  ne12 : ∀ z ∈ ball z0 r, lam1 z ≠ lam2 z
  ne13 : ∀ z ∈ ball z0 r, lam1 z ≠ lam3 z
  ne23 : ∀ z ∈ ball z0 r, lam2 z ≠ lam3 z
  c1_eq : ∀ z ∈ ball z0 r, c1 z =
    lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (lam1 z) (lam2 z) (lam3 z)
  c2_eq : ∀ z ∈ ball z0 r, c2 z =
    lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (lam2 z) (lam1 z) (lam3 z)
  c3_eq : ∀ z ∈ ball z0 r, c3 z =
    lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (lam3 z) (lam1 z) (lam2 z)
  c1_ne : ∀ z ∈ ball z0 r, c1 z ≠ 0
  c2_ne : ∀ z ∈ ball z0 r, c2 z ≠ 0
  formula : ∀ n, ∀ z ∈ ball z0 r, q n z = c1 z * lam1 z ^ n + c2 z * lam2 z ^ n + c3 z * lam3 z ^ n
  lam1_ne : ∀ z ∈ ball z0 r, lam1 z ≠ 0
  lam2_ne : ∀ z ∈ ball z0 r, lam2 z ≠ 0
  dom1 : ∀ z ∈ ball z0 r, ‖lam3 z‖ ≤ ratio * ‖lam1 z‖
  dom2 : ∀ z ∈ ball z0 r, ‖lam3 z‖ ≤ ratio * ‖lam2 z‖
  R_bound : ∀ n, ∀ z ∈ ball z0 r, ‖c3 z / c2 z * (lam3 z / lam2 z) ^ n‖ ≤ C * ratio ^ n

/-- Pointwise data used to extract a disc from eventual statements. -/
private structure PointData (e1 e2 e3 : ℂ → ℂ) (q : ℕ → ℂ → ℂ)
    (L1 L2 L3 : ℂ → ℂ) (ratio C0 : ℝ) (z : ℂ) : Prop where
  rec_ : ∀ n, q (n + 3) z = e1 z * q (n + 2) z - e2 z * q (n + 1) z + e3 z * q n z
  root1 : cubic (e1 z) (e2 z) (e3 z) (L1 z) = 0
  root2 : cubic (e1 z) (e2 z) (e3 z) (L2 z) = 0
  root3 : cubic (e1 z) (e2 z) (e3 z) (L3 z) = 0
  d12 : L1 z - L2 z ≠ 0
  d13 : L1 z - L3 z ≠ 0
  d23 : L2 z - L3 z ≠ 0
  c1ne : lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L1 z) (L2 z) (L3 z) ≠ 0
  c2ne : lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L2 z) (L1 z) (L3 z) ≠ 0
  dom1 : ‖L3 z‖ < ratio * ‖L1 z‖
  dom2 : ‖L3 z‖ < ratio * ‖L2 z‖
  cbound : ‖lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L3 z) (L1 z) (L2 z) /
      lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L2 z) (L1 z) (L3 z)‖ ≤ C0
  dL1 : DifferentiableAt ℂ L1 z
  dL2 : DifferentiableAt ℂ L2 z
  dL3 : DifferentiableAt ℂ L3 z
  dc1 : DifferentiableAt ℂ (fun w => lagC (e1 w) (e2 w) (q 0 w) (q 1 w) (q 2 w)
    (L1 w) (L2 w) (L3 w)) z
  dc2 : DifferentiableAt ℂ (fun w => lagC (e1 w) (e2 w) (q 0 w) (q 1 w) (q 2 w)
    (L2 w) (L1 w) (L3 w)) z
  dc3 : DifferentiableAt ℂ (fun w => lagC (e1 w) (e2 w) (q 0 w) (q 1 w) (q 2 w)
    (L3 w) (L1 w) (L2 w)) z

/-- Analyticity of the Lagrange coefficient as a function of the parameter. -/
theorem analyticAt_lagC {e1 e2 q0 q1 q2 a b c : ℂ → ℂ} {z0 : ℂ}
    (he1 : AnalyticAt ℂ e1 z0) (he2 : AnalyticAt ℂ e2 z0)
    (hq0 : AnalyticAt ℂ q0 z0) (hq1 : AnalyticAt ℂ q1 z0) (hq2 : AnalyticAt ℂ q2 z0)
    (ha : AnalyticAt ℂ a z0) (hb : AnalyticAt ℂ b z0) (hc : AnalyticAt ℂ c z0)
    (hden : (a z0 - b z0) * (a z0 - c z0) ≠ 0) :
    AnalyticAt ℂ (fun z => lagC (e1 z) (e2 z) (q0 z) (q1 z) (q2 z) (a z) (b z) (c z)) z0 := by
  unfold lagC lagA
  have hnum : AnalyticAt ℂ (fun z => q0 z * a z ^ 2 + (q1 z - e1 z * q0 z) * a z +
      (q2 z - e1 z * q1 z + e2 z * q0 z)) z0 :=
    ((hq0.mul (ha.pow 2)).add ((hq1.sub (he1.mul hq0)).mul ha)).add
      ((hq2.sub (he1.mul hq1)).add (he2.mul hq0))
  have hden_an : AnalyticAt ℂ (fun z => (a z - b z) * (a z - c z)) z0 :=
    (ha.sub hb).mul (ha.sub hc)
  exact hnum.div hden_an hden

/-- **(c)+(d)+(e): the analytic three-mode family.**  See the header docstring for the
interface and the meaning of every hypothesis. -/
theorem exists_threeModeFamily {e1 e2 e3 : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {z0 l1 l2 l3 : ℂ}
    (he1 : AnalyticAt ℂ e1 z0) (he2 : AnalyticAt ℂ e2 z0) (he3 : AnalyticAt ℂ e3 z0)
    (hq0 : AnalyticAt ℂ (q 0) z0) (hq1 : AnalyticAt ℂ (q 1) z0) (hq2 : AnalyticAt ℂ (q 2) z0)
    (hrec : ∀ᶠ z in 𝓝 z0, ∀ n,
      q (n + 3) z = e1 z * q (n + 2) z - e2 z * q (n + 1) z + e3 z * q n z)
    (hr1 : cubic (e1 z0) (e2 z0) (e3 z0) l1 = 0)
    (hr2 : cubic (e1 z0) (e2 z0) (e3 z0) l2 = 0)
    (hr3 : cubic (e1 z0) (e2 z0) (e3 z0) l3 = 0)
    (h12 : l1 ≠ l2) (h13 : l1 ≠ l3) (h23 : l2 ≠ l3)
    (hd1 : ‖l3‖ < ‖l1‖) (hd2 : ‖l3‖ < ‖l2‖)
    (hc1 : lagC (e1 z0) (e2 z0) (q 0 z0) (q 1 z0) (q 2 z0) l1 l2 l3 ≠ 0)
    (hc2 : lagC (e1 z0) (e2 z0) (q 0 z0) (q 1 z0) (q 2 z0) l2 l1 l3 ≠ 0) :
    ∃ F : ThreeModeFamily e1 e2 e3 q z0, F.lam1 z0 = l1 ∧ F.lam2 z0 = l2 ∧ F.lam3 z0 = l3 := by
  -- (c) analytic continuation of the three simple roots
  have s1 : cubicDeriv (e1 z0) (e2 z0) l1 ≠ 0 := by
    rw [cubicDeriv_of_roots hr1 hr2 hr3 h12 h13 h23]
    exact mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h13)
  have s2 : cubicDeriv (e1 z0) (e2 z0) l2 ≠ 0 := by
    rw [cubicDeriv_of_roots hr2 hr1 hr3 h12.symm h23 h13]
    exact mul_ne_zero (sub_ne_zero.2 h12.symm) (sub_ne_zero.2 h23)
  have s3 : cubicDeriv (e1 z0) (e2 z0) l3 ≠ 0 := by
    rw [cubicDeriv_of_roots hr3 hr1 hr2 h13.symm h23.symm h12]
    exact mul_ne_zero (sub_ne_zero.2 h13.symm) (sub_ne_zero.2 h23.symm)
  obtain ⟨L1, L1z, L1a, L1r⟩ := exists_analytic_root he1 he2 he3 hr1 s1
  obtain ⟨L2, L2z, L2a, L2r⟩ := exists_analytic_root he1 he2 he3 hr2 s2
  obtain ⟨L3, L3z, L3a, L3r⟩ := exists_analytic_root he1 he2 he3 hr3 s3
  -- distinctness near z0
  have ev12 : ∀ᶠ z in 𝓝 z0, L1 z - L2 z ≠ 0 :=
    (L1a.continuousAt.sub L2a.continuousAt).eventually_ne
      (by simpa [Pi.sub_apply, L1z, L2z] using sub_ne_zero.2 h12)
  have ev13 : ∀ᶠ z in 𝓝 z0, L1 z - L3 z ≠ 0 :=
    (L1a.continuousAt.sub L3a.continuousAt).eventually_ne
      (by simpa [Pi.sub_apply, L1z, L3z] using sub_ne_zero.2 h13)
  have ev23 : ∀ᶠ z in 𝓝 z0, L2 z - L3 z ≠ 0 :=
    (L2a.continuousAt.sub L3a.continuousAt).eventually_ne
      (by simpa [Pi.sub_apply, L2z, L3z] using sub_ne_zero.2 h23)
  -- the Lagrange coefficients as functions, analytic at z0
  have hn1 : (L1 z0 - L2 z0) * (L1 z0 - L3 z0) ≠ 0 := by
    rw [L1z, L2z, L3z]; exact mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h13)
  have hn2 : (L2 z0 - L1 z0) * (L2 z0 - L3 z0) ≠ 0 := by
    rw [L1z, L2z, L3z]; exact mul_ne_zero (sub_ne_zero.2 h12.symm) (sub_ne_zero.2 h23)
  have hn3 : (L3 z0 - L1 z0) * (L3 z0 - L2 z0) ≠ 0 := by
    rw [L1z, L2z, L3z]; exact mul_ne_zero (sub_ne_zero.2 h13.symm) (sub_ne_zero.2 h23.symm)
  have C1a := analyticAt_lagC he1 he2 hq0 hq1 hq2 L1a L2a L3a hn1
  have C2a := analyticAt_lagC he1 he2 hq0 hq1 hq2 L2a L1a L3a hn2
  have C3a := analyticAt_lagC he1 he2 hq0 hq1 hq2 L3a L1a L2a hn3
  -- nonvanishing of c1, c2 near z0
  have hc1' : lagC (e1 z0) (e2 z0) (q 0 z0) (q 1 z0) (q 2 z0) (L1 z0) (L2 z0) (L3 z0) ≠ 0 := by
    rw [L1z, L2z, L3z]; exact hc1
  have hc2' : lagC (e1 z0) (e2 z0) (q 0 z0) (q 1 z0) (q 2 z0) (L2 z0) (L1 z0) (L3 z0) ≠ 0 := by
    rw [L1z, L2z, L3z]; exact hc2
  have evc1 := C1a.continuousAt.eventually_ne hc1'
  have evc2 := C2a.continuousAt.eventually_ne hc2'
  -- (e) dominance by continuity
  set m : ℝ := min ‖l1‖ ‖l2‖ with hm
  have hm3 : ‖l3‖ < m := lt_min hd1 hd2
  have hmpos : 0 < m := lt_of_le_of_lt (norm_nonneg l3) hm3
  set ratio : ℝ := (‖l3‖ + m) / (2 * m) with hratio
  have hratio0 : 0 ≤ ratio := by
    have := norm_nonneg l3
    positivity
  have hratio1 : ratio < 1 := by
    rw [hratio, div_lt_one (by positivity)]
    linarith
  have hrm : ratio * m = (‖l3‖ + m) / 2 := by
    rw [hratio]; field_simp
  have base1 : ‖L3 z0‖ < ratio * ‖L1 z0‖ := by
    rw [L3z, L1z]
    have : ratio * m ≤ ratio * ‖l1‖ := mul_le_mul_of_nonneg_left (min_le_left _ _) hratio0
    linarith
  have base2 : ‖L3 z0‖ < ratio * ‖L2 z0‖ := by
    rw [L3z, L2z]
    have : ratio * m ≤ ratio * ‖l2‖ := mul_le_mul_of_nonneg_left (min_le_right _ _) hratio0
    linarith
  have evd1 : ∀ᶠ z in 𝓝 z0, ‖L3 z‖ < ratio * ‖L1 z‖ :=
    L3a.continuousAt.norm.eventually_lt (continuousAt_const.mul L1a.continuousAt.norm) base1
  have evd2 : ∀ᶠ z in 𝓝 z0, ‖L3 z‖ < ratio * ‖L2 z‖ :=
    L3a.continuousAt.norm.eventually_lt (continuousAt_const.mul L2a.continuousAt.norm) base2
  -- boundedness of c3 / c2 near z0
  have hc2a : (fun z => lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L2 z) (L1 z) (L3 z)) z0 ≠ 0 :=
    hc2'
  have hratioC : ContinuousAt (fun z =>
      lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L3 z) (L1 z) (L2 z) /
      lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L2 z) (L1 z) (L3 z)) z0 :=
    C3a.continuousAt.div C2a.continuousAt hc2a
  set C0 : ℝ := ‖lagC (e1 z0) (e2 z0) (q 0 z0) (q 1 z0) (q 2 z0) (L3 z0) (L1 z0) (L2 z0) /
      lagC (e1 z0) (e2 z0) (q 0 z0) (q 1 z0) (q 2 z0) (L2 z0) (L1 z0) (L3 z0)‖ + 1 with hC0
  have evcb : ∀ᶠ z in 𝓝 z0, ‖lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L3 z) (L1 z) (L2 z) /
      lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L2 z) (L1 z) (L3 z)‖ ≤ C0 := by
    have hlt : ‖lagC (e1 z0) (e2 z0) (q 0 z0) (q 1 z0) (q 2 z0) (L3 z0) (L1 z0) (L2 z0) /
      lagC (e1 z0) (e2 z0) (q 0 z0) (q 1 z0) (q 2 z0) (L2 z0) (L1 z0) (L3 z0)‖ < C0 := by
      rw [hC0]; linarith
    exact (hratioC.norm.eventually_lt continuousAt_const hlt).mono fun z hz => hz.le
  -- differentiability near z0
  have evL1 := analyticAt_iff_eventually_differentiableAt.1 L1a
  have evL2 := analyticAt_iff_eventually_differentiableAt.1 L2a
  have evL3 := analyticAt_iff_eventually_differentiableAt.1 L3a
  have evC1 := analyticAt_iff_eventually_differentiableAt.1 C1a
  have evC2 := analyticAt_iff_eventually_differentiableAt.1 C2a
  have evC3 := analyticAt_iff_eventually_differentiableAt.1 C3a
  -- collect
  have hall : ∀ᶠ z in 𝓝 z0, PointData e1 e2 e3 q L1 L2 L3 ratio C0 z := by
    filter_upwards [hrec, L1r, L2r, L3r, ev12, ev13, ev23, evc1, evc2, evd1, evd2, evcb,
      evL1, evL2, evL3, evC1, evC2, evC3] with z a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
      a15 a16 a17 a18
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff_ball.1 hall
  have hnorm_pos : ∀ z ∈ ball z0 r, ∀ L : ℂ → ℂ, ‖L3 z‖ < ratio * ‖L z‖ → L z ≠ 0 := by
    intro z hz L h hL
    rw [hL, norm_zero, mul_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  refine ⟨
    { r := r, r_pos := hr0
      lam1 := L1, lam2 := L2, lam3 := L3
      c1 := fun z => lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L1 z) (L2 z) (L3 z)
      c2 := fun z => lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L2 z) (L1 z) (L3 z)
      c3 := fun z => lagC (e1 z) (e2 z) (q 0 z) (q 1 z) (q 2 z) (L3 z) (L1 z) (L2 z)
      ratio := ratio, C := C0
      ratio_nonneg := hratio0, ratio_lt_one := hratio1
      lam1_diff := fun z hz => (hr z hz).dL1.differentiableWithinAt
      lam2_diff := fun z hz => (hr z hz).dL2.differentiableWithinAt
      lam3_diff := fun z hz => (hr z hz).dL3.differentiableWithinAt
      c1_diff := fun z hz => (hr z hz).dc1.differentiableWithinAt
      c2_diff := fun z hz => (hr z hz).dc2.differentiableWithinAt
      c3_diff := fun z hz => (hr z hz).dc3.differentiableWithinAt
      root1 := fun z hz => (hr z hz).root1
      root2 := fun z hz => (hr z hz).root2
      root3 := fun z hz => (hr z hz).root3
      ne12 := fun z hz => sub_ne_zero.1 (hr z hz).d12
      ne13 := fun z hz => sub_ne_zero.1 (hr z hz).d13
      ne23 := fun z hz => sub_ne_zero.1 (hr z hz).d23
      c1_eq := fun z hz => rfl
      c2_eq := fun z hz => rfl
      c3_eq := fun z hz => rfl
      c1_ne := fun z hz => (hr z hz).c1ne
      c2_ne := fun z hz => (hr z hz).c2ne
      formula := ?_
      lam1_ne := fun z hz => hnorm_pos z hz L1 (hr z hz).dom1
      lam2_ne := fun z hz => hnorm_pos z hz L2 (hr z hz).dom2
      dom1 := fun z hz => (hr z hz).dom1.le
      dom2 := fun z hz => (hr z hz).dom2.le
      R_bound := ?_ }, L1z, L2z, L3z⟩
  · intro n z hz
    have hp := hr z hz
    exact three_mode_formula (q := fun n => q n z) hp.rec_ hp.root1 hp.root2 hp.root3
      (sub_ne_zero.1 hp.d12) (sub_ne_zero.1 hp.d13) (sub_ne_zero.1 hp.d23) n
  · intro n z hz
    have hp := hr z hz
    have hL2 : L2 z ≠ 0 := hnorm_pos z hz L2 hp.dom2
    have hL2pos : 0 < ‖L2 z‖ := norm_pos_iff.2 hL2
    have hq : ‖L3 z / L2 z‖ ≤ ratio := by
      rw [norm_div, div_le_iff₀ hL2pos]
      exact hp.dom2.le
    have hpow : ‖(L3 z / L2 z) ^ n‖ ≤ ratio ^ n := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hq n
    rw [norm_mul]
    exact mul_le_mul hp.cbound hpow (norm_nonneg _) (le_trans (norm_nonneg _) hp.cbound)

/-- The decomposition `q n = c2 λ2^n (1 + (c1/c2)(λ1/λ2)^n + R_n)` on the disc. -/
theorem ThreeModeFamily.decomp {e1 e2 e3 : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {z0 : ℂ}
    (F : ThreeModeFamily e1 e2 e3 q z0) (n : ℕ) {z : ℂ} (hz : z ∈ ball z0 F.r) :
    q n z = F.c2 z * F.lam2 z ^ n *
      (1 + (F.c1 z / F.c2 z) * (F.lam1 z / F.lam2 z) ^ n
        + F.c3 z / F.c2 z * (F.lam3 z / F.lam2 z) ^ n) := by
  have h2 := F.c2_ne z hz
  have l2 := F.lam2_ne z hz
  rw [F.formula n z hz]
  simp only [div_pow]
  field_simp [h2, pow_ne_zero n l2]
  ring

/-- If `ℓ, k` are logarithms of `lam1/lam2` and `c1/c2`, the dominant part is `exp (n ℓ + k)`. -/
theorem ThreeModeFamily.exp_form {e1 e2 e3 : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {z0 : ℂ}
    (F : ThreeModeFamily e1 e2 e3 q z0) {ℓ k : ℂ} {z : ℂ}
    (hℓ : Complex.exp ℓ = F.lam1 z / F.lam2 z) (hk : Complex.exp k = F.c1 z / F.c2 z) (n : ℕ) :
    (F.c1 z / F.c2 z) * (F.lam1 z / F.lam2 z) ^ n = Complex.exp ((n : ℂ) * ℓ + k) := by
  rw [Complex.exp_add, Complex.exp_nat_mul, hℓ, hk]
  ring

end TwoModeFamily
end FixedEndCylinder
end SteinGate
