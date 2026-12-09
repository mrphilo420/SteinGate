/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Both-fixed cylinders: `thm:both` (iii) — every zero of `Qboth_L` has negative real part

For every critical coupling `a0` (root of the octic in `(0,1)`), every `a ∈ [a0,1]`, every width
`L ≥ 1` and every zero `z` of `Qboth a · L`, we have `z.re < 0`:

`Qboth_re_neg : IsACritical a0 → a0 ≤ a → a ≤ 1 → 1 ≤ L → Qboth a z L = 0 → z.re < 0`.

The proof is the both-fixed analogue of `LastCrossingAux.lastCrossing`
(`LeeYangFixedEndLastCrossing`), a clopen argument on `Ioc (a_both L) 1` for the predicate
`P b := ∃ z, 0 < Re z ∧ Qboth b z L = 0`, with `a = 1` as the base case.

The one point that does not transfer verbatim is the locally uniform zero bound.  The left-fixed
proof uses the reversed presentation `Qleft a z L = z^(2(L-1)) * Gsc a z⁻¹ L` together with
`Gsc a 0 L ≠ 0`; for the both-fixed initial vector `Pi.single 0 1` the analogous reversed
polynomial *vanishes* at `u = 0` (`(Asc a 0 ^ m *ᵥ Pi.single 0 1) 0 = 0` for `m ≥ 1`).  The fix is
a one-step shift: after the first reversed step the vector is `u² • WB a`, so

`Qboth a z L = z^(2(L-2)) * Gb a z⁻¹ L`,  `Gb a u L = (Asc a u ^ (L-2) *ᵥ WB a) 0`,

with `Gb a 0 L = 1` for `L = 2` and `= a^4` for `L ≥ 3`, hence `≠ 0` for `a ≠ 0` (`Gb_zero_ne`).
This yields the locally uniform bound `zero_bound_both`.

Contents:

* `vec_scale_gen`, `Qboth_eq_scaled` — the shifted reversed presentation;
* `Gb_continuous`, `Gb_zero_ne`, `zero_bound_both` — local uniformity of the zeros in `a`;
* `Qboth_differentiable` — holomorphy in `z`;
* `Qboth_one_width`, `Qboth_one_closed` — the base case `a = 1`;
* `no_axis_zero_both` — no imaginary-axis zero above `a_both(L)`;
* `P_stable_both`, `notP_stable_both` — openness and closedness of the clopen argument;
* `bothLastCrossing` — the last-crossing theorem;
* `Qboth_re_neg` — the target.

No `sorry`, no `native_decide`, no new axiom.
-/
import SteinGate.LeeYang.LeeYangFixedEndBothThreshold
import SteinGate.LeeYang.LeeYangFixedEndLastCrossing

set_option maxHeartbeats 4000000

namespace SteinGate
namespace FixedEndCylinder
namespace BothLastCrossingAux

open Complex Matrix Metric Filter Topology Set
open scoped Matrix
open LastCrossingAux

/-! ### The shifted reversed presentation of `Qboth` -/

/-- The scaled initial vector of the reversed recursion, `(scaleVec a v) j = a^{2[j₀≠j₁]} v j`. -/
def scaleVec (a : ℂ) (v : Fin 4 → ℂ) : Fin 4 → ℂ := fun j => a ^ (2 * ee j) * v j

/-- **The reversed recursion, general initial vector.**  For `z ≠ 0`,
`((T a z)^n *ᵥ (diag w a z *ᵥ v)) i = z^(2n + |i|) * ((Asc a z⁻¹)^n *ᵥ scaleVec a v) i`. -/
lemma vec_scale_gen (a z : ℂ) (hz : z ≠ 0) (v : Fin 4 → ℂ) :
    ∀ (n : ℕ) (i : Fin 4),
      (T a z ^ n *ᵥ (Matrix.diagonal (colWeight a z) *ᵥ v)) i =
        z ^ (2 * n + cnt i) * (Asc a z⁻¹ ^ n *ᵥ scaleVec a v) i := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [pow_zero, Matrix.one_mulVec, Matrix.mulVec_diagonal, colWeight_eq, scaleVec]
    ring
  | succ n ih =>
    intro i
    rw [T_pow_succ_mulVec', T_mulVec_apply, Asc_pow_succ_mulVec, Asc_mulVec_apply]
    simp only [ih]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := z2_pow z hz j
    rw [colWeight_eq]
    linear_combination
      (-(z ^ cnt i * a ^ (2 * ee i) * colCoupling a i j * z ^ (2 * n) *
        (Asc a z⁻¹ ^ n *ᵥ scaleVec a v) j)) * hj

/-- `scaleVec a (Pi.single 0 1) = Pi.single 0 1`: the state `0` carries no `a`-weight. -/
lemma scaleVec_single (a : ℂ) :
    scaleVec a (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) = Pi.single 0 (1 : ℂ) := by
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [scaleVec, ee, bit0, bit1]
  · simp [scaleVec, hj]

/-- The vector produced by one reversed step from the both-fixed initial vector. -/
def WB (a : ℂ) : Fin 4 → ℂ := fun i => a ^ (2 * ee i) * colCoupling a i 0

/-- One reversed step applied to `Pi.single 0 1` is `u² • WB a`. -/
lemma Asc_mulVec_single_vec (a u : ℂ) :
    Asc a u *ᵥ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) = u ^ 2 • WB a := by
  funext i
  rw [Asc_mulVec_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  simp [WB, cnt, ee, colCoupling, bit0, bit1]
  split <;> ring

/-- Peeling the first reversed step: `(Asc^(m+1) *ᵥ e₀) 0 = u² * (Asc^m *ᵥ WB a) 0`. -/
lemma Asc_pow_succ_single (a u : ℂ) (m : ℕ) :
    (Asc a u ^ (m + 1) *ᵥ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ)) 0
      = u ^ 2 * (Asc a u ^ m *ᵥ WB a) 0 := by
  rw [pow_succ, ← Matrix.mulVec_mulVec, Asc_mulVec_single_vec, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- Reversed polynomial for the both-fixed boundary condition. -/
noncomputable def Gb (a u : ℂ) (L : ℕ) : ℂ := (Asc a u ^ (L - 2) *ᵥ WB a) 0

/-- **The shifted reversed presentation.**  For `L ≥ 2` and `z ≠ 0`,
`Qboth a z L = z^(2(L-2)) * Gb a z⁻¹ L`. -/
theorem Qboth_eq_scaled (a z : ℂ) (hz : z ≠ 0) {L : ℕ} (hL : 2 ≤ L) :
    Qboth a z L = z ^ (2 * (L - 2)) * Gb a z⁻¹ L := by
  obtain ⟨m, hm⟩ : ∃ m, L - 1 = m + 1 := ⟨L - 2, by omega⟩
  have hLm : L - 2 = m := by omega
  unfold Qboth Gb
  rw [vec_scale_gen a z hz (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) (L - 1) 0, cnt_zero, add_zero,
    scaleVec_single, hLm, hm, Asc_pow_succ_single]
  have hz2 : z ^ (2 * (m + 1)) * (z⁻¹) ^ 2 = z ^ (2 * m) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hz, one_pow, mul_one]
  rw [← mul_assoc, hz2]

/-! ### `Gb a 0 L ≠ 0` and continuity -/

lemma WB_zero (a : ℂ) : WB a 0 = 1 := by
  simp [WB, ee, colCoupling, bit0, bit1]

lemma WB_three (a : ℂ) : WB a 3 = a ^ 2 := by
  simp [WB, ee, colCoupling, bit0, bit1]

/-- At `u = 0` only the column `j = 3` of `Asc a 0` survives, so the third component is unchanged
along the recursion and the zeroth component picks up one factor `a²`:
`(Asc a 0 ^ (k+1) *ᵥ y) 0 = a² y 3`. -/
lemma Asc_zero_pow_succ_apply_zero (a : ℂ) (y : Fin 4 → ℂ) (k : ℕ) :
    (Asc a 0 ^ (k + 1) *ᵥ y) 0 = a ^ 2 * y 3 := by
  induction k generalizing y with
  | zero => simpa using Asc_zero_mulVec_zero a y
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih (Asc a 0 *ᵥ y), Asc_zero_mulVec_three]

/-- `Gb a 0 L ≠ 0` for `a ≠ 0`, `L ≥ 2`: the shifted reversed polynomial does not vanish at the
origin (`= 1` for `L = 2`, `= a⁴` for `L ≥ 3`). -/
theorem Gb_zero_ne (a : ℂ) (ha : a ≠ 0) {L : ℕ} (hL : 2 ≤ L) : Gb a 0 L ≠ 0 := by
  rcases L with _ | _ | k
  · omega
  · omega
  · rcases k with _ | k
    · simp [Gb, WB_zero]
    · unfold Gb
      rw [show (k + 1) + 2 - 2 = k + 1 by omega, Asc_zero_pow_succ_apply_zero, WB_three]
      exact mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 ha)

theorem Gb_continuous (L : ℕ) : Continuous fun p : ℂ × ℂ => Gb p.1 p.2 L := by
  have hA : Continuous fun p : ℂ × ℂ => Asc p.1 p.2 := by
    refine continuous_matrix fun i j => ?_
    simp only [Asc, Matrix.of_apply]
    exact ((continuous_fst.pow (2 * ee i)).mul (colCoupling_continuous i j)).mul
      (continuous_snd.pow (2 - cnt j))
  have hP : Continuous fun p : ℂ × ℂ => Asc p.1 p.2 ^ (L - 2) := hA.pow _
  have hW : Continuous fun p : ℂ × ℂ => WB p.1 := by
    refine continuous_pi fun i => ?_
    simp only [WB]
    exact (continuous_fst.pow (2 * ee i)).mul (colCoupling_continuous i 0)
  exact (continuous_apply 0).comp (hP.matrix_mulVec hW)

/-! ### The locally uniform zero bound -/

/-- **Locally uniform zero bound (both-fixed).**  For `L ≥ 2` and `a0 > 0` the zeros of
`Qboth · L` are bounded on a neighbourhood of `a0`. -/
theorem zero_bound_both (L : ℕ) (hL : 2 ≤ L) {a0 : ℝ} (ha0 : 0 < a0) :
    ∃ R : ℝ, ∀ᶠ a : ℝ in 𝓝 a0, ∀ z : ℂ, Qboth (a : ℂ) z L = 0 → ‖z‖ ≤ R := by
  have hG : Continuous fun p : ℝ × ℂ => Gb (p.1 : ℂ) p.2 L :=
    Continuous.comp (g := fun p : ℂ × ℂ => Gb p.1 p.2 L)
      (f := fun p : ℝ × ℂ => ((p.1 : ℂ), p.2)) (Gb_continuous L) phi_continuous
  have hne : Gb (a0 : ℂ) 0 L ≠ 0 := Gb_zero_ne _ (by exact_mod_cast ha0.ne') hL
  have hev : ∀ᶠ p in 𝓝 (a0, (0 : ℂ)), Gb (p.1 : ℂ) p.2 L ≠ 0 :=
    hG.continuousAt.eventually_ne hne
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεb⟩ := hev
  refine ⟨1 / ε, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε, hε, ?_⟩
  intro a ha z hz
  by_contra hlt
  push Not at hlt
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at hlt
    have hpos : 0 < 1 / ε := by positivity
    linarith
  have hu : dist z⁻¹ 0 < ε := by
    rw [dist_zero_right, norm_inv, inv_lt_comm₀ (norm_pos_iff.2 hz0) hε]
    simpa using hlt
  have hpair : dist (a, z⁻¹) (a0, (0 : ℂ)) < ε := by
    rw [Prod.dist_eq]
    exact max_lt ha hu
  have hG0 := hεb hpair
  apply hG0
  have e := Qboth_eq_scaled (a : ℂ) z hz0 hL
  rw [hz] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ hz0)

/-! ### Holomorphy in `z` -/

theorem Qboth_differentiable (a : ℂ) (L : ℕ) : Differentiable ℂ fun z => Qboth a z L := by
  unfold Qboth
  refine diff_aux a (L - 1)
    (fun z => Matrix.diagonal (colWeight a z) *ᵥ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ))
    (fun i => ?_) 0
  have h := (colWeight_differentiable a i).mul_const ((Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) i)
  simpa only [Matrix.mulVec_diagonal] using h

/-! ### The base case `a = 1` -/

theorem Qboth_one_width (a z : ℂ) : Qboth a z 1 = 1 := by
  simp [Qboth, colWeight, bit0, bit1]

/-- `Qboth 1 z L = (1+z)^(2(L-2))` for every width `L` (with `2*(L-2)` truncated at `0`). -/
theorem Qboth_one_closed (z : ℂ) (L : ℕ) :
    Qboth ((1 : ℝ) : ℂ) z L = (1 + z) ^ (2 * (L - 2)) := by
  rcases Nat.lt_or_ge L 2 with h | h
  · interval_cases L
    · rw [Qboth_L_zero]; simp
    · rw [Qboth_one_width]; simp
  · simpa using Criterion.Qboth_one z L h

/-! ### No imaginary-axis zero above `a_both(L)` -/

theorem aFBoth_nonneg (L : ℕ) : 0 ≤ Criterion.aFBoth L := by
  unfold Criterion.aFBoth
  apply Real.sSup_nonneg
  intro x hx
  exact hx.1.le

/-- No zero of `Qboth · L` on the imaginary axis above `a_both(L)` (by definition of the supremum,
with `a = 1` read off from `Qboth_one_closed`). -/
theorem no_axis_zero_both {L : ℕ} {a : ℝ} (ha : Criterion.aFBoth L < a)
    (ha1 : a ≤ 1) {z : ℂ} (hz : z.re = 0) : Qboth (a : ℂ) z L ≠ 0 := by
  intro hq
  have ha0 : 0 < a := lt_of_le_of_lt (aFBoth_nonneg L) ha
  rcases ha1.lt_or_eq with hlt | heq
  · have hmem : a ∈ Criterion.SigmaBoth L := ⟨ha0, hlt, z, hz, hq⟩
    have hbdd : BddAbove (Criterion.SigmaBoth L) := ⟨1, fun x hx => hx.2.1.le⟩
    exact absurd (le_csSup hbdd hmem) (not_le.2 ha)
  · subst heq
    rw [Qboth_one_closed z L] at hq
    have hne : 2 * (L - 2) ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hq
      exact one_ne_zero hq
    have := pow_eq_zero_iff hne |>.1 hq
    have hre := congrArg Complex.re this
    simp [hz] at hre

/-! ### Continuity in `(a, z)` over `ℝ × ℂ` -/

theorem Qboth_real_continuous' (L : ℕ) : Continuous fun p : ℝ × ℂ => Qboth (p.1 : ℂ) p.2 L :=
  Continuous.comp (g := fun p : ℂ × ℂ => Qboth p.1 p.2 L) (f := fun p : ℝ × ℂ => ((p.1 : ℂ), p.2))
    (Qboth_continuous L) phi_continuous

/-! ### Openness -/

/-- Openness (both-fixed): a zero in the open right half-plane persists for nearby `a`. -/
theorem P_stable_both (L : ℕ) (hL : 2 ≤ L) {a0 : ℝ} (ha0 : 0 < a0) {z0 : ℂ}
    (hz0 : 0 < z0.re) (hQ : Qboth (a0 : ℂ) z0 L = 0) :
    ∀ᶠ a : ℝ in 𝓝 a0, ∃ z : ℂ, 0 < z.re ∧ Qboth (a : ℂ) z L = 0 := by
  have hfd : Differentiable ℂ fun z => Qboth (a0 : ℂ) z L := Qboth_differentiable _ L
  have hnot : ¬ (∀ᶠ z in 𝓝 z0, Qboth (a0 : ℂ) z L = 0) := by
    intro h
    have hA : AnalyticOnNhd ℂ (fun z => Qboth (a0 : ℂ) z L) univ :=
      fun z _ => hfd.analyticAt z
    have hall := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z0) h
    obtain ⟨R, hR⟩ := zero_bound_both L hL ha0
    have hR0 := hR.self_of_nhds
    have h1 : Qboth (a0 : ℂ) ((|R| + 1 : ℝ) : ℂ) L = 0 := hall (mem_univ _)
    have h2 := hR0 _ h1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    linarith [le_abs_self R]
  have hiso := ((hfd.analyticAt z0).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot
  obtain ⟨r0, hr0, hr0'⟩ : ∃ r0 > 0, ∀ z, z ≠ z0 → dist z z0 < r0 → Qboth (a0 : ℂ) z L ≠ 0 := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso
    obtain ⟨ε, hε, h⟩ := hiso
    exact ⟨ε, hε, fun z hne hd => h hd (by simpa using hne)⟩
  set s : ℝ := min (r0 / 2) (z0.re / 2) with hs_def
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hs1 : s ≤ r0 / 2 := min_le_left _ _
  have hs2 : s ≤ z0.re / 2 := min_le_right _ _
  have hsph : ∀ z ∈ sphere z0 s, Qboth (a0 : ℂ) z L ≠ 0 := by
    intro z hz
    rw [mem_sphere] at hz
    exact hr0' z (by rintro rfl; simp at hz; linarith) (by rw [hz]; linarith)
  have hmem : z0 + (s : ℂ) ∈ sphere z0 s := by simp [abs_of_pos hs]
  obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere z0 s).exists_isMinOn ⟨_, hmem⟩
    hfd.continuous.norm.continuousOn
  set ε : ℝ := ‖Qboth (a0 : ℂ) zm L‖ with hε_def
  have hε : 0 < ε := norm_pos_iff.2 (hsph zm hzm)
  have hεle : ∀ z ∈ sphere z0 s, ε ≤ ‖Qboth (a0 : ℂ) z L‖ := fun z hz => isMinOn_iff.1 hmin z hz
  have hcont2 : Continuous fun p : ℝ × ℂ => Qboth (a0 : ℂ) p.2 L :=
    Continuous.comp (g := fun p : ℂ × ℂ => Qboth p.1 p.2 L)
      (f := fun p : ℝ × ℂ => ((a0 : ℂ), p.2)) (Qboth_continuous L)
      (continuous_const.prodMk continuous_snd)
  have htube : ∀ᶠ a : ℝ in 𝓝 a0, ∀ z ∈ closedBall z0 s,
      ‖Qboth (a : ℂ) z L - Qboth (a0 : ℂ) z L‖ < ε / 4 :=
    tube_lt (g := fun p : ℝ × ℂ => ‖Qboth (p.1 : ℂ) p.2 L - Qboth (a0 : ℂ) p.2 L‖)
      (isCompact_closedBall z0 s) (((Qboth_real_continuous' L).sub hcont2).norm)
      (fun z _ => by
        show ‖Qboth (a0 : ℂ) z L - Qboth (a0 : ℂ) z L‖ < ε / 4
        rw [sub_self, norm_zero]; linarith)
  filter_upwards [htube] with a ha
  have hg0 : ‖Qboth (a : ℂ) z0 L‖ < ε / 4 := by
    have := ha z0 (mem_closedBall_self hs.le)
    rwa [hQ, sub_zero] at this
  obtain ⟨z, hz, hgz⟩ := exists_zero_of_small_center (f := fun z => Qboth (a : ℂ) z L)
    (ε := ε / 2) hs (Qboth_differentiable _ L).differentiableOn
    (by show ‖Qboth (a : ℂ) z0 L‖ < ε / 2 / 2; linarith)
    (by
      intro w hw
      have h1 := ha w (sphere_subset_closedBall hw)
      have h2 := hεle w hw
      have h3 := aux_ineq (Qboth (a0 : ℂ) w L) (Qboth (a : ℂ) w L) (Qboth (a : ℂ) z0 L)
      show ε / 2 ≤ ‖Qboth (a : ℂ) w L - Qboth (a : ℂ) z0 L‖
      rw [norm_sub_rev] at h1
      linarith)
  refine ⟨z, ?_, hgz⟩
  have hd : ‖z - z0‖ ≤ s := by simpa [dist_eq_norm] using hz
  have := Complex.abs_re_le_norm (z - z0)
  rw [Complex.sub_re] at this
  have := (abs_le.1 (this.trans hd)).1
  linarith

/-! ### Closedness -/

/-- Closedness (both-fixed): absence of a right-half-plane zero persists. -/
theorem notP_stable_both (L : ℕ) (hL : 2 ≤ L) {a0 : ℝ} (h0 : Criterion.aFBoth L < a0)
    (h1 : a0 ≤ 1) (hn : ¬ ∃ z : ℂ, 0 < z.re ∧ Qboth (a0 : ℂ) z L = 0) :
    ∀ᶠ a : ℝ in 𝓝 a0, ¬ ∃ z : ℂ, 0 < z.re ∧ Qboth (a : ℂ) z L = 0 := by
  have ha0 : 0 < a0 := lt_of_le_of_lt (aFBoth_nonneg L) h0
  obtain ⟨R, hR⟩ := zero_bound_both L hL ha0
  have hKc : IsCompact (closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re}) :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hK : ∀ z ∈ closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re}, Qboth (a0 : ℂ) z L ≠ 0 := by
    intro z hz hq
    have hre : 0 ≤ z.re := hz.2
    rcases hre.lt_or_eq with hpos | hzero
    · exact hn ⟨z, hpos, hq⟩
    · exact no_axis_zero_both h0 h1 hzero.symm hq
  have htube : ∀ᶠ a : ℝ in 𝓝 a0, ∀ z ∈ closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re},
      Qboth (a : ℂ) z L ≠ 0 :=
    tube_ne (F := fun p : ℝ × ℂ => Qboth (p.1 : ℂ) p.2 L) hKc (Qboth_real_continuous' L) hK
  filter_upwards [hR, htube] with a hRa hta
  rintro ⟨z, hz, hq⟩
  exact hta z ⟨mem_closedBall_zero_iff.2 (hRa z hq), hz.le⟩ hq

end BothLastCrossingAux

open Complex Metric Filter Topology Set BothLastCrossingAux

/-! ### The last-crossing theorem and the target -/

/-- **Theorem `thm:both` (iii), last-crossing form.**  Above `a_both(L)` all zeros of
`Qboth · L` have `Re < 0`. -/
theorem bothLastCrossing {L : ℕ} (hL : 2 ≤ L) :
    ∀ a : ℝ, Criterion.aFBoth L < a → a ≤ 1 → ∀ z : ℂ, Qboth (a : ℂ) z L = 0 → z.re < 0 := by
  intro a ha ha1 z hz
  by_contra hre
  push Not at hre
  let P : ℝ → Prop := fun b => ∃ w : ℂ, 0 < w.re ∧ Qboth (b : ℂ) w L = 0
  have hP1 : ¬ P 1 := by
    rintro ⟨w, hw, hq⟩
    rw [Qboth_one_closed w L] at hq
    have hne : 2 * (L - 2) ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hq
      exact one_ne_zero hq
    have := pow_eq_zero_iff hne |>.1 hq
    have hre := congrArg Complex.re this
    simp at hre
    linarith
  have hnP : ¬ P a := by
    let u : Set ℝ := {b | ∀ᶠ c in 𝓝 b, P c}
    let v : Set ℝ := {b | ∀ᶠ c in 𝓝 b, ¬ P c}
    have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
    have hv : IsOpen v := isOpen_setOfPred_eventually_nhds
    have hdisj : Disjoint u v := by
      refine Set.disjoint_left.2 fun b hb1 hb2 => ?_
      obtain ⟨c, hc1, hc2⟩ := (hb1.and hb2).exists
      exact hc2 hc1
    have hcover : Ioc (Criterion.aFBoth L) 1 ⊆ u ∪ v := by
      intro b hb
      by_cases hpb : P b
      · obtain ⟨w, hw, hq⟩ := hpb
        left
        exact P_stable_both L hL (lt_of_le_of_lt (aFBoth_nonneg L) hb.1) hw hq
      · right
        exact notP_stable_both L hL hb.1 hb.2 hpb
    have h1mem : (1 : ℝ) ∈ Ioc (Criterion.aFBoth L) 1 := ⟨lt_of_lt_of_le ha ha1, le_rfl⟩
    rcases isPreconnected_Ioc.subset_or_subset hu hv hdisj hcover with h | h
    · exact absurd (h h1mem).self_of_nhds hP1
    · exact (h ⟨ha, ha1⟩).self_of_nhds
  rcases hre.lt_or_eq with hpos | hzero
  · exact hnP ⟨z, hpos, hz⟩
  · exact no_axis_zero_both ha ha1 hzero.symm hz

/-- **`thm:both` (iii).**  For every critical coupling `a0`, every `a ∈ [a0,1]`, every width
`L ≥ 1` and every zero of `Qboth a · L`, the real part is negative. -/
theorem Qboth_re_neg {a0 : ℝ} (hcrit : IsACritical a0) {a : ℝ} (ha : a0 ≤ a) (ha1 : a ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) {z : ℂ} (hz : Qboth (a : ℂ) z L = 0) : z.re < 0 := by
  rcases Nat.lt_or_ge L 2 with h | h
  · have hL1 : L = 1 := by omega
    subst hL1
    rw [Qboth_one_width] at hz
    exact absurd hz one_ne_zero
  · exact bothLastCrossing h a (lt_of_lt_of_le (aFBoth_lt hcrit L) ha) ha1 z hz

end FixedEndCylinder
end SteinGate
