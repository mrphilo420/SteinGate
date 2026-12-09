/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Left-fixed cylinders: Step 4 (zero localization) of the limit theorem, from Mathlib only

Step 4 of `docs/notes_agent_fixed_end_proof/conj1/CONJ1.md` needs two zero-finding arguments for
analytic functions: (a) a solution `ζ_n` of `ℓ(ζ) + k(ζ)/n = iπ(2m+1)/n` (inverse function theorem),
(b) a Rouché step for `1 + e^{nℓ+k} + R_n`.  Mathlib has no argument principle / Rouché theorem,
but both arguments follow from the *quantitative open mapping lemma*
`DiffContOnCl.ball_subset_image_closedBall`: if `‖f z - f z₀‖ ≥ ε` on `∂B(z₀,s)` then
`B(f z₀, ε/2) ⊆ f(closedBall z₀ s)`.  We prove:

* `exists_zero_of_small_center`: the resulting zero-finding lemma;
* `exists_zero_one_sub_exp_add`: the Rouché-type step for `1 - exp φ + R`;
* `step4_zero_in_right_half_plane`: **conditional on `TwoModeData`** (the analytic spectral
  decomposition with two equimodular dominant modes, which is *not* proved here), there is `N`
  such that for `n ≥ N` the polynomial has a zero with positive real part.

No `sorry`, no `native_decide`.
-/
import Mathlib

namespace SteinGate
namespace FixedEndCylinder

open Complex Metric Filter Topology

/-! ### A zero-finding lemma from the open mapping theorem -/

/-- If `f` is holomorphic on a neighbourhood of `closedBall z₀ s`, `‖f z - f z₀‖ ≥ ε` on the
sphere and `‖f z₀‖ < ε/2`, then `f` has a zero in the closed ball. -/
theorem exists_zero_of_small_center {f : ℂ → ℂ} {z₀ : ℂ} {s ε : ℝ} (hs : 0 < s)
    (hdiff : DifferentiableOn ℂ f (closedBall z₀ s))
    (hz₀ : ‖f z₀‖ < ε / 2) (hsph : ∀ z ∈ sphere z₀ s, ε ≤ ‖f z - f z₀‖) :
    ∃ z ∈ closedBall z₀ s, f z = 0 := by
  have hε : 0 < ε := by
    have := norm_nonneg (f z₀); linarith
  have hdc : DiffContOnCl ℂ f (ball z₀ s) := by
    refine DiffContOnCl.mk_ball (hdiff.mono ball_subset_closedBall) hdiff.continuousOn
  have hfreq : ∃ᶠ z in 𝓝 z₀, f z ≠ f z₀ := by
    by_contra hcon
    rw [not_frequently] at hcon
    have hev : ∀ᶠ z in 𝓝 z₀, f z = f z₀ := hcon.mono fun z hz => not_not.1 hz
    have hA : AnalyticOnNhd ℂ f (ball z₀ s) := hdc.differentiableOn.analyticOnNhd isOpen_ball
    have hq : IsPreconnected (ball z₀ s) := (convex_ball z₀ s).isPreconnected
    have heq : Set.EqOn f (fun _ => f z₀) (ball z₀ s) :=
      hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hq (mem_ball_self hs) hev
    have hcl : Set.EqOn f (fun _ => f z₀) (closedBall z₀ s) :=
      heq.of_subset_closure hdiff.continuousOn continuousOn_const ball_subset_closedBall
        (by rw [closure_ball z₀ hs.ne'])
    have hmem : z₀ + (s : ℂ) ∈ sphere z₀ s := by
      simp [abs_of_pos hs]
    have h0 := hcl (sphere_subset_closedBall hmem)
    have := hsph _ hmem
    simp only at h0
    rw [h0, sub_self, norm_zero] at this
    linarith
  have hsub := hdc.ball_subset_image_closedBall hs hsph hfreq
  have h0mem : (0 : ℂ) ∈ ball (f z₀) (ε / 2) := by
    rw [mem_ball, dist_zero_left]
    simpa [dist_comm, dist_zero_left] using (show ‖f z₀‖ < ε / 2 from hz₀) |>.trans_eq' rfl
  obtain ⟨z, hz, hfz⟩ := hsub h0mem
  exact ⟨z, hz, hfz⟩

/-- Rouché-type step for the main term `1 - exp φ` with a small perturbation `R`. -/
theorem exists_zero_one_sub_exp_add {φ R : ℂ → ℂ} {z₀ : ℂ} {s ε δ : ℝ} (hs : 0 < s)
    (hφ : DifferentiableOn ℂ φ (closedBall z₀ s)) (hR : DifferentiableOn ℂ R (closedBall z₀ s))
    (hφ0 : φ z₀ = 0)
    (hlow : ∀ z ∈ sphere z₀ s, ε ≤ ‖φ z‖) (hup : ∀ z ∈ sphere z₀ s, ‖φ z‖ ≤ 1 / 2)
    (hRb : ∀ z ∈ closedBall z₀ s, ‖R z‖ ≤ δ) (hδ : δ < ε / 8) :
    ∃ z ∈ closedBall z₀ s, 1 - Complex.exp (φ z) + R z = 0 := by
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hRb z₀ (mem_closedBall_self hs.le))
  have hdiff : DifferentiableOn ℂ (fun z => 1 - Complex.exp (φ z) + R z) (closedBall z₀ s) :=
    (differentiableOn_const _ |>.sub (hφ.cexp)).add hR
  refine exists_zero_of_small_center (ε := ε / 2 - 2 * δ) hs hdiff ?_ ?_
  · show ‖1 - Complex.exp (φ z₀) + R z₀‖ < (ε / 2 - 2 * δ) / 2
    rw [hφ0, Complex.exp_zero, sub_self, zero_add]
    have := hRb z₀ (mem_closedBall_self hs.le)
    linarith
  · intro z hz
    have hzc := sphere_subset_closedBall hz
    have h1 : ‖φ z‖ - ‖φ z‖ ^ 2 ≤ ‖1 - Complex.exp (φ z)‖ := by
      have := Complex.norm_exp_sub_one_sub_id_le (x := φ z) (by linarith [hup z hz])
      have e : 1 - Complex.exp (φ z) = -(φ z) - (Complex.exp (φ z) - 1 - φ z) := by ring
      rw [e]
      have := norm_sub_norm_le (-(φ z)) (Complex.exp (φ z) - 1 - φ z)
      rw [norm_neg] at this
      nlinarith [Complex.norm_exp_sub_one_sub_id_le (x := φ z) (by linarith [hup z hz]),
        norm_sub_norm_le (-(φ z)) (Complex.exp (φ z) - 1 - φ z)]
    have h2 : ‖φ z‖ ^ 2 ≤ ‖φ z‖ / 2 := by
      have := hup z hz; have := norm_nonneg (φ z); nlinarith
    have h3 := hlow z hz
    have e2 : (fun z => 1 - Complex.exp (φ z) + R z) z - (fun z => 1 - Complex.exp (φ z) + R z) z₀
        = (1 - Complex.exp (φ z)) + (R z - R z₀) := by
      simp only [hφ0, Complex.exp_zero]; ring
    rw [e2]
    have h4 : ‖1 - Complex.exp (φ z)‖ - ‖R z - R z₀‖ ≤ ‖(1 - Complex.exp (φ z)) + (R z - R z₀)‖ := by
      have := norm_sub_norm_le (1 - Complex.exp (φ z)) (-(R z - R z₀))
      rw [sub_neg_eq_add, norm_neg] at this
      exact this
    have h5 : ‖R z - R z₀‖ ≤ 2 * δ := by
      calc ‖R z - R z₀‖ ≤ ‖R z‖ + ‖R z₀‖ := norm_sub_le _ _
        _ ≤ δ + δ := add_le_add (hRb z hzc) (hRb z₀ (mem_closedBall_self hs.le))
        _ = 2 * δ := by ring
    linarith

/-! ### Strict differentiability, quantitatively -/

/-- A strictly differentiable function is uniformly `(z-w) f' + o(|z-w|)` near the point. -/
theorem strict_estimate {f : ℂ → ℂ} {f' x : ℂ} (hf : HasStrictDerivAt f f' x) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ z ∈ ball x ρ, ∀ w ∈ ball x ρ, ‖f z - f w - (z - w) * f'‖ ≤ η * ‖z - w‖ := by
  have h := hf.hasStrictFDerivAt.isLittleO.def hη
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ρ, hρ, hball⟩ := h
  refine ⟨ρ, hρ, fun z hz w hw => ?_⟩
  have hp : (z, w) ∈ ball (x, x) ρ := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hz hw
  have := hball hp
  simpa [mul_comm] using this

/-! ### The conditional zero-localization theorem -/

/-- **Hypothesis (analytic two-mode decomposition; NOT proved here).**  Near `zs` (in `Re > 0`):
`Q n z = P n z * (1 + exp (n ℓ(z) + k(z)) + R n z)` with `P n ≠ 0`, `ℓ, k, R n` holomorphic,
`ℓ(zs)` purely imaginary, `ℓ'(zs) ≠ 0`, and `‖R n‖ ≤ C q^n`, `q < 1`. -/
structure TwoModeWitness (Q : ℕ → ℂ → ℂ) (zs : ℂ) where
  r0 : ℝ
  r0_pos : 0 < r0
  right : ∀ z ∈ ball zs r0, 0 < z.re
  l : ℂ → ℂ
  k : ℂ → ℂ
  P : ℕ → ℂ → ℂ
  R : ℕ → ℂ → ℂ
  C : ℝ
  q : ℝ
  l_diff : DifferentiableOn ℂ l (ball zs r0)
  k_diff : DifferentiableOn ℂ k (ball zs r0)
  l_re : (l zs).re = 0
  l_deriv : deriv l zs ≠ 0
  q_nonneg : 0 ≤ q
  q_lt : q < 1
  R_diff : ∀ n, DifferentiableOn ℂ (R n) (ball zs r0)
  R_bound : ∀ n, ∀ z ∈ ball zs r0, ‖R n z‖ ≤ C * q ^ n
  P_ne : ∀ n, ∀ z ∈ ball zs r0, P n z ≠ 0
  decomp : ∀ n, ∀ z ∈ ball zs r0,
    Q n z = P n z * (1 + Complex.exp ((n : ℂ) * l z + k z) + R n z)

/-- The hypothesis as a `Prop`. -/
def TwoModeData (Q : ℕ → ℂ → ℂ) (zs : ℂ) : Prop := Nonempty (TwoModeWitness Q zs)

private lemma exp_odd_pi_I (m : ℤ) : Complex.exp ((Real.pi * (2 * m + 1) : ℝ) * I) = -1 := by
  have : ((Real.pi * (2 * m + 1) : ℝ) : ℂ) * I = Real.pi * I + (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

private lemma phase_lower {nR Ll K d D x y a : ℝ} (hn : 0 < nR) (hnL : 4 * K ≤ nR * Ll)
    (hd : 0 ≤ d) (hD : nR * d = D) (a1 : 3 / 4 * Ll * d ≤ x) (a2 : y ≤ K * d)
    (a4 : nR * x - y ≤ a) : 1 / 2 * Ll * D ≤ a := by
  have h1 := mul_le_mul_of_nonneg_left a1 hn.le
  have h2 := mul_le_mul_of_nonneg_right hnL hd
  rw [← hD]
  nlinarith

private lemma phase_upper {nR Ll K d D x y a : ℝ} (hn : 0 < nR) (hnL : 4 * K ≤ nR * Ll)
    (hd : 0 ≤ d) (hD : nR * d = D) (a1 : x ≤ 5 / 4 * Ll * d) (a2 : y ≤ K * d)
    (a4 : a ≤ nR * x + y) : a ≤ 3 / 2 * Ll * D := by
  have h1 := mul_le_mul_of_nonneg_left a1 hn.le
  have h2 := mul_le_mul_of_nonneg_right hnL hd
  rw [← hD]
  nlinarith

private lemma l_lower_est {f : ℂ → ℂ} {f' : ℂ} {z w : ℂ}
    (h : ‖f z - f w - (z - w) * f'‖ ≤ ‖f'‖ / 4 * ‖z - w‖) :
    3 / 4 * ‖f'‖ * ‖z - w‖ ≤ ‖f z - f w‖ ∧ ‖f z - f w‖ ≤ 5 / 4 * ‖f'‖ * ‖z - w‖ := by
  have e : ‖(z - w) * f'‖ = ‖z - w‖ * ‖f'‖ := by rw [norm_mul]
  have h3 := norm_sub_norm_le ((z - w) * f') ((z - w) * f' - (f z - f w))
  have e2 : (z - w) * f' - ((z - w) * f' - (f z - f w)) = f z - f w := by ring
  rw [e2] at h3
  have e3 : ‖(z - w) * f' - (f z - f w)‖ = ‖f z - f w - (z - w) * f'‖ := by
    rw [← norm_neg]; congr 1; ring
  have h4 : ‖f z - f w‖ ≤ ‖f z - f w - (z - w) * f'‖ + ‖(z - w) * f'‖ := by
    have := norm_add_le (f z - f w - (z - w) * f') ((z - w) * f')
    simpa using this
  constructor <;> nlinarith [norm_nonneg (z - w), norm_nonneg f']

private lemma k_up_est {f : ℂ → ℂ} {f' : ℂ} {z w : ℂ}
    (h : ‖f z - f w - (z - w) * f'‖ ≤ 1 * ‖z - w‖) :
    ‖f z - f w‖ ≤ (‖f'‖ + 1) * ‖z - w‖ := by
  have h4 : ‖f z - f w‖ ≤ ‖f z - f w - (z - w) * f'‖ + ‖(z - w) * f'‖ := by
    have := norm_add_le (f z - f w - (z - w) * f') ((z - w) * f')
    simpa using this
  have e : ‖(z - w) * f'‖ = ‖z - w‖ * ‖f'‖ := by rw [norm_mul]
  nlinarith [norm_nonneg (z - w)]

set_option maxHeartbeats 1600000 in
/-- **Step 4 (conditional on `TwoModeData`).**  There is `N` such that for `n ≥ N`,
`Q n` has a zero with positive real part. -/
theorem step4_zero_in_right_half_plane {Q : ℕ → ℂ → ℂ} {zs : ℂ} (H : TwoModeData Q zs) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℂ, 0 < z.re ∧ Q n z = 0 := by
  obtain ⟨W⟩ := H
  have hr0 := W.r0_pos
  have hlA : AnalyticAt ℂ W.l zs := (W.l_diff.analyticOnNhd isOpen_ball) zs (mem_ball_self hr0)
  have hkA : AnalyticAt ℂ W.k zs := (W.k_diff.analyticOnNhd isOpen_ball) zs (mem_ball_self hr0)
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = deriv W.l zs := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k1, k1 = deriv W.k zs := ⟨_, rfl⟩
  have hl1ne : l1 ≠ 0 := hl1 ▸ W.l_deriv
  obtain ⟨Ll, hLl⟩ : ∃ Ll, Ll = ‖l1‖ := ⟨_, rfl⟩
  have hL : 0 < Ll := hLl ▸ norm_pos_iff.2 hl1ne
  have hsl := hlA.hasStrictDerivAt
  have hsk := hkA.hasStrictDerivAt
  rw [← hl1] at hsl
  rw [← hk1] at hsk
  obtain ⟨ρa, hρa, hla⟩ := strict_estimate hsl (η := ‖l1‖ / 4) (by positivity)
  obtain ⟨ρb, hρb, hkb⟩ := strict_estimate hsk (η := 1) one_pos
  obtain ⟨ρ1, hρ1⟩ : ∃ ρ1, ρ1 = min (min ρa ρb) W.r0 := ⟨_, rfl⟩
  have hρ1pos : 0 < ρ1 := hρ1 ▸ lt_min (lt_min hρa hρb) hr0
  have hρ1a : ρ1 ≤ ρa := hρ1 ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρ1b : ρ1 ≤ ρb := hρ1 ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρ1r : ρ1 ≤ W.r0 := hρ1 ▸ min_le_right _ _
  obtain ⟨K, hK⟩ : ∃ K, K = ‖k1‖ + 1 := ⟨_, rfl⟩
  have hKnn : 0 ≤ K := hK ▸ by positivity
  have hl_est : ∀ z ∈ ball zs ρ1, ∀ w ∈ ball zs ρ1,
      3 / 4 * Ll * ‖z - w‖ ≤ ‖W.l z - W.l w‖ ∧ ‖W.l z - W.l w‖ ≤ 5 / 4 * Ll * ‖z - w‖ := by
    intro z hz w hw
    rw [hLl]
    exact l_lower_est (hla z (ball_subset_ball hρ1a hz) w (ball_subset_ball hρ1a hw))
  have hk_up : ∀ z ∈ ball zs ρ1, ∀ w ∈ ball zs ρ1, ‖W.k z - W.k w‖ ≤ K * ‖z - w‖ := by
    intro z hz w hw
    rw [hK]
    exact k_up_est (hkb z (ball_subset_ball hρ1b hz) w (ball_subset_ball hρ1b hw))
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = Real.pi + ‖W.k zs‖ := ⟨_, rfl⟩
  have hB0pos : 0 < B0 := hB0 ▸ by positivity
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = 4 * (B0 + 1) / Ll := ⟨_, rfl⟩
  have hC0pos : 0 < C0 := hC0 ▸ by positivity
  obtain ⟨ε2, hε2⟩ : ∃ ε2, ε2 = 1 / (4 * Ll) := ⟨_, rfl⟩
  have hε2pos : 0 < ε2 := hε2 ▸ by positivity
  have hLC : Ll * C0 / 4 = B0 + 1 := by rw [hC0]; field_simp
  have hLε : Ll * ε2 = 1 / 4 := by rw [hε2]; field_simp
  have ev1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have ev2 : ∀ᶠ n : ℕ in atTop, 4 * K / Ll ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * K / Ll)
  have ev3 : ∀ᶠ n : ℕ in atTop, (C0 + ε2) / ρ1 < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop ((C0 + ε2) / ρ1)
  have ev4 : ∀ᶠ n : ℕ in atTop, W.C * W.q ^ n < 1 / 64 := by
    have ht : Tendsto (fun n : ℕ => W.C * W.q ^ n) atTop (𝓝 (W.C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one W.q_nonneg W.q_lt).const_mul W.C
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := (ev1.and (ev2.and (ev3.and ev4))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hN n hn
  obtain ⟨nR, hnR⟩ : ∃ nR : ℝ, nR = (n : ℝ) := ⟨_, rfl⟩
  have hnC : (n : ℂ) = (nR : ℂ) := by rw [hnR]; push_cast; rfl
  rw [← hnR] at hn2 hn3
  have hnpos : (0 : ℝ) < nR := by rw [hnR]; exact_mod_cast hn1
  have hn3' : (C0 + ε2) < nR * ρ1 := by
    have := (div_lt_iff₀ hρ1pos).1 hn3; linarith
  have hn2' : 4 * K ≤ nR * Ll := by
    have := (div_le_iff₀ hL).1 hn2; linarith
  -- the integer m and the shifted phase
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (W.l zs).im := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(nR * t / Real.pi) / 2⌋ := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, θ = ((Real.pi * (2 * m + 1) : ℝ) : ℂ) * I := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun z => (nR : ℂ) * W.l z + W.k z - θ := ⟨_, rfl⟩
  have hΦapp : ∀ z, Φ z = (nR : ℂ) * W.l z + W.k z - θ := fun z => by rw [hΦ]
  have hΦdiff : DifferentiableOn ℂ Φ (ball zs W.r0) := by
    rw [hΦ]
    exact (((differentiableOn_const _).mul W.l_diff).add W.k_diff).sub (differentiableOn_const _)
  have hlzs : W.l zs = (t : ℂ) * I := by
    apply Complex.ext <;> simp [ht, W.l_re]
  have hΦzs : ‖Φ zs‖ ≤ B0 := by
    have e : Φ zs = ((nR * t - Real.pi * (2 * m + 1) : ℝ) : ℂ) * I + W.k zs := by
      rw [hΦapp, hlzs, hθ]; push_cast; ring
    rw [e]
    have hmb : |nR * t - Real.pi * (2 * m + 1)| ≤ Real.pi := by
      have hp := Real.pi_pos
      have h1 : (m : ℝ) ≤ (nR * t / Real.pi) / 2 := by rw [hm]; exact Int.floor_le _
      have h2 : (nR * t / Real.pi) / 2 < m + 1 := by rw [hm]; exact Int.lt_floor_add_one _
      have h3 : nR * t = (nR * t / Real.pi) * Real.pi := by field_simp
      rw [abs_le]
      constructor <;> nlinarith
    calc _ ≤ ‖((nR * t - Real.pi * (2 * m + 1) : ℝ) : ℂ) * I‖ + ‖W.k zs‖ := norm_add_le _ _
      _ ≤ Real.pi + ‖W.k zs‖ := by
          simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          linarith
      _ = B0 := hB0.symm
  have hρn : 0 < C0 / nR := by positivity
  have hball1 : closedBall zs (C0 / nR) ⊆ ball zs ρ1 := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    have : C0 / nR < ρ1 := by rw [div_lt_iff₀ hnpos]; nlinarith
    linarith
  have hexists : ∃ zn ∈ closedBall zs (C0 / nR), Φ zn = 0 := by
    refine exists_zero_of_small_center (ε := Ll * C0 / 2) hρn
      (hΦdiff.mono (hball1.trans (ball_subset_ball hρ1r))) ?_ ?_
    · linarith
    · intro z hz
      have hzb : z ∈ ball zs ρ1 := hball1 (sphere_subset_closedBall hz)
      have hzs : zs ∈ ball zs ρ1 := mem_ball_self hρ1pos
      have e : Φ z - Φ zs = (nR : ℂ) * (W.l z - W.l zs) + (W.k z - W.k zs) := by
        rw [hΦapp, hΦapp]; ring
      rw [e]
      have hdist : ‖z - zs‖ = C0 / nR := by
        rw [mem_sphere, dist_eq_norm] at hz; exact hz
      have a1 := (hl_est z hzb zs hzs).1
      have a2 := hk_up z hzb zs hzs
      rw [hdist] at a1 a2
      have a3 : ‖(nR : ℂ) * (W.l z - W.l zs)‖ = nR * ‖W.l z - W.l zs‖ := by
        rw [norm_mul]; simp [abs_of_pos hnpos]
      have a4 := norm_sub_norm_le ((nR : ℂ) * (W.l z - W.l zs)) (-(W.k z - W.k zs))
      rw [sub_neg_eq_add, norm_neg] at a4
      have hD : nR * (C0 / nR) = C0 := by field_simp
      have := phase_lower hnpos hn2' hρn.le hD a1 a2 (a := ‖(nR : ℂ) * (W.l z - W.l zs) + (W.k z - W.k zs)‖)
        (by rw [← a3]; exact a4)
      linarith
  obtain ⟨zn, hzn, hΦzn⟩ := hexists
  have hznb : zn ∈ ball zs ρ1 := hball1 hzn
  obtain ⟨s, hs⟩ : ∃ s, s = ε2 / nR := ⟨_, rfl⟩
  have hspos : 0 < s := hs ▸ by positivity
  have hball2 : closedBall zn s ⊆ ball zs ρ1 := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    have h1 := mem_closedBall.1 hzn
    have : (C0 + ε2) / nR < ρ1 := by rw [div_lt_iff₀ hnpos]; linarith
    have e : (C0 + ε2) / nR = C0 / nR + s := by rw [hs]; ring
    rw [dist_eq_norm] at hz h1 ⊢
    have := norm_sub_le_norm_sub_add_norm_sub z zn zs
    linarith
  have hb2 : closedBall zn s ⊆ ball zs W.r0 := hball2.trans (ball_subset_ball hρ1r)
  have hexp : ∀ z, Complex.exp ((n : ℂ) * W.l z + W.k z) = - Complex.exp (Φ z) := by
    intro z
    have : (n : ℂ) * W.l z + W.k z = Φ z + θ := by rw [hΦapp, hnC]; ring
    rw [this, Complex.exp_add, hθ, exp_odd_pi_I]; ring
  have hD : nR * s = ε2 := by rw [hs]; field_simp
  have hΦE : ∀ z, Φ z = (nR : ℂ) * (W.l z - W.l zn) + (W.k z - W.k zn) := by
    intro z
    have : Φ z - Φ zn = (nR : ℂ) * (W.l z - W.l zn) + (W.k z - W.k zn) := by
      rw [hΦapp, hΦapp]; ring
    rw [hΦzn, sub_zero] at this; exact this
  have hres := exists_zero_one_sub_exp_add (φ := Φ) (R := W.R n) (z₀ := zn) (s := s)
    (ε := 1 / 8) (δ := W.C * W.q ^ n) hspos
    (hΦdiff.mono hb2) ((W.R_diff n).mono hb2) hΦzn ?_ ?_ ?_ ?_
  · obtain ⟨z, hz, hz0⟩ := hres
    have hzb := hb2 hz
    refine ⟨z, W.right z hzb, ?_⟩
    rw [W.decomp n z hzb]
    have : 1 + Complex.exp ((n : ℂ) * W.l z + W.k z) + W.R n z = 0 := by
      rw [hexp]; rw [← hz0]; ring
    rw [this, mul_zero]
  · intro z hz
    have hzb : z ∈ ball zs ρ1 := hball2 (sphere_subset_closedBall hz)
    have hdist : ‖z - zn‖ = s := by rw [mem_sphere, dist_eq_norm] at hz; exact hz
    have a1 := (hl_est z hzb zn hznb).1
    have a2 := hk_up z hzb zn hznb
    rw [hdist] at a1 a2
    rw [hΦE z]
    have a3 : ‖(nR : ℂ) * (W.l z - W.l zn)‖ = nR * ‖W.l z - W.l zn‖ := by
      rw [norm_mul]; simp [abs_of_pos hnpos]
    have a4 := norm_sub_norm_le ((nR : ℂ) * (W.l z - W.l zn)) (-(W.k z - W.k zn))
    rw [sub_neg_eq_add, norm_neg] at a4
    have := phase_lower hnpos hn2' hspos.le hD a1 a2
      (a := ‖(nR : ℂ) * (W.l z - W.l zn) + (W.k z - W.k zn)‖) (by rw [← a3]; exact a4)
    have e8 : 1 / 2 * Ll * ε2 = 1 / 8 := by linear_combination (1 / 2) * hLε
    linarith
  · intro z hz
    have hzb : z ∈ ball zs ρ1 := hball2 (sphere_subset_closedBall hz)
    have hdist : ‖z - zn‖ = s := by rw [mem_sphere, dist_eq_norm] at hz; exact hz
    have a1 := (hl_est z hzb zn hznb).2
    have a2 := hk_up z hzb zn hznb
    rw [hdist] at a1 a2
    rw [hΦE z]
    have a3 : ‖(nR : ℂ) * (W.l z - W.l zn)‖ = nR * ‖W.l z - W.l zn‖ := by
      rw [norm_mul]; simp [abs_of_pos hnpos]
    have a4 := norm_add_le ((nR : ℂ) * (W.l z - W.l zn)) (W.k z - W.k zn)
    have := phase_upper hnpos hn2' hspos.le hD a1 a2
      (a := ‖(nR : ℂ) * (W.l z - W.l zn) + (W.k z - W.k zn)‖) (by rw [← a3]; exact a4)
    have e8 : 3 / 2 * Ll * ε2 = 3 / 8 := by linear_combination (3 / 2) * hLε
    linarith
  · intro z hz
    exact W.R_bound n z (hb2 hz)
  · linarith

end FixedEndCylinder
end SteinGate
