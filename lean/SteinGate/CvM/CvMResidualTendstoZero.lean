/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The `tR` residual bound vanishes as `n → ∞`

Step H's Phase 2 (`OPEN_OBLIGATIONS.md` Obligation #11, "(H) — what remains") needs `ℓ(n), lam(n)`
chosen as explicit functions of `n` — for the now-fixed `Kn n` schedule (`CvMKnSchedule.lean`) —
satisfying `cvmRatPairSup_tail_master`'s `hℓ`, `hℓ1`, `htRdef` hypotheses, with the resulting
`tR(n) := d(ℓ(n)-1)/√n + √n·d/4^{Kn n}` tending to `0`.

**Definitions.** `lamRes d η n := log(d·(4^{Kn n}+1)·6/η)` — coupled to `η`, mirroring
`CvMTcTendstoZero.lean`'s `lamC` trick, so the residual Chernoff failure term
`d·(4^{Kn n}+1)·exp(−lamRes)` is exactly `η/6`. `ellRes d η n := ⌈3n/4^{Kn n}+lamRes⌉₊+1`, chosen
minimally to satisfy `hℓ`/`hℓ1`.

**`tRes_tendsto_zero`.** Both summands of `tR(n)` vanish: `√n·d/4^{Kn n} → 0` is
`CvMKnSchedule.lean::sqrt_div_Kn_four_pow_tendsto_zero` directly; `d(ℓ(n)-1)/√n → 0` needs
`ellRes(n)-1 = ⌈3n/4^{Kn n}+lamRes⌉₊ < 3n/4^{Kn n}+lamRes+1` (`Nat.ceil_lt_add_one`), splitting
into `3√n/4^{Kn n} → 0` (again `sqrt_div_Kn_four_pow_tendsto_zero`) and `(lamRes+1)/√n → 0`
(`lamRes_div_sqrt_tendsto_zero`, itself from bounding `lamRes(n) ≤ log(12d/η) + (2/3)log(n)` via
`Kn_le` and using `log(n)/√n → 0`, `isLittleO_log_rpow_atTop`).
-/
import SteinGate.CvM.CvMKnSchedule

namespace SteinGate

open Filter Topology Real

/-- `lam(n) := log(d*(4^{Kn n}+1)*6/η)`, coupling to `η` so the residual Chernoff failure is
exactly `η/6`. -/
noncomputable def lamRes (d : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  Real.log ((d:ℝ) * ((4:ℝ)^(Kn n) + 1) * 6 / η)

/-- `ℓ(n) := ⌈3n/4^{Kn n} + lam(n)⌉₊ + 1`, satisfying the master bound's `hℓ`/`hℓ1` hypotheses. -/
noncomputable def ellRes (d : ℕ) (η : ℝ) (n : ℕ) : ℕ :=
  ⌈3 * (n:ℝ) / (4:ℝ)^(Kn n) + lamRes d η n⌉₊ + 1

theorem ellRes_spec (d : ℕ) (η : ℝ) (n : ℕ) :
    3 * (n:ℝ) / (4:ℝ)^(Kn n) + lamRes d η n ≤ (ellRes d η n : ℝ) ∧ 1 ≤ ellRes d η n := by
  constructor
  · unfold ellRes
    push_cast
    have := Nat.le_ceil (3 * (n:ℝ) / (4:ℝ)^(Kn n) + lamRes d η n)
    linarith
  · unfold ellRes; omega

theorem lamRes_nonneg_eventually {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ lamRes d η n := by
  have h1 : Tendsto (fun n : ℕ => (d:ℝ) * ((4:ℝ)^(Kn n) + 1) * 6 / η) atTop atTop := by
    have hb : Tendsto (fun n : ℕ => (4:ℝ)^(Kn n)) atTop atTop := Kn_four_pow_tendsto_atTop
    have hb2 : Tendsto (fun n : ℕ => (4:ℝ)^(Kn n) + 1) atTop atTop := tendsto_atTop_add_const_right atTop 1 hb
    have hb3 : Tendsto (fun n : ℕ => (d:ℝ) * ((4:ℝ)^(Kn n) + 1)) atTop atTop :=
      hb2.const_mul_atTop (by exact_mod_cast hd)
    have hb4 : Tendsto (fun n : ℕ => (d:ℝ) * ((4:ℝ)^(Kn n) + 1) * 6) atTop atTop :=
      hb3.atTop_mul_const (by norm_num)
    exact hb4.atTop_div_const hη
  have hev := h1.eventually_ge_atTop 1
  filter_upwards [hev] with n hn
  unfold lamRes
  exact Real.log_nonneg hn

theorem lamRes_le_log_bound {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) (n : ℕ) (hn : 1 ≤ n) :
    lamRes d η n ≤ Real.log (12 * (d:ℝ) / η) + (2/3:ℝ) * Real.log n := by
  unfold lamRes
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hKle := Kn_le n hn
  have hn23_ge1 : (1:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hstep1 : (d:ℝ) * ((4:ℝ)^(Kn n) + 1) * 6 / η ≤ (d:ℝ) * (2 * (n:ℝ)^(2/3:ℝ)) * 6 / η := by
    apply div_le_div_of_nonneg_right _ hη.le
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast Nat.zero_le d)
    linarith
  have hpos1 : (0:ℝ) < (d:ℝ) * ((4:ℝ)^(Kn n) + 1) * 6 / η := by positivity
  have hpos2 : (0:ℝ) < (d:ℝ) * (2 * (n:ℝ)^(2/3:ℝ)) * 6 / η := by positivity
  have hstep2 : Real.log ((d:ℝ) * ((4:ℝ)^(Kn n) + 1) * 6 / η)
      ≤ Real.log ((d:ℝ) * (2 * (n:ℝ)^(2/3:ℝ)) * 6 / η) := Real.log_le_log hpos1 hstep1
  have heq : (d:ℝ) * (2 * (n:ℝ)^(2/3:ℝ)) * 6 / η = (12 * (d:ℝ) / η) * (n:ℝ)^(2/3:ℝ) := by ring
  rw [heq] at hstep2
  have hlog_mul : Real.log ((12 * (d:ℝ) / η) * (n:ℝ)^(2/3:ℝ))
      = Real.log (12 * (d:ℝ) / η) + Real.log ((n:ℝ)^(2/3:ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [hlog_mul] at hstep2
  have hlogpow : Real.log ((n:ℝ)^(2/3:ℝ)) = (2/3:ℝ) * Real.log n := Real.log_rpow hn' _
  linarith [hstep2, hlogpow]

theorem lamRes_div_sqrt_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => lamRes d η n / Real.sqrt n) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop, lamRes d η n / Real.sqrt n
      ≤ (Real.log (12 * (d:ℝ) / η) + (2/3:ℝ) * Real.log n) / Real.sqrt n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right (lamRes_le_log_bound hd hη n hn) (by positivity)
  have hnn : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ lamRes d η n / Real.sqrt n := by
    filter_upwards [eventually_ge_atTop 1, lamRes_nonneg_eventually hd hη] with n hn hlamnn
    positivity
  have hg_tendsto : Tendsto (fun n : ℕ => (Real.log (12 * (d:ℝ) / η) + (2/3:ℝ) * Real.log n) / Real.sqrt n)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
    have hloglin : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
    have hlo : Real.log =o[atTop] (fun x : ℝ => x ^ (1/2:ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hlo' := hlo.tendsto_div_nhds_zero
    have hsqrt_eq : ∀ x : ℝ, x^(1/2:ℝ) = Real.sqrt x := fun x => (Real.sqrt_eq_rpow x).symm
    simp only [hsqrt_eq] at hlo'
    have h2 : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) :=
      hlo'.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => (2/3:ℝ) * (Real.log n / Real.sqrt n)) atTop (𝓝 0) := by
      have := h2.const_mul (2/3:ℝ)
      simpa using this
    have h4 : Tendsto (fun n : ℕ => Real.log (12 * (d:ℝ) / η) / Real.sqrt n) atTop (𝓝 0) := by
      have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
        (Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hs
    have h5 := h4.add h3
    simp only [add_zero] at h5
    convert h5 using 1
    ext n
    ring
  exact squeeze_zero' hnn hbound hg_tendsto

/-- **`n / √n = √n`** for `n ≥ 0`. -/
theorem n_div_sqrt_n (n : ℝ) (hn : 0 ≤ n) : n / Real.sqrt n = Real.sqrt n := by
  rcases eq_or_lt_of_le hn with h | h
  · simp [← h]
  · rw [eq_comm, eq_div_iff (by positivity : Real.sqrt n ≠ 0)]
    exact Real.mul_self_sqrt hn

/-- **`tRes(n) := d(ℓ_Res(n)-1)/√n + √n·d/4^{Kn n} → 0`** as `n → ∞`. -/
theorem tRes_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (d:ℝ) * (((ellRes d η n - 1 : ℕ)):ℝ) / Real.sqrt n
      + Real.sqrt n * ((d:ℝ) / (4:ℝ)^(Kn n))) atTop (𝓝 0) := by
  have hnn : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ (d:ℝ) * (((ellRes d η n - 1 : ℕ)):ℝ) / Real.sqrt n
      + Real.sqrt n * ((d:ℝ) / (4:ℝ)^(Kn n)) := by
    filter_upwards with n; positivity
  have hbound : ∀ᶠ n : ℕ in atTop, (d:ℝ) * (((ellRes d η n - 1 : ℕ)):ℝ) / Real.sqrt n
        + Real.sqrt n * ((d:ℝ) / (4:ℝ)^(Kn n))
      ≤ (d:ℝ) * (3 * (Real.sqrt n / (4:ℝ)^(Kn n)) + (lamRes d η n + 1) / Real.sqrt n)
        + Real.sqrt n * ((d:ℝ) / (4:ℝ)^(Kn n)) := by
    filter_upwards [eventually_ge_atTop 1, lamRes_nonneg_eventually hd hη] with n hn hlamnn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hxnn : (0:ℝ) ≤ 3 * (n:ℝ) / (4:ℝ)^(Kn n) + lamRes d η n := by positivity
    have h1 : (1:ℕ) ≤ ellRes d η n := (ellRes_spec d η n).2
    have hceil_lt : ((⌈3 * (n:ℝ) / (4:ℝ)^(Kn n) + lamRes d η n⌉₊ : ℕ) : ℝ)
        < 3 * (n:ℝ) / (4:ℝ)^(Kn n) + lamRes d η n + 1 := Nat.ceil_lt_add_one hxnn
    have hellm1 : ellRes d η n - 1 = ⌈3 * (n:ℝ) / (4:ℝ)^(Kn n) + lamRes d η n⌉₊ := by
      unfold ellRes; omega
    have hellnat : ((ellRes d η n - 1 : ℕ) : ℝ) ≤ 3 * (n:ℝ) / (4:ℝ)^(Kn n) + lamRes d η n + 1 := by
      rw [hellm1]; linarith
    have hdiv : ((ellRes d η n - 1 : ℕ) : ℝ) / Real.sqrt n
        ≤ (3 * (n:ℝ) / (4:ℝ)^(Kn n) + (lamRes d η n + 1)) / Real.sqrt n :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have heq : (3 * (n:ℝ) / (4:ℝ)^(Kn n) + (lamRes d η n + 1)) / Real.sqrt n
        = 3 * (Real.sqrt n / (4:ℝ)^(Kn n)) + (lamRes d η n + 1) / Real.sqrt n := by
      have h4pow : (4:ℝ)^(Kn n) ≠ 0 := by positivity
      have hsqne : Real.sqrt n ≠ 0 := by positivity
      have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
      field_simp
      linarith [hsq]
    have hcalc : (d:ℝ) * (((ellRes d η n - 1 : ℕ)):ℝ) / Real.sqrt n
        ≤ (d:ℝ) * (3 * (Real.sqrt n / (4:ℝ)^(Kn n)) + (lamRes d η n + 1) / Real.sqrt n) := by
      calc (d:ℝ) * (((ellRes d η n - 1 : ℕ)):ℝ) / Real.sqrt n
            ≤ (d:ℝ) * ((3 * (n:ℝ) / (4:ℝ)^(Kn n) + (lamRes d η n + 1)) / Real.sqrt n) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hdiv (by exact_mod_cast Nat.zero_le d)
        _ = (d:ℝ) * (3 * (Real.sqrt n / (4:ℝ)^(Kn n)) + (lamRes d η n + 1) / Real.sqrt n) := by rw [heq]
    linarith [hcalc]
  have hg_tendsto : Tendsto (fun n : ℕ => (d:ℝ) * (3 * (Real.sqrt n / (4:ℝ)^(Kn n)) + (lamRes d η n + 1) / Real.sqrt n)
        + Real.sqrt n * ((d:ℝ) / (4:ℝ)^(Kn n))) atTop (𝓝 0) := by
    have h1 := sqrt_div_Kn_four_pow_tendsto_zero
    have h2 := lamRes_div_sqrt_tendsto_zero hd hη
    have h1inv : Tendsto (fun n : ℕ => (1:ℝ) / Real.sqrt n) atTop (𝓝 0) := by
      have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hs
    have h2' : Tendsto (fun n : ℕ => (lamRes d η n + 1) / Real.sqrt n) atTop (𝓝 0) := by
      have := h2.add h1inv
      have heq2 : ∀ n : ℕ, lamRes d η n / Real.sqrt n + 1 / Real.sqrt n
          = (lamRes d η n + 1) / Real.sqrt n := fun n => by ring
      simp only [heq2] at this
      simpa using this
    have h3 : Tendsto (fun n : ℕ => (d:ℝ) * (3 * (Real.sqrt n / (4:ℝ)^(Kn n)) + (lamRes d η n + 1) / Real.sqrt n))
        atTop (𝓝 0) := by
      have := (h1.const_mul (3:ℝ)).add h2'
      have h4 := this.const_mul (d:ℝ)
      simp only [mul_zero, zero_add, add_zero] at h4
      convert h4 using 1
    have h5 : Tendsto (fun n : ℕ => Real.sqrt n * ((d:ℝ) / (4:ℝ)^(Kn n))) atTop (𝓝 0) := by
      have := h1.const_mul (d:ℝ)
      simp only [mul_zero] at this
      convert this using 1
      ext n; ring
    have h6 := h3.add h5
    simpa using h6
  exact squeeze_zero' hnn hbound hg_tendsto

end SteinGate
