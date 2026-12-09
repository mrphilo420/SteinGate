/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Even-Index Karhunen–Loève Eigenfunctions via Secular Equation

For multi-indices `k : Fin d → ℕ+` where some coordinates are even, the
operator `T_d` does NOT have closed-form tensor eigenfunctions — see
`CvMEigenTensorEvenD.lean` for the negative result.  The even-index
eigenvalues can be found via the secular equation for a rank‑one perturbation.

## Status (2026-08-02)

- ✔ `lambda1` — `1/(π²j²)` (was undefined before this revision)
- ✔ `lambda1_pos`, `lambda1_lt_lambda1`, `lambda1_inj` — basic properties
- ✔ `crossMoment_sq_even`, `crossMoment_sq_pos` — `m_j² = 2·λ_j` for even j
- ✔ `evenIndices`, `secularFunctionN`, `continuousOn_secularFunctionN` — finite truncation infrastructure
- ✔ `secularFunctionN_split` — helper: splits off the two poles at `λ_{2j+2}`, `λ_{2j}`
- ✔ `secularFunctionN_interlacing` — closed 2026-08-02 via one-sided `atBot`/`atTop`
  divergence at each pole (`tendsto_inv_nhdsGT_zero` / `tendsto_inv_nhdsLT_zero`) plus
  `intermediate_value_Icc`; note the `1 - Σ` sign convention flips the informal sketch's
  `+∞`/`−∞` assignment at the two endpoints (see the theorem's own docstring)
- ✔ `secularFunctionN_strictMonoOn`, `secularFunctionN_interlacing_unique` — closed
  2026-08-02: the interior root is unique (strict monotonicity via fixed-sign
  `1/x`-antitone argument on the pole-free interval)
- ✔ `secularFunctionN_split_one`, `secularFunctionN_strictMonoOn_Ioi`,
  `secularFunctionN_top_root` — closed 2026-08-02: unique root above `λ_2` (single-pole
  divergence at `λ_2` plus `F_N → 1` at `∞`, `intermediate_value_Icc`)
- ✔ `secular_equation_interlacing_pos` — closed 2026-08-02: correctly-scoped (`0 < r`)
  version of the infinite interlacing theorem, via an explicit telescoping witness
  (`F`, `headSum`, `shiftTelescope`, `tail_tendsto_zero`, `term_eq`,
  `partialSum_tendsto_one`, `summable_even`/`summable_full`, `range_eq_Ico`) — the root is
  exactly the old odd eigenvalue `λ_{2r+1}`, no IVT needed for the infinite case
- ✔ `secularFunction_odd_root`, `secular_sum_identity` — added 2026-10-21 (paper #17,
  ledger C16, tag L2): the infinite secular identity exported as a theorem,
  `secularFunction λ_{2r+1} = 0` ⇔ `Σ_j m_j²/(λ_{2r+1} − λ_j) = 1`, for **every**
  `r : ℕ` (no `0 < r` guard — the guard on `secular_equation_interlacing_pos` is needed
  only for the enclosing interval `(λ_{2r+2}, λ_{2r})`, not for the identity itself);
  proof = the witness branch of `secular_equation_interlacing_pos` (`summable_full`,
  `range_eq_Ico`, `partialSum_tendsto_one`, uniqueness of limits)
- ✗ `secular_equation_interlacing` — REMOVED: the unguarded (`∀ n : ℕ`, no `0 < n`)
  statement is FALSE at `n = 0` and not closable as stated. It is deleted (not
  `sorry`-stubbed); `secular_equation_interlacing_pos` above is the correctly-scoped
  (`0 < r`), fully-proved replacement (see also the removal note near the file's end)
- ✗ `uncentered_eigenvalues` — OBSTRUCTED: spectral theory (not in mathlib)

## References
- Kac & Siegert (1947), Ghanem & Spanos (2003)
- `CvMEigenbasisD1.lean`, `CvMEigenTensorGeneralD.lean`, `CvMEigenvalueBounds.lean`
-/
import Mathlib
import SteinGate.CvM.CvMEigenbasisD1
import SteinGate.CvM.CvMCornerMeasureFubini
import SteinGate.CvM.CvMEigenvalueBounds
import SteinGate.CvM.CvMEigenTensorGeneralD

namespace SteinGate

open MeasureTheory Set Filter
open scoped Real Topology

/-- The classical Brownian-bridge eigenvalue `λ_j = 1/(π²j²)`.
For `j = 0` returns `0`; `λ₀` is never needed in the eigenvalue problem. -/
noncomputable def lambda1 (j : ℕ) : ℝ := 1 / ((π * (j : ℝ)) ^ 2)

@[simp] lemma lambda1_zero : lambda1 0 = 0 := by simp [lambda1]

lemma lambda1_pos {j : ℕ} (hj : 0 < j) : 0 < lambda1 j := by
  dsimp [lambda1]; positivity

lemma lambda1_lt_lambda1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hlt : a < b) :
    lambda1 b < lambda1 a := by
  dsimp [lambda1]
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hab : (a : ℝ) < (b : ℝ) := by exact_mod_cast hlt
  have hpi : (0 : ℝ) < π := Real.pi_pos
  refine (one_div_lt_one_div (by positivity) (by positivity)).mpr ?_
  have hkey : π * (a : ℝ) < π * (b : ℝ) := mul_lt_mul_of_pos_left hab hpi
  nlinarith [hkey, mul_pos hpi ha', mul_pos hpi hb']

lemma lambda1_inj {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : lambda1 a = lambda1 b) :
    a = b := by
  by_contra! hne
  wlog hlt : a < b
  · exact this hb ha h.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (by omega) hne.symm)
  have h_lt := lambda1_lt_lambda1 ha hb hlt
  linarith

/-- The infinite secular function `Δ(μ) = 1 − Σ_{j≥1} m_j²/(μ−λ_j)`, for the
POSITIVE rank-one update `S = T + p⊗p`. (A `+` sign here is the secular equation
for the NEGATIVE update `T − p⊗p` instead — see the module docstring's sign
correction.) -/
noncomputable def secularFunction (μ : ℝ) :=
  1 - ∑' j : ℕ, (crossMoment j)^2 / (μ - lambda1 j)

theorem crossMoment_closed_form_even (j : ℕ) (hj : 1 ≤ j) (hj_even : Even j) :
    crossMoment j = -Real.sqrt 2 / ((j : ℝ) * π) :=
  crossMoment_even_closed_form hj hj_even

lemma crossMoment_sq_even {j : ℕ} (hj : 1 ≤ j) (hj_even : Even j) :
    (crossMoment j)^2 = 2 * lambda1 j := by
  rw [crossMoment_closed_form_even j hj hj_even, lambda1]
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : ((-Real.sqrt 2) / ((j : ℝ) * π)) ^ 2 = 2 / ((π * (j : ℝ)) ^ 2) := by
    rw [div_pow, neg_sq, hsqrt2]
    ring
  rw [h]; ring

lemma crossMoment_sq_pos {j : ℕ} (hj : 1 ≤ j) (hj_even : Even j) :
    0 < (crossMoment j)^2 := by
  have heq : (crossMoment j)^2 = 2 * lambda1 j := crossMoment_sq_even hj hj_even
  have hjR : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj
  have hpi : (0:ℝ) < π := Real.pi_pos
  rw [heq, lambda1]
  positivity

/-- The first `N` even positive integers: `{2, 4, 6, …, 2N}`. -/
def evenIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).map ⟨fun n => 2*(n+1), by intro a b h; simp only at h; omega⟩

lemma mem_evenIndices_iff {N j : ℕ} : j ∈ evenIndices N ↔ ∃ n < N, j = 2*(n+1) := by
  unfold evenIndices
  simp only [Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩

lemma evenIndices_pos {N j : ℕ} (hj : j ∈ evenIndices N) : 0 < j := by
  rcases mem_evenIndices_iff.mp hj with ⟨n, -, rfl⟩; omega

lemma evenIndices_even {N j : ℕ} (hj : j ∈ evenIndices N) : Even j := by
  rcases mem_evenIndices_iff.mp hj with ⟨n, -, rfl⟩; exact ⟨n+1, by ring⟩

lemma evenIndex_succ_mem {N j : ℕ} (hj : j < N) : 2*(j+1) ∈ evenIndices N := by
  rw [mem_evenIndices_iff]; exact ⟨j, hj, by ring⟩

lemma evenIndex_mem {N j : ℕ} (hj : 0 < j) (hjN : j < N) : 2*j ∈ evenIndices N := by
  rw [mem_evenIndices_iff]
  have : 2*j = 2*((j-1)+1) := by omega
  rw [this]
  refine ⟨j-1, ?_, rfl⟩
  omega

/-- The finite‑truncation secular function.
`Δ_N(μ) = 1 − Σ_{k ∈ evenIndices N} m_k²/(μ − λ_k)`. -/
noncomputable def secularFunctionN (N : ℕ) (μ : ℝ) : ℝ :=
  1 - ∑ j ∈ evenIndices N, (crossMoment j)^2 / (μ - lambda1 j)

lemma continuousOn_secularFunctionN (N : ℕ) (s : Set ℝ)
    (hs : ∀ j ∈ evenIndices N, lambda1 j ∉ s) :
    ContinuousOn (secularFunctionN N) s := by
  unfold secularFunctionN
  refine (continuousOn_const).sub
    (continuousOn_finsetSum (evenIndices N)
      (f := fun j μ => (crossMoment j)^2 / (μ - lambda1 j)) fun j hj => ?_)
  have hj' : lambda1 j ∉ s := hs j hj
  refine ContinuousOn.div continuousOn_const
    (continuousOn_id.sub continuousOn_const) (fun μ hμs hzero => ?_)
  have heq : μ = lambda1 j := sub_eq_zero.mp hzero
  exact hj' (heq ▸ hμs)

/-- Splits `secularFunctionN N μ` off the two poles at `λ_{2j+2}` and `λ_{2j}`,
leaving the (continuous-away-from-these-two-poles) remainder as an explicit
finite sum over `evenIndices N` with those two indices erased. Pure `Finset`
sum bookkeeping (`Finset.add_sum_erase` applied twice) plus `ring`. -/
lemma secularFunctionN_split (N j : ℕ) (hj_pos : 0 < j) (hjN : j < N) (μ : ℝ) :
    secularFunctionN N μ =
      1 - (crossMoment (2*j+2))^2 / (μ - lambda1 (2*j+2))
        - (crossMoment (2*j))^2 / (μ - lambda1 (2*j))
        - ∑ k ∈ ((evenIndices N).erase (2*j+2)).erase (2*j),
            (crossMoment k)^2 / (μ - lambda1 k) := by
  have hmem1 : 2*j+2 ∈ evenIndices N := evenIndex_succ_mem hjN
  have hmem2 : 2*j ∈ evenIndices N := evenIndex_mem hj_pos hjN
  have hne : (2*j+2) ≠ 2*j := by omega
  have hmem2' : 2*j ∈ (evenIndices N).erase (2*j+2) :=
    Finset.mem_erase.mpr ⟨hne.symm, hmem2⟩
  unfold secularFunctionN
  rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2']
  ring

/-- `secularFunctionN_interlacing`: For any finite `N` and `j ∈ {1,…,N-1}`,
the finite secular function `F_N = secularFunctionN N` has a root strictly
between the consecutive even eigenvalues `λ_{2j+2} < λ_{2j}`.

Proof (re-derived from scratch against the actual `1 - Σ ...` sign convention
in `secularFunctionN`, correcting the sign the informal sketch above used):
set `a = λ_{2j+2}`, `b = λ_{2j}`, `c = m_{2j+2}² > 0`, `d = m_{2j}² > 0`. By
`secularFunctionN_split`, `F_N(μ) = 1 - c/(μ−a) - d/(μ−b) - R(μ)` where `R`
sums over the remaining (finitely many) indices, whose poles are all `≠ a, b`
by `lambda1_inj`, hence `R` is continuous at `a` and at `b`.
- As `μ → a⁺`: `-c/(μ−a) → -∞` (since `c > 0` and `(μ-a)⁻¹ → +∞` via
  `tendsto_inv_nhdsGT_zero`), while `-d/(μ−b) - R(μ)` stays bounded (continuous
  at `a`, `b ≠ a`). So `F_N(μ) → -∞` (atBot).
- As `μ → b⁻`: `-d/(μ−b) → +∞` (since `d > 0` and `(μ-b)⁻¹ → -∞` via
  `tendsto_inv_nhdsLT_zero`, times `-d < 0`), while `-c/(μ−a) - R(μ)` stays
  bounded. So `F_N(μ) → +∞` (atTop).
- Extract witnesses `μ₁ ∈ (a, mid)` with `F_N(μ₁) < 0` and `μ₂ ∈ (mid, b)`
  with `F_N(μ₂) > 0`, `mid = (a+b)/2`, so `μ₁ < μ₂`.
- `F_N` is continuous on `[μ₁, μ₂]` — every other pole `λ_k` (`k ∈ evenIndices N`)
  lies outside `[μ₁, μ₂]`: `k < 2j ⟹ λ_k > b`, `k = 2j ⟹ λ_k = b`, `2j < k < 2j+2`
  is impossible for even `k`, `k = 2j+2 ⟹ λ_k = a`, `k > 2j+2 ⟹ λ_k < a`, and in
  every case this places `λ_k` outside `[μ₁,μ₂] ⊆ (a,b)`. `intermediate_value_Icc`
  then gives the root. -/
theorem secularFunctionN_interlacing (N : ℕ) (j : ℕ) (hj_pos : 0 < j) (hjN : j < N) :
    ∃ μ ∈ Set.Ioo (lambda1 (2*j + 2)) (lambda1 (2*j)),
      secularFunctionN N μ = 0 := by
  set a := lambda1 (2*j + 2) with ha_def
  set b := lambda1 (2*j) with hb_def
  set c := (crossMoment (2*j+2))^2 with hc_def
  set d := (crossMoment (2*j))^2 with hd_def
  have hj2pos : 0 < 2*j + 2 := by omega
  have hjpos' : 0 < 2*j := by omega
  have hab : a < b := lambda1_lt_lambda1 hjpos' hj2pos (by omega)
  have hc : 0 < c := crossMoment_sq_pos (by omega) ⟨j+1, by ring⟩
  have hd : 0 < d := crossMoment_sq_pos (by omega) ⟨j, by ring⟩
  have hmem1 : 2*j+2 ∈ evenIndices N := evenIndex_succ_mem hjN
  have hmem2 : 2*j ∈ evenIndices N := evenIndex_mem hj_pos hjN
  have hne : (2*j+2) ≠ 2*j := by omega
  have hmem2' : 2*j ∈ (evenIndices N).erase (2*j+2) :=
    Finset.mem_erase.mpr ⟨hne.symm, hmem2⟩
  set T := ((evenIndices N).erase (2*j+2)).erase (2*j) with hT_def
  set R : ℝ → ℝ := fun μ => ∑ k ∈ T, (crossMoment k)^2 / (μ - lambda1 k) with hR_def
  have hdecomp : ∀ μ, secularFunctionN N μ = 1 - c/(μ-a) - d/(μ-b) - R μ :=
    secularFunctionN_split N j hj_pos hjN
  -- poles of T avoid a and b
  have hTa : ∀ k ∈ T, lambda1 k ≠ a := by
    intro k hk
    have hk' : k ∈ evenIndices N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkne1 : k ≠ 2*j+2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    intro heq
    exact hkne1 (lambda1_inj (evenIndices_pos hk') hj2pos heq)
  have hTb : ∀ k ∈ T, lambda1 k ≠ b := by
    intro k hk
    have hk' : k ∈ evenIndices N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkne2 : k ≠ 2*j := (Finset.mem_erase.mp hk).1
    intro heq
    exact hkne2 (lambda1_inj (evenIndices_pos hk') hjpos' heq)
  -- continuity of R at a and b (each term tends to its value; finite sum of tendstos)
  have hRtendsto_a : Filter.Tendsto R (𝓝[>] a) (𝓝 (R a)) := by
    apply tendsto_finsetSum T
    intro k hk
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - lambda1 k) (𝓝[>] a) (𝓝 (a - lambda1 k)) :=
      ((continuous_id.sub continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.div h1 (sub_ne_zero.mpr (hTa k hk).symm)
  have hRtendsto_b : Filter.Tendsto R (𝓝[<] b) (𝓝 (R b)) := by
    apply tendsto_finsetSum T
    intro k hk
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - lambda1 k) (𝓝[<] b) (𝓝 (b - lambda1 k)) :=
      ((continuous_id.sub continuous_const).tendsto b).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.div h1 (sub_ne_zero.mpr (hTb k hk).symm)
  -- the d/(μ-b) term is continuous at a (finite), c/(μ-a) is continuous at b
  have hd_contAt_a : Filter.Tendsto (fun μ : ℝ => d/(μ-b)) (𝓝[>] a) (𝓝 (d/(a-b))) := by
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - b) (𝓝[>] a) (𝓝 (a - b)) :=
      ((continuous_id.sub continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.div h1 (sub_ne_zero.mpr hab.ne)
  have hc_contAt_b : Filter.Tendsto (fun μ : ℝ => c/(μ-a)) (𝓝[<] b) (𝓝 (c/(b-a))) := by
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - a) (𝓝[<] b) (𝓝 (b - a)) :=
      ((continuous_id.sub continuous_const).tendsto b).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.div h1 (sub_ne_zero.mpr hab.ne')
  -- divergence of -c/(μ-a) at a+
  have hnegc_atBot_a : Filter.Tendsto (fun μ : ℝ => -(c / (μ - a))) (𝓝[>] a) Filter.atBot := by
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - a) (𝓝[>] a) (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h0 : Filter.Tendsto (fun μ : ℝ => μ - a) (𝓝 a) (𝓝 (a - a)) :=
          (continuous_id.sub continuous_const).tendsto a
        have h0' : Filter.Tendsto (fun μ : ℝ => μ - a) (𝓝 a) (𝓝 (0:ℝ)) := by simpa using h0
        exact h0'.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with μ hμ
        simp only [Set.mem_Ioi] at hμ ⊢; linarith
    have h2 : Filter.Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0:ℝ)) Filter.atTop := tendsto_inv_nhdsGT_zero
    have h3 := h2.comp h1
    have h4 : Filter.Tendsto (fun μ : ℝ => (-c) * (μ - a)⁻¹) (𝓝[>] a) Filter.atBot :=
      h3.const_mul_atTop_of_neg (show (-c:ℝ) < 0 by linarith)
    refine h4.congr (fun μ => ?_)
    rw [div_eq_mul_inv]; ring
  -- divergence of -d/(μ-b) at b- goes to +∞
  have hnegd_atTop_b : Filter.Tendsto (fun μ : ℝ => -(d / (μ - b))) (𝓝[<] b) Filter.atTop := by
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - b) (𝓝[<] b) (𝓝[<] (0:ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h0 : Filter.Tendsto (fun μ : ℝ => μ - b) (𝓝 b) (𝓝 (b - b)) :=
          (continuous_id.sub continuous_const).tendsto b
        have h0' : Filter.Tendsto (fun μ : ℝ => μ - b) (𝓝 b) (𝓝 (0:ℝ)) := by simpa using h0
        exact h0'.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with μ hμ
        simp only [Set.mem_Iio] at hμ ⊢; linarith
    have h2 : Filter.Tendsto (fun x : ℝ => x⁻¹) (𝓝[<] (0:ℝ)) Filter.atBot := tendsto_inv_nhdsLT_zero
    have h3 := h2.comp h1
    have h4 : Filter.Tendsto (fun μ : ℝ => (-d) * (μ - b)⁻¹) (𝓝[<] b) Filter.atTop :=
      h3.const_mul_atBot_of_neg (show (-d:ℝ) < 0 by linarith)
    refine h4.congr (fun μ => ?_)
    rw [div_eq_mul_inv]; ring
  -- combine: secularFunctionN N μ → atBot as μ → a+
  have hbounded_a : Filter.Tendsto (fun μ : ℝ => 1 - d/(μ-b) - R μ) (𝓝[>] a)
      (𝓝 (1 - d/(a-b) - R a)) := (tendsto_const_nhds.sub hd_contAt_a).sub hRtendsto_a
  have hF_atBot_a : Filter.Tendsto (fun μ => secularFunctionN N μ) (𝓝[>] a) Filter.atBot := by
    have heq : (fun μ => -(c/(μ-a)) + (1 - d/(μ-b) - R μ)) =ᶠ[𝓝[>] a]
        (fun μ => secularFunctionN N μ) := by
      filter_upwards with μ
      show -(c/(μ-a)) + (1 - d/(μ-b) - R μ) = secularFunctionN N μ
      rw [hdecomp]; ring
    exact Filter.Tendsto.congr' heq (hnegc_atBot_a.atBot_add hbounded_a)
  -- combine: secularFunctionN N μ → atTop as μ → b-
  have hbounded_b : Filter.Tendsto (fun μ : ℝ => 1 - c/(μ-a) - R μ) (𝓝[<] b)
      (𝓝 (1 - c/(b-a) - R b)) := (tendsto_const_nhds.sub hc_contAt_b).sub hRtendsto_b
  have hF_atTop_b : Filter.Tendsto (fun μ => secularFunctionN N μ) (𝓝[<] b) Filter.atTop := by
    have heq : (fun μ => -(d/(μ-b)) + (1 - c/(μ-a) - R μ)) =ᶠ[𝓝[<] b]
        (fun μ => secularFunctionN N μ) := by
      filter_upwards with μ
      show -(d/(μ-b)) + (1 - c/(μ-a) - R μ) = secularFunctionN N μ
      rw [hdecomp]; ring
    exact Filter.Tendsto.congr' heq (hnegd_atTop_b.atTop_add hbounded_b)
  -- witnesses
  set mid := (a+b)/2 with hmid_def
  have hmid1 : a < mid := by rw [hmid_def]; linarith
  have hmid2 : mid < b := by rw [hmid_def]; linarith
  obtain ⟨μ1, hμ1a, hμ1mid, hμ1neg⟩ :
      ∃ μ1, a < μ1 ∧ μ1 < mid ∧ secularFunctionN N μ1 < 0 := by
    have h1 : ∀ᶠ μ in 𝓝[>] a, secularFunctionN N μ < 0 :=
      hF_atBot_a.eventually (Filter.eventually_lt_atBot 0)
    have h2 : Set.Ioo a mid ∈ 𝓝[>] a := Ioo_mem_nhdsGT hmid1
    obtain ⟨μ1, hlt, hmem⟩ := (h1.and (h2 : ∀ᶠ μ in 𝓝[>] a, μ ∈ Set.Ioo a mid)).exists
    exact ⟨μ1, hmem.1, hmem.2, hlt⟩
  obtain ⟨μ2, hμ2mid, hμ2b, hμ2pos⟩ :
      ∃ μ2, mid < μ2 ∧ μ2 < b ∧ 0 < secularFunctionN N μ2 := by
    have h1 : ∀ᶠ μ in 𝓝[<] b, 0 < secularFunctionN N μ :=
      hF_atTop_b.eventually (Filter.eventually_gt_atTop 0)
    have h2 : Set.Ioo mid b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hmid2
    obtain ⟨μ2, hlt, hmem⟩ := (h1.and (h2 : ∀ᶠ μ in 𝓝[<] b, μ ∈ Set.Ioo mid b)).exists
    exact ⟨μ2, hmem.1, hmem.2, hlt⟩
  have hμ1μ2 : μ1 < μ2 := hμ1mid.trans hμ2mid
  -- continuity on [μ1, μ2]: no pole of evenIndices N lies in [μ1,μ2]
  have hcontIcc : ContinuousOn (secularFunctionN N) (Set.Icc μ1 μ2) := by
    apply continuousOn_secularFunctionN
    intro k hk hmem_icc
    rcases lt_trichotomy k (2*j) with hlt | heq | hgt
    · -- k < 2j ⟹ λ_k > b = λ_{2j} ⟹ λ_k ∉ [μ1,μ2] since μ2 < b
      have hkpos : 0 < k := evenIndices_pos hk
      have hgtb : b < lambda1 k := lambda1_lt_lambda1 hkpos hjpos' hlt
      have hgtμ2 : μ2 < lambda1 k := hμ2b.trans hgtb
      exact absurd hmem_icc.2 (not_le.mpr hgtμ2)
    · -- k = 2j ⟹ λ_k = b ∉ [μ1,μ2] since μ2 < b
      exfalso
      have hkey : lambda1 k = b := by rw [heq]
      rw [hkey] at hmem_icc
      exact absurd hmem_icc.2 (not_le.mpr hμ2b)
    · rcases lt_trichotomy k (2*j+2) with hlt2 | heq2 | hgt2
      · -- 2j < k < 2j+2 is impossible for even k
        have hkeven : Even k := evenIndices_even hk
        obtain ⟨m, hm⟩ := hkeven
        omega
      · exfalso
        have hkey : lambda1 k = a := by rw [heq2]
        rw [hkey] at hmem_icc
        exact absurd hmem_icc.1 (not_le.mpr hμ1a)
      · have hkpos : 0 < k := evenIndices_pos hk
        have hlt3 : lambda1 k < a := lambda1_lt_lambda1 hj2pos hkpos hgt2
        have hlt4 : lambda1 k < μ1 := hlt3.trans hμ1a
        exact absurd hmem_icc.1 (not_le.mpr hlt4)
  obtain ⟨μ, hμmem, hμeq⟩ := intermediate_value_Icc hμ1μ2.le hcontIcc
    (show (0:ℝ) ∈ Set.Icc (secularFunctionN N μ1) (secularFunctionN N μ2) from
      ⟨hμ1neg.le, hμ2pos.le⟩)
  refine ⟨μ, ⟨?_, ?_⟩, hμeq⟩
  · rcases hμmem.1.lt_or_eq with h | h
    · exact hμ1a.trans h
    · exfalso; rw [← h] at hμeq; linarith
  · rcases hμmem.2.lt_or_eq with h | h
    · exact h.trans hμ2b
    · exfalso; rw [h] at hμeq; linarith

/-- `secularFunctionN N` is strictly increasing on the pole-free open interval
`(λ_{2j+2}, λ_{2j})`: every other pole `λ_k` (`k ∈ evenIndices N`) lies outside
this interval (same case split as in `secularFunctionN_interlacing`'s IVT step:
`k < 2j ⟹ λ_k > λ_{2j}`, `k = 2j ⟹ λ_k = λ_{2j}`, `2j < k < 2j+2` impossible for
even `k`, `k = 2j+2 ⟹ λ_k = λ_{2j+2}`, `k > 2j+2 ⟹ λ_k < λ_{2j+2}`), so on this
interval `μ - λ_k` has a sign fixed by `k` alone (not depending on `μ`), and
`x ↦ 1/x` is strictly decreasing on each fixed-sign side. Hence each term of
`-Σ (crossMoment k)²/(μ-λ_k)` is strictly increasing in `μ`, giving strict
monotonicity of the full sum via `Finset.sum_lt_sum_of_nonempty`. -/
lemma secularFunctionN_strictMonoOn (N j : ℕ) (hj_pos : 0 < j) (hjN : j < N) :
    StrictMonoOn (secularFunctionN N) (Set.Ioo (lambda1 (2*j+2)) (lambda1 (2*j))) := by
  have hj2pos : 0 < 2*j + 2 := by omega
  have hjpos' : 0 < 2*j := by omega
  intro μ hμ ν hν hμν
  unfold secularFunctionN
  have hkey : ∑ k ∈ evenIndices N, (crossMoment k)^2 / (ν - lambda1 k)
      < ∑ k ∈ evenIndices N, (crossMoment k)^2 / (μ - lambda1 k) := by
    have hmem1 : 2*j+2 ∈ evenIndices N := evenIndex_succ_mem hjN
    apply Finset.sum_lt_sum_of_nonempty ⟨2*j+2, hmem1⟩
    intro k hk
    have hkpos : 0 < k := evenIndices_pos hk
    have hkeven : Even k := evenIndices_even hk
    have hmpos : 0 < (crossMoment k)^2 := crossMoment_sq_pos hkpos hkeven
    rcases lt_trichotomy k (2*j) with hlt | heqk | hgt
    · -- λ_k > b, so μ,ν < b < λ_k, both denominators negative
      have hgtb : lambda1 (2*j) < lambda1 k := lambda1_lt_lambda1 hkpos hjpos' hlt
      have hνneg : ν - lambda1 k < 0 := by have := hν.2; linarith
      have hμltν : μ - lambda1 k < ν - lambda1 k := by linarith
      have hinv := one_div_lt_one_div_of_neg_of_lt hνneg hμltν
      rw [one_div, one_div] at hinv
      calc (crossMoment k)^2 / (ν - lambda1 k) = (crossMoment k)^2 * (ν - lambda1 k)⁻¹ := div_eq_mul_inv _ _
        _ < (crossMoment k)^2 * (μ - lambda1 k)⁻¹ := mul_lt_mul_of_pos_left hinv hmpos
        _ = (crossMoment k)^2 / (μ - lambda1 k) := (div_eq_mul_inv _ _).symm
    · -- k = 2j: λ_k = b
      subst heqk
      have hνneg : ν - lambda1 (2*j) < 0 := by have := hν.2; linarith
      have hμltν : μ - lambda1 (2*j) < ν - lambda1 (2*j) := by linarith
      have hinv := one_div_lt_one_div_of_neg_of_lt hνneg hμltν
      rw [one_div, one_div] at hinv
      calc (crossMoment (2*j))^2 / (ν - lambda1 (2*j))
            = (crossMoment (2*j))^2 * (ν - lambda1 (2*j))⁻¹ := div_eq_mul_inv _ _
        _ < (crossMoment (2*j))^2 * (μ - lambda1 (2*j))⁻¹ := mul_lt_mul_of_pos_left hinv hmpos
        _ = (crossMoment (2*j))^2 / (μ - lambda1 (2*j)) := (div_eq_mul_inv _ _).symm
    · rcases lt_trichotomy k (2*j+2) with hlt2 | heq2 | hgt2
      · exfalso
        obtain ⟨m, hm⟩ := hkeven
        omega
      · -- k = 2j+2: λ_k = a
        subst heq2
        have hμpos : 0 < μ - lambda1 (2*j+2) := by have := hμ.1; linarith
        have hμltν : μ - lambda1 (2*j+2) < ν - lambda1 (2*j+2) := by linarith
        have hinv := one_div_lt_one_div_of_lt hμpos hμltν
        rw [one_div, one_div] at hinv
        calc (crossMoment (2*j+2))^2 / (ν - lambda1 (2*j+2))
              = (crossMoment (2*j+2))^2 * (ν - lambda1 (2*j+2))⁻¹ := div_eq_mul_inv _ _
          _ < (crossMoment (2*j+2))^2 * (μ - lambda1 (2*j+2))⁻¹ := mul_lt_mul_of_pos_left hinv hmpos
          _ = (crossMoment (2*j+2))^2 / (μ - lambda1 (2*j+2)) := (div_eq_mul_inv _ _).symm
      · -- k > 2j+2: λ_k < a, both denominators positive
        have hlta : lambda1 k < lambda1 (2*j+2) := lambda1_lt_lambda1 hj2pos hkpos hgt2
        have hμpos : 0 < μ - lambda1 k := by have := hμ.1; linarith
        have hμltν : μ - lambda1 k < ν - lambda1 k := by linarith
        have hinv := one_div_lt_one_div_of_lt hμpos hμltν
        rw [one_div, one_div] at hinv
        calc (crossMoment k)^2 / (ν - lambda1 k) = (crossMoment k)^2 * (ν - lambda1 k)⁻¹ := div_eq_mul_inv _ _
          _ < (crossMoment k)^2 * (μ - lambda1 k)⁻¹ := mul_lt_mul_of_pos_left hinv hmpos
          _ = (crossMoment k)^2 / (μ - lambda1 k) := (div_eq_mul_inv _ _).symm
  linarith

/-- Strengthens `secularFunctionN_interlacing` to uniqueness: the root in
`(λ_{2j+2}, λ_{2j})` is the *only* root there, by `secularFunctionN_strictMonoOn`
(a strictly monotone function is injective, hence has at most one root). -/
theorem secularFunctionN_interlacing_unique (N j : ℕ) (hj_pos : 0 < j) (hjN : j < N) :
    ∃! μ, μ ∈ Set.Ioo (lambda1 (2*j + 2)) (lambda1 (2*j)) ∧ secularFunctionN N μ = 0 := by
  obtain ⟨μ, hμmem, hμeq⟩ := secularFunctionN_interlacing N j hj_pos hjN
  refine ⟨μ, ⟨hμmem, hμeq⟩, ?_⟩
  rintro ν ⟨hνmem, hνeq⟩
  have hmono := secularFunctionN_strictMonoOn N j hj_pos hjN
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hνmem hμmem hlt
    rw [hνeq, hμeq] at this
    exact absurd this (lt_irrefl 0)
  · have := hmono hμmem hνmem hgt
    rw [hμeq, hνeq] at this
    exact absurd this (lt_irrefl 0)

/-- Splits `secularFunctionN N μ` off the single pole at `λ_2` (the largest
even eigenvalue), leaving the remainder as an explicit finite sum over
`evenIndices N` with index `2` erased. -/
lemma secularFunctionN_split_one (N : ℕ) (hN : 0 < N) (μ : ℝ) :
    secularFunctionN N μ =
      1 - (crossMoment 2)^2 / (μ - lambda1 2)
        - ∑ k ∈ (evenIndices N).erase 2, (crossMoment k)^2 / (μ - lambda1 k) := by
  have hmem : (2:ℕ) ∈ evenIndices N := by
    have := evenIndex_succ_mem (N := N) (j := 0) hN
    simpa using this
  unfold secularFunctionN
  rw [← Finset.add_sum_erase _ _ hmem]
  ring

/-- `secularFunctionN N` is strictly increasing on `(λ_2, ∞)`: since `λ_2` is the
*largest* even eigenvalue (`lambda1` is strictly decreasing in the index), every
pole `λ_k` (`k ∈ evenIndices N`) satisfies `λ_k ≤ λ_2 < μ`, so `μ - λ_k > 0`
throughout with a uniform sign — no case split needed, unlike the two-pole
interior interlacing case. -/
lemma secularFunctionN_strictMonoOn_Ioi (N : ℕ) (hN : 0 < N) :
    StrictMonoOn (secularFunctionN N) (Set.Ioi (lambda1 2)) := by
  intro μ hμ ν hν hμν
  simp only [Set.mem_Ioi] at hμ hν
  unfold secularFunctionN
  have hmem : (2:ℕ) ∈ evenIndices N := by
    have := evenIndex_succ_mem (N := N) (j := 0) hN
    simpa using this
  have hkey : ∑ k ∈ evenIndices N, (crossMoment k)^2 / (ν - lambda1 k)
      < ∑ k ∈ evenIndices N, (crossMoment k)^2 / (μ - lambda1 k) := by
    apply Finset.sum_lt_sum_of_nonempty ⟨2, hmem⟩
    intro k hk
    have hkpos : 0 < k := evenIndices_pos hk
    have hkeven : Even k := evenIndices_even hk
    have hmpos : 0 < (crossMoment k)^2 := crossMoment_sq_pos hkpos hkeven
    have hlek : lambda1 k ≤ lambda1 2 := by
      rcases eq_or_ne k 2 with heq | hne
      · rw [heq]
      · have hgt : 2 < k := by
          obtain ⟨m, hm⟩ := hkeven
          omega
        exact (lambda1_lt_lambda1 (by norm_num) hkpos hgt).le
    have hμpos : 0 < μ - lambda1 k := by linarith
    have hμltν : μ - lambda1 k < ν - lambda1 k := by linarith
    have hinv := one_div_lt_one_div_of_lt hμpos hμltν
    rw [one_div, one_div] at hinv
    calc (crossMoment k)^2 / (ν - lambda1 k) = (crossMoment k)^2 * (ν - lambda1 k)⁻¹ := div_eq_mul_inv _ _
      _ < (crossMoment k)^2 * (μ - lambda1 k)⁻¹ := mul_lt_mul_of_pos_left hinv hmpos
      _ = (crossMoment k)^2 / (μ - lambda1 k) := (div_eq_mul_inv _ _).symm
  linarith

/-- `secularFunctionN_top_root`: for any finite `N ≥ 1`, `secularFunctionN N`
has a unique root strictly above `λ_2` (the largest even eigenvalue).

Proof: set `a = λ_2`, `c = m_2² > 0`. By `secularFunctionN_split_one`,
`F_N(μ) = 1 - c/(μ-a) - R(μ)` where `R` sums over `(evenIndices N).erase 2`,
all of whose poles are `< a` (`secularFunctionN_split_one`'s companion fact),
hence `R` is continuous at `a` and `R(μ) → 0` as `μ → ∞` (finite sum of terms
each `→ 0`).
- As `μ → a⁺`: `-c/(μ-a) → -∞`, `1 - R(μ)` bounded, so `F_N(μ) → -∞` (atBot).
- As `μ → ∞`: `-c/(μ-a) → 0`, `1 - R(μ) → 1`, so `F_N(μ) → 1`.
- Witnesses `μ₁ > a` with `F_N(μ₁) < 0` and `μ₂ > μ₁` with `F_N(μ₂) > 0` (using
  `F_N → 1 > 0` eventually), then `intermediate_value_Icc` on `[μ₁,μ₂]`
  (continuous there since all poles are `< a < μ₁`) gives the root.
Uniqueness is `secularFunctionN_strictMonoOn_Ioi`. -/
theorem secularFunctionN_top_root (N : ℕ) (hN : 0 < N) :
    ∃! μ, μ ∈ Set.Ioi (lambda1 2) ∧ secularFunctionN N μ = 0 := by
  set a := lambda1 2 with ha_def
  set c := (crossMoment 2)^2 with hc_def
  have hc : 0 < c := crossMoment_sq_pos (by norm_num) ⟨1, by ring⟩
  set T := (evenIndices N).erase 2 with hT_def
  set R : ℝ → ℝ := fun μ => ∑ k ∈ T, (crossMoment k)^2 / (μ - lambda1 k) with hR_def
  have hdecomp : ∀ μ, secularFunctionN N μ = 1 - c/(μ-a) - R μ :=
    secularFunctionN_split_one N hN
  have hTa : ∀ k ∈ T, lambda1 k < a := by
    intro k hk
    have hk' : k ∈ evenIndices N := Finset.mem_of_mem_erase hk
    have hkne : k ≠ 2 := Finset.ne_of_mem_erase hk
    have hkpos : 0 < k := evenIndices_pos hk'
    have hkeven : Even k := evenIndices_even hk'
    have hgt : 2 < k := by obtain ⟨m, hm⟩ := hkeven; omega
    exact lambda1_lt_lambda1 (by norm_num) hkpos hgt
  -- R is continuous at a (all poles of T are < a, hence ≠ a) and tends to 0 at infinity
  have hRtendsto_a : Filter.Tendsto R (𝓝[>] a) (𝓝 (R a)) := by
    apply tendsto_finsetSum T
    intro k hk
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - lambda1 k) (𝓝[>] a) (𝓝 (a - lambda1 k)) :=
      ((continuous_id.sub continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.div h1 (sub_ne_zero.mpr (hTa k hk).ne')
  have hRtendsto_atTop : Filter.Tendsto R Filter.atTop (𝓝 (0:ℝ)) := by
    have heq0 : (0:ℝ) = ∑ _k ∈ T, (0:ℝ) := by simp
    rw [heq0]
    apply tendsto_finsetSum T
    intro k _hk
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - lambda1 k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_id
    exact (tendsto_const_nhds (x := (crossMoment k)^2)).div_atTop h1
  have hnegc_atBot_a : Filter.Tendsto (fun μ : ℝ => -(c / (μ - a))) (𝓝[>] a) Filter.atBot := by
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - a) (𝓝[>] a) (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h0 : Filter.Tendsto (fun μ : ℝ => μ - a) (𝓝 a) (𝓝 (a - a)) :=
          (continuous_id.sub continuous_const).tendsto a
        have h0' : Filter.Tendsto (fun μ : ℝ => μ - a) (𝓝 a) (𝓝 (0:ℝ)) := by simpa using h0
        exact h0'.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with μ hμ
        simp only [Set.mem_Ioi] at hμ ⊢; linarith
    have h2 : Filter.Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0:ℝ)) Filter.atTop := tendsto_inv_nhdsGT_zero
    have h3 := h2.comp h1
    have h4 : Filter.Tendsto (fun μ : ℝ => (-c) * (μ - a)⁻¹) (𝓝[>] a) Filter.atBot :=
      h3.const_mul_atTop_of_neg (show (-c:ℝ) < 0 by linarith)
    refine h4.congr (fun μ => ?_)
    rw [div_eq_mul_inv]; ring
  have hnegc_atTop0 : Filter.Tendsto (fun μ : ℝ => -(c / (μ - a))) Filter.atTop (𝓝 (0:ℝ)) := by
    have h1 : Filter.Tendsto (fun μ : ℝ => μ - a) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_id
    have h2 : Filter.Tendsto (fun μ : ℝ => c / (μ - a)) Filter.atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.div_atTop h1
    simpa using h2.neg
  -- combine
  have hbounded_a : Filter.Tendsto (fun μ : ℝ => 1 - R μ) (𝓝[>] a) (𝓝 (1 - R a)) :=
    tendsto_const_nhds.sub hRtendsto_a
  have hF_atBot_a : Filter.Tendsto (fun μ => secularFunctionN N μ) (𝓝[>] a) Filter.atBot := by
    have heq : (fun μ => -(c/(μ-a)) + (1 - R μ)) =ᶠ[𝓝[>] a] (fun μ => secularFunctionN N μ) := by
      filter_upwards with μ
      show -(c/(μ-a)) + (1 - R μ) = secularFunctionN N μ
      rw [hdecomp]; ring
    exact Filter.Tendsto.congr' heq (hnegc_atBot_a.atBot_add hbounded_a)
  have hbounded_top : Filter.Tendsto (fun μ : ℝ => 1 - R μ) Filter.atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hRtendsto_atTop
  have hF_atTop1 : Filter.Tendsto (fun μ => secularFunctionN N μ) Filter.atTop (𝓝 (1:ℝ)) := by
    have heq : (fun μ => -(c/(μ-a)) + (1 - R μ)) =ᶠ[Filter.atTop] (fun μ => secularFunctionN N μ) := by
      filter_upwards with μ
      show -(c/(μ-a)) + (1 - R μ) = secularFunctionN N μ
      rw [hdecomp]; ring
    have := Filter.Tendsto.congr' heq (hnegc_atTop0.add hbounded_top)
    simpa using this
  -- witnesses
  obtain ⟨μ1, hμ1a, hμ1neg⟩ : ∃ μ1, a < μ1 ∧ secularFunctionN N μ1 < 0 := by
    have h1 : ∀ᶠ μ in 𝓝[>] a, secularFunctionN N μ < 0 :=
      hF_atBot_a.eventually (Filter.eventually_lt_atBot 0)
    obtain ⟨μ1, hlt, hmem⟩ := (h1.and (self_mem_nhdsWithin (s := Set.Ioi a))).exists
    exact ⟨μ1, hmem, hlt⟩
  obtain ⟨μ2, hμ2gt, hμ2pos⟩ : ∃ μ2, μ1 < μ2 ∧ 0 < secularFunctionN N μ2 := by
    have h1 : ∀ᶠ μ in Filter.atTop, secularFunctionN N μ ∈ Set.Ioi (0:ℝ) :=
      hF_atTop1.eventually_mem (by
        have : (0:ℝ) < 1 := by norm_num
        exact Ioi_mem_nhds this)
    have h2 : ∀ᶠ μ in Filter.atTop, μ1 < μ := Filter.eventually_gt_atTop μ1
    obtain ⟨μ2, hmem, hlt⟩ := (h1.and h2).exists
    exact ⟨μ2, hlt, hmem⟩
  have hμ1μ2 : μ1 < μ2 := hμ2gt
  have hcontIcc : ContinuousOn (secularFunctionN N) (Set.Icc μ1 μ2) := by
    apply continuousOn_secularFunctionN
    intro k hk hmem_icc
    rcases eq_or_ne k 2 with heq | hne
    · exfalso
      rw [heq] at hmem_icc
      exact absurd hmem_icc.1 (not_le.mpr hμ1a)
    · have hkpos : 0 < k := evenIndices_pos hk
      have hkeven : Even k := evenIndices_even hk
      have hgt : 2 < k := by obtain ⟨m, hm⟩ := hkeven; omega
      have hlta : lambda1 k < a := lambda1_lt_lambda1 (by norm_num) hkpos hgt
      have : lambda1 k < μ1 := hlta.trans hμ1a
      exact absurd hmem_icc.1 (not_le.mpr this)
  obtain ⟨μ, hμmem, hμeq⟩ := intermediate_value_Icc hμ1μ2.le hcontIcc
    (show (0:ℝ) ∈ Set.Icc (secularFunctionN N μ1) (secularFunctionN N μ2) from
      ⟨hμ1neg.le, hμ2pos.le⟩)
  have hμa : a < μ := hμ1a.trans_le hμmem.1
  refine ⟨μ, ⟨hμa, hμeq⟩, ?_⟩
  rintro ν ⟨hνa, hνeq⟩
  simp only [Set.mem_Ioi] at hμa hνa
  have hmono := secularFunctionN_strictMonoOn_Ioi N hN
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono (show ν ∈ Set.Ioi a from hνa) (show μ ∈ Set.Ioi a from hμa) hlt
    rw [hνeq, hμeq] at this
    exact absurd this (lt_irrefl 0)
  · have := hmono (show μ ∈ Set.Ioi a from hμa) (show ν ∈ Set.Ioi a from hνa) hgt
    rw [hμeq, hνeq] at this
    exact absurd this (lt_irrefl 0)

/-- The explicit telescoping witness `F r n = 1/(2n − (2r+1))`, used only to prove
`secular_equation_interlacing_pos`. `F r n − F r (n + (2r+1))` is (up to the factor
`2r+1`) exactly the `n`-th term `(crossMoment (2n))²/(λ_{2r+1} − λ_{2n})` of the
secular sum at the odd eigenvalue `λ_{2r+1}` (`term_eq`). -/
noncomputable def F (r n : ℕ) : ℝ := 1 / (2*(n:ℝ) - (2*r+1:ℝ))

/-- Closed form for the head of the telescoping sum: `Σ_{n=1}^{2r+1} F r n = 1/(2r+1)`.
Proved by induction on `r`, using a shift-by-one reindex (`Finset.sum_Ico_add'`) to relate
the head sum at `r+1` to the head sum at `r`. -/
lemma headSum (r : ℕ) :
    ∑ n ∈ Finset.Ico 1 (2*r+2), F r n = 1/(2*r+1 : ℝ) := by
  induction r with
  | zero => norm_num [F]
  | succ r ih =>
    have hshift := Finset.sum_Ico_add' (fun x => F (r+1) x) 0 (2*r+3) 1
    simp only [zero_add] at hshift
    have hbound : 2*r+3+1 = 2*(r+1)+2 := by ring
    rw [hbound] at hshift
    have hFeq : ∀ m, F (r+1) (m+1) = F r m := by
      intro m
      unfold F
      push_cast
      congr 1
      ring
    simp_rw [hFeq] at hshift
    rw [← hshift]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : (0:ℕ) < 2*r+3)]
    have hIco3 : (2*r+3) = (2*r+2) + 1 := by ring
    rw [hIco3, Finset.sum_Ico_succ_top (by omega : (1:ℕ) ≤ 2*r+2)]
    rw [ih]
    have hF0 : F r 0 = -(1/(2*(r:ℝ)+1)) := by
      unfold F
      push_cast
      rw [show (2*(0:ℝ) - (2*(r:ℝ)+1)) = -(2*(r:ℝ)+1) by ring, div_neg]
    have hFtop : F r (2*r+2) = 1/(2*(r:ℝ)+3) := by
      unfold F
      push_cast
      congr 1
      ring
    rw [hF0, hFtop]
    have h1 : (2*(r:ℝ)+1) ≠ 0 := by positivity
    have h2 : (2*(r:ℝ)+3) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The general shift-telescoping identity `Σ_{n=1}^N (F r n − F r (n+k)) = S(r) − tail(N)`
for `k = 2r+1 ≤ N`, obtained by reindexing the `f(n+k)` sum by `k` (`Finset.sum_Ico_add'`)
and splitting both sums at the shared middle range `[k+1, N+1)` (`Finset.sum_Ico_consecutive`),
which cancels, leaving only the head (`headSum`) and tail pieces. -/
lemma shiftTelescope (r N : ℕ) (hN : 2*r+1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 (N+1), (F r n - F r (n + (2*r+1))) =
      1/(2*r+1 : ℝ) - ∑ n ∈ Finset.Ico (N+1) (N+(2*r+1)+1), F r n := by
  set k := 2*r+1 with hk_def
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ n ∈ Finset.Ico 1 (N+1), F r (n + k) = ∑ n ∈ Finset.Ico (1+k) (N+1+k), F r n := by
    have := Finset.sum_Ico_add' (fun x => F r x) 1 (N+1) k
    simpa using this
  rw [hshift]
  have hsplit1 : ∑ n ∈ Finset.Ico 1 (N+1), F r n
      = ∑ n ∈ Finset.Ico 1 (k+1), F r n + ∑ n ∈ Finset.Ico (k+1) (N+1), F r n := by
    rw [Finset.sum_Ico_consecutive _ (by omega : (1:ℕ) ≤ k+1) (by omega : k+1 ≤ N+1)]
  have hsplit2 : ∑ n ∈ Finset.Ico (1+k) (N+1+k), F r n
      = ∑ n ∈ Finset.Ico (k+1) (N+1), F r n + ∑ n ∈ Finset.Ico (N+1) (N+k+1), F r n := by
    have heq1 : (1+k) = (k+1) := by ring
    have heq2 : (N+1+k) = (N+k+1) := by ring
    rw [heq1, heq2, Finset.sum_Ico_consecutive _ (by omega : (k+1:ℕ) ≤ N+1) (by omega : N+1 ≤ N+k+1)]
  rw [hsplit1, hsplit2, headSum r]
  ring

/-- The tail `Σ_{n=N+1}^{N+2r} F r n` (exactly `2r+1` terms, each `→ 0`) tends to `0`
as `N → ∞`: reindex to `Finset.range (2r+1)` (a fixed finset) via `Finset.sum_Ico_eq_sum_range`,
then each term `F r (N+1+i) → 0` since its denominator `→ ∞`. -/
lemma tail_tendsto_zero (r : ℕ) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (N+1) (N+(2*r+1)+1), F r n)
      Filter.atTop (nhds (0:ℝ)) := by
  have hrw : ∀ N : ℕ, ∑ n ∈ Finset.Ico (N+1) (N+(2*r+1)+1), F r n
      = ∑ i ∈ Finset.range (2*r+1), F r (N+1+i) := by
    intro N
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : (N+(2*r+1)+1) - (N+1) = 2*r+1 := by omega
    rw [hsub]
  simp_rw [hrw]
  have heq0 : (0:ℝ) = ∑ _i ∈ Finset.range (2*r+1), (0:ℝ) := by simp
  rw [heq0]
  apply tendsto_finsetSum
  intro i _
  unfold F
  have hden : Filter.Tendsto (fun N : ℕ => 2*((N:ℝ)+1+i) - (2*r+1)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_add_const_right
    apply Filter.tendsto_atTop_mono (fun N => by
      show ((N:ℝ)+1+i) ≤ 2*((N:ℝ)+1+i)
      nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) i])
    apply Filter.tendsto_atTop_add_const_right
    exact Filter.tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop)
  have := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hden
  refine this.congr (fun N => ?_)
  push_cast
  ring_nf

/-- The per-term algebraic identity connecting `crossMoment`/`lambda1` (the actual secular
sum) to the telescoping witness `F`: `m_{2n}²/(λ_{2r+1} − λ_{2n}) = (2r+1)·(F r n − F r (n+2r+1))`.
Re-derived from scratch (Phase 0.5) and double-checked: both sides equal
`2(2r+1)²/((2n)² − (2r+1)²)` after clearing denominators. -/
lemma term_eq (r n : ℕ) (hn : 1 ≤ n) :
    (crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n))
      = (2*r+1 : ℝ) * (F r n - F r (n + (2*r+1))) := by
  have h2n1 : 1 ≤ 2*n := by omega
  have h2neven : Even (2*n) := ⟨n, by ring⟩
  have hcm : (crossMoment (2*n))^2 = 2 * lambda1 (2*n) := crossMoment_sq_even h2n1 h2neven
  rw [hcm]
  unfold lambda1 F
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hpi : (0:ℝ) < π := Real.pi_pos
  have hne1 : ((2*(n:ℝ)) - (2*(r:ℝ)+1)) ≠ 0 := by
    intro heq
    have hcast : (2*n : ℕ) = 2*r+1 := by exact_mod_cast (by linarith : (2*(n:ℝ)) = (2*(r:ℝ)+1))
    omega
  have hne3 : ((2*(n:ℝ)) + (2*(r:ℝ)+1)) ≠ 0 := by positivity
  have hne2 : (2*((n:ℝ)+(2*(r:ℝ)+1)) - (2*(r:ℝ)+1)) ≠ 0 := by
    have : 2*((n:ℝ)+(2*(r:ℝ)+1)) - (2*(r:ℝ)+1) = 2*(n:ℝ)+(2*(r:ℝ)+1) := by ring
    rw [this]; exact hne3
  have hpine : (π:ℝ) ≠ 0 := ne_of_gt hpi
  have hkne : (2*(r:ℝ)+1) ≠ 0 := by positivity
  have h2nne : (2*(n:ℝ)) ≠ 0 := by positivity
  have hne4 : ((2*(n:ℝ))^2 - (2*(r:ℝ)+1)^2) ≠ 0 := by
    have hfact : (2*(n:ℝ))^2 - (2*(r:ℝ)+1)^2
        = ((2*(n:ℝ)) - (2*(r:ℝ)+1)) * ((2*(n:ℝ)) + (2*(r:ℝ)+1)) := by ring
    rw [hfact]; exact mul_ne_zero hne1 hne3
  have hne5 : (1/(π*(2*(r:ℝ)+1))^2 - 1/(π*(2*(n:ℝ)))^2) ≠ 0 := by
    have heq : (1/(π*(2*(r:ℝ)+1))^2 - 1/(π*(2*(n:ℝ)))^2)
        = ((2*(n:ℝ))^2 - (2*(r:ℝ)+1)^2) / (π^2 * (2*(r:ℝ)+1)^2 * (2*(n:ℝ))^2) := by
      field_simp
    rw [heq]
    exact div_ne_zero hne4 (by positivity)
  -- both sides reduce (via div_eq_div_iff, clearing the outer division only) to a
  -- polynomial identity that field_simp+ring can close since the remaining fractions
  -- have only atomic (non-subtracted) nonzero denominators
  have hLHS : 2 * (1/(π*(2*(n:ℝ)))^2) / (1/(π*(2*(r:ℝ)+1))^2 - 1/(π*(2*(n:ℝ)))^2)
      = 2*(2*(r:ℝ)+1)^2 / ((2*(n:ℝ))^2 - (2*(r:ℝ)+1)^2) := by
    rw [div_eq_div_iff hne5 hne4]
    field_simp
  have hRHS : (2*(r:ℝ)+1) * (1/((2*(n:ℝ)) - (2*(r:ℝ)+1)) - 1/((2*((n:ℝ)+(2*(r:ℝ)+1))) - (2*(r:ℝ)+1)))
      = 2*(2*(r:ℝ)+1)^2 / ((2*(n:ℝ))^2 - (2*(r:ℝ)+1)^2) := by
    rw [eq_div_iff hne4]
    field_simp
    ring
  push_cast
  rw [hLHS, hRHS]

/-- Combining `shiftTelescope`, `headSum`, `tail_tendsto_zero` and `term_eq`: the partial
sums `Σ_{n=1}^N m_{2n}²/(λ_{2r+1} − λ_{2n})` of the actual secular-sum terms tend to `1`
as `N → ∞`. -/
lemma partialSum_tendsto_one (r : ℕ) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Ico 1 (N+1), (crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n)))
      Filter.atTop (nhds (1:ℝ)) := by
  have hcongr : ∀ N : ℕ, N ≥ 2*r+1 →
      ∑ n ∈ Finset.Ico 1 (N+1), (crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n))
        = 1 - (2*r+1:ℝ) * ∑ n ∈ Finset.Ico (N+1) (N+(2*r+1)+1), F r n := by
    intro N hN
    have hst := shiftTelescope r N hN
    have hstep : ∑ n ∈ Finset.Ico 1 (N+1), (crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n))
        = ∑ n ∈ Finset.Ico 1 (N+1), (2*r+1:ℝ) * (F r n - F r (n + (2*r+1))) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      exact term_eq r n hn1
    have hkne : (2*(r:ℝ)+1) ≠ 0 := by positivity
    rw [hstep, ← Finset.mul_sum, hst]
    field_simp
  have hlim : Filter.Tendsto
      (fun N : ℕ => 1 - (2*r+1:ℝ) * ∑ n ∈ Finset.Ico (N+1) (N+(2*r+1)+1), F r n)
      Filter.atTop (nhds (1:ℝ)) := by
    have hmul : Filter.Tendsto (fun N : ℕ => (2*r+1:ℝ) * ∑ n ∈ Finset.Ico (N+1) (N+(2*r+1)+1), F r n)
        Filter.atTop (nhds ((2*(r:ℝ)+1) * 0)) := Filter.Tendsto.const_mul (2*(r:ℝ)+1) (tail_tendsto_zero r)
    rw [mul_zero] at hmul
    have hthis := Filter.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ))) hmul
    rwa [sub_zero] at hthis
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [Filter.eventually_ge_atTop (2*r+1)] with N hN
  exact (hcongr N hN).symm

/-- `F`-difference closed form, used only for the summability bound below. -/
lemma F_diff_eq (r n : ℕ) (hn : 2*r+1 ≤ n) :
    F r n - F r (n + (2*r+1)) =
      2*(2*(r:ℝ)+1) / (((2*(n:ℝ)) - (2*(r:ℝ)+1)) * ((2*(n:ℝ)) + (2*(r:ℝ)+1))) := by
  unfold F
  have hkn : (2*(r:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast hn
  have hne1 : ((2*(n:ℝ)) - (2*(r:ℝ)+1)) ≠ 0 := by nlinarith [hkn]
  have hne3 : ((2*(n:ℝ)) + (2*(r:ℝ)+1)) ≠ 0 := by positivity
  have hne2 : (2*((n:ℝ)+(2*(r:ℝ)+1)) - (2*(r:ℝ)+1)) ≠ 0 := by nlinarith [hne3]
  push_cast
  rw [div_sub_div _ _ hne1 (by
    have : 2*((n:ℝ)+(2*(r:ℝ)+1)) - (2*(r:ℝ)+1) = (2*(n:ℝ)) + (2*(r:ℝ)+1) := by ring
    rw [this]; exact hne3)]
  congr 1
  · ring
  · ring

/-- Eventual bound `|m_{2n}²/(λ_{2r+1} − λ_{2n})| ≤ (2r+1)²/n²` for `n ≥ 2r+1`, giving an
`O(1/n²)` comparison for the summability test below. -/
lemma term_bound (r n : ℕ) (hn : 2*r+1 ≤ n) (hnpos : 1 ≤ n) :
    |(crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n))| ≤ (2*(r:ℝ)+1)^2 / (n:ℝ)^2 := by
  rw [term_eq r n hnpos, F_diff_eq r n hn]
  set k : ℝ := 2*(r:ℝ)+1 with hk_def
  have hkn : k ≤ (n:ℝ) := by rw [hk_def]; exact_mod_cast hn
  have hkpos : 0 < k := by positivity
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hnpos
  have hpos_denom : 0 < ((2*(n:ℝ)) - k) * ((2*(n:ℝ)) + k) := by nlinarith [hkn, hnR]
  rw [show k * (2*k / (((2*(n:ℝ)) - k) * ((2*(n:ℝ)) + k))) = 2*k^2 / (((2*(n:ℝ)) - k) * ((2*(n:ℝ)) + k)) by ring]
  rw [abs_of_pos (by positivity : (0:ℝ) < 2*k^2 / (((2*(n:ℝ)) - k) * ((2*(n:ℝ)) + k)))]
  rw [div_le_div_iff₀ hpos_denom (by positivity : (0:ℝ) < (n:ℝ)^2)]
  have hksq : k^2 ≤ (n:ℝ)^2 := by nlinarith [hkn, hkpos]
  nlinarith [hksq, hkn, sq_nonneg ((n:ℝ) - k), hnR, hkpos]

/-- Summability of the even-indexed subsequence, via `Summable.of_norm_bounded_eventually_nat`
comparison to the convergent `p`-series `Σ 1/n²` (`Real.summable_one_div_nat_pow`). -/
lemma summable_even (r : ℕ) :
    Summable (fun n : ℕ => (crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n))) := by
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ => (2*(r:ℝ)+1)^2 * (1/(n:ℝ)^2))
  · exact ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).mul_left _
  · filter_upwards [Filter.eventually_ge_atTop (2*r+1)] with n hn
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · exfalso; omega
    · rw [Real.norm_eq_abs]
      have := term_bound r n hn hnpos
      rwa [mul_one_div]

/-- Full summability of `j ↦ m_j²/(λ_{2r+1} − λ_j)` over all `j : ℕ` (needed for the `∑'`
in `secularFunction`'s definition), obtained from `summable_even` via the injective reindex
`n ↦ 2n` and the fact the family vanishes off the range of that map (odd `j`, via
`crossMoment_eq_zero_of_odd`). -/
lemma summable_full (r : ℕ) :
    Summable (fun j : ℕ => (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j)) := by
  have hinj : Function.Injective (fun n : ℕ => 2*n) := by
    intro a b h
    simp only at h
    omega
  have hvanish : ∀ j ∉ Set.range (fun n : ℕ => 2*n),
      (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j) = 0 := by
    intro j hj
    have hodd : Odd j := by
      rcases Nat.even_or_odd j with he | ho
      · exfalso; apply hj; obtain ⟨m, hm⟩ := he; exact ⟨m, by simp; omega⟩
      · exact ho
    have hj1 : 1 ≤ j := hodd.pos
    rw [crossMoment_eq_zero_of_odd hj1 hodd]
    simp
  have hiff := hinj.summable_iff hvanish
  have hcomp : Summable ((fun j : ℕ => (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j))
      ∘ (fun n : ℕ => 2*n)) := summable_even r
  exact hiff.mp hcomp

/-- Correspondence between the `Finset.range`-indexed partial sums (needed for the `tsum`
bridge) and the `Finset.Ico`-indexed ones used by `partialSum_tendsto_one`: since all
odd-indexed terms vanish, `Σ_{j<2N+1} f j = Σ_{n=1}^{N} f(2n)` exactly, by induction on `N`. -/
lemma range_eq_Ico (r N : ℕ) :
    ∑ j ∈ Finset.range (2*N+1), (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j)
      = ∑ n ∈ Finset.Ico 1 (N+1), (crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n)) := by
  induction N with
  | zero =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    have hr : Finset.range (2*0+1) = {0} := by decide
    rw [hr]
    simp
  | succ N ih =>
    have hstep : 2*(N+1)+1 = (2*N+1) + 1 + 1 := by ring
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hoddterm : (crossMoment (2*N+1))^2 / (lambda1 (2*r+1) - lambda1 (2*N+1)) = 0 := by
      have hodd : Odd (2*N+1) := ⟨N, rfl⟩
      rw [crossMoment_eq_zero_of_odd (by omega) hodd]
      simp
    have hIcostep : Finset.Ico 1 (N+1+1) = insert (N+1) (Finset.Ico 1 (N+1)) := by
      rw [Nat.Ico_succ_right_eq_insert_Ico (by omega : (1:ℕ) ≤ N+1)]
    rw [hIcostep, Finset.sum_insert (by simp)]
    have h2N2 : 2*(N+1) = 2*N+1+1 := by ring
    rw [h2N2, hoddterm]
    ring

/-- `secular_equation_interlacing_pos`: the correctly-scoped, PROVED version of the infinite
interlacing theorem, requiring `0 < r` (matching the `hj_pos` guard on the finite sibling
`secularFunctionN_interlacing`). See the docstring on `secular_equation_interlacing` below
for why the unguarded `∀ n : ℕ` statement is false at `n = 0` and this restricted version
is the one actually provable and proved.

Proof: the witness is the *odd* eigenvalue itself, `μ = λ_{2r+1}` (not an IVT-produced
point as in the finite case — remarkably, the infinite sum's root sits exactly at the old
eigenvalue). `λ_{2r+1} ∈ (λ_{2r+2}, λ_{2r})` is immediate from `lambda1_lt_lambda1`.
`secularFunction λ_{2r+1} = 1 − ∑' j, m_j²/(λ_{2r+1} − λ_j) = 1 − 1 = 0`: the `tsum` is
identified as `1` by combining `summable_full` (so `HasSum.tendsto_sum_nat` applies),
`range_eq_Ico` (relating the `Finset.range`-partial-sum subsequence at `M = 2N+1` to the
`Finset.Ico`-partial-sum in `partialSum_tendsto_one`), and uniqueness of limits
(`tendsto_nhds_unique`) to conclude the `tsum` must equal the already-computed value `1`. -/
theorem secular_equation_interlacing_pos (r : ℕ) (hr : 0 < r) :
    ∃ μ ∈ Set.Ioo (lambda1 (2*r + 2)) (lambda1 (2*r)), secularFunction μ = 0 := by
  refine ⟨lambda1 (2*r+1), ⟨?_, ?_⟩, ?_⟩
  · exact lambda1_lt_lambda1 (by omega) (by omega) (by omega)
  · exact lambda1_lt_lambda1 (by omega) (by omega) (by omega)
  · -- secularFunction μ = 1 - ∑' j, term j = 1 - 1 = 0
    have hSummable := summable_full r
    have hHasSum := hSummable.hasSum
    have hTendstoRange : Filter.Tendsto
        (fun M => ∑ j ∈ Finset.range M, (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j))
        Filter.atTop (nhds (∑' j, (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j))) :=
      hHasSum.tendsto_sum_nat
    have hSubseqEmb : Filter.Tendsto (fun N : ℕ => 2*N+1) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2*N+1)
      exact Filter.tendsto_id
    have hSubseq := hTendstoRange.comp hSubseqEmb
    have hSubseqEq : ∀ N, (fun M => ∑ j ∈ Finset.range M, (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j))
        ((fun N : ℕ => 2*N+1) N)
        = ∑ n ∈ Finset.Ico 1 (N+1), (crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n)) := by
      intro N
      exact range_eq_Ico r N
    have hSubseq' : Filter.Tendsto
        (fun N => ∑ n ∈ Finset.Ico 1 (N+1), (crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n)))
        Filter.atTop (nhds (∑' j, (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j))) := by
      apply Filter.Tendsto.congr (fun N => hSubseqEq N) hSubseq
    have huniq := tendsto_nhds_unique hSubseq' (partialSum_tendsto_one r)
    unfold secularFunction
    rw [huniq]
    ring

/-- `secularFunction_odd_root` (paper #17, ledger C16, tag L2): the exact infinite
scalar identity, exported as a theorem instead of being recovered from the proof body
of `secular_equation_interlacing_pos`. The secular function vanishes *at the odd
eigenvalue itself*: `secularFunction λ_{2r+1} = 0`, i.e. `Σ_j m_j²/(λ_{2r+1} − λ_j) = 1`.

Note the absence of the `0 < r` guard that `secular_equation_interlacing_pos` carries:
that guard is needed only so the enclosing open interval `(λ_{2r+2}, λ_{2r})` is
non-degenerate (it fails at `r = 0` because `lambda1 0 = 0` is a junk value), not for
the identity itself. Every ingredient used here (`summable_full`, `range_eq_Ico`,
`partialSum_tendsto_one`) is unguarded, so the identity holds for all `r : ℕ`,
including `r = 0` where it reads `secularFunction (1/π²) = 0`.

Proof: the witness branch of `secular_equation_interlacing_pos` verbatim — the `tsum`
inside `secularFunction λ_{2r+1}` equals `1` by combining `summable_full` (so
`HasSum.tendsto_sum_nat` applies), `range_eq_Ico` (relating the `Finset.range`
subsequence at `M = 2N+1` to the `Finset.Ico` partial sums),
`partialSum_tendsto_one`, and uniqueness of limits (`tendsto_nhds_unique`). -/
theorem secularFunction_odd_root (r : ℕ) :
    secularFunction (lambda1 (2*r + 1)) = 0 := by
  have hSummable := summable_full r
  have hHasSum := hSummable.hasSum
  have hTendstoRange : Filter.Tendsto
      (fun M => ∑ j ∈ Finset.range M, (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j))
      Filter.atTop (nhds (∑' j, (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j))) :=
    hHasSum.tendsto_sum_nat
  have hSubseqEmb : Filter.Tendsto (fun N : ℕ => 2*N+1) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2*N+1)
    exact Filter.tendsto_id
  have hSubseq := hTendstoRange.comp hSubseqEmb
  have hSubseq' : Filter.Tendsto
      (fun N => ∑ n ∈ Finset.Ico 1 (N+1), (crossMoment (2*n))^2 / (lambda1 (2*r+1) - lambda1 (2*n)))
      Filter.atTop (nhds (∑' j, (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j))) := by
    apply Filter.Tendsto.congr (fun N => range_eq_Ico r N) hSubseq
  have huniq := tendsto_nhds_unique hSubseq' (partialSum_tendsto_one r)
  unfold secularFunction
  rw [huniq]
  ring

/-- `secular_sum_identity` (paper #17, ledger C16, tag L2): the same identity in
summed form — for every `r : ℕ`,
`Σ' j, m_j² / (λ_{2r+1} − λ_j) = 1`, where `m_j = crossMoment j` and
`λ_j = lambda1 j`. -/
theorem secular_sum_identity (r : ℕ) :
    ∑' j : ℕ, (crossMoment j)^2 / (lambda1 (2*r+1) - lambda1 j) = 1 := by
  have h := secularFunction_odd_root r
  unfold secularFunction at h
  linarith

/- The theorem formerly named `secular_equation_interlacing` (unguarded `∀ n : ℕ`, no
`0 < n` hypothesis) was removed 2026-08-02: it is **false at `n = 0`**, since
`Set.Ioo (lambda1 2) (lambda1 0) = Set.Ioo (lambda1 2) 0` is empty (`lambda1 0 = 0` is a
Lean junk value, not a continuation of `lambda1`'s decreasing pattern). No file in the
project referenced it. `secular_equation_interlacing_pos` above is the correctly-scoped
(`0 < r`) replacement, fully proved. -/

/- OBSTRUCTION (2026-08-01): a further theorem `uncentered_eigenvalues` was
attempted here, characterizing the full eigenvalue set of the uncentered operator
`S₁ = T₁ + P₁⊗P₁` as `Set.range (fun j => lambda1 (2*j+1)) ∪ {μ | secularFunction μ = 0}`.
It is removed (rather than merely `sorry`-stubbed) because its RHS,
`{μ | μ is an eigenvalue of S₁}`, was never valid Lean — `S₁` is not defined in this file
(nor is a formal notion of "eigenvalue of a compact operator" available in the pinned
mathlib), and the correct definitions are a mathematical-content decision, not a syntax
fix. Restoring this theorem requires: (a) defining `S₁` as an operator on the space
`crossMoment`/`lambda1` live on, (b) a standard `eigenvalue`/`eigenspace` predicate (or
mathlib's own compact-operator spectral theory, not currently in the pinned toolchain),
and (c) the rank-one perturbation lemma itself. -/

end SteinGate
