/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Both-fixed ends: verified rational checkers with a START INDEX

Formalization, step 2, of the computer-assisted both-fixed theorem.  Analogue of
`LeeYangFixedEndInvariantChecker` / `...M2Checker` / `...Scaled`, for the sequence
`v_n = Qboth (n+1)` of `LeeYangFixedEndBothSeq`, with a start index `n0`:

* the first `n0` terms are checked nonzero directly (interval enclosures `vTrip`);
* M1 (`M1DataB`) / M2 (`M2DataB`) start from `(v_{n0}, v_{n0+1}, v_{n0+2})`;
* `M1ScaledDataB` (large `y`, variable `v = 1/y`) works with `ũ_m = v_{m+1}/z^(2m)`.

`M1DataB.check_sound`, `M2DataB.check_sound`, `M1ScaledDataB.check_sound` : a passing datum gives
`Qboth a (I*y) L ≠ 0` for all `L ≥ 1` and all `(a,y)` in the box.
The Python mirror of the acceptance tests is `docs/notes_agent_fixed_end_proof/both_fixed_lean/bothlean.py`.
-/
import SteinGate.LeeYang.LeeYangFixedEndBothSeq
import SteinGate.LeeYang.LeeYangFixedEndInvariantM2Checker
import SteinGate.LeeYang.LeeYangFixedEndInvariantScaled

namespace SteinGate
namespace FixedEndCylinder
open Complex Matrix

/-! ### Interval enclosures of the sequences -/

def twoCI : CI := CI.pt 2 0

lemma mem_twoCI : twoCI.Mem 2 := CI.mem_pt (by simp) (by simp)

def v2CI (A Z : CI) : CI := 1 + twoCI * (A ^ 4 * Z) + A ^ 4 * Z ^ 2

def vStep (A Z : CI) (t : CI × CI × CI) : CI × CI × CI :=
  (t.2.1, t.2.2, E1CI A Z * t.2.2 - E2CI A Z * t.2.1 + E3CI A Z * t.1)

/-- `(vTrip A Z n) = (V_n, V_{n+1}, V_{n+2})`, enclosures of `v_n, v_{n+1}, v_{n+2}`. -/
def vTrip (A Z : CI) : ℕ → CI × CI × CI
  | 0 => (1, 1, v2CI A Z)
  | n + 1 => vStep A Z (vTrip A Z n)

section MemV
variable {A Z : CI} {a z : ℂ}

lemma mem_v2 (hA : A.Mem a) (hZ : Z.Mem z) : (v2CI A Z).Mem (vB a z 2) := by
  rw [vB_two]
  have e : 1 + 2 * a ^ 4 * z + a ^ 4 * z ^ 2 = 1 + 2 * (a ^ 4 * z) + a ^ 4 * z ^ 2 := by ring
  rw [e]
  unfold v2CI
  exact CI.mem_add (CI.mem_add CI.mem_one (CI.mem_mul mem_twoCI (CI.mem_mul (CI.mem_pow hA 4) hZ)))
    (CI.mem_mul (CI.mem_pow hA 4) (CI.mem_pow hZ 2))

lemma mem_vTrip (hA : A.Mem a) (hZ : Z.Mem z) (n : ℕ) :
    (vTrip A Z n).1.Mem (vB a z n) ∧ (vTrip A Z n).2.1.Mem (vB a z (n + 1)) ∧
      (vTrip A Z n).2.2.Mem (vB a z (n + 2)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · show (1 : CI).Mem (vB a z 0)
      rw [vB_zero]; exact CI.mem_one
    · show (1 : CI).Mem (vB a z 1)
      rw [vB_one]; exact CI.mem_one
    · exact mem_v2 hA hZ
  | succ k ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    refine ⟨i1, i2, ?_⟩
    show (E1CI A Z * (vTrip A Z k).2.2 - E2CI A Z * (vTrip A Z k).2.1 +
      E3CI A Z * (vTrip A Z k).1).Mem (vB a z (k + 1 + 2))
    have h3 : vB a z (k + 1 + 2) = E1 a z * vB a z (k + 2) - E2 a z * vB a z (k + 1)
        + E3 a z * vB a z k := vB_rec a z k
    rw [h3]
    exact CI.mem_add (CI.mem_sub (CI.mem_mul (mem_E1 hA hZ) i2) (CI.mem_mul (mem_E2 hA hZ) i1))
      (CI.mem_mul (mem_E3 hA hZ) i0)

end MemV

lemma ne_zero_of_nsqLow {z : ℂ} {c : CI} (h : c.Mem z) (hp : 0 < c.nsqLow) : z ≠ 0 := by
  intro h0
  have h1 := CI.le_norm_sq h
  have h2 : (0 : ℝ) < (c.nsqLow : ℝ) := by exact_mod_cast hp
  rw [h0, norm_zero] at h1
  nlinarith

/-! ### M1 core with a general first term `U0` -/

namespace M1Hint

/-- Acceptance condition for enclosures `U0 U1 U2` of the start triple. -/
def CoreOkB (h : M1Hint) (E1 E2 E3 U0 U1 U2 : CI) : Prop :=
  0 ≤ h.r ∧ 0 < h.slo ∧ h.slo ^ 2 ≤ h.n2 ∧ h.r < h.slo ∧
  0 < U0.nsqLow ∧
  (U1 - h.c * U0).nsqUp ≤ h.r ^ 2 * U0.nsqLow ∧
  (U2 - h.c * U1).nsqUp ≤ h.r ^ 2 * U1.nsqLow ∧
  0 ≤ h.e2b ∧ 0 ≤ h.e3b ∧ 0 ≤ h.res ∧
  E2.nsqUp ≤ h.e2b ^ 2 ∧ E3.nsqUp ≤ h.e3b ^ 2 ∧
  (h.c - (E1 - E2 * h.ci + E3 * (h.ci * h.ci))).nsqUp ≤ h.res ^ 2 ∧
  h.res + (h.e2b / (h.slo * (h.slo - h.r)) + h.e3b / ((h.slo - h.r) ^ 2 * h.slo)
    + h.e3b / ((h.slo - h.r) * h.slo ^ 2)) * h.r ≤ h.r

instance (h : M1Hint) (E1 E2 E3 U0 U1 U2 : CI) : Decidable (h.CoreOkB E1 E2 E3 U0 U1 U2) := by
  unfold CoreOkB; infer_instance

theorem coreB_sound (h : M1Hint) {E1 E2 E3 U0 U1 U2 : CI}
    (hok : h.CoreOkB E1 E2 E3 U0 U1 U2)
    {e1 e2 e3 u0 u1 u2 : ℂ} (m1 : E1.Mem e1) (mE2 : E2.Mem e2) (mE3 : E3.Mem e3)
    (mu0 : U0.Mem u0) (mu1 : U1.Mem u1) (mu2 : U2.Mem u2) :
    M1Gen e1 e2 e3 u0 u1 u2 ⟨(h.cre : ℝ), (h.cim : ℝ)⟩ h.r := by
  obtain ⟨hr0, hs0, hs2, hrs, hn0, hp0, hp1, he2, he3, hres0, hE2, hE3, hres, htr⟩ := hok
  set cC : ℂ := ⟨(h.cre : ℝ), (h.cim : ℝ)⟩ with hcC
  have hcm : h.c.Mem cC := CI.mem_pt rfl rfl
  have hn2 : ‖cC‖ ^ 2 = (h.n2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [n2, hcC]; ring
  have hr0' : (0 : ℝ) ≤ h.r := by exact_mod_cast hr0
  have hs0' : (0 : ℝ) < h.slo := by exact_mod_cast hs0
  have hslo : (h.slo : ℝ) ≤ ‖cC‖ := by
    by_contra hc; rw [not_le] at hc
    have h1 : ((h.slo : ℚ) : ℝ) ^ 2 ≤ (h.n2 : ℝ) := by exact_mod_cast hs2
    nlinarith [norm_nonneg cC]
  have hr_s : (h.r : ℝ) < h.slo := by exact_mod_cast hrs
  have hrc : (h.r : ℝ) < ‖cC‖ := lt_of_lt_of_le hr_s hslo
  have hu0ne : u0 ≠ 0 := ne_zero_of_nsqLow mu0 hn0
  have hu0n : 0 < ‖u0‖ := norm_pos_iff.mpr hu0ne
  have hp0' : ‖u1 - cC * u0‖ ≤ h.r * ‖u0‖ := by
    have h1 := CI.norm_sq_le (CI.mem_sub mu1 (CI.mem_mul hcm mu0))
    have h2 : (CI.nsqUp (U1 - h.c * U0) : ℝ) ≤ (h.r : ℝ) ^ 2 * (CI.nsqLow U0 : ℝ) := by
      exact_mod_cast hp0
    have h3 := CI.le_norm_sq mu0
    apply M1Data.le_of_sq (mul_nonneg hr0' (norm_nonneg _))
    calc ‖u1 - cC * u0‖ ^ 2 ≤ (h.r : ℝ) ^ 2 * (CI.nsqLow U0 : ℝ) := by linarith
      _ ≤ (h.r : ℝ) ^ 2 * ‖u0‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hu1pos : 0 < ‖u1‖ := by
    have h1 : ‖cC * u0‖ ≤ ‖u1‖ + ‖u1 - cC * u0‖ := by
      calc ‖cC * u0‖ = ‖u1 - (u1 - cC * u0)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    rw [norm_mul] at h1
    nlinarith [mul_pos (sub_pos.2 hrc) hu0n]
  have hu1ne : u1 ≠ 0 := norm_pos_iff.mp hu1pos
  have hq0 : ‖u1 / u0 - cC‖ ≤ h.r := by
    have e : u1 / u0 - cC = (u1 - cC * u0) / u0 := by field_simp
    rw [e, norm_div, div_le_iff₀ hu0n]
    exact hp0'
  have hp1' : ‖u2 / u1 - cC‖ ≤ h.r := by
    have h1 := CI.norm_sq_le (CI.mem_sub mu2 (CI.mem_mul hcm mu1))
    have h2 : (CI.nsqUp (U2 - h.c * U1) : ℝ) ≤ (h.r : ℝ) ^ 2 * (CI.nsqLow U1 : ℝ) := by
      exact_mod_cast hp1
    have h3 := CI.le_norm_sq mu1
    have h4 : ‖u2 - cC * u1‖ ≤ h.r * ‖u1‖ := by
      apply M1Data.le_of_sq (mul_nonneg hr0' (norm_nonneg _))
      calc ‖u2 - cC * u1‖ ^ 2 ≤ (h.r : ℝ) ^ 2 * (CI.nsqLow U1 : ℝ) := by linarith
        _ ≤ (h.r : ℝ) ^ 2 * ‖u1‖ ^ 2 := by gcongr
        _ = _ := by ring
    have e : u2 / u1 - cC = (u2 - cC * u1) / u1 := by field_simp
    rw [e, norm_div, div_le_iff₀ hu1pos]
    exact h4
  have hci : (CI.pt (h.cre / h.n2) (-h.cim / h.n2)).Mem cC⁻¹ := by
    apply CI.mem_pt
    · rw [Complex.inv_re, Complex.normSq_apply]; simp [n2, hcC]; ring
    · rw [Complex.inv_im, Complex.normSq_apply]; simp [n2, hcC]; ring
  have hres_mem : (h.c - (E1 - E2 * h.ci + E3 * (h.ci * h.ci))).Mem
      (cC - ratioMap e1 e2 e3 cC cC) := by
    have e : cC - ratioMap e1 e2 e3 cC cC = cC - (e1 - e2 * cC⁻¹ + e3 * (cC⁻¹ * cC⁻¹)) := by
      unfold ratioMap; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    rw [e]
    have hci' : h.ci.Mem cC⁻¹ := hci
    exact CI.mem_sub hcm (CI.mem_add (CI.mem_sub m1 (CI.mem_mul mE2 hci'))
      (CI.mem_mul mE3 (CI.mem_mul hci' hci')))
  have hresn : ‖cC - ratioMap e1 e2 e3 cC cC‖ ≤ h.res := by
    have h1 := CI.norm_sq_le hres_mem
    have h2 : (CI.nsqUp (h.c - (E1 - E2 * h.ci + E3 * (h.ci * h.ci))) : ℝ) ≤ (h.res : ℝ) ^ 2 := by
      exact_mod_cast hres
    exact M1Data.le_of_sq (by exact_mod_cast hres0) (by linarith)
  have hE2n : ‖e2‖ ≤ h.e2b := by
    have h1 := CI.norm_sq_le mE2
    have h2 : (CI.nsqUp E2 : ℝ) ≤ (h.e2b : ℝ) ^ 2 := by exact_mod_cast hE2
    exact M1Data.le_of_sq (by exact_mod_cast he2) (by linarith)
  have hE3n : ‖e3‖ ≤ h.e3b := by
    have h1 := CI.norm_sq_le mE3
    have h2 : (CI.nsqUp E3 : ℝ) ≤ (h.e3b : ℝ) ^ 2 := by exact_mod_cast hE3
    exact M1Data.le_of_sq (by exact_mod_cast he3) (by linarith)
  have hm : (0 : ℝ) < h.slo - h.r := by linarith
  have hm' : (0 : ℝ) < ‖cC‖ - h.r := by linarith
  have hs' : (0 : ℝ) < ‖cC‖ := by linarith
  have hmm : (h.slo : ℝ) - h.r ≤ ‖cC‖ - h.r := by linarith
  have hα : alphaC e2 e3 ‖cC‖ h.r ≤
      h.e2b / (h.slo * (h.slo - h.r)) + h.e3b / ((h.slo - h.r) ^ 2 * h.slo) := by
    unfold alphaC
    have e2' : ‖e2‖ / (‖cC‖ * (‖cC‖ - h.r)) ≤ h.e2b / (h.slo * (h.slo - h.r)) := by
      apply div_le_div₀ (by exact_mod_cast he2) hE2n (by positivity)
      exact mul_le_mul hslo hmm hm.le hs'.le
    have e3' : ‖e3‖ / ((‖cC‖ - h.r) ^ 2 * ‖cC‖) ≤ h.e3b / ((h.slo - h.r) ^ 2 * h.slo) := by
      apply div_le_div₀ (by exact_mod_cast he3) hE3n (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ hm.le hmm 2) hslo hs0'.le (by positivity)
    linarith
  have hβ : betaC e3 ‖cC‖ h.r ≤ h.e3b / ((h.slo - h.r) * h.slo ^ 2) := by
    unfold betaC
    apply div_le_div₀ (by exact_mod_cast he3) hE3n (by positivity)
    exact mul_le_mul hmm (pow_le_pow_left₀ hs0'.le hslo 2) (by positivity) hm'.le
  have htr' : (h.res : ℝ) + (h.e2b / (h.slo * (h.slo - h.r)) + h.e3b / ((h.slo - h.r) ^ 2 * h.slo)
      + h.e3b / ((h.slo - h.r) * h.slo ^ 2)) * h.r ≤ h.r := by exact_mod_cast htr
  refine ⟨hrc, hu0ne, hq0, hp1', ?_⟩
  calc _ ≤ (h.res : ℝ) + (alphaC e2 e3 ‖cC‖ h.r + betaC e3 ‖cC‖ h.r) * h.r := by gcongr
    _ ≤ (h.res : ℝ) + (h.e2b / (h.slo * (h.slo - h.r)) + h.e3b / ((h.slo - h.r) ^ 2 * h.slo)
      + h.e3b / ((h.slo - h.r) * h.slo ^ 2)) * h.r := by gcongr
    _ ≤ h.r := htr'

end M1Hint

/-! ### M1 for `v_n` (mid range) -/

structure M1DataB where
  alo : ℚ
  ahi : ℚ
  ylo : ℚ
  yhi : ℚ
  n0 : ℕ
  hint : M1Hint

namespace M1DataB

def A (d : M1DataB) : CI := ⟨⟨d.alo, d.ahi⟩, ⟨0, 0⟩⟩
def Z (d : M1DataB) : CI := ⟨⟨0, 0⟩, ⟨d.ylo, d.yhi⟩⟩

def Ok (d : M1DataB) : Prop :=
  (∀ k, k < d.n0 → 0 < (vTrip d.A d.Z k).1.nsqLow) ∧
  d.hint.CoreOkB (E1CI d.A d.Z) (E2CI d.A d.Z) (E3CI d.A d.Z)
    (vTrip d.A d.Z d.n0).1 (vTrip d.A d.Z d.n0).2.1 (vTrip d.A d.Z d.n0).2.2

instance (d : M1DataB) : Decidable d.Ok := by unfold Ok; infer_instance

def check (d : M1DataB) : Bool := decide d.Ok

theorem sound (d : M1DataB) (h : d.Ok) (a y : ℝ) (ha : (d.alo : ℝ) ≤ a ∧ a ≤ d.ahi)
    (hy : (d.ylo : ℝ) ≤ y ∧ y ≤ d.yhi) :
    (∀ k, k < d.n0 → vB (a : ℂ) (I * y) k ≠ 0) ∧
      M1CertB a y d.n0 ⟨(d.hint.cre : ℝ), (d.hint.cim : ℝ)⟩ d.hint.r := by
  obtain ⟨hd, hc⟩ := h
  have hA : d.A.Mem (a : ℂ) := ⟨ha, by simp [A, IQ.Mem]⟩
  have hZ : d.Z.Mem (I * (y : ℂ)) :=
    ⟨by simp [Z, IQ.Mem], by simpa [Z, IQ.Mem] using hy⟩
  refine ⟨fun k hk => ne_zero_of_nsqLow (mem_vTrip hA hZ k).1 (hd k hk), ?_⟩
  obtain ⟨t0, t1, t2⟩ := mem_vTrip hA hZ d.n0
  exact M1Hint.coreB_sound d.hint hc (mem_E1 hA hZ) (mem_E2 hA hZ) (mem_E3 hA hZ) t0 t1 t2

theorem check_sound (d : M1DataB) (h : d.check = true) (a y : ℝ)
    (ha : (d.alo : ℝ) ≤ a ∧ a ≤ d.ahi) (hy : (d.ylo : ℝ) ≤ y ∧ y ≤ d.yhi) :
    ∀ L : ℕ, 1 ≤ L → Qboth (a : ℂ) (I * y) L ≠ 0 := by
  obtain ⟨hd, hc⟩ := sound d (of_decide_eq_true h) a y ha hy
  exact M1CertB_Qboth_ne_zero hd hc

end M1DataB

/-! ### M2 for `v_n` -/

/-- An M2 datum (`base`: box, eigenbasis `V`, exact inverse `W`, norm hints) and a start index. -/
structure M2DataB where
  base : M2Data
  n0 : ℕ

namespace M2DataB

/-- interval entry of `x₀ = W (v_{n0}, v_{n0+1}, v_{n0+2})` -/
def xq (d : M2DataB) (i : Fin 3) : CI :=
  (d.base.W i 0).ci * (vTrip d.base.A d.base.Z d.n0).1 +
    (d.base.W i 1).ci * (vTrip d.base.A d.base.Z d.n0).2.1 +
    (d.base.W i 2).ci * (vTrip d.base.A d.base.Z d.n0).2.2

def Ok (d : M2DataB) : Prop :=
  (∀ k, k < d.n0 → 0 < (vTrip d.base.A d.base.Z k).1.nsqLow) ∧
  0 < d.base.box.ylo ∧
  (∀ i j : Fin 3, d.base.W i 0 * d.base.Vq 0 j + d.base.W i 1 * d.base.Vq 1 j
      + d.base.W i 2 * d.base.Vq 2 j = if i = j then 1 else 0) ∧
  (∀ i j : Fin 3, 0 ≤ d.base.nb i j) ∧
  (d.base.nb 0 0) ^ 2 ≤ (d.base.Nq 0 0).nsqLow ∧
  (∀ i j : Fin 3, ¬ (i = 0 ∧ j = 0) → (d.base.Nq i j).nsqUp ≤ (d.base.nb i j) ^ 2) ∧
  0 < d.base.nb 0 0 - d.base.nb 1 0 - d.base.nb 2 0 ∧
  d.base.nb 0 1 + d.base.nb 1 1 + d.base.nb 2 1 ≤
    d.base.nb 0 0 - d.base.nb 1 0 - d.base.nb 2 0 ∧
  d.base.nb 0 2 + d.base.nb 1 2 + d.base.nb 2 2 ≤
    d.base.nb 0 0 - d.base.nb 1 0 - d.base.nb 2 0 ∧
  (∀ i : Fin 3, 0 ≤ d.base.xb i) ∧
  (d.base.xb 0) ^ 2 ≤ (d.xq 0).nsqLow ∧
  (d.xq 1).nsqUp ≤ (d.base.xb 1) ^ 2 ∧ (d.xq 2).nsqUp ≤ (d.base.xb 2) ^ 2 ∧
  d.base.xb 1 + d.base.xb 2 < d.base.xb 0

instance (d : M2DataB) : Decidable d.Ok := by unfold Ok; infer_instance

def check (d : M2DataB) : Bool := decide d.Ok

theorem sound (d : M2DataB) (h : d.Ok) (a y : ℝ) (hb : d.base.box.mem a y) :
    (∀ k, k < d.n0 → vB (a : ℂ) (I * y) k ≠ 0) ∧
    M2CertB a y d.n0 d.base.Vc
      (d.base.Wc * (companion (E1 (a : ℂ) (I * y)) (E2 (a : ℂ) (I * y)) (E3 (a : ℂ) (I * y))
        * d.base.Vc))
      (d.base.Wc *ᵥ ![vB (a : ℂ) (I * y) d.n0, vB (a : ℂ) (I * y) (d.n0 + 1),
        vB (a : ℂ) (I * y) (d.n0 + 2)]) := by
  obtain ⟨hd, hy0, hWV, hnb0, hlo, hup, hg, hc1, hc2, hxb0, hxlo, hx1, hx2, hxc⟩ := h
  obtain ⟨ha, hy⟩ := hb
  have hA : d.base.A.Mem (a : ℂ) := ⟨ha, by simp [M2Data.A, IQ.Mem]⟩
  have hZ : d.base.Z.Mem (I * (y : ℂ)) :=
    ⟨by simp [M2Data.Z, IQ.Mem], by simpa [M2Data.Z, IQ.Mem] using hy⟩
  refine ⟨fun k hk => ne_zero_of_nsqLow (mem_vTrip hA hZ k).1 (hd k hk), ?_⟩
  have mE1 := mem_E1 hA hZ
  have mE2 := mem_E2 hA hZ
  have mE3 := mem_E3 hA hZ
  obtain ⟨t0, t1, t2⟩ := mem_vTrip hA hZ d.n0
  set E1v := E1 (a : ℂ) (I * y)
  set E2v := E2 (a : ℂ) (I * y)
  set E3v := E3 (a : ℂ) (I * y)
  set u0v := vB (a : ℂ) (I * y) d.n0
  set u1v := vB (a : ℂ) (I * y) (d.n0 + 1)
  set u2v := vB (a : ℂ) (I * y) (d.n0 + 2)
  have hWV' := M2Data.Wc_mul_Vc d.base hWV
  have hVW : d.base.Vc * d.base.Wc = 1 := mul_eq_one_comm.mp hWV'
  have hrow : ∀ j, d.base.Vc 0 j = 1 := by
    intro j; simp [M2Data.Vc, M2Data.Vq, GQ.toC_one]
  have mW : ∀ i j, (d.base.W i j).ci.Mem (d.base.Wc i j) := fun i j => GQ.mem_ci _
  have mV : ∀ i j, (d.base.Vq i j).ci.Mem (d.base.Vc i j) := fun i j => GQ.mem_ci _
  set N := d.base.Wc * (companion E1v E2v E3v * d.base.Vc) with hN
  have mN : ∀ i j, (d.base.Nq i j).Mem (N i j) := by
    intro i j
    rw [hN, M2Data.Nent]
    exact CI.mem_add (CI.mem_add (CI.mem_mul (mW _ _) (mV _ _)) (CI.mem_mul (mW _ _) (mV _ _)))
      (CI.mem_mul (mW _ _) (CI.mem_add (CI.mem_sub (CI.mem_mul mE3 (mV _ _))
        (CI.mem_mul mE2 (mV _ _))) (CI.mem_mul mE1 (mV _ _))))
  have nlo : (d.base.nb 0 0 : ℝ) ≤ ‖N 0 0‖ := M2Data.le_norm_of (mN 0 0) (hnb0 0 0) hlo
  have nup : ∀ i j, ¬ (i = 0 ∧ j = 0) → ‖N i j‖ ≤ d.base.nb i j :=
    fun i j hij => M2Data.norm_le_of (mN i j) (hnb0 i j) (hup i j hij)
  have n10 := nup 1 0 (by decide)
  have n20 := nup 2 0 (by decide)
  have n01 := nup 0 1 (by decide)
  have n11 := nup 1 1 (by decide)
  have n21 := nup 2 1 (by decide)
  have n02 := nup 0 2 (by decide)
  have n12 := nup 1 2 (by decide)
  have n22 := nup 2 2 (by decide)
  have hg' : (0 : ℝ) < d.base.nb 0 0 - d.base.nb 1 0 - d.base.nb 2 0 := by exact_mod_cast hg
  have hc1' : (d.base.nb 0 1 : ℝ) + d.base.nb 1 1 + d.base.nb 2 1 ≤
      d.base.nb 0 0 - d.base.nb 1 0 - d.base.nb 2 0 := by exact_mod_cast hc1
  have hc2' : (d.base.nb 0 2 : ℝ) + d.base.nb 1 2 + d.base.nb 2 2 ≤
      d.base.nb 0 0 - d.base.nb 1 0 - d.base.nb 2 0 := by exact_mod_cast hc2
  have hcone : ConeCriterion N := by
    refine ⟨by linarith, by linarith, by linarith⟩
  have mx : ∀ i, (d.xq i).Mem ((d.base.Wc *ᵥ ![u0v, u1v, u2v]) i) := by
    intro i
    have e : (d.base.Wc *ᵥ ![u0v, u1v, u2v]) i =
        d.base.Wc i 0 * u0v + d.base.Wc i 1 * u1v + d.base.Wc i 2 * u2v := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [e]
    exact CI.mem_add (CI.mem_add (CI.mem_mul (mW _ _) t0) (CI.mem_mul (mW _ _) t1))
      (CI.mem_mul (mW _ _) t2)
  have xlo : (d.base.xb 0 : ℝ) ≤ ‖(d.base.Wc *ᵥ ![u0v, u1v, u2v]) 0‖ :=
    M2Data.le_norm_of (mx 0) (hxb0 0) hxlo
  have xu1 := M2Data.norm_le_of (mx 1) (hxb0 1) hx1
  have xu2 := M2Data.norm_le_of (mx 2) (hxb0 2) hx2
  have hxc' : (d.base.xb 1 : ℝ) + d.base.xb 2 < d.base.xb 0 := by exact_mod_cast hxc
  refine ⟨hrow, ?_, ?_, hcone, ?_⟩
  · rw [hN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVW, Matrix.one_mul]
  · rw [Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]
  · show ‖(d.base.Wc *ᵥ ![u0v, u1v, u2v]) 1‖ + ‖(d.base.Wc *ᵥ ![u0v, u1v, u2v]) 2‖ <
      ‖(d.base.Wc *ᵥ ![u0v, u1v, u2v]) 0‖
    linarith

theorem check_sound (d : M2DataB) (h : d.check = true) :
    ∀ a y : ℝ, d.base.box.mem a y → ∀ L : ℕ, 1 ≤ L → Qboth (a : ℂ) (I * y) L ≠ 0 := by
  intro a y hb
  obtain ⟨hd, hc⟩ := sound d (of_decide_eq_true h) a y hb
  exact M2CertB_Qboth_ne_zero hd hc

end M2DataB

/-! ### Scaled M1 (large `y`): `ũ_m = v_{m+1}/z^(2m)`, `w = 1/z` -/

def us1CI (A W : CI) : CI := W ^ 2 + twoCI * (A ^ 4 * W) + A ^ 4
def g3CI (A W : CI) : CI := A ^ 2 * (1 - A ^ 2) ^ 3 * W
def us2CI (A W : CI) : CI := Eh1CI A W * us1CI A W - Eh2CI A W + g3CI A W

def sStep (A W : CI) (t : CI × CI × CI) : CI × CI × CI :=
  (t.2.1, t.2.2, Eh1CI A W * t.2.2 - Eh2CI A W * t.2.1 + Eh3CI A W * t.1)

/-- enclosures of `(ũ_n, ũ_{n+1}, ũ_{n+2})`. -/
def sTrip (A W : CI) : ℕ → CI × CI × CI
  | 0 => (1, us1CI A W, us2CI A W)
  | n + 1 => sStep A W (sTrip A W n)

def us1 (a w : ℂ) : ℂ := w ^ 2 + 2 * (a ^ 4 * w) + a ^ 4
def g3 (a w : ℂ) : ℂ := a ^ 2 * (1 - a ^ 2) ^ 3 * w
def us2 (a w : ℂ) : ℂ := eh1 a w * us1 a w - eh2 a w + g3 a w

lemma uS_zero (a z : ℂ) : uS a z 0 = 1 := by
  simp [uS, vB_one]

lemma uS_one (a z : ℂ) (hz : z ≠ 0) : uS a z 1 = us1 a z⁻¹ := by
  have : uS a z 1 = (1 + 2 * a ^ 4 * z + a ^ 4 * z ^ 2) / z ^ (2 * 1) := by
    show vB a z 2 / z ^ (2 * 1) = _
    rw [vB_two]
  rw [this]; unfold us1; field_simp; ring

lemma uS_two (a z : ℂ) (hz : z ≠ 0) : uS a z 2 = us2 a z⁻¹ := by
  have h3 : vB a z 3 = E1 a z * vB a z 2 - E2 a z * vB a z 1 + E3 a z * vB a z 0 :=
    vB_rec a z 0
  have : uS a z 2 = (E1 a z * (1 + 2 * a ^ 4 * z + a ^ 4 * z ^ 2) - E2 a z + E3 a z) /
      z ^ (2 * 2) := by
    show vB a z 3 / z ^ (2 * 2) = _
    rw [h3, vB_two, vB_one, vB_zero]; ring
  rw [this]; unfold us2 us1 g3 eh1 eh2 E1 E2 E3; field_simp; ring

lemma uS_rec_w (a z : ℂ) (hz : z ≠ 0) (n : ℕ) :
    uS a z (n + 3) = eh1 a z⁻¹ * uS a z (n + 2) - eh2 a z⁻¹ * uS a z (n + 1)
      + eh3 a z⁻¹ * uS a z n := by
  have := scaled_rec (u := fun m => vB a z (m + 1)) hz (vS_rec a z) n
  rw [sc_E1 a z hz, sc_E2 a z hz, sc_E3 a z hz] at this
  exact this

section MemS
variable {A W : CI} {a z : ℂ}

lemma mem_us1 {w : ℂ} (hA : A.Mem a) (hW : W.Mem w) : (us1CI A W).Mem (us1 a w) := by
  unfold us1CI us1
  exact CI.mem_add (CI.mem_add (CI.mem_pow hW 2)
    (CI.mem_mul mem_twoCI (CI.mem_mul (CI.mem_pow hA 4) hW))) (CI.mem_pow hA 4)

lemma mem_g3 {w : ℂ} (hA : A.Mem a) (hW : W.Mem w) : (g3CI A W).Mem (g3 a w) := by
  unfold g3CI g3
  exact CI.mem_mul (CI.mem_mul (CI.mem_pow hA 2)
    (CI.mem_pow (CI.mem_sub CI.mem_one (CI.mem_pow hA 2)) 3)) hW

lemma mem_us2 {w : ℂ} (hA : A.Mem a) (hW : W.Mem w) : (us2CI A W).Mem (us2 a w) := by
  unfold us2CI us2
  exact CI.mem_add (CI.mem_sub (CI.mem_mul (mem_Eh1 hA hW) (mem_us1 hA hW)) (mem_Eh2 hA hW))
    (mem_g3 hA hW)

lemma mem_sTrip (hz : z ≠ 0) (hA : A.Mem a) (hW : W.Mem z⁻¹) (n : ℕ) :
    (sTrip A W n).1.Mem (uS a z n) ∧ (sTrip A W n).2.1.Mem (uS a z (n + 1)) ∧
      (sTrip A W n).2.2.Mem (uS a z (n + 2)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · show (1 : CI).Mem (uS a z 0)
      rw [uS_zero]; exact CI.mem_one
    · show (us1CI A W).Mem (uS a z 1)
      rw [uS_one a z hz]; exact mem_us1 hA hW
    · show (us2CI A W).Mem (uS a z 2)
      rw [uS_two a z hz]; exact mem_us2 hA hW
  | succ k ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    refine ⟨i1, i2, ?_⟩
    show (Eh1CI A W * (sTrip A W k).2.2 - Eh2CI A W * (sTrip A W k).2.1 +
      Eh3CI A W * (sTrip A W k).1).Mem (uS a z (k + 1 + 2))
    have h3 : uS a z (k + 1 + 2) = eh1 a z⁻¹ * uS a z (k + 2) - eh2 a z⁻¹ * uS a z (k + 1)
        + eh3 a z⁻¹ * uS a z k := uS_rec_w a z hz k
    rw [h3]
    exact CI.mem_add (CI.mem_sub (CI.mem_mul (mem_Eh1 hA hW) i2) (CI.mem_mul (mem_Eh2 hA hW) i1))
      (CI.mem_mul (mem_Eh3 hA hW) i0)

end MemS

structure M1ScaledDataB where
  alo : ℚ
  ahi : ℚ
  vlo : ℚ
  vhi : ℚ
  m0 : ℕ
  hint : M1Hint

namespace M1ScaledDataB

def A (d : M1ScaledDataB) : CI := ⟨⟨d.alo, d.ahi⟩, ⟨0, 0⟩⟩
/-- `w = 1/z = -I v`. -/
def W (d : M1ScaledDataB) : CI := ⟨⟨0, 0⟩, ⟨-d.vhi, -d.vlo⟩⟩

def Ok (d : M1ScaledDataB) : Prop :=
  (∀ k, k < d.m0 → 0 < (sTrip d.A d.W k).1.nsqLow) ∧
  d.hint.CoreOkB (Eh1CI d.A d.W) (Eh2CI d.A d.W) (Eh3CI d.A d.W)
    (sTrip d.A d.W d.m0).1 (sTrip d.A d.W d.m0).2.1 (sTrip d.A d.W d.m0).2.2

instance (d : M1ScaledDataB) : Decidable d.Ok := by unfold Ok; infer_instance

def check (d : M1ScaledDataB) : Bool := decide d.Ok

lemma mem_w {v : ℝ} (d : M1ScaledDataB) (hv1 : (d.vlo : ℝ) ≤ v ∧ v ≤ d.vhi) :
    d.W.Mem ((I * ((v⁻¹ : ℝ) : ℂ))⁻¹) := by
  have e : (I * ((v⁻¹ : ℝ) : ℂ))⁻¹ = ⟨0, -v⟩ := by
    apply Complex.ext <;> simp
  rw [e]
  refine ⟨by simp [W, IQ.Mem], ?_⟩
  simp only [W, IQ.Mem]
  push_cast
  constructor <;> linarith [hv1.1, hv1.2]

theorem sound (d : M1ScaledDataB) (h : d.Ok) (a v : ℝ) (hv : v ≠ 0)
    (ha : (d.alo : ℝ) ≤ a ∧ a ≤ d.ahi) (hv1 : (d.vlo : ℝ) ≤ v ∧ v ≤ d.vhi) :
    (∀ m, m < d.m0 → vB (a : ℂ) (I * ((v⁻¹ : ℝ) : ℂ)) (m + 1) ≠ 0) ∧
      M1CertScaledB a (v⁻¹) d.m0 ⟨(d.hint.cre : ℝ), (d.hint.cim : ℝ)⟩ d.hint.r := by
  obtain ⟨hd, hc⟩ := h
  have hA : d.A.Mem (a : ℂ) := ⟨ha, by simp [A, IQ.Mem]⟩
  have hW := mem_w d hv1
  have hy : (v⁻¹ : ℝ) ≠ 0 := inv_ne_zero hv
  have hz : (I * ((v⁻¹ : ℝ) : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hy)
  refine ⟨fun m hm => ?_, ?_⟩
  · have := ne_zero_of_nsqLow (mem_sTrip hz hA hW m).1 (hd m hm)
    exact (scaled_ne_zero_iff hz _ m).mp this
  · obtain ⟨t0, t1, t2⟩ := mem_sTrip hz hA hW d.m0
    have key := M1Hint.coreB_sound d.hint hc (mem_Eh1 hA hW) (mem_Eh2 hA hW) (mem_Eh3 hA hW)
      t0 t1 t2
    unfold M1CertScaledB
    rw [sc_E1 _ _ hz, sc_E2 _ _ hz, sc_E3 _ _ hz]
    exact key

theorem check_sound (d : M1ScaledDataB) (h : d.check = true) (a y : ℝ) (hy : 0 < y)
    (ha : (d.alo : ℝ) ≤ a ∧ a ≤ d.ahi) (hv : (d.vlo : ℝ) ≤ y⁻¹ ∧ y⁻¹ ≤ d.vhi) :
    ∀ L : ℕ, 1 ≤ L → Qboth (a : ℂ) (I * y) L ≠ 0 := by
  obtain ⟨hd, hc⟩ := sound d (of_decide_eq_true h) a (y⁻¹) (inv_ne_zero hy.ne') ha hv
  rw [inv_inv] at hd hc
  exact M1CertScaledB_Qboth_ne_zero hy.ne' hd hc

end M1ScaledDataB

end FixedEndCylinder
end SteinGate
