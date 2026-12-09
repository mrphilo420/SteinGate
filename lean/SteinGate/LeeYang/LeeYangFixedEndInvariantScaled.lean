/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Verified checker for the scaled M1 certificate (large `y`, variable `v = 1/y`)

For `y ≥ Y2 = 4` the Python cover (`docs/notes_agent_K_independent`, `kindep.py`, mode `large`)
tests the M1 invariant disc for the rescaled sequence `ũ_n = u_n / z^(2n)`, `z = I*y`, expressed in
the variable `w = 1/z = -I*v`, `v = 1/y ∈ [vlo, vhi] ⊆ [0, 1/4]`.  In `w` all rescaled coefficients
are polynomials, so the interval test is *regular at `v = 0`* (`y = ∞`).

* `M1ScaledData` : box `[alo,ahi] × [vlo,vhi]` in `(a, v)` plus hints `(c, r, slo, e2b, e3b, res)`.
* `M1ScaledData.check : Bool` : decidable, rational-only (kernel-evaluable).
* `M1ScaledData.check_sound` : `check d = true → a ∈ [alo,ahi] → 0 < y → y⁻¹ ∈ [vlo,vhi] →
  ∀ L ≥ 1, Qleft a (I*y) L ≠ 0`.

The generic core `M1Hint.CoreOk` / `core_sound` abstracts the five interval enclosures
`(e1,e2,e3,u1,u2)` of the (rescaled) recurrence data.
-/
import SteinGate.LeeYang.LeeYangFixedEndInvariantChecker

namespace SteinGate
namespace FixedEndCylinder
open Complex

/-- Untrusted hints for the M1 disc test (centre `c`, radius `r`, bounds). -/
structure M1Hint where
  cre : ℚ
  cim : ℚ
  r : ℚ
  slo : ℚ
  e2b : ℚ
  e3b : ℚ
  res : ℚ

namespace M1Hint

def c (h : M1Hint) : CI := CI.pt h.cre h.cim
def n2 (h : M1Hint) : ℚ := h.cre ^ 2 + h.cim ^ 2
def ci (h : M1Hint) : CI := CI.pt (h.cre / h.n2) (-h.cim / h.n2)

/-- Acceptance condition for interval enclosures `E1 E2 E3 U1 U2`. -/
def CoreOk (h : M1Hint) (E1 E2 E3 U1 U2 : CI) : Prop :=
  0 ≤ h.r ∧ 0 < h.slo ∧ h.slo ^ 2 ≤ h.n2 ∧ h.r < h.slo ∧
  (U1 - h.c).nsqUp ≤ h.r ^ 2 ∧
  (U2 - h.c * U1).nsqUp ≤ h.r ^ 2 * U1.nsqLow ∧
  0 ≤ h.e2b ∧ 0 ≤ h.e3b ∧ 0 ≤ h.res ∧
  E2.nsqUp ≤ h.e2b ^ 2 ∧ E3.nsqUp ≤ h.e3b ^ 2 ∧
  (h.c - (E1 - E2 * h.ci + E3 * (h.ci * h.ci))).nsqUp ≤ h.res ^ 2 ∧
  h.res + (h.e2b / (h.slo * (h.slo - h.r)) + h.e3b / ((h.slo - h.r) ^ 2 * h.slo)
    + h.e3b / ((h.slo - h.r) * h.slo ^ 2)) * h.r ≤ h.r

instance (h : M1Hint) (E1 E2 E3 U1 U2 : CI) : Decidable (h.CoreOk E1 E2 E3 U1 U2) := by
  unfold CoreOk; infer_instance

theorem core_sound (h : M1Hint) {E1 E2 E3 U1 U2 : CI} (hok : h.CoreOk E1 E2 E3 U1 U2)
    {e1 e2 e3 u1 u2 : ℂ} (m1 : E1.Mem e1) (mE2 : E2.Mem e2) (mE3 : E3.Mem e3)
    (mu1 : U1.Mem u1) (mu2 : U2.Mem u2) :
    M1Gen e1 e2 e3 1 u1 u2 ⟨(h.cre : ℝ), (h.cim : ℝ)⟩ h.r := by
  obtain ⟨hr0, hs0, hs2, hrs, hp0, hp1, he2, he3, hres0, hE2, hE3, hres, htr⟩ := hok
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
  have hp0' : ‖u1 - cC‖ ≤ h.r := by
    have h1 := CI.norm_sq_le (CI.mem_sub mu1 hcm)
    have h2 : (CI.nsqUp (U1 - h.c) : ℝ) ≤ (h.r : ℝ) ^ 2 := by exact_mod_cast hp0
    exact M1Data.le_of_sq hr0' (by linarith)
  have hu1ne : u1 ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at hp0'
    linarith
  have hu1n : (h.slo : ℝ) - h.r ≤ ‖u1‖ := by
    have := norm_sub_norm_le cC u1
    rw [norm_sub_rev] at this
    linarith
  have hp1' : ‖u2 / u1 - cC‖ ≤ h.r := by
    have h1 := CI.norm_sq_le (CI.mem_sub mu2 (CI.mem_mul hcm mu1))
    have h2 : (CI.nsqUp (U2 - h.c * U1) : ℝ) ≤ (h.r : ℝ) ^ 2 * (CI.nsqLow U1 : ℝ) := by
      exact_mod_cast hp1
    have h3 := CI.le_norm_sq mu1
    have h4 : ‖u2 - cC * u1‖ ≤ h.r * ‖u1‖ := by
      apply M1Data.le_of_sq (by positivity)
      calc ‖u2 - cC * u1‖ ^ 2 ≤ (h.r : ℝ) ^ 2 * (CI.nsqLow U1 : ℝ) := by linarith
        _ ≤ (h.r : ℝ) ^ 2 * ‖u1‖ ^ 2 := by gcongr
        _ = _ := by ring
    have e : u2 / u1 - cC = (u2 - cC * u1) / u1 := by field_simp
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.mpr hu1ne)]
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
  refine ⟨hrc, one_ne_zero, by simpa using hp0', hp1', ?_⟩
  calc _ ≤ (h.res : ℝ) + (alphaC e2 e3 ‖cC‖ h.r + betaC e3 ‖cC‖ h.r) * h.r := by gcongr
    _ ≤ (h.res : ℝ) + (h.e2b / (h.slo * (h.slo - h.r)) + h.e3b / ((h.slo - h.r) ^ 2 * h.slo)
      + h.e3b / ((h.slo - h.r) * h.slo ^ 2)) * h.r := by gcongr
    _ ≤ h.r := htr'

end M1Hint

/-! ### Rescaled data in the variable `w = 1/z` -/

/-- Rescaled `E1/z²` in `w = 1/z`. -/
def Eh1CI (A W : CI) : CI := 1 + A ^ 2 * (1 + A ^ 2) * W + W ^ 2
def Eh2CI (A W : CI) : CI := (1 - A ^ 2) * (A ^ 2 * W + (A ^ 2 + 1) * W ^ 2 + A ^ 2 * W ^ 3)
def Eh3CI (A W : CI) : CI := A ^ 2 * (1 - A ^ 2) ^ 3 * W ^ 3
/-- `(E1+Sc)/z²`. -/
def Q0CI (A W : CI) : CI := Eh1CI A W - (1 - A) * ((1 + A) + A ^ 2 * (1 - A) * W)
def T0hCI (A W : CI) : CI := A ^ 2 * (1 - A) ^ 3 * (1 + A) * W
/-- `u₂/z⁴`. -/
def U2sCI (A W : CI) : CI := Eh1CI A W * Q0CI A W - Eh2CI A W + T0hCI A W

/-- Complex counterparts, `w = 1/z`. -/
def eh1 (a w : ℂ) : ℂ := 1 + a ^ 2 * (1 + a ^ 2) * w + w ^ 2
def eh2 (a w : ℂ) : ℂ := (1 - a ^ 2) * (a ^ 2 * w + (a ^ 2 + 1) * w ^ 2 + a ^ 2 * w ^ 3)
def eh3 (a w : ℂ) : ℂ := a ^ 2 * (1 - a ^ 2) ^ 3 * w ^ 3
def q0 (a w : ℂ) : ℂ := eh1 a w - (1 - a) * ((1 + a) + a ^ 2 * (1 - a) * w)
def t0h (a w : ℂ) : ℂ := a ^ 2 * (1 - a) ^ 3 * (1 + a) * w
def u2s (a w : ℂ) : ℂ := eh1 a w * q0 a w - eh2 a w + t0h a w

section ScaledMem
variable {A W : CI} {a w : ℂ} (hA : A.Mem a) (hW : W.Mem w)
include hA hW

lemma mem_Eh1 : (Eh1CI A W).Mem (eh1 a w) := by
  unfold Eh1CI eh1
  exact CI.mem_add (CI.mem_add CI.mem_one (CI.mem_mul (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_add CI.mem_one (CI.mem_pow hA 2))) hW)) (CI.mem_pow hW 2)
lemma mem_Eh2 : (Eh2CI A W).Mem (eh2 a w) := by
  unfold Eh2CI eh2
  exact CI.mem_mul (CI.mem_sub CI.mem_one (CI.mem_pow hA 2))
    (CI.mem_add (CI.mem_add (CI.mem_mul (CI.mem_pow hA 2) hW) (CI.mem_mul (CI.mem_add (CI.mem_pow hA 2) CI.mem_one) (CI.mem_pow hW 2))) (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_pow hW 3)))
lemma mem_Eh3 : (Eh3CI A W).Mem (eh3 a w) := by
  unfold Eh3CI eh3
  exact CI.mem_mul (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_pow (CI.mem_sub CI.mem_one (CI.mem_pow hA 2)) 3)) (CI.mem_pow hW 3)
lemma mem_Q0 : (Q0CI A W).Mem (q0 a w) := by
  unfold Q0CI q0
  exact CI.mem_sub (mem_Eh1 hA hW) (CI.mem_mul (CI.mem_sub CI.mem_one hA) (CI.mem_add (CI.mem_add CI.mem_one hA) (CI.mem_mul (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_sub CI.mem_one hA)) hW)))
lemma mem_T0h : (T0hCI A W).Mem (t0h a w) := by
  unfold T0hCI t0h
  exact CI.mem_mul (CI.mem_mul (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_pow (CI.mem_sub CI.mem_one hA) 3)) (CI.mem_add CI.mem_one hA)) hW
lemma mem_U2s : (U2sCI A W).Mem (u2s a w) := by
  unfold U2sCI u2s
  exact CI.mem_add (CI.mem_sub (CI.mem_mul (mem_Eh1 hA hW) (mem_Q0 hA hW)) (mem_Eh2 hA hW))
    (mem_T0h hA hW)
end ScaledMem

/-- Scaling identities (`w = z⁻¹`). -/
lemma sc_E1 (a z : ℂ) (hz : z ≠ 0) : E1 a z / z ^ 2 = eh1 a z⁻¹ := by
  unfold eh1 E1; field_simp; ring
lemma sc_E2 (a z : ℂ) (hz : z ≠ 0) : E2 a z / z ^ 4 = eh2 a z⁻¹ := by
  unfold eh2 E2; field_simp; ring
lemma sc_E3 (a z : ℂ) (hz : z ≠ 0) : E3 a z / z ^ 6 = eh3 a z⁻¹ := by
  unfold eh3 E3; field_simp
lemma sc_u1 (a z : ℂ) (hz : z ≠ 0) : (E1 a z + Sc a z) / z ^ 2 = q0 a z⁻¹ := by
  unfold q0 eh1 E1 Sc; field_simp; ring
lemma sc_u2 (a z : ℂ) (hz : z ≠ 0) :
    (E1 a z * (E1 a z + Sc a z) - E2 a z + T0 a z) / z ^ 4 = u2s a z⁻¹ := by
  unfold u2s q0 eh1 eh2 t0h E1 E2 Sc T0; field_simp; ring

/-- Box `[alo,ahi] × [vlo,vhi]` in `(a, v)`, `v = 1/y`, with hints (same layout as `M1Data`). -/
structure M1ScaledData where
  alo : ℚ
  ahi : ℚ
  vlo : ℚ
  vhi : ℚ
  cre : ℚ
  cim : ℚ
  r : ℚ
  slo : ℚ
  e2b : ℚ
  e3b : ℚ
  res : ℚ

namespace M1ScaledData

def A (d : M1ScaledData) : CI := ⟨⟨d.alo, d.ahi⟩, ⟨0, 0⟩⟩
/-- `w = 1/z = -I v`. -/
def W (d : M1ScaledData) : CI := ⟨⟨0, 0⟩, ⟨-d.vhi, -d.vlo⟩⟩
def hint (d : M1ScaledData) : M1Hint := ⟨d.cre, d.cim, d.r, d.slo, d.e2b, d.e3b, d.res⟩

def Ok (d : M1ScaledData) : Prop :=
  d.hint.CoreOk (Eh1CI d.A d.W) (Eh2CI d.A d.W) (Eh3CI d.A d.W) (Q0CI d.A d.W) (U2sCI d.A d.W)

instance (d : M1ScaledData) : Decidable d.Ok := by unfold Ok; infer_instance

/-- Computable checker. -/
def check (d : M1ScaledData) : Bool := decide d.Ok

lemma mem_w {v : ℝ} (d : M1ScaledData) (hv1 : (d.vlo : ℝ) ≤ v ∧ v ≤ d.vhi) :
    d.W.Mem ((I * ((v⁻¹ : ℝ) : ℂ))⁻¹) := by
  have e : (I * ((v⁻¹ : ℝ) : ℂ))⁻¹ = ⟨0, -v⟩ := by
    apply Complex.ext <;> simp
  rw [e]
  refine ⟨by simp [W, IQ.Mem], ?_⟩
  simp only [W, IQ.Mem]
  push_cast
  constructor <;> linarith [hv1.1, hv1.2]

theorem sound (d : M1ScaledData) (h : d.Ok) (a v : ℝ) (hv : v ≠ 0)
    (ha : (d.alo : ℝ) ≤ a ∧ a ≤ d.ahi) (hv1 : (d.vlo : ℝ) ≤ v ∧ v ≤ d.vhi) :
    M1CertScaled a (v⁻¹) ⟨(d.cre : ℝ), (d.cim : ℝ)⟩ d.r := by
  have hA : d.A.Mem (a : ℂ) := ⟨ha, by simp [A, IQ.Mem]⟩
  have hW := mem_w d hv1
  have hy : (v⁻¹ : ℝ) ≠ 0 := inv_ne_zero hv
  have hz : (I * ((v⁻¹ : ℝ) : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hy)
  have key := M1Hint.core_sound d.hint h (mem_Eh1 hA hW) (mem_Eh2 hA hW) (mem_Eh3 hA hW)
    (mem_Q0 hA hW) (mem_U2s hA hW)
  unfold M1CertScaled
  rw [sc_E1 _ _ hz, sc_E2 _ _ hz, sc_E3 _ _ hz, sc_u1 _ _ hz, sc_u2 _ _ hz]
  exact key

/-- **Soundness of the scaled checker.**  `y>0` with `y⁻¹ ∈ [vlo,vhi]`. -/
theorem check_sound (d : M1ScaledData) (h : d.check = true) (a y : ℝ) (hy : 0 < y)
    (ha : (d.alo : ℝ) ≤ a ∧ a ≤ d.ahi) (hv : (d.vlo : ℝ) ≤ y⁻¹ ∧ y⁻¹ ≤ d.vhi) :
    ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (I * y) L ≠ 0 := by
  have hs := sound d (of_decide_eq_true h) a (y⁻¹) (inv_ne_zero hy.ne') ha hv
  rw [inv_inv] at hs
  exact M1CertScaled_Qleft_ne_zero hy.ne' hs

end M1ScaledData

end FixedEndCylinder
end SteinGate
