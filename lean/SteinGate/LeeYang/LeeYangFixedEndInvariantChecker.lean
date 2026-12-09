/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# A verified checker for the M1 certificate on a rational box

`M1Data.Ok d` is a decidable proposition about rationals only (interval arithmetic over `ℚ`).
`M1Data.sound`: `d.Ok` implies `M1Cert a y c r` for **every** real `(a,y)` in the box
`[alo,ahi] × [ylo,yhi]`, hence `Qleft a (I*y) L ≠ 0` for all `L ≥ 1`.

The data fields `slo, e2b, e3b, res` are untrusted hints (lower bound of `‖c‖`, upper bounds of
`‖E2‖`, `‖E3‖`, `‖c - φ(c,c)‖`); they are re-checked inside `Ok`.
-/
import SteinGate.LeeYang.LeeYangFixedEndInvariantCert
import SteinGate.LeeYang.LeeYangFixedEndInvariantInterval

namespace SteinGate
namespace FixedEndCylinder
open Complex
set_option maxHeartbeats 800000

def E1CI (A Z : CI) : CI := 1 + A ^ 2 * (1 + A ^ 2) * Z + Z ^ 2
def E2CI (A Z : CI) : CI := Z * (1 - A ^ 2) * (A ^ 2 * (Z ^ 2 + Z + 1) + Z)
def E3CI (A Z : CI) : CI := A ^ 2 * Z ^ 3 * (1 - A ^ 2) ^ 3
def ScCI (A Z : CI) : CI := -(Z * (1 - A) * ((1 + A) * Z + A ^ 2 * (1 - A)))
def T0CI (A Z : CI) : CI := A ^ 2 * Z ^ 3 * (1 - A) ^ 3 * (1 + A)

section Mem
variable {A Z : CI} {a z : ℂ} (hA : A.Mem a) (hZ : Z.Mem z)
include hA hZ

lemma mem_E1 : (E1CI A Z).Mem (E1 a z) := by
  unfold E1CI E1
  exact CI.mem_add (CI.mem_add CI.mem_one (CI.mem_mul (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_add CI.mem_one (CI.mem_pow hA 2))) hZ)) (CI.mem_pow hZ 2)
lemma mem_E2 : (E2CI A Z).Mem (E2 a z) := by
  unfold E2CI E2
  exact CI.mem_mul (CI.mem_mul hZ (CI.mem_sub CI.mem_one (CI.mem_pow hA 2)))
    (CI.mem_add (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_add (CI.mem_add (CI.mem_pow hZ 2) hZ) CI.mem_one)) hZ)
lemma mem_E3 : (E3CI A Z).Mem (E3 a z) := by
  unfold E3CI E3
  exact CI.mem_mul (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_pow hZ 3)) (CI.mem_pow (CI.mem_sub CI.mem_one (CI.mem_pow hA 2)) 3)
lemma mem_Sc : (ScCI A Z).Mem (Sc a z) := by
  unfold ScCI Sc
  exact CI.mem_neg (CI.mem_mul (CI.mem_mul hZ (CI.mem_sub CI.mem_one hA))
    (CI.mem_add (CI.mem_mul (CI.mem_add CI.mem_one hA) hZ) (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_sub CI.mem_one hA))))
lemma mem_T0 : (T0CI A Z).Mem (T0 a z) := by
  unfold T0CI T0
  exact CI.mem_mul (CI.mem_mul (CI.mem_mul (CI.mem_pow hA 2) (CI.mem_pow hZ 3)) (CI.mem_pow (CI.mem_sub CI.mem_one hA) 3)) (CI.mem_add CI.mem_one hA)
end Mem

structure M1Data where
  alo : ℚ
  ahi : ℚ
  ylo : ℚ
  yhi : ℚ
  cre : ℚ
  cim : ℚ
  r : ℚ
  slo : ℚ
  e2b : ℚ
  e3b : ℚ
  res : ℚ

namespace M1Data

def A (d : M1Data) : CI := ⟨⟨d.alo, d.ahi⟩, ⟨0, 0⟩⟩
def Z (d : M1Data) : CI := ⟨⟨0, 0⟩, ⟨d.ylo, d.yhi⟩⟩
def c (d : M1Data) : CI := CI.pt d.cre d.cim
def n2 (d : M1Data) : ℚ := d.cre ^ 2 + d.cim ^ 2
def ci (d : M1Data) : CI := CI.pt (d.cre / d.n2) (-d.cim / d.n2)
def u1 (d : M1Data) : CI := E1CI d.A d.Z + ScCI d.A d.Z
def u2 (d : M1Data) : CI := E1CI d.A d.Z * d.u1 - E2CI d.A d.Z + T0CI d.A d.Z
def resv (d : M1Data) : CI :=
  d.c - (E1CI d.A d.Z - E2CI d.A d.Z * d.ci + E3CI d.A d.Z * (d.ci * d.ci))

/-- The decidable acceptance condition. -/
def Ok (d : M1Data) : Prop :=
  0 ≤ d.r ∧ 0 < d.slo ∧ d.slo ^ 2 ≤ d.n2 ∧ d.r < d.slo ∧
  (d.u1 - d.c).nsqUp ≤ d.r ^ 2 ∧
  (d.u2 - d.c * d.u1).nsqUp ≤ d.r ^ 2 * d.u1.nsqLow ∧
  0 ≤ d.e2b ∧ 0 ≤ d.e3b ∧ 0 ≤ d.res ∧
  (E2CI d.A d.Z).nsqUp ≤ d.e2b ^ 2 ∧ (E3CI d.A d.Z).nsqUp ≤ d.e3b ^ 2 ∧
  d.resv.nsqUp ≤ d.res ^ 2 ∧
  d.res + (d.e2b / (d.slo * (d.slo - d.r)) + d.e3b / ((d.slo - d.r) ^ 2 * d.slo)
    + d.e3b / ((d.slo - d.r) * d.slo ^ 2)) * d.r ≤ d.r

instance (d : M1Data) : Decidable d.Ok := by unfold Ok; infer_instance

lemma le_of_sq {x b : ℝ} (hb : 0 ≤ b) (h : x ^ 2 ≤ b ^ 2) : x ≤ b := by
  by_contra hc; rw [not_le] at hc; nlinarith

theorem sound (d : M1Data) (h : d.Ok) (a y : ℝ) (ha : (d.alo : ℝ) ≤ a ∧ a ≤ d.ahi)
    (hy : (d.ylo : ℝ) ≤ y ∧ y ≤ d.yhi) :
    M1Cert a y ⟨(d.cre : ℝ), (d.cim : ℝ)⟩ d.r := by
  obtain ⟨hr0, hs0, hs2, hrs, hp0, hp1, he2, he3, hres0, hE2, hE3, hres, htr⟩ := h
  have hA : d.A.Mem (a : ℂ) := ⟨ha, by simp [A, IQ.Mem]⟩
  have hZ : d.Z.Mem (I * (y : ℂ)) :=
    ⟨by simp [Z, IQ.Mem], by simpa [Z, IQ.Mem] using hy⟩
  set cC : ℂ := ⟨(d.cre : ℝ), (d.cim : ℝ)⟩ with hcC
  have hcm : d.c.Mem cC := CI.mem_pt rfl rfl
  have hn2 : ‖cC‖ ^ 2 = (d.n2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [n2, hcC]; ring
  have hr0' : (0 : ℝ) ≤ d.r := by exact_mod_cast hr0
  have hs0' : (0 : ℝ) < d.slo := by exact_mod_cast hs0
  have hslo : (d.slo : ℝ) ≤ ‖cC‖ := by
    by_contra hc; rw [not_le] at hc
    have h1 : ((d.slo : ℚ) : ℝ) ^ 2 ≤ (d.n2 : ℝ) := by exact_mod_cast hs2
    nlinarith [norm_nonneg cC]
  have hr_s : (d.r : ℝ) < d.slo := by exact_mod_cast hrs
  have hrc : (d.r : ℝ) < ‖cC‖ := lt_of_lt_of_le hr_s hslo
  -- memberships
  have mE1 := mem_E1 hA hZ
  have mE2 := mem_E2 hA hZ
  have mE3 := mem_E3 hA hZ
  have m1 : d.u1.Mem (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y)) :=
    CI.mem_add mE1 (mem_Sc hA hZ)
  have m2 : d.u2.Mem (E1 (a : ℂ) (I * y) * (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y))
      - E2 (a : ℂ) (I * y) + T0 (a : ℂ) (I * y)) :=
    CI.mem_add (CI.mem_sub (CI.mem_mul mE1 m1) mE2) (mem_T0 hA hZ)
  set u1 := E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y) with hu1
  set u2 := E1 (a : ℂ) (I * y) * u1 - E2 (a : ℂ) (I * y) + T0 (a : ℂ) (I * y) with hu2
  -- p0
  have hp0' : ‖u1 - cC‖ ≤ d.r := by
    have h1 := CI.norm_sq_le (CI.mem_sub m1 hcm)
    have h2 : (CI.nsqUp (d.u1 - d.c) : ℝ) ≤ (d.r : ℝ) ^ 2 := by exact_mod_cast hp0
    exact le_of_sq hr0' (by linarith)
  have hu1ne : u1 ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at hp0'
    linarith
  have hu1n : (d.slo : ℝ) - d.r ≤ ‖u1‖ := by
    have := norm_sub_norm_le cC u1
    rw [norm_sub_rev] at this
    linarith
  -- p1
  have hp1' : ‖u2 / u1 - cC‖ ≤ d.r := by
    have h1 := CI.norm_sq_le (CI.mem_sub m2 (CI.mem_mul hcm m1))
    have h2 : (CI.nsqUp (d.u2 - d.c * d.u1) : ℝ) ≤ (d.r : ℝ) ^ 2 * (CI.nsqLow d.u1 : ℝ) := by
      exact_mod_cast hp1
    have h3 := CI.le_norm_sq m1
    have h4 : ‖u2 - cC * u1‖ ≤ d.r * ‖u1‖ := by
      apply le_of_sq (by positivity)
      calc ‖u2 - cC * u1‖ ^ 2 ≤ (d.r : ℝ) ^ 2 * (CI.nsqLow d.u1 : ℝ) := by linarith
        _ ≤ (d.r : ℝ) ^ 2 * ‖u1‖ ^ 2 := by gcongr
        _ = _ := by ring
    have e : u2 / u1 - cC = (u2 - cC * u1) / u1 := by field_simp
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.mpr hu1ne)]
    exact h4
  -- transition
  have hci : (CI.pt (d.cre / d.n2) (-d.cim / d.n2)).Mem cC⁻¹ := by
    apply CI.mem_pt
    · rw [Complex.inv_re, Complex.normSq_apply]; simp [n2, hcC]; ring
    · rw [Complex.inv_im, Complex.normSq_apply]; simp [n2, hcC]; ring
  have hres_mem : d.resv.Mem (cC - ratioMap (E1 (a : ℂ) (I * y)) (E2 (a : ℂ) (I * y))
      (E3 (a : ℂ) (I * y)) cC cC) := by
    have e : cC - ratioMap (E1 (a : ℂ) (I * y)) (E2 (a : ℂ) (I * y)) (E3 (a : ℂ) (I * y)) cC cC
        = cC - (E1 (a : ℂ) (I * y) - E2 (a : ℂ) (I * y) * cC⁻¹
          + E3 (a : ℂ) (I * y) * (cC⁻¹ * cC⁻¹)) := by
      unfold ratioMap; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    rw [e]
    have hci' : d.ci.Mem cC⁻¹ := hci
    unfold resv
    exact CI.mem_sub hcm (CI.mem_add (CI.mem_sub mE1 (CI.mem_mul mE2 hci'))
      (CI.mem_mul mE3 (CI.mem_mul hci' hci')))
  have hresn : ‖cC - ratioMap (E1 (a : ℂ) (I * y)) (E2 (a : ℂ) (I * y))
      (E3 (a : ℂ) (I * y)) cC cC‖ ≤ d.res := by
    have h1 := CI.norm_sq_le hres_mem
    have h2 : (CI.nsqUp d.resv : ℝ) ≤ (d.res : ℝ) ^ 2 := by exact_mod_cast hres
    exact le_of_sq (by exact_mod_cast hres0) (by linarith)
  have hE2n : ‖E2 (a : ℂ) (I * y)‖ ≤ d.e2b := by
    have h1 := CI.norm_sq_le mE2
    have h2 : (CI.nsqUp (E2CI d.A d.Z) : ℝ) ≤ (d.e2b : ℝ) ^ 2 := by exact_mod_cast hE2
    exact le_of_sq (by exact_mod_cast he2) (by linarith)
  have hE3n : ‖E3 (a : ℂ) (I * y)‖ ≤ d.e3b := by
    have h1 := CI.norm_sq_le mE3
    have h2 : (CI.nsqUp (E3CI d.A d.Z) : ℝ) ≤ (d.e3b : ℝ) ^ 2 := by exact_mod_cast hE3
    exact le_of_sq (by exact_mod_cast he3) (by linarith)
  have hm : (0 : ℝ) < d.slo - d.r := by linarith
  have hm' : (0 : ℝ) < ‖cC‖ - d.r := by linarith
  have hs' : (0 : ℝ) < ‖cC‖ := by linarith
  have hmm : (d.slo : ℝ) - d.r ≤ ‖cC‖ - d.r := by linarith
  have hα : alphaC (E2 (a : ℂ) (I * y)) (E3 (a : ℂ) (I * y)) ‖cC‖ d.r ≤
      d.e2b / (d.slo * (d.slo - d.r)) + d.e3b / ((d.slo - d.r) ^ 2 * d.slo) := by
    unfold alphaC
    have e2 : ‖E2 (a : ℂ) (I * y)‖ / (‖cC‖ * (‖cC‖ - d.r)) ≤
        d.e2b / (d.slo * (d.slo - d.r)) := by
      apply div_le_div₀ (by exact_mod_cast he2) hE2n (by positivity)
      exact mul_le_mul hslo hmm hm.le hs'.le
    have e3 : ‖E3 (a : ℂ) (I * y)‖ / ((‖cC‖ - d.r) ^ 2 * ‖cC‖) ≤
        d.e3b / ((d.slo - d.r) ^ 2 * d.slo) := by
      apply div_le_div₀ (by exact_mod_cast he3) hE3n (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ hm.le hmm 2) hslo hs0'.le (by positivity)
    linarith
  have hβ : betaC (E3 (a : ℂ) (I * y)) ‖cC‖ d.r ≤ d.e3b / ((d.slo - d.r) * d.slo ^ 2) := by
    unfold betaC
    apply div_le_div₀ (by exact_mod_cast he3) hE3n (by positivity)
    exact mul_le_mul hmm (pow_le_pow_left₀ hs0'.le hslo 2) (by positivity) hm'.le
  have htr' : (d.res : ℝ) + (d.e2b / (d.slo * (d.slo - d.r)) + d.e3b / ((d.slo - d.r) ^ 2 * d.slo)
      + d.e3b / ((d.slo - d.r) * d.slo ^ 2)) * d.r ≤ d.r := by exact_mod_cast htr
  refine ⟨hrc, one_ne_zero, by simpa [hu1] using hp0', by simpa [hu1, hu2] using hp1', ?_⟩
  calc _ ≤ (d.res : ℝ) + (alphaC (E2 (a : ℂ) (I * y)) (E3 (a : ℂ) (I * y)) ‖cC‖ d.r
        + betaC (E3 (a : ℂ) (I * y)) ‖cC‖ d.r) * d.r := by gcongr
    _ ≤ (d.res : ℝ) + (d.e2b / (d.slo * (d.slo - d.r)) + d.e3b / ((d.slo - d.r) ^ 2 * d.slo)
      + d.e3b / ((d.slo - d.r) * d.slo ^ 2)) * d.r := by gcongr
    _ ≤ d.r := htr'

/-- Checker (Boolean form). -/
def check (d : M1Data) : Bool := decide d.Ok

theorem check_sound (d : M1Data) (h : d.check = true) (a y : ℝ)
    (ha : (d.alo : ℝ) ≤ a ∧ a ≤ d.ahi) (hy : (d.ylo : ℝ) ≤ y ∧ y ≤ d.yhi) :
    ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (I * y) L ≠ 0 :=
  M1Cert_Qleft_ne_zero (sound d (of_decide_eq_true h) a y ha hy)

end M1Data

end FixedEndCylinder
end SteinGate
