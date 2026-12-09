/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# A verified checker for the M2 (cone) certificate on a rational box

`M2Data` carries a rational box `[alo,ahi] × [ylo,yhi]`, an approximate eigenbasis `V`
(first row `(1,1,1)`, rows 1 and 2 given by Gaussian rationals) and an exact inverse `W = V⁻¹`
(untrusted hints, `W V = 1` is re-checked exactly over `ℚ(i)`), and bound hints `nb`, `xb`.

`M2Data.Ok d` is a decidable proposition about rationals only:
* `W V = 1` exactly;
* the interval matrix `N = W · C(box) · V` (`C` = companion matrix, `E_j` enclosed with `CI`)
  satisfies the column-sum cone criterion `ConeCriterion` for all parameters in the box
  (`nb 0 0` lower-bounds `‖N₀₀‖`, the other `nb i j` upper-bound `‖N_ij‖`);
* the initial vector `x₀ = W (u₀,u₁,u₂)` lies in the cone (`xb 0` lower-bounds `‖x₀₀‖`,
  `xb 1`, `xb 2` upper-bound `‖x₀₁‖`, `‖x₀₂‖`).

`M2Data.check_sound`: `d.check = true` implies `Qleft a (I*y) L ≠ 0` for all `L ≥ 1` and all
`(a,y)` in the box.  This mirrors `m2` in `docs/notes_agent_K_independent/kindep.py`.
-/
import SteinGate.LeeYang.LeeYangFixedEndInvariantChecker

namespace SteinGate
namespace FixedEndCylinder
open Complex Matrix

/-- Gaussian rationals. -/
structure GQ where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace GQ
instance : Add GQ := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul GQ := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : One GQ := ⟨⟨1, 0⟩⟩
instance : Zero GQ := ⟨⟨0, 0⟩⟩

noncomputable def toC (x : GQ) : ℂ := ⟨(x.re : ℝ), (x.im : ℝ)⟩
def ci (x : GQ) : CI := CI.pt x.re x.im

lemma add_def (x y : GQ) : x + y = ⟨x.re + y.re, x.im + y.im⟩ := rfl
lemma mul_def (x y : GQ) : x * y = ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩ := rfl
lemma one_def : (1 : GQ) = ⟨1, 0⟩ := rfl
lemma zero_def : (0 : GQ) = ⟨0, 0⟩ := rfl

lemma toC_add (x y : GQ) : (x + y).toC = x.toC + y.toC := by
  rw [add_def]; apply Complex.ext <;> simp [toC]
lemma toC_mul (x y : GQ) : (x * y).toC = x.toC * y.toC := by
  rw [mul_def]; apply Complex.ext <;> simp [toC]
lemma toC_one : (1 : GQ).toC = 1 := by
  rw [one_def]; apply Complex.ext <;> simp [toC]
lemma toC_zero : (0 : GQ).toC = 0 := by
  rw [zero_def]; apply Complex.ext <;> simp [toC]
lemma mem_ci (x : GQ) : x.ci.Mem x.toC := CI.mem_pt rfl rfl
end GQ

/-- Parameter box. -/
structure M2Box where
  alo : ℚ
  ahi : ℚ
  ylo : ℚ
  yhi : ℚ

def M2Box.mem (b : M2Box) (a y : ℝ) : Prop :=
  ((b.alo : ℝ) ≤ a ∧ a ≤ b.ahi) ∧ ((b.ylo : ℝ) ≤ y ∧ y ≤ b.yhi)

structure M2Data where
  box : M2Box
  /-- the matrix `V`; row 0 is ignored (it is `(1,1,1)`) -/
  V : Fin 3 → Fin 3 → GQ
  /-- the exact inverse of `V` (hint) -/
  W : Fin 3 → Fin 3 → GQ
  /-- norm bounds for `N`: `nb 0 0` lower, the others upper (hints) -/
  nb : Fin 3 → Fin 3 → ℚ
  /-- norm bounds for `x₀`: `xb 0` lower, `xb 1`, `xb 2` upper (hints) -/
  xb : Fin 3 → ℚ

namespace M2Data

/-- the matrix `V` with first row `(1,1,1)` -/
def Vq (d : M2Data) (i j : Fin 3) : GQ := if i = 0 then 1 else d.V i j

def A (d : M2Data) : CI := ⟨⟨d.box.alo, d.box.ahi⟩, ⟨0, 0⟩⟩
def Z (d : M2Data) : CI := ⟨⟨0, 0⟩, ⟨d.box.ylo, d.box.yhi⟩⟩
def u1 (d : M2Data) : CI := E1CI d.A d.Z + ScCI d.A d.Z
def u2 (d : M2Data) : CI := E1CI d.A d.Z * d.u1 - E2CI d.A d.Z + T0CI d.A d.Z

/-- interval entry of `N = W · C · V` -/
def Nq (d : M2Data) (i j : Fin 3) : CI :=
  (d.W i 0).ci * (d.Vq 1 j).ci + (d.W i 1).ci * (d.Vq 2 j).ci +
    (d.W i 2).ci * (E3CI d.A d.Z * (d.Vq 0 j).ci - E2CI d.A d.Z * (d.Vq 1 j).ci
      + E1CI d.A d.Z * (d.Vq 2 j).ci)

/-- interval entry of `x₀ = W (1, u₁, u₂)` -/
def xq (d : M2Data) (i : Fin 3) : CI :=
  (d.W i 0).ci + (d.W i 1).ci * d.u1 + (d.W i 2).ci * d.u2

/-- The decidable acceptance condition. -/
def Ok (d : M2Data) : Prop :=
  0 < d.box.ylo ∧
  (∀ i j : Fin 3, d.W i 0 * d.Vq 0 j + d.W i 1 * d.Vq 1 j + d.W i 2 * d.Vq 2 j
      = if i = j then 1 else 0) ∧
  (∀ i j : Fin 3, 0 ≤ d.nb i j) ∧
  (d.nb 0 0) ^ 2 ≤ (d.Nq 0 0).nsqLow ∧
  (∀ i j : Fin 3, ¬ (i = 0 ∧ j = 0) → (d.Nq i j).nsqUp ≤ (d.nb i j) ^ 2) ∧
  0 < d.nb 0 0 - d.nb 1 0 - d.nb 2 0 ∧
  d.nb 0 1 + d.nb 1 1 + d.nb 2 1 ≤ d.nb 0 0 - d.nb 1 0 - d.nb 2 0 ∧
  d.nb 0 2 + d.nb 1 2 + d.nb 2 2 ≤ d.nb 0 0 - d.nb 1 0 - d.nb 2 0 ∧
  (∀ i : Fin 3, 0 ≤ d.xb i) ∧
  (d.xb 0) ^ 2 ≤ (d.xq 0).nsqLow ∧
  (d.xq 1).nsqUp ≤ (d.xb 1) ^ 2 ∧ (d.xq 2).nsqUp ≤ (d.xb 2) ^ 2 ∧
  d.xb 1 + d.xb 2 < d.xb 0

instance (d : M2Data) : Decidable d.Ok := by unfold Ok; infer_instance

def check (d : M2Data) : Bool := decide d.Ok

/-! ### soundness -/

lemma norm_le_of {z : ℂ} {c : CI} {b : ℚ} (h : c.Mem z) (hb : 0 ≤ b) (hs : c.nsqUp ≤ b ^ 2) :
    ‖z‖ ≤ b := by
  have h1 := CI.norm_sq_le h
  have h2 : (c.nsqUp : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hs
  exact M1Data.le_of_sq (by exact_mod_cast hb) (by linarith)

lemma le_norm_of {z : ℂ} {c : CI} {b : ℚ} (h : c.Mem z) (hb : 0 ≤ b) (hs : b ^ 2 ≤ c.nsqLow) :
    (b : ℝ) ≤ ‖z‖ := by
  have h1 := CI.le_norm_sq h
  have h2 : (b : ℝ) ^ 2 ≤ (c.nsqLow : ℝ) := by exact_mod_cast hs
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  by_contra hc; rw [not_le] at hc
  nlinarith [norm_nonneg z]

noncomputable def Vc (d : M2Data) : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (d.Vq i j).toC
noncomputable def Wc (d : M2Data) : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (d.W i j).toC

lemma Wc_mul_Vc (d : M2Data)
    (h : ∀ i j : Fin 3, d.W i 0 * d.Vq 0 j + d.W i 1 * d.Vq 1 j + d.W i 2 * d.Vq 2 j
      = if i = j then 1 else 0) : d.Wc * d.Vc = 1 := by
  ext i j
  have := congrArg GQ.toC (h i j)
  simp only [GQ.toC_add, GQ.toC_mul] at this
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  simp only [Wc, Vc]
  rw [this]
  split_ifs
  · exact GQ.toC_one
  · exact GQ.toC_zero

lemma Nent (W V : Matrix (Fin 3) (Fin 3) ℂ) (E1 E2 E3 : ℂ) (i j : Fin 3) :
    (W * (companion E1 E2 E3 * V)) i j =
      W i 0 * V 1 j + W i 1 * V 2 j + W i 2 * (E3 * V 0 j - E2 * V 1 j + E1 * V 2 j) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  simp [companion, Matrix.of_apply]
  exact Or.inl (by ring)

theorem sound (d : M2Data) (h : d.Ok) (a y : ℝ) (hb : d.box.mem a y) :
    M2Cert a y d.Vc (d.Wc * (companion (E1 (a : ℂ) (I * y)) (E2 (a : ℂ) (I * y))
      (E3 (a : ℂ) (I * y)) * d.Vc)) (d.Wc *ᵥ ![1, E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y),
    E1 (a : ℂ) (I * y) * (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y))
      - E2 (a : ℂ) (I * y) + T0 (a : ℂ) (I * y)]) := by
  obtain ⟨hy0, hWV, hnb0, hlo, hup, hg, hc1, hc2, hxb0, hxlo, hx1, hx2, hxc⟩ := h
  obtain ⟨ha, hy⟩ := hb
  have hA : d.A.Mem (a : ℂ) := ⟨ha, by simp [A, IQ.Mem]⟩
  have hZ : d.Z.Mem (I * (y : ℂ)) :=
    ⟨by simp [Z, IQ.Mem], by simpa [Z, IQ.Mem] using hy⟩
  have mE1 := mem_E1 hA hZ
  have mE2 := mem_E2 hA hZ
  have mE3 := mem_E3 hA hZ
  have m1 : d.u1.Mem (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y)) :=
    CI.mem_add mE1 (mem_Sc hA hZ)
  have m2 : d.u2.Mem (E1 (a : ℂ) (I * y) * (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y))
      - E2 (a : ℂ) (I * y) + T0 (a : ℂ) (I * y)) :=
    CI.mem_add (CI.mem_sub (CI.mem_mul mE1 m1) mE2) (mem_T0 hA hZ)
  set E1v := E1 (a : ℂ) (I * y)
  set E2v := E2 (a : ℂ) (I * y)
  set E3v := E3 (a : ℂ) (I * y)
  set u1v := E1v + Sc (a : ℂ) (I * y) with hu1
  set u2v := E1v * u1v - E2v + T0 (a : ℂ) (I * y) with hu2
  have hWV' := Wc_mul_Vc d hWV
  have hVW : d.Vc * d.Wc = 1 := mul_eq_one_comm.mp hWV'
  have hrow : ∀ j, d.Vc 0 j = 1 := by
    intro j; simp [Vc, Vq, GQ.toC_one]
  have mW : ∀ i j, (d.W i j).ci.Mem (d.Wc i j) := fun i j => GQ.mem_ci _
  have mV : ∀ i j, (d.Vq i j).ci.Mem (d.Vc i j) := fun i j => GQ.mem_ci _
  set N := d.Wc * (companion E1v E2v E3v * d.Vc) with hN
  have mN : ∀ i j, (d.Nq i j).Mem (N i j) := by
    intro i j
    rw [hN, Nent]
    exact CI.mem_add (CI.mem_add (CI.mem_mul (mW _ _) (mV _ _)) (CI.mem_mul (mW _ _) (mV _ _)))
      (CI.mem_mul (mW _ _) (CI.mem_add (CI.mem_sub (CI.mem_mul mE3 (mV _ _))
        (CI.mem_mul mE2 (mV _ _))) (CI.mem_mul mE1 (mV _ _))))
  have nlo : (d.nb 0 0 : ℝ) ≤ ‖N 0 0‖ := le_norm_of (mN 0 0) (hnb0 0 0) hlo
  have nup : ∀ i j, ¬ (i = 0 ∧ j = 0) → ‖N i j‖ ≤ d.nb i j :=
    fun i j hij => norm_le_of (mN i j) (hnb0 i j) (hup i j hij)
  have n10 := nup 1 0 (by decide)
  have n20 := nup 2 0 (by decide)
  have n01 := nup 0 1 (by decide)
  have n11 := nup 1 1 (by decide)
  have n21 := nup 2 1 (by decide)
  have n02 := nup 0 2 (by decide)
  have n12 := nup 1 2 (by decide)
  have n22 := nup 2 2 (by decide)
  have hg' : (0 : ℝ) < d.nb 0 0 - d.nb 1 0 - d.nb 2 0 := by exact_mod_cast hg
  have hc1' : (d.nb 0 1 : ℝ) + d.nb 1 1 + d.nb 2 1 ≤ d.nb 0 0 - d.nb 1 0 - d.nb 2 0 := by
    exact_mod_cast hc1
  have hc2' : (d.nb 0 2 : ℝ) + d.nb 1 2 + d.nb 2 2 ≤ d.nb 0 0 - d.nb 1 0 - d.nb 2 0 := by
    exact_mod_cast hc2
  have hcone : ConeCriterion N := by
    refine ⟨by linarith, by linarith, by linarith⟩
  -- initial vector
  have mx : ∀ i, (d.xq i).Mem ((d.Wc *ᵥ ![1, u1v, u2v]) i) := by
    intro i
    have e : (d.Wc *ᵥ ![1, u1v, u2v]) i = d.Wc i 0 + d.Wc i 1 * u1v + d.Wc i 2 * u2v := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [e]
    exact CI.mem_add (CI.mem_add (mW _ _) (CI.mem_mul (mW _ _) m1)) (CI.mem_mul (mW _ _) m2)
  have xlo : (d.xb 0 : ℝ) ≤ ‖(d.Wc *ᵥ ![1, u1v, u2v]) 0‖ := le_norm_of (mx 0) (hxb0 0) hxlo
  have xu1 := norm_le_of (mx 1) (hxb0 1) hx1
  have xu2 := norm_le_of (mx 2) (hxb0 2) hx2
  have hxc' : (d.xb 1 : ℝ) + d.xb 2 < d.xb 0 := by exact_mod_cast hxc
  refine ⟨hrow, ?_, ?_, hcone, ?_⟩
  · rw [hN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVW, Matrix.one_mul]
  · rw [Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]
  · show ‖(d.Wc *ᵥ ![1, u1v, u2v]) 1‖ + ‖(d.Wc *ᵥ ![1, u1v, u2v]) 2‖ <
      ‖(d.Wc *ᵥ ![1, u1v, u2v]) 0‖
    linarith

/-- **M2 checker soundness.** -/
theorem check_sound (d : M2Data) (h : d.check = true) :
    ∀ a y : ℝ, d.box.mem a y → ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (I * y) L ≠ 0 :=
  fun a y hb => M2Cert_Qleft_ne_zero (sound d (of_decide_eq_true h) a y hb)

end M2Data

end FixedEndCylinder
end SteinGate
