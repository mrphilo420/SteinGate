/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Fixed-end cylinders: basic facts for `LastCrossing` (paper 19, `thm:last`)

Regularity of `Qleft`, the closed form at `a = 1`, and the reversed ("u = 1/z") presentation that
gives a zero bound locally uniform in `a`.

* `Qleft_continuous`, `Qleft_differentiable`: joint continuity in `(a, z)` and holomorphy in `z`.
* `Qleft_one_closed`: `Qleft 1 z L = (1 + z) ^ (2 * (L - 1))`.
* `Qleft_eq_scaled`: for `z ≠ 0`, `Qleft a z L = z ^ (2 (L-1)) * Gsc a z⁻¹ L`, where `Gsc` is
  jointly continuous and `Gsc a 0 L ≠ 0` for `a ≠ 0` (so zeros are bounded locally uniformly in `a`).

No `sorry`, no `native_decide`.
-/
import SteinGate.LeeYang.LeeYangFixedEndCylinder

namespace SteinGate
namespace FixedEndCylinder
namespace LastCrossingAux

open Complex Matrix Filter Topology

lemma T_apply (a ζ : ℂ) (i j : Fin 4) :
    T a ζ i j = colWeight a ζ i * colCoupling a i j := by
  simp [T, Matrix.diagonal_mul]

lemma T_pow_succ_mulVec (a ζ : ℂ) (n : ℕ) (v : Fin 4 → ℂ) :
    (T a ζ) ^ (n + 1) *ᵥ v = (T a ζ) ^ n *ᵥ ((T a ζ) *ᵥ v) := by
  rw [pow_succ, ← Matrix.mulVec_mulVec]

lemma T_pow_succ_mulVec' (a ζ : ℂ) (n : ℕ) (v : Fin 4 → ℂ) :
    (T a ζ) ^ (n + 1) *ᵥ v = (T a ζ) *ᵥ ((T a ζ) ^ n *ᵥ v) := by
  rw [pow_succ', ← Matrix.mulVec_mulVec]

lemma T_mulVec_apply (a ζ : ℂ) (v : Fin 4 → ℂ) (i : Fin 4) :
    (T a ζ *ᵥ v) i = colWeight a ζ i * ∑ j, colCoupling a i j * v j := by
  simp only [Matrix.mulVec, dotProduct, T_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Dvec_apply (a ζ : ℂ) (i : Fin 4) :
    (Matrix.diagonal (colWeight a ζ) *ᵥ fun _ => (1 : ℂ)) i = colWeight a ζ i := by
  simp [Matrix.mulVec_diagonal]

/-! ### Regularity -/

lemma colWeight_differentiable (a : ℂ) (k : Fin 4) :
    Differentiable ℂ fun z => colWeight a z k := by
  unfold colWeight; fun_prop

lemma colWeight_continuous (k : Fin 4) :
    Continuous fun p : ℂ × ℂ => colWeight p.1 p.2 k := by
  unfold colWeight; fun_prop

lemma colCoupling_continuous (i j : Fin 4) :
    Continuous fun p : ℂ × ℂ => colCoupling p.1 i j := by
  unfold colCoupling; fun_prop

lemma diff_aux (a : ℂ) : ∀ (n : ℕ) (v : ℂ → Fin 4 → ℂ),
    (∀ i, Differentiable ℂ fun z => v z i) →
    ∀ i, Differentiable ℂ fun z => ((T a z) ^ n *ᵥ v z) i := by
  intro n
  induction n with
  | zero => intro v hv i; simpa using hv i
  | succ n ih =>
    intro v hv i
    have h : ∀ z, (T a z) ^ (n + 1) *ᵥ v z = (T a z) ^ n *ᵥ (T a z *ᵥ v z) :=
      fun z => T_pow_succ_mulVec a z n (v z)
    simp only [h]
    refine ih (fun z => T a z *ᵥ v z) (fun k => ?_) i
    have hw := colWeight_differentiable a k
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    have h3 := hv 3
    simp only [T_mulVec_apply, Fin.sum_univ_four]
    fun_prop

lemma cont_aux : ∀ (n : ℕ) (v : ℂ × ℂ → Fin 4 → ℂ),
    (∀ i, Continuous fun p => v p i) →
    ∀ i, Continuous fun p : ℂ × ℂ => ((T p.1 p.2) ^ n *ᵥ v p) i := by
  intro n
  induction n with
  | zero => intro v hv i; simpa using hv i
  | succ n ih =>
    intro v hv i
    have h : ∀ p : ℂ × ℂ, (T p.1 p.2) ^ (n + 1) *ᵥ v p = (T p.1 p.2) ^ n *ᵥ (T p.1 p.2 *ᵥ v p) :=
      fun p => T_pow_succ_mulVec p.1 p.2 n (v p)
    simp only [h]
    refine ih (fun p => T p.1 p.2 *ᵥ v p) (fun k => ?_) i
    have hw := colWeight_continuous k
    have hc0 := colCoupling_continuous k 0
    have hc1 := colCoupling_continuous k 1
    have hc2 := colCoupling_continuous k 2
    have hc3 := colCoupling_continuous k 3
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    have h3 := hv 3
    simp only [T_mulVec_apply, Fin.sum_univ_four]
    fun_prop

theorem Qleft_differentiable (a : ℂ) (L : ℕ) : Differentiable ℂ fun z => Qleft a z L := by
  unfold Qleft
  refine diff_aux a (L - 1) (fun z => Matrix.diagonal (colWeight a z) *ᵥ fun _ => (1 : ℂ))
    (fun i => ?_) 0
  simp only [Dvec_apply]
  exact colWeight_differentiable a i

theorem Qleft_continuous (L : ℕ) : Continuous fun p : ℂ × ℂ => Qleft p.1 p.2 L := by
  unfold Qleft
  refine cont_aux (L - 1) (fun p => Matrix.diagonal (colWeight p.1 p.2) *ᵥ fun _ => (1 : ℂ))
    (fun i => ?_) 0
  simp only [Dvec_apply]
  exact colWeight_continuous i

/-! ### The case `a = 1` -/

lemma T_one_mulVec (z : ℂ) :
    T 1 z *ᵥ (Matrix.diagonal (colWeight 1 z) *ᵥ fun _ => (1 : ℂ)) =
      (1 + z) ^ 2 • (Matrix.diagonal (colWeight 1 z) *ᵥ fun _ => (1 : ℂ)) := by
  funext i
  rw [T_mulVec_apply]
  simp only [Dvec_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four, colCoupling, one_pow,
    one_mul]
  simp only [colWeight, bit0, bit1]
  fin_cases i <;> simp <;> ring

theorem T_one_pow_mulVec (z : ℂ) (n : ℕ) :
    T 1 z ^ n *ᵥ (Matrix.diagonal (colWeight 1 z) *ᵥ fun _ => (1 : ℂ)) =
      (1 + z) ^ (2 * n) • (Matrix.diagonal (colWeight 1 z) *ᵥ fun _ => (1 : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [T_pow_succ_mulVec', ih, Matrix.mulVec_smul, T_one_mulVec, smul_smul, ← pow_add]
    congr 2

theorem Qleft_one_closed (z : ℂ) (L : ℕ) : Qleft 1 z L = (1 + z) ^ (2 * (L - 1)) := by
  unfold Qleft
  rw [T_one_pow_mulVec]
  simp [Dvec_apply, colWeight, bit0, bit1]

/-! ### The reversed presentation -/

/-- Number of occupied sites of a column state. -/
def cnt (s : Fin 4) : ℕ := (if bit0 s then 1 else 0) + (if bit1 s then 1 else 0)
/-- Indicator that the two sites of a column differ. -/
def ee (s : Fin 4) : ℕ := if bit0 s ≠ bit1 s then 1 else 0

lemma colWeight_eq (a z : ℂ) (s : Fin 4) : colWeight a z s = z ^ cnt s * a ^ (2 * ee s) := rfl

lemma cnt_le (j : Fin 4) : cnt j ≤ 2 := by
  fin_cases j <;> simp [cnt, bit0, bit1]

lemma cnt_zero : cnt 0 = 0 := by simp [cnt, bit0, bit1]

/-- The reversed one-step matrix `diag(a^{2e}) M diag(u^{2 - |j|})`. -/
noncomputable def Asc (a u : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => a ^ (2 * ee i) * colCoupling a i j * u ^ (2 - cnt j)

/-- Initial vector of the reversed recursion. -/
def S0 (a : ℂ) : Fin 4 → ℂ := fun i => a ^ (2 * ee i)

/-- `Gsc a u L = (Asc^(L-1) S0)_0`; equals `u^(2(L-1)) Qleft a (1/u) L`. -/
noncomputable def Gsc (a u : ℂ) (L : ℕ) : ℂ := (Asc a u ^ (L - 1) *ᵥ S0 a) 0

lemma Asc_mulVec_apply (a u : ℂ) (y : Fin 4 → ℂ) (i : Fin 4) :
    (Asc a u *ᵥ y) i = ∑ j, a ^ (2 * ee i) * colCoupling a i j * u ^ (2 - cnt j) * y j := by
  simp [Matrix.mulVec, dotProduct, Asc]

lemma z2_pow (z : ℂ) (hz : z ≠ 0) (j : Fin 4) :
    z ^ 2 * (z⁻¹) ^ (2 - cnt j) = z ^ (cnt j) := by
  have h : (2 : ℕ) = cnt j + (2 - cnt j) := by have := cnt_le j; omega
  calc z ^ 2 * (z⁻¹) ^ (2 - cnt j) = z ^ (cnt j + (2 - cnt j)) * (z⁻¹) ^ (2 - cnt j) := by
        rw [← h]
    _ = z ^ (cnt j) := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]

lemma Asc_pow_succ_mulVec (a u : ℂ) (n : ℕ) (v : Fin 4 → ℂ) :
    (Asc a u) ^ (n + 1) *ᵥ v = (Asc a u) *ᵥ ((Asc a u) ^ n *ᵥ v) := by
  rw [pow_succ', ← Matrix.mulVec_mulVec]

lemma vec_scale (a z : ℂ) (hz : z ≠ 0) : ∀ (n : ℕ) (i : Fin 4),
    (T a z ^ n *ᵥ (Matrix.diagonal (colWeight a z) *ᵥ fun _ => (1 : ℂ))) i =
      z ^ (2 * n + cnt i) * (Asc a z⁻¹ ^ n *ᵥ S0 a) i := by
  intro n
  induction n with
  | zero => intro i; simp [Dvec_apply, colWeight_eq, S0]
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
        (Asc a z⁻¹ ^ n *ᵥ S0 a) j)) * hj

lemma Qleft_eq_scaled (a z : ℂ) (hz : z ≠ 0) (L : ℕ) :
    Qleft a z L = z ^ (2 * (L - 1)) * Gsc a z⁻¹ L := by
  unfold Qleft Gsc
  rw [vec_scale a z hz (L - 1) 0, cnt_zero, add_zero]

lemma Asc_zero_mulVec_three (a : ℂ) (y : Fin 4 → ℂ) : (Asc a 0 *ᵥ y) 3 = y 3 := by
  rw [Asc_mulVec_apply]
  simp [Fin.sum_univ_four, ee, cnt, colCoupling, bit0, bit1]

lemma Asc_zero_mulVec_zero (a : ℂ) (y : Fin 4 → ℂ) : (Asc a 0 *ᵥ y) 0 = a ^ 2 * y 3 := by
  rw [Asc_mulVec_apply]
  simp [Fin.sum_univ_four, ee, cnt, colCoupling, bit0, bit1]

lemma Asc_zero_pow_three (a : ℂ) : ∀ n : ℕ, (Asc a 0 ^ n *ᵥ S0 a) 3 = 1 := by
  intro n
  induction n with
  | zero => simp [S0, ee, bit0, bit1]
  | succ n ih => rw [Asc_pow_succ_mulVec, Asc_zero_mulVec_three, ih]

theorem Gsc_zero_ne (a : ℂ) (ha : a ≠ 0) (L : ℕ) : Gsc a 0 L ≠ 0 := by
  unfold Gsc
  rcases Nat.eq_zero_or_pos (L - 1) with h | h
  · rw [h]; simp [S0, ee, bit0, bit1]
  · obtain ⟨m, hm⟩ : ∃ m, L - 1 = m + 1 := ⟨L - 1 - 1, by omega⟩
    rw [hm, Asc_pow_succ_mulVec, Asc_zero_mulVec_zero, Asc_zero_pow_three, mul_one]
    exact pow_ne_zero _ ha

theorem Gsc_continuous (L : ℕ) : Continuous fun p : ℂ × ℂ => Gsc p.1 p.2 L := by
  have hA : Continuous fun p : ℂ × ℂ => Asc p.1 p.2 := by
    refine continuous_matrix fun i j => ?_
    simp only [Asc, Matrix.of_apply]
    have := colCoupling_continuous i j
    fun_prop
  have hP : Continuous fun p : ℂ × ℂ => Asc p.1 p.2 ^ (L - 1) := hA.pow _
  have hS : Continuous fun p : ℂ × ℂ => S0 p.1 := by
    refine continuous_pi fun i => ?_
    simp only [S0]
    fun_prop
  exact (continuous_apply 0).comp (hP.matrix_mulVec hS)

end LastCrossingAux
end FixedEndCylinder
end SteinGate
