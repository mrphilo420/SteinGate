/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Invariant-set certificates for `Qleft a (I*y) L ≠ 0`

Instantiates the abstract tests of `LeeYangFixedEndInvariantCore` (M1 ratio disc, M2 cone,
and the `z^(2n)` rescaling for large `y`) at the sequence `u_n = Qleft a (I*y) (n+1)` of
`LeeYangFixedEndUniformDominance`, whose recurrence coefficients are `E1, E2, E3` and whose first
terms are `u₀ = 1`, `u₁ = E1 + Sc`, `u₂ = E1 u₁ - E2 + T0`.

Only soundness is proved: `M1Cert a y c r → ∀ L ≥ 1, Qleft a (I*y) L ≠ 0`, likewise for the
scaled M1 test and for M2.  Nothing here says that a certificate exists for any particular
`(a, y)`; that is the (unformalized) covering part of the computer-assisted proof.
-/
import SteinGate.LeeYang.LeeYangFixedEndInvariantCore
import SteinGate.LeeYang.LeeYangFixedEndUniformDominance

namespace SteinGate
namespace FixedEndCylinder
open Complex Matrix

/-- The sequence `u_n = Qleft a z (n+1)`. -/
noncomputable def uSeq (a z : ℂ) (n : ℕ) : ℂ := Qleft a z (n + 1)

lemma uSeq_rec (a z : ℂ) (n : ℕ) :
    uSeq a z (n + 3) = E1 a z * uSeq a z (n + 2) - E2 a z * uSeq a z (n + 1)
      + E3 a z * uSeq a z n := by
  simpa [uSeq] using Qleft_rec a z n

lemma uSeq_zero (a z : ℂ) : uSeq a z 0 = 1 := Qleft_one a z
lemma uSeq_one (a z : ℂ) : uSeq a z 1 = E1 a z + Sc a z := Qleft_two' a z
lemma uSeq_two (a z : ℂ) :
    uSeq a z 2 = E1 a z * (E1 a z + Sc a z) - E2 a z + T0 a z := by
  have h := Qleft_three a z
  rw [Qleft_two'] at h
  simpa [uSeq] using h

/-- Generic (model-free) form of the M1 certificate for a recurrence with first terms `u0,u1,u2`. -/
def M1Gen (E1 E2 E3 u0 u1 u2 c : ℂ) (r : ℝ) : Prop :=
  r < ‖c‖ ∧ u0 ≠ 0 ∧ ‖u1 / u0 - c‖ ≤ r ∧ ‖u2 / u1 - c‖ ≤ r ∧
  ‖c - ratioMap E1 E2 E3 c c‖ + (alphaC E2 E3 ‖c‖ r + betaC E3 ‖c‖ r) * r ≤ r

theorem M1Gen_ne_zero {u : ℕ → ℂ} {E1 E2 E3 c : ℂ} {r : ℝ}
    (hu : ∀ n, u (n + 3) = E1 * u (n + 2) - E2 * u (n + 1) + E3 * u n)
    (h : M1Gen E1 E2 E3 (u 0) (u 1) (u 2) c r) : ∀ n, u n ≠ 0 := by
  obtain ⟨hrc, h0, hp0, hp1, htr⟩ := h
  have hr : 0 ≤ r := (norm_nonneg _).trans hp0
  exact m1_nonvanishing_of_norm hu hr hrc h0 hp0 hp1 htr

/-- M1 certificate at `(a, y)`: disc `D(c, r)`, with `z = I*y`. -/
def M1Cert (a y : ℝ) (c : ℂ) (r : ℝ) : Prop :=
  M1Gen (E1 (a : ℂ) (I * y)) (E2 (a : ℂ) (I * y)) (E3 (a : ℂ) (I * y)) 1
    (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y))
    (E1 (a : ℂ) (I * y) * (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y))
      - E2 (a : ℂ) (I * y) + T0 (a : ℂ) (I * y)) c r

/-- **M1 soundness at `(a,y)`.** -/
theorem M1Cert_Qleft_ne_zero {a y : ℝ} {c : ℂ} {r : ℝ} (h : M1Cert a y c r) :
    ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (I * y) L ≠ 0 := by
  intro L hL
  have key := M1Gen_ne_zero (u := uSeq (a : ℂ) (I * y)) (uSeq_rec _ _) (by
    rw [uSeq_zero, uSeq_one, uSeq_two]; exact h) (L - 1)
  simpa [uSeq, Nat.sub_add_cancel hL] using key

/-- M1 certificate for the rescaled sequence `ũ_n = u_n / z^(2n)`, `z = I*y` (used for large `y`). -/
def M1CertScaled (a y : ℝ) (c : ℂ) (r : ℝ) : Prop :=
  M1Gen (E1 (a : ℂ) (I * y) / (I * y) ^ 2) (E2 (a : ℂ) (I * y) / (I * y) ^ 4)
    (E3 (a : ℂ) (I * y) / (I * y) ^ 6) 1
    ((E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y)) / (I * y) ^ 2)
    ((E1 (a : ℂ) (I * y) * (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y))
      - E2 (a : ℂ) (I * y) + T0 (a : ℂ) (I * y)) / (I * y) ^ 4) c r

/-- **Scaled M1 soundness** (`y ≠ 0`). -/
theorem M1CertScaled_Qleft_ne_zero {a y : ℝ} (hy : y ≠ 0) {c : ℂ} {r : ℝ}
    (h : M1CertScaled a y c r) : ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (I * y) L ≠ 0 := by
  intro L hL
  have hz : (I * (y : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hy)
  set z : ℂ := I * y with hzdef
  set ut : ℕ → ℂ := fun n => uSeq (a : ℂ) z n / z ^ (2 * n) with hut
  have hrec : ∀ n, ut (n + 3) = E1 (a : ℂ) z / z ^ 2 * ut (n + 2) - E2 (a : ℂ) z / z ^ 4 * ut (n + 1)
      + E3 (a : ℂ) z / z ^ 6 * ut n := fun n => scaled_rec hz (uSeq_rec _ _) n
  have key := M1Gen_ne_zero (u := ut) hrec (by
    have e0 : ut 0 = 1 := by simp [hut, uSeq_zero]
    have e1 : ut 1 = (E1 (a : ℂ) z + Sc (a : ℂ) z) / z ^ 2 := by simp [hut, uSeq_one]
    have e2 : ut 2 = (E1 (a : ℂ) z * (E1 (a : ℂ) z + Sc (a : ℂ) z) - E2 (a : ℂ) z
        + T0 (a : ℂ) z) / z ^ 4 := by simp [hut, uSeq_two]
    rw [e0, e1, e2]; exact h) (L - 1)
  simp only [hut] at key
  have := (scaled_ne_zero_iff hz (uSeq (a : ℂ) z (L - 1)) (L - 1)).mp key
  simpa [uSeq, Nat.sub_add_cancel hL] using this

/-- The rescaled coefficients in the variable `w = 1/z` (as in `kindep.py`, mode `large`). -/
lemma scaled_E1 (a z : ℂ) (hz : z ≠ 0) :
    E1 a z / z ^ 2 = 1 + a ^ 2 * (1 + a ^ 2) * z⁻¹ + (z⁻¹) ^ 2 := by
  unfold E1; field_simp; ring
lemma scaled_E2 (a z : ℂ) (hz : z ≠ 0) :
    E2 a z / z ^ 4 = (1 - a ^ 2) * (a ^ 2 * z⁻¹ + (a ^ 2 + 1) * (z⁻¹) ^ 2 + a ^ 2 * (z⁻¹) ^ 3) := by
  unfold E2; field_simp; ring
lemma scaled_E3 (a z : ℂ) (hz : z ≠ 0) :
    E3 a z / z ^ 6 = a ^ 2 * (1 - a ^ 2) ^ 3 * (z⁻¹) ^ 3 := by
  unfold E3; field_simp

/-- M2 certificate: change of basis `V`, matrix `N` with `V N = M V`, initial vector `x0`. -/
def M2Cert (a y : ℝ) (V N : Matrix (Fin 3) (Fin 3) ℂ) (x0 : Fin 3 → ℂ) : Prop :=
  (∀ j, V 0 j = 1) ∧
  V * N = companion (E1 (a : ℂ) (I * y)) (E2 (a : ℂ) (I * y)) (E3 (a : ℂ) (I * y)) * V ∧
  V *ᵥ x0 = ![1, E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y),
    E1 (a : ℂ) (I * y) * (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y))
      - E2 (a : ℂ) (I * y) + T0 (a : ℂ) (I * y)] ∧
  ConeCriterion N ∧ InCone x0

/-- **M2 soundness at `(a,y)`.** -/
theorem M2Cert_Qleft_ne_zero {a y : ℝ} {V N : Matrix (Fin 3) (Fin 3) ℂ} {x0 : Fin 3 → ℂ}
    (h : M2Cert a y V N x0) : ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (I * y) L ≠ 0 := by
  intro L hL
  obtain ⟨hrow, hVN, hx0, hN, hc⟩ := h
  have key := m2_nonvanishing (u := uSeq (a : ℂ) (I * y)) (uSeq_rec _ _) hrow hVN
    (by rw [hx0, uSeq_zero, uSeq_one, uSeq_two]) hN hc (L - 1)
  simpa [uSeq, Nat.sub_add_cancel hL] using key

end FixedEndCylinder
end SteinGate
