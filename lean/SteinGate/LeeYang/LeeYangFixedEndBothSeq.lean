/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Both-fixed ends: the sequence `v_n = Qboth (n+1)`, its recurrence, and START-INDEX soundness

Formalization, step 1, of the computer-assisted both-fixed theorem
`Qboth a (I*y) L ≠ 0` (`docs/notes_agent_fixed_end_proof/both_fixed_cert/BOTH_CERT.md`).

* `wB a z = diag(w) e₀₀` (the start vector), `Qboth_succ : Qboth (n+1) = (T^n wB)₀`.
* `T_cubicB` : the 4×4 vector identity `(T³ - E1 T² + E2 T - E3) wB = 0`.
* `vB_rec` : `v_{n+3} = E1 v_{n+2} - E2 v_{n+1} + E3 v_n`; `vB_zero`, `vB_one`, `vB_two` :
  `v₀ = v₁ = 1`, `v₂ = 1 + 2 a⁴ z + a⁴ z²`.
* `seq_ne_zero_M1` / `seq_ne_zero_M2` : START-INDEX variants of the abstract soundness theorems
  `m1_nonvanishing` / `m2_nonvanishing` of `LeeYangFixedEndInvariantCore` (shift the sequence by `n0`;
  the first `n0` terms are hypotheses to be checked directly).
* `M1CertB`, `M2CertB`, `M1CertScaledB` and the soundness theorems `*_Qboth_ne_zero`.

Only soundness is proved here; the interval checkers are in `LeeYangFixedEndBothChecker`.
-/
import SteinGate.LeeYang.LeeYangFixedEndInvariantCert

namespace SteinGate
namespace FixedEndCylinder
open Complex Matrix

/-- Start vector of the both-fixed polynomial: `diag(w) e₀₀`. -/
noncomputable def wB (a z : ℂ) : Fin 4 → ℂ :=
  Matrix.diagonal (colWeight a z) *ᵥ Pi.single 0 (1 : ℂ)

lemma Qboth_succ (a z : ℂ) (n : ℕ) : Qboth a z (n + 1) = ((T a z) ^ n *ᵥ wB a z) 0 := by
  simp only [Qboth, wB, Nat.add_sub_cancel]

lemma T_cubicB (a z : ℂ) :
    (T a z) *ᵥ ((T a z) *ᵥ ((T a z) *ᵥ wB a z)) =
      E1 a z • ((T a z) *ᵥ ((T a z) *ᵥ wB a z)) - E2 a z • ((T a z) *ᵥ wB a z)
        + E3 a z • wB a z := by
  ext i
  fin_cases i <;>
  simp [T, colWeight, colCoupling, bit0, bit1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.mul_apply, Matrix.diagonal_apply, wB, Pi.single_apply, E1, E2, E3] <;> ring

/-- The both-fixed sequence `v_n = Qboth (n+1)`. -/
noncomputable def vB (a z : ℂ) (n : ℕ) : ℂ := Qboth a z (n + 1)

lemma vB_rec (a z : ℂ) (n : ℕ) :
    vB a z (n + 3) = E1 a z * vB a z (n + 2) - E2 a z * vB a z (n + 1) + E3 a z * vB a z n := by
  have key : (T a z) ^ (n + 3) *ᵥ wB a z =
      E1 a z • ((T a z) ^ (n + 2) *ᵥ wB a z) - E2 a z • ((T a z) ^ (n + 1) *ᵥ wB a z)
        + E3 a z • ((T a z) ^ n *ᵥ wB a z) := by
    rw [T_pow_succ_mulVec a z (n + 2), T_pow_succ_mulVec a z (n + 1), T_pow_succ_mulVec a z n,
      T_pow_succ_mulVec a z (n + 1), T_pow_succ_mulVec a z n, T_pow_succ_mulVec a z n,
      T_cubicB]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have := congrFun key 0
  simp only [vB, Qboth_succ]
  rw [this]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

lemma vB_zero (a z : ℂ) : vB a z 0 = 1 := by
  simp [vB, Qboth, colWeight, bit0, bit1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.diagonal_apply, Pi.single_apply]

lemma vB_one (a z : ℂ) : vB a z 1 = 1 := by
  have : Qboth a z 2 = ((T a z) *ᵥ (Matrix.diagonal (colWeight a z) *ᵥ Pi.single 0 (1 : ℂ))) 0 := by
    simp only [Qboth]; rw [show 2 - 1 = 1 from rfl, pow_one]
  show Qboth a z 2 = 1
  rw [this]
  simp [T, colWeight, colCoupling, bit0, bit1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply]

lemma vB_two (a z : ℂ) : vB a z 2 = 1 + 2 * a ^ 4 * z + a ^ 4 * z ^ 2 := Qboth_three a z

/-! ### Start-index soundness (abstract) -/

/-- **M1 with a start index.**  If the first `n0` terms are nonzero and the ratio disc test holds for
the triple `(u n0, u (n0+1), u (n0+2))`, then `u n ≠ 0` for all `n`. -/
theorem seq_ne_zero_M1 {u : ℕ → ℂ} {E1 E2 E3 c : ℂ} {r : ℝ}
    (hu : ∀ n, u (n + 3) = E1 * u (n + 2) - E2 * u (n + 1) + E3 * u n) (n0 : ℕ)
    (hdir : ∀ k, k < n0 → u k ≠ 0)
    (h : M1Gen E1 E2 E3 (u n0) (u (n0 + 1)) (u (n0 + 2)) c r) : ∀ n, u n ≠ 0 := by
  intro n
  rcases lt_or_ge n n0 with hn | hn
  · exact hdir n hn
  · have key := M1Gen_ne_zero (u := fun m => u (n0 + m)) (fun m => by
        show u (n0 + (m + 3)) = E1 * u (n0 + (m + 2)) - E2 * u (n0 + (m + 1)) + E3 * u (n0 + m)
        have := hu (n0 + m)
        simpa [Nat.add_assoc] using this) h (n - n0)
    simpa [Nat.add_sub_of_le hn] using key

/-- **M2 with a start index.** -/
theorem seq_ne_zero_M2 {u : ℕ → ℂ} {E1 E2 E3 : ℂ}
    (hu : ∀ n, u (n + 3) = E1 * u (n + 2) - E2 * u (n + 1) + E3 * u n) (n0 : ℕ)
    (hdir : ∀ k, k < n0 → u k ≠ 0)
    {V N : Matrix (Fin 3) (Fin 3) ℂ} (hrow : ∀ j, V 0 j = 1)
    (hVN : V * N = companion E1 E2 E3 * V) {x0 : Fin 3 → ℂ}
    (hx0 : V *ᵥ x0 = ![u n0, u (n0 + 1), u (n0 + 2)]) (hN : ConeCriterion N) (hc : InCone x0) :
    ∀ n, u n ≠ 0 := by
  intro n
  rcases lt_or_ge n n0 with hn | hn
  · exact hdir n hn
  · have key := m2_nonvanishing (u := fun m => u (n0 + m)) (fun m => by
        show u (n0 + (m + 3)) = E1 * u (n0 + (m + 2)) - E2 * u (n0 + (m + 1)) + E3 * u (n0 + m)
        have := hu (n0 + m)
        simpa [Nat.add_assoc] using this) hrow hVN hx0 hN hc (n - n0)
    simpa [Nat.add_sub_of_le hn] using key

/-! ### Certificates at `(a, y)`, `z = I*y` -/

/-- M1 certificate for `v_n = Qboth (n+1)` with start index `n0`. -/
def M1CertB (a y : ℝ) (n0 : ℕ) (c : ℂ) (r : ℝ) : Prop :=
  M1Gen (E1 (a : ℂ) (I * y)) (E2 (a : ℂ) (I * y)) (E3 (a : ℂ) (I * y))
    (vB (a : ℂ) (I * y) n0) (vB (a : ℂ) (I * y) (n0 + 1)) (vB (a : ℂ) (I * y) (n0 + 2)) c r

theorem M1CertB_Qboth_ne_zero {a y : ℝ} {n0 : ℕ} {c : ℂ} {r : ℝ}
    (hdir : ∀ k, k < n0 → vB (a : ℂ) (I * y) k ≠ 0) (h : M1CertB a y n0 c r) :
    ∀ L : ℕ, 1 ≤ L → Qboth (a : ℂ) (I * y) L ≠ 0 := by
  intro L hL
  have key := seq_ne_zero_M1 (vB_rec (a : ℂ) (I * y)) n0 hdir h (L - 1)
  simpa [vB, Nat.sub_add_cancel hL] using key

/-- M2 certificate for `v_n` with start index `n0`. -/
def M2CertB (a y : ℝ) (n0 : ℕ) (V N : Matrix (Fin 3) (Fin 3) ℂ) (x0 : Fin 3 → ℂ) : Prop :=
  (∀ j, V 0 j = 1) ∧
  V * N = companion (E1 (a : ℂ) (I * y)) (E2 (a : ℂ) (I * y)) (E3 (a : ℂ) (I * y)) * V ∧
  V *ᵥ x0 = ![vB (a : ℂ) (I * y) n0, vB (a : ℂ) (I * y) (n0 + 1), vB (a : ℂ) (I * y) (n0 + 2)] ∧
  ConeCriterion N ∧ InCone x0

theorem M2CertB_Qboth_ne_zero {a y : ℝ} {n0 : ℕ} {V N : Matrix (Fin 3) (Fin 3) ℂ}
    {x0 : Fin 3 → ℂ} (hdir : ∀ k, k < n0 → vB (a : ℂ) (I * y) k ≠ 0)
    (h : M2CertB a y n0 V N x0) : ∀ L : ℕ, 1 ≤ L → Qboth (a : ℂ) (I * y) L ≠ 0 := by
  intro L hL
  obtain ⟨hrow, hVN, hx0, hN, hc⟩ := h
  have key := seq_ne_zero_M2 (vB_rec (a : ℂ) (I * y)) n0 hdir hrow hVN hx0 hN hc (L - 1)
  simpa [vB, Nat.sub_add_cancel hL] using key

/-! ### Scaled version (large `y`): `ũ_m = v_{m+1} / z^(2m)` -/

/-- `ũ_m = v_{m+1} / z^(2m)` (regular at `w = 1/z = 0`: `ũ₀ = 1`, `ũ₁ = w² + 2a⁴w + a⁴`). -/
noncomputable def uS (a z : ℂ) (m : ℕ) : ℂ := vB a z (m + 1) / z ^ (2 * m)

lemma vS_rec (a z : ℂ) (n : ℕ) :
    vB a z (n + 3 + 1) = E1 a z * vB a z (n + 2 + 1) - E2 a z * vB a z (n + 1 + 1)
      + E3 a z * vB a z (n + 1) := vB_rec a z (n + 1)

/-- Scaled M1 certificate: start index `m0` in the sequence `ũ`. -/
def M1CertScaledB (a y : ℝ) (m0 : ℕ) (c : ℂ) (r : ℝ) : Prop :=
  M1Gen (E1 (a : ℂ) (I * y) / (I * y) ^ 2) (E2 (a : ℂ) (I * y) / (I * y) ^ 4)
    (E3 (a : ℂ) (I * y) / (I * y) ^ 6)
    (uS (a : ℂ) (I * y) m0) (uS (a : ℂ) (I * y) (m0 + 1)) (uS (a : ℂ) (I * y) (m0 + 2)) c r

theorem M1CertScaledB_Qboth_ne_zero {a y : ℝ} (hy : y ≠ 0) {m0 : ℕ} {c : ℂ} {r : ℝ}
    (hdir : ∀ m, m < m0 → vB (a : ℂ) (I * y) (m + 1) ≠ 0) (h : M1CertScaledB a y m0 c r) :
    ∀ L : ℕ, 1 ≤ L → Qboth (a : ℂ) (I * y) L ≠ 0 := by
  intro L hL
  have hz : (I * (y : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hy)
  set z : ℂ := I * y with hzdef
  have hrec : ∀ n, uS (a : ℂ) z (n + 3) = E1 (a : ℂ) z / z ^ 2 * uS (a : ℂ) z (n + 2)
      - E2 (a : ℂ) z / z ^ 4 * uS (a : ℂ) z (n + 1) + E3 (a : ℂ) z / z ^ 6 * uS (a : ℂ) z n :=
    fun n => scaled_rec (u := fun m => vB (a : ℂ) z (m + 1)) hz (vS_rec (a : ℂ) z) n
  have hd : ∀ k, k < m0 → uS (a : ℂ) z k ≠ 0 := fun k hk =>
    (scaled_ne_zero_iff hz _ k).mpr (hdir k hk)
  have key := seq_ne_zero_M1 hrec m0 hd h
  rcases Nat.exists_eq_add_of_le' hL with ⟨k, rfl⟩
  rcases k with _ | k
  · have : Qboth (a : ℂ) z 1 = 1 := vB_zero (a : ℂ) z
    rw [show 0 + 1 = 1 from rfl, this]; exact one_ne_zero
  · have := (scaled_ne_zero_iff hz (vB (a : ℂ) z (k + 1)) k).mp (key k)
    simpa [vB] using this

end FixedEndCylinder
end SteinGate
