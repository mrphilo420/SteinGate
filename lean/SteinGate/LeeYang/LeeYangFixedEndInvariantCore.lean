/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Invariant-set soundness tests for an order-3 complex recurrence

Abstract (model-independent) soundness theorems behind the global-cover certificate of
paper 19 (`docs/notes_agent_K_independent/kindep.py`):

* `m1_nonvanishing` (test M1, ratio disc): an invariant closed disc `D(c,r)`, `0 ∉ D`, for the ratio
  recurrence `p_{n+2} = E1 - E2/p_{n+1} + E3/(p_n p_{n+1})`, containing the first two ratios,
  forces `u_n ≠ 0` for all `n`.  `m1_transition_of_norm` turns the infinite quantification
  "for all `p q ∈ D`" into one explicit real inequality.
* `m2_nonvanishing` (test M2, cone): `V N = M V` with `V` having first row `(1,1,1)`, the
  column-sum criterion for the cone `|x₁| > |x₂| + |x₃|` and the initial vector in the cone.
* `scaled_rec`: rescaling `ũ_n = u_n / z^(2n)`.

Nothing here refers to the transfer matrix; the instantiation is in
`LeeYangFixedEndInvariantCert`.
-/
import Mathlib

namespace SteinGate
namespace FixedEndCylinder
open Complex Matrix

section M1

/-- The ratio map `(p,q) ↦ E1 - E2/p + E3/(q p)`. -/
noncomputable def ratioMap (E1 E2 E3 p q : ℂ) : ℂ := E1 - E2 / p + E3 / (q * p)

lemma inv_sub_norm_le {p c : ℂ} {m : ℝ} (hm : 0 < m) (hp : m ≤ ‖p‖) (hc : 0 < ‖c‖) :
    ‖p⁻¹ - c⁻¹‖ ≤ ‖c - p‖ / (m * ‖c‖) := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm hp)
  have hc0 : c ≠ 0 := norm_pos_iff.mp hc
  have : p⁻¹ - c⁻¹ = (c - p) / (p * c) := by field_simp
  rw [this, norm_div, norm_mul]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right hp hc.le

/-- Constants of the transition test, `s = ‖c‖`, `m = s - r`. -/
noncomputable def alphaC (E2 E3 : ℂ) (s r : ℝ) : ℝ :=
  ‖E2‖ / (s * (s - r)) + ‖E3‖ / ((s - r) ^ 2 * s)
noncomputable def betaC (E3 : ℂ) (s r : ℝ) : ℝ := ‖E3‖ / ((s - r) * s ^ 2)

/-- Lipschitz estimate of the ratio map on the disc around `c`. -/
lemma ratioMap_sub_le {E1 E2 E3 c p q : ℂ} {r : ℝ} (hr : 0 ≤ r) (hrc : r < ‖c‖)
    (hp : ‖p - c‖ ≤ r) (hq : ‖q - c‖ ≤ r) :
    ‖ratioMap E1 E2 E3 p q - ratioMap E1 E2 E3 c c‖ ≤
      (alphaC E2 E3 ‖c‖ r + betaC E3 ‖c‖ r) * r := by
  set s := ‖c‖ with hs
  have hm : 0 < s - r := by linarith
  have hs0 : 0 < s := lt_of_le_of_lt hr hrc
  have hpn : s - r ≤ ‖p‖ := by
    have := norm_sub_norm_le c p
    rw [norm_sub_rev] at this; linarith
  have hqn : s - r ≤ ‖q‖ := by
    have := norm_sub_norm_le c q
    rw [norm_sub_rev] at this; linarith
  have hcp : ‖c - p‖ ≤ r := by rw [norm_sub_rev]; exact hp
  have hcq : ‖c - q‖ ≤ r := by rw [norm_sub_rev]; exact hq
  have h1 : ‖p⁻¹ - c⁻¹‖ ≤ r / ((s - r) * s) :=
    (inv_sub_norm_le hm hpn hs0).trans
      (div_le_div_of_nonneg_right hcp (by positivity))
  have h2 : ‖q⁻¹ - c⁻¹‖ ≤ r / ((s - r) * s) :=
    (inv_sub_norm_le hm hqn hs0).trans
      (div_le_div_of_nonneg_right hcq (by positivity))
  have hp0 : p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm hpn)
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm hqn)
  have hc0 : c ≠ 0 := norm_pos_iff.mp hs0
  have key : ratioMap E1 E2 E3 p q - ratioMap E1 E2 E3 c c =
      -E2 * (p⁻¹ - c⁻¹) + E3 * (q⁻¹ * (p⁻¹ - c⁻¹) + c⁻¹ * (q⁻¹ - c⁻¹)) := by
    unfold ratioMap; field_simp; ring
  rw [key]
  have hqi : ‖q⁻¹‖ ≤ 1 / (s - r) := by
    rw [norm_inv, one_div]; exact inv_anti₀ hm hqn
  have hci : ‖c⁻¹‖ ≤ 1 / s := by rw [norm_inv, one_div]
  have t1 : ‖-E2 * (p⁻¹ - c⁻¹)‖ ≤ ‖E2‖ / (s * (s - r)) * r := by
    rw [norm_mul, norm_neg]
    calc ‖E2‖ * ‖p⁻¹ - c⁻¹‖ ≤ ‖E2‖ * (r / ((s - r) * s)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖E2‖ / (s * (s - r)) * r := by field_simp
  have t2 : ‖q⁻¹ * (p⁻¹ - c⁻¹)‖ ≤ 1 / (s - r) * (r / ((s - r) * s)) := by
    rw [norm_mul]
    exact mul_le_mul hqi h1 (norm_nonneg _) (by positivity)
  have t3 : ‖c⁻¹ * (q⁻¹ - c⁻¹)‖ ≤ 1 / s * (r / ((s - r) * s)) := by
    rw [norm_mul]
    exact mul_le_mul hci h2 (norm_nonneg _) (by positivity)
  have t4 : ‖E3 * (q⁻¹ * (p⁻¹ - c⁻¹) + c⁻¹ * (q⁻¹ - c⁻¹))‖ ≤
      (‖E3‖ / ((s - r) ^ 2 * s) + ‖E3‖ / ((s - r) * s ^ 2)) * r := by
    rw [norm_mul]
    calc ‖E3‖ * ‖q⁻¹ * (p⁻¹ - c⁻¹) + c⁻¹ * (q⁻¹ - c⁻¹)‖
        ≤ ‖E3‖ * (1 / (s - r) * (r / ((s - r) * s)) + 1 / s * (r / ((s - r) * s))) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add t2 t3)) (norm_nonneg _)
      _ = _ := by field_simp
  calc _ ≤ ‖-E2 * (p⁻¹ - c⁻¹)‖ + ‖E3 * (q⁻¹ * (p⁻¹ - c⁻¹) + c⁻¹ * (q⁻¹ - c⁻¹))‖ :=
        norm_add_le _ _
    _ ≤ _ := by
      unfold alphaC betaC
      nlinarith [t1, t4]

/-- The explicit, checkable transition inequality of M1:
`‖c - φ(c,c)‖ + (α+β) r ≤ r` implies `φ(D × D) ⊆ D`. -/
theorem m1_transition_of_norm {E1 E2 E3 c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hrc : r < ‖c‖)
    (h : ‖c - ratioMap E1 E2 E3 c c‖ + (alphaC E2 E3 ‖c‖ r + betaC E3 ‖c‖ r) * r ≤ r) :
    ∀ p q : ℂ, ‖p - c‖ ≤ r → ‖q - c‖ ≤ r → ‖ratioMap E1 E2 E3 p q - c‖ ≤ r := by
  intro p q hp hq
  have h1 := ratioMap_sub_le (E1 := E1) (E2 := E2) (E3 := E3) hr hrc hp hq
  calc ‖ratioMap E1 E2 E3 p q - c‖
      = ‖(ratioMap E1 E2 E3 p q - ratioMap E1 E2 E3 c c) + (ratioMap E1 E2 E3 c c - c)‖ := by
        congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (alphaC E2 E3 ‖c‖ r + betaC E3 ‖c‖ r) * r + ‖c - ratioMap E1 E2 E3 c c‖ := by
        rw [norm_sub_rev (ratioMap E1 E2 E3 c c) c]; linarith
    _ ≤ r := by linarith

/-- **M1 (ratio-disc test), abstract soundness.** -/
theorem m1_nonvanishing {u : ℕ → ℂ} {E1 E2 E3 c : ℂ} {r : ℝ}
    (hu : ∀ n, u (n + 3) = E1 * u (n + 2) - E2 * u (n + 1) + E3 * u n)
    (hrc : r < ‖c‖)
    (hu0 : u 0 ≠ 0) (hp0 : ‖u 1 / u 0 - c‖ ≤ r) (hp1 : ‖u 2 / u 1 - c‖ ≤ r)
    (htr : ∀ p q : ℂ, ‖p - c‖ ≤ r → ‖q - c‖ ≤ r → ‖ratioMap E1 E2 E3 p q - c‖ ≤ r) :
    ∀ n, u n ≠ 0 := by
  have nz : ∀ p : ℂ, ‖p - c‖ ≤ r → p ≠ 0 := by
    intro p hp h0
    rw [h0, zero_sub, norm_neg] at hp
    linarith
  have hu1 : u 1 ≠ 0 := by
    intro h; apply nz _ hp0; rw [h]; simp
  have inv : ∀ n, u n ≠ 0 ∧ u (n + 1) ≠ 0 ∧ ‖u (n + 1) / u n - c‖ ≤ r ∧
      ‖u (n + 2) / u (n + 1) - c‖ ≤ r := by
    intro n
    induction n with
    | zero => exact ⟨hu0, hu1, hp0, hp1⟩
    | succ k ih =>
      obtain ⟨a0, a1, b0, b1⟩ := ih
      have a2 : u (k + 2) ≠ 0 := by
        intro h; apply nz _ b1; rw [h]; simp
      refine ⟨a1, a2, b1, ?_⟩
      have := htr _ _ b1 b0
      have e : u (k + 3) / u (k + 2) =
          ratioMap E1 E2 E3 (u (k + 2) / u (k + 1)) (u (k + 1) / u k) := by
        rw [hu k]; unfold ratioMap; field_simp
      show ‖u (k + 3) / u (k + 2) - c‖ ≤ r
      rw [e]; exact this
  exact fun n => (inv n).1

/-- M1 with the explicit transition inequality. -/
theorem m1_nonvanishing_of_norm {u : ℕ → ℂ} {E1 E2 E3 c : ℂ} {r : ℝ}
    (hu : ∀ n, u (n + 3) = E1 * u (n + 2) - E2 * u (n + 1) + E3 * u n)
    (hr : 0 ≤ r) (hrc : r < ‖c‖)
    (hu0 : u 0 ≠ 0) (hp0 : ‖u 1 / u 0 - c‖ ≤ r) (hp1 : ‖u 2 / u 1 - c‖ ≤ r)
    (h : ‖c - ratioMap E1 E2 E3 c c‖ + (alphaC E2 E3 ‖c‖ r + betaC E3 ‖c‖ r) * r ≤ r) :
    ∀ n, u n ≠ 0 :=
  m1_nonvanishing hu hrc hu0 hp0 hp1 (m1_transition_of_norm hr hrc h)

end M1

section Scaling

/-- Rescaling lemma: `ũ_n = u_n / z^(2n)` satisfies the recurrence with
coefficients `E1/z²`, `E2/z⁴`, `E3/z⁶`. -/
lemma scaled_rec {u : ℕ → ℂ} {E1 E2 E3 z : ℂ} (hz : z ≠ 0)
    (hu : ∀ n, u (n + 3) = E1 * u (n + 2) - E2 * u (n + 1) + E3 * u n) (n : ℕ) :
    u (n + 3) / z ^ (2 * (n + 3)) =
      E1 / z ^ 2 * (u (n + 2) / z ^ (2 * (n + 2))) - E2 / z ^ 4 * (u (n + 1) / z ^ (2 * (n + 1)))
        + E3 / z ^ 6 * (u n / z ^ (2 * n)) := by
  rw [hu n]
  have e1 : z ^ (2 * (n + 3)) = z ^ (2 * n) * z ^ 6 := by rw [← pow_add]; ring_nf
  have e2 : z ^ (2 * (n + 2)) = z ^ (2 * n) * z ^ 4 := by rw [← pow_add]; ring_nf
  have e3 : z ^ (2 * (n + 1)) = z ^ (2 * n) * z ^ 2 := by rw [← pow_add]; ring_nf
  rw [e1, e2, e3]
  field_simp

lemma scaled_ne_zero_iff {z : ℂ} (hz : z ≠ 0) (x : ℂ) (n : ℕ) :
    x / z ^ (2 * n) ≠ 0 ↔ x ≠ 0 := by
  simp [hz]

end Scaling

section M2

/-- Companion matrix of `u_{n+3} = E1 u_{n+2} - E2 u_{n+1} + E3 u_n`. -/
def companion (E1 E2 E3 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; E3, -E2, E1]

/-- Column-sum criterion for invariance of the cone `{|x₀| > |x₁| + |x₂|}` under `N`. -/
def ConeCriterion (N : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  0 < ‖N 0 0‖ - ‖N 1 0‖ - ‖N 2 0‖ ∧
  ‖N 0 1‖ + ‖N 1 1‖ + ‖N 2 1‖ ≤ ‖N 0 0‖ - ‖N 1 0‖ - ‖N 2 0‖ ∧
  ‖N 0 2‖ + ‖N 1 2‖ + ‖N 2 2‖ ≤ ‖N 0 0‖ - ‖N 1 0‖ - ‖N 2 0‖

def InCone (x : Fin 3 → ℂ) : Prop := ‖x 1‖ + ‖x 2‖ < ‖x 0‖

lemma aux_norm (a p q : ℂ) : ‖a‖ ≤ ‖a + p + q‖ + ‖p‖ + ‖q‖ := by
  have e : a = a + p + q - p - q := by ring
  have h1 := norm_sub_le (a + p + q - p) q
  have h2 := norm_sub_le (a + p + q) p
  calc ‖a‖ = ‖a + p + q - p - q‖ := by rw [← e]
    _ ≤ _ := by linarith

lemma cone_invariant {N : Matrix (Fin 3) (Fin 3) ℂ} (hN : ConeCriterion N) {x : Fin 3 → ℂ}
    (hx : InCone x) : InCone (N *ᵥ x) := by
  obtain ⟨hg, h1, h2⟩ := hN
  unfold InCone at *
  have e : ∀ i, (N *ᵥ x) i = N i 0 * x 0 + N i 1 * x 1 + N i 2 * x 2 := by
    intro i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [e 0, e 1, e 2]
  have up : ∀ i, ‖N i 0 * x 0 + N i 1 * x 1 + N i 2 * x 2‖ ≤
      ‖N i 0‖ * ‖x 0‖ + ‖N i 1‖ * ‖x 1‖ + ‖N i 2‖ * ‖x 2‖ := by
    intro i
    have h1 := norm_add_le (N i 0 * x 0 + N i 1 * x 1) (N i 2 * x 2)
    have h2 := norm_add_le (N i 0 * x 0) (N i 1 * x 1)
    simp only [norm_mul] at h1 h2 ⊢
    linarith
  have lo : ‖N 0 0‖ * ‖x 0‖ - ‖N 0 1‖ * ‖x 1‖ - ‖N 0 2‖ * ‖x 2‖ ≤
      ‖N 0 0 * x 0 + N 0 1 * x 1 + N 0 2 * x 2‖ := by
    have h := aux_norm (N 0 0 * x 0) (N 0 1 * x 1) (N 0 2 * x 2)
    simp only [norm_mul] at h ⊢
    linarith
  have u1 := up 1
  have u2 := up 2
  have n0 := norm_nonneg (x 0)
  have n1 := norm_nonneg (x 1)
  have n2 := norm_nonneg (x 2)
  nlinarith [mul_le_mul_of_nonneg_right h1 n1, mul_le_mul_of_nonneg_right h2 n2,
    mul_pos hg (show 0 < ‖x 0‖ - ‖x 1‖ - ‖x 2‖ by linarith)]

/-- **M2 (cone test), abstract soundness.**  `V N = M V`, `V` has first row `(1,1,1)`, the
initial state `(u₀,u₁,u₂) = V x₀`, `N` satisfies the column-sum criterion and `x₀` is in the cone. -/
theorem m2_nonvanishing {u : ℕ → ℂ} {E1 E2 E3 : ℂ}
    (hu : ∀ n, u (n + 3) = E1 * u (n + 2) - E2 * u (n + 1) + E3 * u n)
    {V N : Matrix (Fin 3) (Fin 3) ℂ} (hrow : ∀ j, V 0 j = 1)
    (hVN : V * N = companion E1 E2 E3 * V) {x0 : Fin 3 → ℂ}
    (hx0 : V *ᵥ x0 = ![u 0, u 1, u 2]) (hN : ConeCriterion N) (hc : InCone x0) :
    ∀ n, u n ≠ 0 := by
  have state : ∀ n, V *ᵥ ((N ^ n) *ᵥ x0) = ![u n, u (n + 1), u (n + 2)] := by
    intro n
    induction n with
    | zero => simpa using hx0
    | succ k ih =>
      have e : V *ᵥ ((N ^ (k + 1)) *ᵥ x0) = companion E1 E2 E3 *ᵥ (V *ᵥ ((N ^ k) *ᵥ x0)) := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M *ᵥ ((N ^ k) *ᵥ x0)) hVN
        simp only [← Matrix.mulVec_mulVec] at h
        exact h
      rw [e, ih]
      ext i
      fin_cases i <;>
        simp [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu k] <;> ring
  have cone : ∀ n, InCone ((N ^ n) *ᵥ x0) := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact cone_invariant hN ih
  intro n
  have h0 := congrFun (state n) 0
  have hs : u n = ((N ^ n) *ᵥ x0) 0 + ((N ^ n) *ᵥ x0) 1 + ((N ^ n) *ᵥ x0) 2 := by
    have : (V *ᵥ ((N ^ n) *ᵥ x0)) 0 = u n := by simpa using h0
    rw [← this]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hrow]
  have hcn := cone n
  unfold InCone at hcn
  intro h
  rw [hs] at h
  set y := (N ^ n) *ᵥ x0
  have : y 0 = -(y 1 + y 2) := by linear_combination h
  have h2 : ‖y 0‖ ≤ ‖y 1‖ + ‖y 2‖ := by
    rw [this, norm_neg]; exact norm_add_le _ _
  linarith

end M2

end FixedEndCylinder
end SteinGate
