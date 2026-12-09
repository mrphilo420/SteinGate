/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Two-mode family, part 2: the Lagrange three-mode formula

Item (d).  If `q : ℕ → ℂ` satisfies `q (n+3) = e1 q (n+2) - e2 q (n+1) + e3 q n` and the cubic
`Y^3 - e1 Y^2 + e2 Y - e3` has three distinct roots `a b c`, then
`q n = C_a a^n + C_b b^n + C_c c^n` with `C_a = A(a) / ((a-b)(a-c))` (and `(a-b)(a-c) = P'(a)`,
see `cubicDeriv_of_roots`), `A(X) = q0 X^2 + (q1 - e1 q0) X + (q2 - e1 q1 + e2 q0)`.

No `sorry`, no `native_decide`.
-/
import SteinGate.LeeYang.LeeYangFixedEndTwoModeFamilyRoot

namespace SteinGate
namespace FixedEndCylinder
namespace TwoModeFamily

/-- The Lagrange numerator `A(X) = q0 X^2 + (q1 - e1 q0) X + (q2 - e1 q1 + e2 q0)`. -/
def lagA (e1 e2 q0 q1 q2 X : ℂ) : ℂ :=
  q0 * X ^ 2 + (q1 - e1 * q0) * X + (q2 - e1 * q1 + e2 * q0)

/-- The Lagrange coefficient of the mode `a` among the modes `a, b, c`:
`A(a) / ((a - b) (a - c)) = A(a) / P'(a)`. -/
noncomputable def lagC (e1 e2 q0 q1 q2 a b c : ℂ) : ℂ :=
  lagA e1 e2 q0 q1 q2 a / ((a - b) * (a - c))

/-- Each root generates a solution of the recurrence. -/
theorem pow_rec_of_cubic {e1 e2 e3 x : ℂ} (hx : cubic e1 e2 e3 x = 0) (n : ℕ) :
    x ^ (n + 3) = e1 * x ^ (n + 2) - e2 * x ^ (n + 1) + e3 * x ^ n := by
  unfold cubic at hx
  linear_combination x ^ n * hx

/-- **(d) Lagrange three-mode formula.** -/
theorem three_mode_formula {q : ℕ → ℂ} {e1 e2 e3 a b c : ℂ}
    (hrec : ∀ n, q (n + 3) = e1 * q (n + 2) - e2 * q (n + 1) + e3 * q n)
    (ha : cubic e1 e2 e3 a = 0) (hb : cubic e1 e2 e3 b = 0) (hc : cubic e1 e2 e3 c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (n : ℕ) :
    q n = lagC e1 e2 (q 0) (q 1) (q 2) a b c * a ^ n
        + lagC e1 e2 (q 0) (q 1) (q 2) b a c * b ^ n
        + lagC e1 e2 (q 0) (q 1) (q 2) c a b * c ^ n := by
  obtain ⟨h1, h2, h3⟩ := cubic_vieta ha hb hc hab hac hbc
  set s : ℕ → ℂ := fun n =>
    lagC e1 e2 (q 0) (q 1) (q 2) a b c * a ^ n
      + lagC e1 e2 (q 0) (q 1) (q 2) b a c * b ^ n
      + lagC e1 e2 (q 0) (q 1) (q 2) c a b * c ^ n with hs
  have srec : ∀ n, s (n + 3) = e1 * s (n + 2) - e2 * s (n + 1) + e3 * s n := by
    intro n
    simp only [hs]
    linear_combination (lagC e1 e2 (q 0) (q 1) (q 2) a b c) * pow_rec_of_cubic ha n
      + (lagC e1 e2 (q 0) (q 1) (q 2) b a c) * pow_rec_of_cubic hb n
      + (lagC e1 e2 (q 0) (q 1) (q 2) c a b) * pow_rec_of_cubic hc n
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have hac' : a - c ≠ 0 := sub_ne_zero.2 hac
  have hbc' : b - c ≠ 0 := sub_ne_zero.2 hbc
  have hba' : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hca' : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have hcb' : c - b ≠ 0 := sub_ne_zero.2 hbc.symm
  have s0 : s 0 = q 0 := by
    simp only [hs, lagC, lagA, pow_zero, mul_one]
    rw [h1, h2]
    field_simp
    ring
  have s1 : s 1 = q 1 := by
    simp only [hs, lagC, lagA, pow_one]
    rw [h1, h2]
    field_simp
    ring
  have s2 : s 2 = q 2 := by
    simp only [hs, lagC, lagA]
    rw [h1, h2]
    field_simp
    ring
  have key : ∀ n, q n = s n ∧ q (n + 1) = s (n + 1) ∧ q (n + 2) = s (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨s0.symm, s1.symm, s2.symm⟩
    | succ m ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      refine ⟨i1, i2, ?_⟩
      have e : q (m + 1 + 2) = q (m + 3) := rfl
      have e' : s (m + 1 + 2) = s (m + 3) := rfl
      rw [e, e', hrec m, srec m, i0, i1, i2]
  exact (key n).1

end TwoModeFamily
end FixedEndCylinder
end SteinGate
