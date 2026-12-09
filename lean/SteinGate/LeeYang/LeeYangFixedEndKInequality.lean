/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Leading-mode dominance with `K < 1` above `a_c*` (CONDITIONAL reduction)

The `K < 1` target for the left-fixed 2×L cylinder: for every real `a ∈ (a_c*, 1]` and real `y`, the
sequence `n ↦ Qleft a (I*y) (n+1)` is a three-term exponential sum `c₁λ₁ⁿ + c₂λ₂ⁿ + c₃λ₃ⁿ` with
`|λ₂|, |λ₃| ≤ |λ₁|`, `λ₁ ≠ 0`, `c₁ ≠ 0` and `|c₂| + |c₃| < |c₁|`.

## What is and is not proved here

* `octic`, `IsACritical`: the definition of `a_c*` (the root in `(0,1)` of the octic in `s = a²`).
* `LeadingDominanceAbove a0`: a **hypothesis** (a `Prop`), NOT proved in Lean.  It has been verified
  by a computer-assisted proof (ball arithmetic, `docs/notes_agent_K_inequality/`), which is not
  formalized.
* `Qleft_ne_zero_of_leadingDominance` (proved, no `sorry`): the hypothesis implies
  `Qleft a (I*y) L ≠ 0` for every `L ≥ 1`, every `a ∈ (a0, 1]`, every real `y`.
-/
import SteinGate.LeeYang.LeeYangFixedEndCylinder

namespace SteinGate

open Complex Matrix

namespace FixedEndCylinder

/-- The octic in `s = a²` whose root in `(0,1)` is `a_c*²`. -/
def octic (s : ℝ) : ℝ :=
  s ^ 8 + 2 * s ^ 7 - 2 * s ^ 6 + 26 * s ^ 5 - 48 * s ^ 4 + 30 * s ^ 3 - 2 * s ^ 2 - 2 * s - 1

/-- `a` is the critical coupling `a_c* ≈ 0.86378505668702...`: the (unique) `a ∈ (0,1)` with
`octic (a²) = 0`. -/
def IsACritical (a : ℝ) : Prop := 0 < a ∧ a < 1 ∧ octic (a ^ 2) = 0

/-- **Hypothesis (NOT proved in Lean).**  Strict leading-mode dominance above `a0`. -/
def LeadingDominanceAbove (a0 : ℝ) : Prop :=
  ∀ a : ℝ, a0 < a → a ≤ 1 → ∀ y : ℝ,
    ∃ c1 c2 c3 l1 l2 l3 : ℂ,
      (∀ n : ℕ, Qleft a (I * y) (n + 1) = c1 * l1 ^ n + c2 * l2 ^ n + c3 * l3 ^ n) ∧
      c1 ≠ 0 ∧ l1 ≠ 0 ∧ ‖l2‖ ≤ ‖l1‖ ∧ ‖l3‖ ≤ ‖l1‖ ∧ ‖c2‖ + ‖c3‖ < ‖c1‖

/-- Under `LeadingDominanceAbove a0`, `Qleft a (I*y) L ≠ 0` for all `L ≥ 1` (the abstract
three-term lemma with `ρ = 1`, `K = (‖c2‖+‖c3‖)/‖c1‖ < 1`). -/
theorem Qleft_ne_zero_of_leadingDominance {a0 : ℝ} (hD : LeadingDominanceAbove a0)
    {L : ℕ} (hL : 1 ≤ L) :
    ∀ a : ℝ, a0 < a → a ≤ 1 → ∀ y : ℝ, Qleft a (I * y) L ≠ 0 := by
  intro a ha0 ha1 y
  obtain ⟨c1, c2, c3, l1, l2, l3, hseq, hc1, hl1, h2, h3, hc⟩ := hD a ha0 ha1 y
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [hseq]
  have hpos : 0 < ‖c1‖ := norm_pos_iff.2 hc1
  refine three_term_ne_zero (ρ := 1) (K := (‖c2‖ + ‖c3‖) / ‖c1‖) (n := n)
    (by simpa using h2) (by simpa using h3) ?_ hc1 hl1 (by norm_num) ?_
  · rw [div_mul_cancel₀ _ hpos.ne']
  · rw [one_pow, mul_one, div_lt_one hpos]; exact hc

end FixedEndCylinder

end SteinGate
