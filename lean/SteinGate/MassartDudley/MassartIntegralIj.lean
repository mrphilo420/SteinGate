/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Dudley eq. (1.107): the staircase-simplex integral `I_j` in closed form

R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), §1.5, Proposition 1.35 (printed
pp. 42-43, read directly from the source PDF), defines the nested iterated integral (eq. 1.105)

```
  I_j(ε) = ∫_0^ε dx_1 ∫_{x_1}^{ε+1/n} dx_2 ⋯ ∫_{x_{j-1}}^{ε+(j-1)/n} dx_j
```

and claims (eq. 1.107) that `I_j(ε) = ε·(j/n + ε)^{j-1} / j!`.

**Encoding.** Rather than formalize the full `j`-fold iterated integral with variable limits, we
take Dudley's own change-of-variables recursion as the DEFINITION. His substitution
`ξ_i = x_i − x_1` (with `δ := ε − x_1 + 1/n`) turns the inner `(j−1)`-fold integral into
`I_{j-1}(δ)`, i.e.
```
  I_0(ε) = 1,     I_{j+1}(ε) = ∫_0^ε I_j(ε − x + 1/n) dx.
```
This reproduces `I_1(ε) = ε`, `I_2(ε) = ε²/2 + ε/n`, `I_3(ε) = ε³/6 + ε²/n + 3ε/(2n²)`, … The
closed form (1.107) then follows by a single-variable induction: each step is one interval
integral closed by the fundamental theorem of calculus with an explicit polynomial
antiderivative — no multivariable change of variables, no order-statistics density theory (which
Mathlib entirely lacks).

**Pre-verification.** The whole argument was cross-checked by a fresh-context `/math-olympiad`
adversarial pass (4/4 CONFIRMED, no dissent) BEFORE this formalization: `I_1, I_2, I_3` match by
direct computation, the boundary "junk" terms `(j/n)^j` cancel exactly, and `ε ≥ 0`, `n > 0`
alone suffice (no `ε ≤ 1 − (j−1)/n` is needed — the identity is a pure polynomial in `ε`).

**The inductive-step antiderivative.** With `A := (j+2)/n + ε` and `w(x) := A − x`, the step's
integrand `(ε − x + 1/n)·((j+2)/n + ε − x)^j = w^{j+1} − ((j+1)/n)·w^j` has antiderivative
`G(x) = −w^{j+2}/(j+2) + (1/n)·w^{j+1}`, and `G(ε) − G(0) = ε·A^{j+1}/(j+2)` (the `w=(j+2)/n`
endpoint's terms cancel to `0`).
-/
import Mathlib

namespace SteinGate

open Real Set intervalIntegral

/-- Dudley's staircase-simplex integral `I_j(ε)` (eq. 1.105), encoded via the
change-of-variables recursion `I_{j+1}(ε) = ∫_0^ε I_j(ε − x + 1/n) dx`, with `I_0 := 1`. -/
noncomputable def massartI (n : ℕ) : ℕ → ℝ → ℝ
  | 0,       _ => 1
  | (j + 1), ε => ∫ x in (0 : ℝ)..ε, massartI n j (ε - x + 1 / (n : ℝ))

@[simp] theorem massartI_zero (n : ℕ) (ε : ℝ) : massartI n 0 ε = 1 := rfl

theorem massartI_succ (n : ℕ) (j : ℕ) (ε : ℝ) :
    massartI n (j + 1) ε = ∫ x in (0 : ℝ)..ε, massartI n j (ε - x + 1 / (n : ℝ)) := rfl

/-- `I_1(ε) = ε`: the base of the closed form. -/
theorem massartI_one (n : ℕ) (ε : ℝ) : massartI n 1 ε = ε := by
  rw [massartI_succ]
  simp

/-- **The shifted-power interval integral** `∫_0^ε (A − x)^k dx = (A^{k+1} − (A−ε)^{k+1})/(k+1)`,
obtained by the reflection `x ↦ A − x` (`integral_comp_sub_left`) and `integral_pow`. This is the
one calculus fact the inductive step needs — no `HasDerivAt` bookkeeping. -/
theorem integral_sub_pow (A : ℝ) (k : ℕ) (a b : ℝ) :
    (∫ x in a..b, (A - x) ^ k) = ((A - a) ^ (k + 1) - (A - b) ^ (k + 1)) / ((k : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ k) A, integral_pow]

/-! ## The closed form (Dudley eq. 1.107)

`I_{j+1}(ε) = ε·((j+1)/n + ε)^j / (j+1)!` for all `ε ≥ 0`, by induction on `j`. (Indexing by
`j+1` rather than `j` avoids the truncated `ℕ`-subtraction `j - 1` in the exponent.) -/

/-- Continuity/integrability helper: `x ↦ (A - x)^k` is interval-integrable on any `a..b`. -/
private theorem intervalIntegrable_sub_pow (A : ℝ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => (A - x) ^ k) MeasureTheory.volume a b :=
  (Continuous.intervalIntegrable (by fun_prop) a b)

/-- **Dudley eq. (1.107).** With `massartI` defined by the change-of-variables recursion, the
staircase-simplex integral has the closed form `I_{j+1}(ε) = ε·((j+1)/n + ε)^j / (j+1)!`. -/
theorem massartI_closed (n : ℕ) (hn : 0 < n) :
    ∀ (j : ℕ) (ε : ℝ), 0 ≤ ε →
      massartI n (j + 1) ε
        = ε * (((j : ℝ) + 1) / n + ε) ^ j / (Nat.factorial (j + 1) : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  intro j
  induction j with
  | zero =>
      intro ε _hε
      rw [massartI_one]
      simp
  | succ k ih =>
      intro ε hε
      have hnn : (n : ℝ) ≠ 0 := hnR.ne'
      -- Normalize the `↑(k+1) + 1` cast to `↑k + 2` FIRST (via `push_cast`, not `show` —
      -- `↑(k+1)+1` and `↑k+2` are propositionally but not definitionally equal for `ℝ`, since
      -- `2 : ℝ` is an `OfNat` numeral, not `1+1`), so the subsequent `set A := (k+2)/n + ε`
      -- actually matches the goal's power base syntactically.
      have hgoal_eq : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
      simp only [Nat.cast_add, Nat.cast_one, hgoal_eq]
      -- Abbreviations `A := (k+2)/n + ε` and `B := (k+2)/n`, kept as OPAQUE atoms so no `n⁻¹`
      -- ever enters a `^k` power base (which would block `ring`'s junk-term cancellation).
      set A : ℝ := ((k : ℝ) + 2) / n + ε with hA
      set B : ℝ := ((k : ℝ) + 2) / n with hB
      -- Sever `A`/`B` from their `let`-definitions (`clear_value`) so `field_simp`/`ring`
      -- downstream can never silently unfold them back into `n⁻¹`-laden expressions inside a
      -- `^k` power base — the single biggest gotcha in this proof.
      clear_value A B
      -- Step 1: unfold the recursion and rewrite the integrand via the induction hypothesis.
      rw [massartI_succ]
      have hcongr : (∫ x in (0:ℝ)..ε, massartI n (k + 1) (ε - x + 1 / (n : ℝ)))
          = ∫ x in (0:ℝ)..ε,
              ((A - x) ^ (k + 1) - (((k : ℝ) + 1) / n) * (A - x) ^ k)
                / (Nat.factorial (k + 1) : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        -- On `uIcc 0 ε = [0, ε]`, `δ := ε - x + 1/n ≥ 1/n > 0`, so `ih` applies.
        rw [Set.uIcc_of_le hε] at hx
        have hδ : (0 : ℝ) ≤ ε - x + 1 / (n : ℝ) := by
          have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
          have hxle : x ≤ ε := hx.2
          linarith
        rw [ih (ε - x + 1 / (n : ℝ)) hδ]
        -- Rewrite the closed-form integrand into the `A - x` polynomial shape.
        have hbase : ((k : ℝ) + 1) / n + (ε - x + 1 / (n : ℝ)) = A - x := by
          rw [hA, hB]; field_simp; ring
        rw [hbase]
        -- `δ = (ε - x + 1/n) = (A - x) - (k+1)/n`, and the target integrand is
        -- `((A-x)^{k+1} - ((k+1)/n)(A-x)^k)/(k+1)!`.
        have hδeq : ε - x + 1 / (n : ℝ) = (A - x) - ((k : ℝ) + 1) / n := by
          rw [hA, hB]; field_simp; ring
        rw [hδeq]
        rw [sub_mul, pow_succ]
        ring
      rw [hcongr]
      -- Step 2: pull out the constant `1/(k+1)!` and split the integral.
      rw [intervalIntegral.integral_div,
          intervalIntegral.integral_sub
            (intervalIntegrable_sub_pow A (k + 1) 0 ε)
            ((intervalIntegrable_sub_pow A k 0 ε).const_mul _),
          intervalIntegral.integral_const_mul,
          integral_sub_pow A (k + 1) 0 ε, integral_sub_pow A k 0 ε]
      -- Step 3: the algebra. `A - 0 = A`, `A - ε = B`; substitute the two relations
      -- `A - B = ε` and `n·B = k+2` to make the goal a pure `ring` identity (the `B`-power
      -- junk cancels formally once `n·B = k+2` is in play).
      have hAmε : A - ε = B := by rw [hA, hB]; ring
      have hA0 : A - 0 = A := by ring
      rw [hAmε, hA0]
      have hAB : A - B = ε := by rw [hA, hB]; ring
      have hnB : (n : ℝ) * B = (k : ℝ) + 2 := by rw [hB]; field_simp
      have hBne : B ≠ 0 := by rw [hB]; positivity
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hfac1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (k + 1)).ne'
      -- `(k+2)! = (k+2)·(k+1)!`, then rewrite `k+2 = n·B` and `ε = A - B` everywhere.
      have hfac2 : (Nat.factorial (k + 2) : ℝ) = ((k : ℝ) + 2) * (Nat.factorial (k + 1) : ℝ) := by
        have : Nat.factorial (k + 2) = (k + 2) * Nat.factorial (k + 1) := by
          rw [Nat.factorial_succ]
        rw [this]; push_cast; ring
      -- Eliminate `n` from the goal entirely (rather than reintroducing it via `field_simp`
      -- and cancelling with `linear_combination`): substitute `(k+1)/n = (k+1)·B/(k+2)`
      -- directly, using `n·B = k+2`. Everything downstream is then a pure `A`,`B`,`k`
      -- polynomial identity that `ring` closes with no residual hypothesis needed.
      have hcoef : ((k : ℝ) + 1) / n = ((k : ℝ) + 1) * B / ((k : ℝ) + 2) := by
        rw [hB]; field_simp
      rw [hcoef, hfac2, ← hAB, pow_succ A (k + 1), pow_succ B (k + 1)]
      field_simp
      -- `↑(1+k) : ℝ` is a distinct atom from `1 + ↑k` to `ring` until normalised.
      push_cast
      ring

end SteinGate
