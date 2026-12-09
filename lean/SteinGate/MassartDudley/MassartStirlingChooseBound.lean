/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: the Stirling-based `n choose j` bound

**Source.** R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), Theorem 1.17 and the
opening of Proposition 1.36's proof for `j ≥ 1` (printed pp. 13, 45 — PDF pages 26, 58), read
directly from the source PDF (`Dudley_2013_Uniform Central Limit Theorems (2nd Edition).pdf`)
at high resolution, not reconstructed from memory.

**Theorem 1.17** (Dudley's own numbering; a form of Stirling's formula with error bounds). For
`n = 1, 2, . . .`:
```
  e^{1/(12n+1)} ≤ n!·(e/n)^n·(2πn)^{-1/2} ≤ e^{1/12n}.
```
Dudley's own proof of this is a two-word citation ("See Feller (1968), vol. 1, Section II.9,
p. 54") — he does not reprove it either. Matching that scope exactly (not a gap introduced
here), the theorem is captured by `DudleyTheorem117` below and taken as an explicit
hypothesis parameter. Mathlib's
own Stirling development (`Mathlib.Analysis.SpecialFunctions.Stirling`) proves only the
*unrefined* one-sided bound `√(2πn)(n/e)^n ≤ n!` (`le_factorial_stirling`), not the sharp
two-sided correction-term form Dudley's proof of Proposition 1.36 actually needs: the negative
correction `-1/(12j+1)` in `C_j` below is load-bearing in the final assembly (Dudley p. 49 / PDF
p. 62: "Noting that θ − 1/12 < 0.4 finishes the proof for j ≥ 1" needs the *sharp* lower bound
on `j!`, `(n-j)!`, not just Mathlib's weak one — using the weak bound instead would leave a
strictly positive, uncancellable `+1/(12n)` term with the wrong sign).

**Main result** (`massart_choose_stirling_bound`, Dudley p. 45 / PDF p. 58, matching his own
displayed inequality). For integers `1 ≤ j < n`:
```
  C(n,j) ≤ (1/√(2π))·√(n/(j·k))·n^n/(j^j·k^k)·C_j       (k := n - j)
```
where `C_j := exp(-1/(12j+1))`.

**Proof strategy.** Apply the upper half of Theorem 1.17 to `n!` and the lower half to `j!` and
`k! = (n-j)!`, divide, and simplify: the `√(2π)` prefactors combine to `(1/√(2π))√(n/(jk))`
(via `Real.sqrt_mul`/`Real.sqrt_div` cancelling one shared `√(2π)` factor), the
`e^{-n}/(e^{-j}e^{-k})` factor cancels exactly since `j+k=n`, leaving the correction exponent
`1/(12n) - 1/(12j+1) - 1/(12k+1)`, which is `≤ -1/(12j+1)` because `1/(12n) ≤ 1/(12k+1)`
(equivalent to `12k+1 ≤ 12n`, i.e. `1 ≤ 12j`, true since `j ≥ 1`). Independently verified via
`/math-olympiad` (fresh-context solver agent, pure algebra, no computation) before formalizing —
confirmed no sign or off-by-one error in either the substitution or the final exponent
inequality.

**Honest scope.** This is one sub-piece of Proposition 1.36's `j ≥ 1` proof. The final assembly
(combining this bound with Lemma 1.39/`massart_lemma2`, Claims 1-3, and the separate `j=0` case)
is substantially more work and not attempted here.
-/

import Mathlib

namespace SteinGate

open Real

/-- The type of **Dudley's Theorem 1.17** (Feller 1968, Vol. 1, §II.9, p. 54 — Dudley cites this
without reproving it in his own book; matched here as an explicit hypothesis parameter, the
project's standard "interface hypothesis" pattern for a cited external result, not a gap
introduced by this formalization). For `n ≥ 1`:
`e^{1/(12n+1)} ≤ n!(e/n)^n(2πn)^{-1/2} ≤ e^{1/(12n)}`, equivalently (the form used below):
`√(2πn)(n/e)^n · e^{1/(12n+1)} ≤ n! ≤ √(2πn)(n/e)^n · e^{1/(12n)}`. -/
def DudleyTheorem117 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / (12 * (m : ℝ) + 1))
        ≤ (Nat.factorial m : ℝ) ∧
      (Nat.factorial m : ℝ) ≤
        Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / (12 * (m : ℝ)))

/-- The correction factor `C_j := exp(-1/(12j+1))` from Dudley's proof of Proposition 1.36. -/
noncomputable def massartCj (j : ℕ) : ℝ := Real.exp (-1 / (12 * (j : ℝ) + 1))

/-- **The `n choose j` Stirling bound** (Dudley p. 45 / PDF p. 58), given Theorem 1.17. For
integers `1 ≤ j < n`, with `k := n - j`:
`C(n,j) ≤ (1/√(2π))·√(n/(j·k))·n^n/(j^j·k^k)·C_j`. -/
theorem massart_choose_stirling_bound (stirling17 : DudleyTheorem117)
    (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) :
    ((n.choose j : ℕ) : ℝ) ≤
      (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((j : ℝ) * ((n - j : ℕ) : ℝ)))
        * ((n : ℝ) ^ n / ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j))) * massartCj j := by
  set k := n - j with hkdef
  have hjk : j + k = n := by omega
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn1
  have hjR : (0:ℝ) < j := by exact_mod_cast hj1
  have hkR : (0:ℝ) < k := by exact_mod_cast hk1
  obtain ⟨_, hUn⟩ := stirling17 n hn1
  obtain ⟨hLj, _⟩ := stirling17 j hj1
  obtain ⟨hLk, _⟩ := stirling17 k hk1
  -- abbreviations
  set Un : ℝ := Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n
      * Real.exp (1 / (12 * (n : ℝ))) with hUndef
  set Lj : ℝ := Real.sqrt (2 * Real.pi * j) * ((j : ℝ) / Real.exp 1) ^ j
      * Real.exp (1 / (12 * (j : ℝ) + 1)) with hLjdef
  set Lk : ℝ := Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k
      * Real.exp (1 / (12 * (k : ℝ) + 1)) with hLkdef
  have hLjpos : 0 < Lj := by rw [hLjdef]; positivity
  have hLkpos : 0 < Lk := by rw [hLkdef]; positivity
  have hchooseR :
      ((n.choose j : ℕ) : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial k : ℝ)
        = (Nat.factorial n : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ n by omega)
    rw [← hkdef] at this
    exact_mod_cast this
  have hprodLE : Lj * Lk ≤ (Nat.factorial j : ℝ) * (Nat.factorial k : ℝ) :=
    mul_le_mul hLj hLk hLkpos.le (Nat.cast_nonneg _)
  have hchoosenonneg : 0 ≤ ((n.choose j : ℕ) : ℝ) := Nat.cast_nonneg _
  have step1 :
      ((n.choose j : ℕ) : ℝ) * (Lj * Lk)
        ≤ ((n.choose j : ℕ) : ℝ) * ((Nat.factorial j : ℝ) * (Nat.factorial k : ℝ)) :=
    mul_le_mul_of_nonneg_left hprodLE hchoosenonneg
  have step2 : ((n.choose j : ℕ) : ℝ) * (Lj * Lk) ≤ (Nat.factorial n : ℝ) := by
    calc ((n.choose j : ℕ) : ℝ) * (Lj * Lk)
        ≤ ((n.choose j : ℕ) : ℝ)
            * ((Nat.factorial j : ℝ) * (Nat.factorial k : ℝ)) := step1
      _ = (Nat.factorial n : ℝ) := by rw [← mul_assoc]; exact hchooseR
  have step3 : ((n.choose j : ℕ) : ℝ) * (Lj * Lk) ≤ Un := step2.trans hUn
  have hLprodpos : 0 < Lj * Lk := mul_pos hLjpos hLkpos
  have step4 : ((n.choose j : ℕ) : ℝ) ≤ Un / (Lj * Lk) :=
    (le_div_iff₀ hLprodpos).mpr step3
  -- Now: algebraically simplify Un / (Lj * Lk) and bound it by the target.
  refine step4.trans ?_
  -- Split Un/(Lj*Lk) into sqrt-ratio * pow-ratio * exp-ratio.
  have hsqrtn : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
    Real.sqrt_mul (by positivity) _
  have hsqrtj : Real.sqrt (2 * Real.pi * j) = Real.sqrt (2 * Real.pi) * Real.sqrt j :=
    Real.sqrt_mul (by positivity) _
  have hsqrtk : Real.sqrt (2 * Real.pi * k) = Real.sqrt (2 * Real.pi) * Real.sqrt k :=
    Real.sqrt_mul (by positivity) _
  have h2pipos : (0:ℝ) < Real.sqrt (2 * Real.pi) := by positivity
  have hsqrtjk : Real.sqrt ((j:ℝ) * k) = Real.sqrt j * Real.sqrt k :=
    Real.sqrt_mul hjR.le _
  have hsqrtdiv : Real.sqrt ((n:ℝ) / ((j:ℝ) * k)) = Real.sqrt n / Real.sqrt ((j:ℝ) * k) :=
    Real.sqrt_div hnR.le _
  have hsqrtn_pos : (0:ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hsqrtj_pos : (0:ℝ) < Real.sqrt j := Real.sqrt_pos.mpr hjR
  have hsqrtk_pos : (0:ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hkR
  -- power ratio: (n/e)^n / ((j/e)^j * (k/e)^k) = n^n / (j^j * k^k)
  have hexp_eq : Real.exp 1 ^ n = Real.exp 1 ^ j * Real.exp 1 ^ k := by
    rw [← hjk, pow_add]
  have hpowratio :
      ((n : ℝ) / Real.exp 1) ^ n / (((j : ℝ) / Real.exp 1) ^ j * ((k : ℝ) / Real.exp 1) ^ k)
        = (n : ℝ) ^ n / ((j : ℝ) ^ j * (k : ℝ) ^ k) := by
    rw [div_pow, div_pow, div_pow, hexp_eq]
    have hejne : Real.exp 1 ^ j ≠ 0 := by positivity
    have hekne : Real.exp 1 ^ k ≠ 0 := by positivity
    have hjjne : (j:ℝ) ^ j ≠ 0 := by positivity
    have hkkne : (k:ℝ) ^ k ≠ 0 := by positivity
    field_simp
  -- exp ratio: exp(1/(12n)) / (exp(1/(12j+1)) * exp(1/(12k+1)))
  --          = exp(1/(12n) - 1/(12j+1) - 1/(12k+1))
  have hexpratio :
      Real.exp (1 / (12 * (n : ℝ)))
          / (Real.exp (1 / (12 * (j : ℝ) + 1)) * Real.exp (1 / (12 * (k : ℝ) + 1)))
        = Real.exp
            (1 / (12 * (n : ℝ)) - 1 / (12 * (j : ℝ) + 1) - 1 / (12 * (k : ℝ) + 1)) := by
    rw [← Real.exp_add, ← Real.exp_sub, sub_add_eq_sub_sub]
  have hexpbound :
      Real.exp (1 / (12 * (n : ℝ)) - 1 / (12 * (j : ℝ) + 1) - 1 / (12 * (k : ℝ) + 1))
        ≤ Real.exp (-1 / (12 * (j : ℝ) + 1)) := by
    apply Real.exp_le_exp.mpr
    have hnk : (12:ℝ) * k + 1 ≤ 12 * n := by
      have : (12:ℝ) * (n:ℝ) = 12 * (j:ℝ) + 12 * (k:ℝ) := by
        have := hjk; push_cast [← this]; ring
      rw [this]
      have hj1R : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj1
      linarith
    have hinv : 1 / (12 * (n:ℝ)) ≤ 1 / (12 * (k:ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hnk
    rw [neg_div]
    linarith
  have hUnLjLk :
      Un / (Lj * Lk) =
        (Real.sqrt (2 * Real.pi * n)
              / (Real.sqrt (2 * Real.pi * j) * Real.sqrt (2 * Real.pi * k)))
          * (((n : ℝ) / Real.exp 1) ^ n
              / (((j : ℝ) / Real.exp 1) ^ j * ((k : ℝ) / Real.exp 1) ^ k))
          * (Real.exp (1 / (12 * (n : ℝ)))
              / (Real.exp (1 / (12 * (j : ℝ) + 1)) * Real.exp (1 / (12 * (k : ℝ) + 1)))) := by
    rw [hUndef, hLjdef, hLkdef]
    field_simp
  have hsqrtratio :
      Real.sqrt (2 * Real.pi * n) / (Real.sqrt (2 * Real.pi * j) * Real.sqrt (2 * Real.pi * k))
        = (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((j : ℝ) * (k:ℝ))) := by
    rw [hsqrtn, hsqrtj, hsqrtk, hsqrtdiv, hsqrtjk]
    field_simp
  rw [hUnLjLk, hsqrtratio, hpowratio, hexpratio]
  have hpref_nonneg :
      (0:ℝ) ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((j : ℝ) * (k:ℝ)))
        * ((n : ℝ) ^ n / ((j : ℝ) ^ j * (k : ℝ) ^ k)) := by positivity
  unfold massartCj
  calc (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((j : ℝ) * (k:ℝ)))
        * ((n : ℝ) ^ n / ((j : ℝ) ^ j * (k : ℝ) ^ k))
        * Real.exp (1 / (12 * (n : ℝ)) - 1 / (12 * (j : ℝ) + 1) - 1 / (12 * (k : ℝ) + 1))
      ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((j : ℝ) * (k:ℝ)))
        * ((n : ℝ) ^ n / ((j : ℝ) ^ j * (k : ℝ) ^ k))
        * Real.exp (-1 / (12 * (j : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hexpbound hpref_nonneg

end SteinGate
