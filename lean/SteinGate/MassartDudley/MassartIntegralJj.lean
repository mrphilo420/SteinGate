/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Dudley eq. (1.106): the tail integral `J_j` in closed form

R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), §1.5, proof of Proposition 1.35
(printed p. 42, PDF p. 56), defines the tail integral

```
  J_j := ∫_{ε+j/n}^1 (1 - x_{j+1})^{n-j-1} dx_{j+1} = (1 - ε - j/n)^{n-j} / (n-j).   (1.106)
```

**Errata note.** Dudley's own printed integrand exponent reads `n-j+1` (confirmed by extracting
the embedded PDF text directly, not an OCR artifact) — but this is internally inconsistent with
the rest of the same proof: (a) direct antidifferentiation of `(1-x)^{n-j+1}` gives
`(1-a)^{n-j+2}/(n-j+2)`, not the printed `(1-a)^{n-j}/(n-j)`; (b) the joint density of the order
statistics `X_(1),...,X_(j+1)` derived on the immediately preceding page (printed p. 41) is
`n!(1-x_{j+1})^{n-j-1}/(n-j-1)!` — exponent `n-j-1`, matching `J_j`'s role as that density's
`x_{j+1}`-marginal integral; (c) decisively, cross-multiplying `n!/(n-j-1)! · I_j · J_j` (using
the already-proved `I_j = ε(j/n+ε)^{j-1}/j!`, eq. 1.107) against Proposition 1.35's own
independently-stated closed form `p_{λ,n}(j)` (eq. 1.104) collapses to an EXACT match (all
powers of `n` cancelling to `n⁰`) only when `J_j`'s integrand exponent is `n-j-1`; the printed
`n-j+1` leaves an uncancelled discrepancy. Independently verified via `/math-olympiad` (fresh
context, pure algebra, 3-way triangulation) before formalizing. This file uses the
internally-consistent exponent `n-j-1`.
-/
import Mathlib

namespace SteinGate

open Real intervalIntegral

/-- **Dudley eq. (1.106)** (with the corrected exponent `n-j-1` — see the module docstring):
`J_j := ∫_{ε+j/n}^1 (1-x)^{n-j-1} dx = (1-ε-j/n)^{n-j}/(n-j)`, for `0 ≤ ε+j/n ≤ 1` and `j < n`. -/
theorem massart_Jj (n j : ℕ) (hjn : j < n) (ε : ℝ)
    (_hlo : (0 : ℝ) ≤ ε + (j : ℝ) / n) (_hhi : ε + (j : ℝ) / n ≤ 1) :
    (∫ x in (ε + (j : ℝ) / n)..1, (1 - x) ^ (n - j - 1))
      = (1 - ε - (j : ℝ) / n) ^ (n - j) / ((n : ℝ) - j) := by
  have hcast : ((n - j - 1 : ℕ) : ℝ) + 1 = ((n - j : ℕ) : ℝ) := by
    have h1 : n - j - 1 + 1 = n - j := by omega
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) h1
  -- `∫ x in a..b, (1-x)^k = -[(1-x)^{k+1}/(k+1)]_a^b`, via the reflection `x ↦ 1-x`.
  have hstep : (∫ x in (ε + (j : ℝ) / n)..1, (1 - x) ^ (n - j - 1))
      = ((1 - (ε + (j : ℝ) / n)) ^ (n - j - 1 + 1) - (1 - (1 : ℝ)) ^ (n - j - 1 + 1))
        / (((n - j - 1 : ℕ) : ℝ) + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (n - j - 1)) 1, integral_pow]
  rw [hstep]
  have hjcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by
    exact_mod_cast Nat.cast_sub hjn.le
  rw [hcast, hjcast]
  have hnj0 : n - j ≠ 0 := by omega
  rw [show (n - j - 1 + 1) = n - j from by omega, sub_self,
      zero_pow hnj0]
  ring_nf

end SteinGate
