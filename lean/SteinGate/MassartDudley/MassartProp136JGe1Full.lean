/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: the `j ≥ 1` case, fully chained end-to-end

**What this file does.**
`lean/SteinGate/MassartProp136AssemblyJGe1.lean`'s `massart_prop136_jge1_assembly` takes Dudley's
eq. (1.116) as an explicit hypothesis (`h116`); `lean/SteinGate/MassartProp136Eq1116.lean`'s
`massart_eq1116` now proves exactly that hypothesis from the Stirling `n choose j` bound
(Theorem 1.17) and Lemma 1.37(ii). This file composes the two into a single theorem with
**no unproved
hypothesis about `p_{λ,n}(j)` at all** — the full `j ≥ 1` chain (Theorem 1.17 → eq. 1.116 →
Lemma 1.39 → Claims 2, 3 → target bound 1.113) is now closed end-to-end.

**Hypothesis set.** The combined theorem's hypotheses are the union of both files' needs: the
`assembly` file's ambient-context hypotheses (`hnε2`, `hns'`, `hε3s2`) plus `eq1116`'s Stirling
hypothesis (`stirling17`) and its *strict* form of `ε < 3s'` (needed to get `s'-ε/3 > 0` for
Lemma 1.37(ii)'s hypothesis) — strictly stronger than, and hence implying, `assembly`'s own
non-strict `ε ≤ 3s'`. -/

import SteinGate.MassartDudley.MassartProp136AssemblyJGe1
import SteinGate.MassartDudley.MassartProp136Eq1116

namespace SteinGate

/-- **Proposition 1.36, `j ≥ 1` case, fully closed.** Given Theorem 1.17 (Stirling, as an
explicit hypothesis parameter — Dudley himself cites it without reproving it), for `n ≥ 2`,
`1 ≤ j < n`, `ε > 0` with `2 ≤ nε`, `1 ≤ ns'`, `ε ≤ 3s/2`, and `ε < 3s'`:
```
p_{λ,n}(j) ≤ (1/n)·(1-ε/(3s')+ε²/(6s'²))·exp(0.4/(ns) - ε²vₙ(s)/(24n) - ε²vₙ(s')/(24n))·f_λ(s)
``` -/
theorem massart_prop136_jge1_full (stirling17 : DudleyTheorem117)
    (n j : ℕ) (hn2 : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n)
    (ε s s' : ℝ) (hε : 0 < ε) (hnε2 : 2 ≤ (n : ℝ) * ε)
    (hs_def : s = 2 * ε / 3 + (j : ℝ) / n) (hs'_def : s' = 1 - s)
    (hns' : 1 ≤ (n : ℝ) * s') (hε3s2 : ε ≤ 3 * s / 2) (hε3s' : ε < 3 * s') :
    massartPLambdaN n j ε ≤ (1 / (n : ℝ)) * (1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
        * Real.exp (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))
            - ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ)))
        * massartFLambda n ε s := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs'pos : (0 : ℝ) < s' := by nlinarith [hns', hnR]
  have hspos : (0 : ℝ) < s := by rw [hs'_def] at hs'pos; linarith
  have h1spos : (0 : ℝ) < 1 - s := by rw [hs'_def] at hs'pos; exact hs'pos
  have hf : (0 : ℝ) ≤ massartFLambda n ε s := by
    unfold massartFLambda; positivity
  have h116 := massart_eq1116 stirling17 n j hn2 hj1 hjn ε s s' hε hs_def hs'_def hε3s'
  exact massart_prop136_jge1_assembly n j hn2 hj1 hjn ε s s' hε hnε2 hs_def hs'_def hns'
    hε3s2 hε3s'.le (massartPLambdaN n j ε) (massartFLambda n ε s) hf h116

end SteinGate
