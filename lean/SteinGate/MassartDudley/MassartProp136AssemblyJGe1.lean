/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: the `j ≥ 1` final assembly

**Source.** R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), proof of Proposition 1.36,
"Now to finish the proof of Proposition 1.36 for j ≥ 1" (printed p. 49, PDF p. 62), read directly
from the source PDF.

**What this file does.** Dudley's derivation of the target bound (1.113) for `j ≥ 1` starts from
an already-derived bound (his eq. 1.116):
```
  p_{λ,n}(j) ≤ (Cⱼ/n)·(1+2ε/(3s'))^{-1/2}·exp(-nε·g(t)/t + ψ(t))·f_λ(s),   t := nε/j
```
(itself obtained earlier via Theorem 1.17's Stirling bound on `n choose j`, Lemma 1.37, and
algebra — a separate, larger piece not attempted here; see `lean/SteinGate/
MassartStirlingChooseBound.lean` for the Stirling half of that derivation). **This file starts
from (1.116) as an explicit hypothesis** (matching the Claims' self-contained-hypothesis style)
and proves the remaining, genuinely-new combination step: (1.116) + Lemma 1.39
(`massart_lemma2`) + Claim 2 + Claim 3 together imply (1.113).

**Proof strategy** (independently verified via `/math-olympiad`, fresh-context solver, pure
algebra, before formalizing — confirmed no sign/off-by-one error in any step below):
1. **Identity A**: `ns·t = nε·(1+2t/3)` exactly, given `t=nε/j`, `s=2ε/3+j/n` (both sides equal
   `2n²ε²/(3j)+nε` after expansion).
2. **Step B**: `massart_lemma2` at `ν:=nε`, gives `T(nε,t) > 0`, i.e.
   `(nε)²g(t) - (nε)tψ(t) + θt²/(1+2t/3) > 0`. Dividing by `nε·t>0` and using Identity A to
   rewrite the `θ`-term's denominator as `ns·t` gives the exact bound
   `-nε·g(t)/t + ψ(t) < θ/(ns)`.
3. **Identity C**: `12j+1 = 1+12n(s-2ε/3)` exactly, since `s-2ε/3 = j/n`.
4. **Step D**: Claim 3 lower-bounds `(1+12n(s-2ε/3))⁻¹`; combined with Identity C this gives
   `log(Cⱼ) = -1/(12j+1) ≤ -1/(12ns) - ε²vₙ(s)/(24n)`.
5. **Step E**: combine B, D (using `θ-1/12 < 0.4`, numerically `0.4833...-0.0833...≈0.39997`)
   and Claim 2 (bounding the `(1+2ε/(3s'))^{-1/2}` factor) via `exp(a)·exp(b)=exp(a+b)` and
   monotone multiplication by nonnegative factors, to reach exactly Dudley's target (1.113)
   (`E_{n,λ,s}`'s two-`vₙ` exponent, eq. 1.114).
-/

import SteinGate.MassartDudley.MassartLemma2
import SteinGate.MassartDudley.MassartProp136Claim2
import SteinGate.MassartDudley.MassartProp136Claim3
import SteinGate.MassartDudley.MassartStirlingChooseBound

namespace SteinGate

/-- **The `j ≥ 1` final assembly** (Dudley p. 49 / PDF p. 62). Given Dudley's eq. (1.116) as a
hypothesis (`h116`), combined with Lemma 1.39 (`massart_lemma2`, already proved), Claim 2, and
Claim 3 (both already proved), this derives Dudley's target bound (1.113)/(1.114) for `j ≥ 1`. -/
theorem massart_prop136_jge1_assembly
    (n j : ℕ) (hn2 : 2 ≤ n) (hj1 : 1 ≤ j) (_hjn : j < n)
    (ε s s' : ℝ) (hε : 0 < ε) (hnε2 : 2 ≤ (n : ℝ) * ε)
    (hs_def : s = 2 * ε / 3 + (j : ℝ) / n) (_hs'_def : s' = 1 - s)
    (hns' : 1 ≤ (n : ℝ) * s') (hε3s2 : ε ≤ 3 * s / 2) (hε3s' : ε ≤ 3 * s')
    (p f : ℝ) (hf : 0 ≤ f)
    (h116 : p ≤ (massartCj j / n) * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
        * Real.exp (-(n : ℝ) * ε * massartPhi ((n : ℝ) * ε / j) / ((n : ℝ) * ε / j)
            + massartPsi ((n : ℝ) * ε / j)) * f) :
    p ≤ (1 / (n : ℝ)) * (1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
        * Real.exp (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))
            - ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))) * f := by
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjR : (0:ℝ) < j := by exact_mod_cast hj1
  have hjne : (j:ℝ) ≠ 0 := hjR.ne'
  have hνpos : (0:ℝ) < (n:ℝ) * ε := by positivity
  set t : ℝ := (n : ℝ) * ε / j with htdef
  have htpos : 0 < t := by rw [htdef]; positivity
  have htle : t ≤ (n:ℝ) * ε := by
    rw [htdef, div_le_iff₀ hjR]
    have hj1R : (1:ℝ) ≤ j := by exact_mod_cast hj1
    nlinarith [hνpos]
  -- Identity A: n·s·t = nε·(1+2t/3)
  have hA : (n:ℝ) * s * t = (n:ℝ) * ε * (1 + 2 * t / 3) := by
    rw [hs_def, htdef]; field_simp; ring
  -- Lemma 1.39 (already proved): T(nε,t) > 0
  have hT := massart_lemma2 ((n:ℝ) * ε) t htpos htle
  unfold massartT at hT
  have hnspos : (0:ℝ) < (n:ℝ) * s := by
    have hpos : (0:ℝ) < (n:ℝ) * s * t := by rw [hA]; positivity
    nlinarith [hpos, htpos]
  -- Step B: cleared-denominator form, then convert to the fraction bound.
  have hcleared :
      (n:ℝ) * ε * t * massartPsi t - ((n:ℝ) * ε) ^ 2 * massartPhi t
        ≤ 0.4833 * t ^ 2 / (1 + 2 * t / 3) := by
    linarith [hT]
  have hνtpos : (0:ℝ) < (n:ℝ) * ε * t := by positivity
  have hrhs_eq : (0.4833:ℝ) / ((n:ℝ) * s) = 0.4833 * t / ((n:ℝ) * ε * (1 + 2 * t / 3)) := by
    rw [div_eq_div_iff hnspos.ne' (by positivity)]
    nlinarith [hA]
  have hcleared2 :
      ((n:ℝ) * ε * t * massartPsi t - ((n:ℝ) * ε) ^ 2 * massartPhi t) * (1 + 2 * t / 3)
        ≤ 0.4833 * t ^ 2 := by
    rw [← le_div_iff₀ (by positivity : (0:ℝ) < 1 + 2 * t / 3)]
    exact hcleared
  have hexp_ineq :
      massartPsi t - (n:ℝ) * ε * massartPhi t / t ≤ 0.4833 / ((n:ℝ) * s) := by
    rw [hrhs_eq, sub_le_iff_le_add,
      div_add_div _ _ (by positivity : (n:ℝ) * ε * (1 + 2 * t / 3) ≠ 0) htpos.ne',
      le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ) * ε * (1 + 2 * t / 3) * t)]
    nlinarith [hcleared2]
  -- Step C/D: Claim 3 gives the Cⱼ bound.
  have hspos : (0:ℝ) < s := by rw [hs_def]; positivity
  have h1n : 1 / (n:ℝ) ≤ ε := by rw [div_le_iff₀ hnR]; linarith [hnε2]
  have hC : (12:ℝ) * (j:ℝ) + 1 = 1 + 12 * (n:ℝ) * (s - 2 * ε / 3) := by
    rw [hs_def]; field_simp; ring
  have hclaim3 := massart_claim3 n (by omega) ε s hε hspos h1n hε3s2
  have hD : Real.log (massartCj j) ≤
      -(1 / (12 * (n:ℝ) * s))
        - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ)) := by
    unfold massartCj
    rw [Real.log_exp,
      show (-1:ℝ) / (12 * (j:ℝ) + 1) = -(1 / (12 * (j:ℝ) + 1)) from by ring, hC]
    linarith [hclaim3]
  -- Step E: combine B, D, and Claim 2.
  have hCjpos : 0 < massartCj j := by unfold massartCj; positivity
  have hX : (0:ℝ) ≤ 1 / ((n:ℝ) * s) := by positivity
  have hθ : (0.4833:ℝ) - 1 / 12 ≤ 0.4 := by norm_num
  have he1 : (1:ℝ) / (12 * (n:ℝ) * s) = (1 / 12) * (1 / ((n:ℝ) * s)) := by ring
  have he2 : (0.4833:ℝ) / ((n:ℝ) * s) = 0.4833 * (1 / ((n:ℝ) * s)) := by ring
  have he3 : (0.4:ℝ) / ((n:ℝ) * s) = 0.4 * (1 / ((n:ℝ) * s)) := by ring
  have hprod : (0.4833 - 1/12 : ℝ) * (1 / ((n:ℝ) * s)) ≤ 0.4 * (1 / ((n:ℝ) * s)) :=
    mul_le_mul_of_nonneg_right hθ hX
  have hD' : Real.log (massartCj j) ≤
      -((1/12) * (1 / ((n:ℝ) * s)))
        - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ)) := by
    rw [← he1]; exact hD
  have hexp_ineq' :
      -(n:ℝ) * ε * massartPhi t / t + massartPsi t ≤ 0.4833 * (1 / ((n:ℝ) * s)) := by
    have heqn : -(n:ℝ) * ε * massartPhi t / t = -((n:ℝ) * ε * massartPhi t / t) := by ring
    rw [heqn, ← he2]; linarith [hexp_ineq]
  have hcombine :
      Real.log (massartCj j) + (-(n:ℝ) * ε * massartPhi t / t + massartPsi t)
        ≤ 0.4 / ((n:ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ)) := by
    rw [he3]; linarith [hD', hexp_ineq', hprod]
  have hexp2 :
      massartCj j * Real.exp (-(n:ℝ) * ε * massartPhi t / t + massartPsi t) ≤
        Real.exp (0.4 / ((n:ℝ) * s)
          - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))) := by
    rw [show massartCj j * Real.exp (-(n:ℝ) * ε * massartPhi t / t + massartPsi t)
        = Real.exp (Real.log (massartCj j) + (-(n:ℝ) * ε * massartPhi t / t + massartPsi t))
        from by nth_rewrite 1 [← Real.exp_log hCjpos]; rw [← Real.exp_add]]
    exact Real.exp_le_exp.mpr hcombine
  have hs'pos : (0:ℝ) < s' := by
    have hpos : (0:ℝ) < (n:ℝ) * s' / (n:ℝ) := div_pos (by linarith [hns']) hnR
    rwa [mul_div_cancel_left₀ _ hnR.ne'] at hpos
  have hclaim2 := massart_claim2 n (by omega) ε s' hs'pos hnε2 hns' hε3s'
  have hpow_nonneg : (0:ℝ) ≤ (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2) := by positivity
  have hexpfactor_nonneg :
      (0:ℝ) ≤ Real.exp (0.4 / ((n:ℝ) * s)
          - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))) :=
    (Real.exp_pos _).le
  have hCj_nonneg : (0:ℝ) ≤ massartCj j := hCjpos.le
  have hfinal_pow :
      massartCj j * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
          * Real.exp (-(n:ℝ) * ε * massartPhi t / t + massartPsi t)
        ≤ (1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
            * Real.exp (0.4 / ((n:ℝ) * s)
                - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))
                - ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))) := by
    have hstep1 :
        massartCj j * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
            * Real.exp (-(n:ℝ) * ε * massartPhi t / t + massartPsi t)
          ≤ (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
              * Real.exp (0.4 / ((n:ℝ) * s)
                  - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))) := by
      calc massartCj j * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
              * Real.exp (-(n:ℝ) * ε * massartPhi t / t + massartPsi t)
          = (massartCj j * Real.exp (-(n:ℝ) * ε * massartPhi t / t + massartPsi t))
              * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2) := by ring
        _ ≤ Real.exp (0.4 / ((n:ℝ) * s)
              - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ)))
              * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hexp2 hpow_nonneg
        _ = (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
              * Real.exp (0.4 / ((n:ℝ) * s)
                  - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))) := by
          ring
    calc massartCj j * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
            * Real.exp (-(n:ℝ) * ε * massartPhi t / t + massartPsi t)
        ≤ (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
            * Real.exp (0.4 / ((n:ℝ) * s)
                - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))) := hstep1
      _ ≤ (1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
            * Real.exp (-(ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n:ℝ) ^ 2))))) / (24 * (n:ℝ)))
            * Real.exp (0.4 / ((n:ℝ) * s)
                - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))) :=
          mul_le_mul_of_nonneg_right hclaim2 hexpfactor_nonneg
      _ = (1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
            * Real.exp (0.4 / ((n:ℝ) * s)
                - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))
                - ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  calc p ≤ (massartCj j / n) * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
          * Real.exp (-(n : ℝ) * ε * massartPhi t / t + massartPsi t) * f := h116
    _ = (1 / (n:ℝ)) * (massartCj j * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
          * Real.exp (-(n:ℝ) * ε * massartPhi t / t + massartPsi t)) * f := by ring
    _ ≤ (1 / (n:ℝ)) * ((1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
          * Real.exp (0.4 / ((n:ℝ) * s)
              - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))
              - ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ)))) * f := by
        gcongr
    _ = (1 / (n:ℝ)) * (1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
          * Real.exp (0.4 / ((n:ℝ) * s)
              - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))
              - ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n:ℝ) ^ 2)))) / (24 * (n:ℝ))) * f := by
      ring

end SteinGate
