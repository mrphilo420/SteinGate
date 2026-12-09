/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: equation (1.116)

**Source.** R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), proof of Proposition 1.36
for `j ≥ 1` (printed pp. 45-46, PDF pp. 58-60), read directly from the source PDF at high
resolution.

**What this file does.** `lean/SteinGate/MassartProp136AssemblyJGe1.lean` takes Dudley's eq. (1.116)
as an explicit hypothesis (`h116`), noting it is "obtained earlier via Theorem 1.17's Stirling
bound on `n choose j`, Lemma 1.37, and algebra." This file supplies exactly that derivation:
starting from Smirnov's closed-form formula for `p_{λ,n}(j)` (Dudley eq. 1.104, Proposition 1.35
— reproduced here as a pure algebraic *definition*, `massartPLambdaN`, since Proposition 1.35's
own proof that this formula equals a certain order-statistics probability is a separate,
self-contained probabilistic fact not needed to derive (1.116) itself — Dudley's own proof of
(1.116) starts directly from (1.104) as a known formula, exactly as done here) and Csáki's
closed form for `f_λ(s)` (eq. 1.110, `massartFLambda`), combined with the already-proved Stirling
bound on `n choose j` (`massart_choose_stirling_bound`) and Lemma 1.37(ii)
(`massartH_ge_refined`), derives (1.116):
```
  p_{λ,n}(j) ≤ (Cⱼ/n)·(1+2ε/(3s'))^{-1/2}·exp(-nε·g(t)/t + ψ(t))·f_λ(s),   t := nε/j
```
with `λ` eliminated throughout via `λ = ε√n` (so `λ√n = nε`, `λ² = nε²`), matching the variable
set (`n, j, ε, s, s'`, no `λ`) already used by `MassartProp136AssemblyJGe1.lean`.

**Extra hypothesis beyond the Assembly file's set.** The Assembly file's `hε3s' : ε ≤ 3*s'` is
non-strict; deriving (1.116) genuinely needs the strict form `ε < 3*s'` (to get `s' - ε/3 > 0`,
required by Lemma 1.37/`massartH_ge_refined`'s strict hypothesis `0 < p`). This mirrors the
precedent set by `MassartProp136Claim2.lean`, which added `ε ≤ 3*s'` itself as an explicit
"not implied by `nε≥2, ns'≥1` alone" hypothesis; here the same quantity is needed in its strict
form. (Dudley's own ambient context for Proposition 1.36, `j < n − λ√n`, gives this slack for
free; it is simply not carried by the Assembly file's non-strict hypothesis set.) Conversely, the
Assembly file's `hε3s2 : ε ≤ 3s/2` is *not* needed as a hypothesis here — it is derived
internally from `hs_def` and `j ≥ 1`, since `s = 2ε/3 + j/n` with `j/n > 0` forces `s > 2ε/3`
strictly.

**Proof strategy** (independently hand-verified twice against the source PDF, in *log space*,
before formalizing — this is the key architectural choice: rather than threading `Real.exp`s
through a large product term-by-term, take `Real.log` of both the Stirling-substituted bound and
the target once, reduce everything to a single real-number *inequality between explicit log-sums*
(computed via `Real.log_mul`/`Real.log_div`/`Real.log_pow`/`Real.log_sqrt`/`Real.log_rpow`), and
only re-exponentiate at the very end via monotonicity of `Real.exp`). Writing `A := j+nε`,
`B := n-j-nε`, `p := s'-ε/3`, `t := nε/j`:
1. Apply the Stirling bound to `C(n,j)` inside (1.104); call the result `X` (the RHS after
   substitution). The `n^n` factors cancel exactly.
2. Compute `Real.log X` as an explicit sum of atomic logs.
3. The crux identity: `j·log(A/j) + (n-j)·log(B/(n-j)) = -n·massartH(p,ε)` (proved via the value
   substitutions `j = n(s-2ε/3)`, `n-j = n(s'+2ε/3)`, `A = n(s+ε/3)`, `B = np`), combined with
   Lemma 1.37(ii) (`massartH_ge_refined`, already proved) applied at `(p,ε)`, gives
   `Real.log X ≤` an explicit expression involving `massartPhi t`.
4. Compute `Real.log Y` (`Y` := the target RHS) as an explicit sum of atomic logs.
5. Two closed-form log identities finish the match: (a) `log(s'+2ε/3) = log(1+2ε/(3s')) + log s'`
   and (b) `massartPsi t = (3/2)log s - (1/2)log(s-2ε/3) - log(s+ε/3)` (both proved directly from
   `massartPsi`'s definition and `t = ε/(s-2ε/3)`). These make `Real.log X ≤ Real.log Y` an exact
   `linarith` consequence of steps 2-4. Re-exponentiate to conclude `X ≤ Y`, then combine with
   step 1's `massartPLambdaN n j ε ≤ X` for the final result.
-/

import SteinGate.MassartDudley.MassartLemma2
import SteinGate.MassartDudley.MassartStirlingChooseBound

namespace SteinGate

open Real

/-- **`p_{λ,n}(j)`, Dudley eq. (1.104) / Proposition 1.35 (Smirnov)**, with `λ` eliminated via
`λ = ε√n` (so `λ√n = nε`): `p_{λ,n}(j) = nε·(j+nε)^{j-1}·(n-j-nε)^{n-j}·n^{-n}·C(n,j)`. Taken here
as a pure algebraic definition matching Dudley's closed form exactly; the separate fact that this
equals a certain order-statistics probability (Proposition 1.35's own content) is not needed to
derive (1.116) and is not attempted here. -/
noncomputable def massartPLambdaN (n j : ℕ) (ε : ℝ) : ℝ :=
  (n : ℝ) * ε * ((j : ℝ) + (n : ℝ) * ε) ^ (j - 1) * ((n : ℝ) - (j : ℝ) - (n : ℝ) * ε) ^ (n - j)
    / (n : ℝ) ^ n * (n.choose j : ℝ)

/-- **`f_λ(s)`, Dudley/Csáki eq. (1.110)**, with `λ` eliminated via `λ = ε√n`:
`f_λ(s) = (ε√n/√(2π))·s^{-3/2}·(1-s)^{-1/2}·exp(-nε²/(2s(1-s)))`. -/
noncomputable def massartFLambda (n : ℕ) (ε s : ℝ) : ℝ :=
  (ε * Real.sqrt n / Real.sqrt (2 * Real.pi)) * (1 / (s ^ (3 / 2 : ℝ) * Real.sqrt (1 - s)))
    * Real.exp (-((n : ℝ) * ε ^ 2) / (2 * s * (1 - s)))

set_option maxHeartbeats 1000000 in
-- reason for change: the `set`-bound intermediate quantities (A, B, X, Y, p, t) make several
-- downstream `linarith`/`positivity` calls expensive to elaborate; raise the heartbeat budget.
/-- **Dudley's equation (1.116)**, derived from Smirnov's formula (1.104) for `p_{λ,n}(j)`, the
Stirling bound on `n choose j` (Theorem 1.17, via `massart_choose_stirling_bound`), and
Lemma 1.37(ii) (`massartH_ge_refined`). See the module docstring for the extra hypothesis
(`hε3s'` strict) needed beyond `MassartProp136AssemblyJGe1.lean`'s hypothesis set. -/
theorem massart_eq1116 (stirling17 : DudleyTheorem117)
    (n j : ℕ) (hn2 : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n)
    (ε s s' : ℝ) (hε : 0 < ε)
    (hs_def : s = 2 * ε / 3 + (j : ℝ) / n) (hs'_def : s' = 1 - s)
    (hε3s' : ε < 3 * s') :
    massartPLambdaN n j ε ≤
      (massartCj j / n) * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
        * Real.exp (-(n : ℝ) * ε * massartPhi ((n : ℝ) * ε / j) / ((n : ℝ) * ε / j)
            + massartPsi ((n : ℝ) * ε / j))
        * massartFLambda n ε s := by
  ------------------------------------------------------------------
  -- Step 0: basic positivity / value identities
  ------------------------------------------------------------------
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
  have hcast_nj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
    exact_mod_cast Nat.cast_sub hjn.le
  have hcast_j1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj1]; push_cast; ring
  have hjn_div : (j : ℝ) / n = s - 2 * ε / 3 := by rw [hs_def]; ring
  have hj_eq : (j : ℝ) = (n : ℝ) * (s - 2 * ε / 3) := by
    have h1 : (n : ℝ) * ((j : ℝ) / n) = (j : ℝ) := by field_simp
    rw [hjn_div] at h1; linarith [h1]
  have hnj_eq : (n : ℝ) - (j : ℝ) = (n : ℝ) * (s' + 2 * ε / 3) := by
    have hrw : (n : ℝ) * (s' + 2 * ε / 3) = (n : ℝ) * (1 - s + 2 * ε / 3) := by rw [hs'_def]
    have hrw2 : (n : ℝ) * (1 - s + 2 * ε / 3) = (n : ℝ) - (n : ℝ) * (s - 2 * ε / 3) := by ring
    rw [hrw, hrw2, ← hj_eq]
  have hs_pos : 0 < s := by rw [hs_def]; have := div_pos hjR hnR; linarith
  have hεs2 : 2 * ε / 3 < s := by rw [hs_def]; have := div_pos hjR hnR; linarith
  have hs'_lt1 : s' < 1 := by rw [hs'_def]; linarith [hs_pos]
  have hjnepos : 0 < (n : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < n := by exact_mod_cast hjn
    linarith
  -- p := s' - ε/3 (Lemma 1.37's "p"); q := 1 - p = s + ε/3
  set p : ℝ := s' - ε / 3 with hpdef
  have hp0 : 0 < p := by rw [hpdef]; linarith [hε3s']
  have hq_eq : 1 - p = s + ε / 3 := by rw [hpdef, hs'_def]; ring
  have hp1 : p < 1 := by rw [hpdef]; linarith [hs'_lt1]
  have hεq : ε < 1 - p := by rw [hq_eq]; linarith [hεs2]
  have hqmeps : (1 - p) - ε = s - 2 * ε / 3 := by rw [hq_eq]; ring
  have hpe3 : p + ε / 3 = s' := by rw [hpdef]; ring
  have hqe3 : (1 - p) - ε / 3 = s := by rw [hq_eq]; ring
  have ht_eq : ε / ((1 - p) - ε) = (n : ℝ) * ε / j := by
    rw [hqmeps, ← hjn_div]; field_simp
  set t : ℝ := (n : ℝ) * ε / j with htdef
  have htpos : 0 < t := by rw [htdef]; positivity
  -- A := j + nε, B := n - j - nε
  set A : ℝ := (j : ℝ) + (n : ℝ) * ε with hAdef
  set B : ℝ := (n : ℝ) - (j : ℝ) - (n : ℝ) * ε with hBdef
  have hA_eq : A = (n : ℝ) * (s + ε / 3) := by rw [hAdef, hj_eq]; ring
  have hB_eq : B = (n : ℝ) * p := by rw [hBdef, hnj_eq, hpdef]; ring
  have hApos : 0 < A := by rw [hA_eq]; apply mul_pos hnR; linarith [hs_pos]
  have hBpos : 0 < B := by rw [hB_eq]; exact mul_pos hnR hp0
  ------------------------------------------------------------------
  -- Step 1: apply the Stirling bound to C(n,j) inside massartPLambdaN's formula.
  -- X := the Stirling-substituted upper bound.
  ------------------------------------------------------------------
  have hstirling := massart_choose_stirling_bound stirling17 n j hj1 hjn
  have hcoeff_nonneg : (0 : ℝ) ≤ (n : ℝ) * ε * A ^ (j - 1) * B ^ (n - j) / (n : ℝ) ^ n := by
    positivity
  set X : ℝ :=
    (n : ℝ) * ε * A ^ (j - 1) * B ^ (n - j) / (n : ℝ) ^ n *
      ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((j : ℝ) * ((n - j : ℕ) : ℝ)))
        * ((n : ℝ) ^ n / ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j))) * massartCj j) with hXdef
  have hstep1 : massartPLambdaN n j ε ≤ X := by
    unfold massartPLambdaN
    rw [← hAdef, ← hBdef, hXdef]
    exact mul_le_mul_of_nonneg_left hstirling hcoeff_nonneg
  have hCjpos : 0 < massartCj j := by unfold massartCj; positivity
  have hXpos : 0 < X := by rw [hXdef, hcast_nj]; positivity
  ------------------------------------------------------------------
  -- Step 2: Real.log X, computed as an explicit sum of atomic logs.
  ------------------------------------------------------------------
  have hlogX :
      Real.log X =
        Real.log ε - (1/2) * Real.log n - (1/2) * Real.log (2 * Real.pi)
          - (1/2) * Real.log (s - 2*ε/3) - (1/2) * Real.log (s' + 2*ε/3)
          - Real.log (s + ε/3)
          + ((j:ℝ) * Real.log (A / j) + ((n:ℝ) - (j:ℝ)) * Real.log (B / ((n:ℝ) - (j:ℝ))))
          + Real.log (massartCj j) := by
    have hjjne : (j:ℝ) ≠ 0 := hjR.ne'
    have hnjne : ((n:ℝ) - (j:ℝ)) ≠ 0 := hjnepos.ne'
    have hnne : (n:ℝ) ≠ 0 := hnR.ne'
    -- log of hcoeff := n·ε·A^(j-1)·B^(n-j)/n^n
    have e_hcoeff :
        Real.log ((n:ℝ)*ε*A^(j-1)*B^(n-j)/(n:ℝ)^n)
          = Real.log (n:ℝ) + Real.log ε + ((j:ℝ)-1) * Real.log A
            + ((n:ℝ)-(j:ℝ)) * Real.log B - (n:ℝ) * Real.log (n:ℝ) := by
      rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (pow_ne_zero _ hBpos.ne'),
          Real.log_mul (by positivity) (pow_ne_zero _ hApos.ne'),
          Real.log_mul hnne hε.ne',
          Real.log_pow, Real.log_pow, Real.log_pow, hcast_j1, hcast_nj]
    -- log of the three factors making up the Stirling bound's RHS
    have e_P1a : Real.log (1 / Real.sqrt (2 * Real.pi)) = -(1/2) * Real.log (2 * Real.pi) := by
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_sqrt (by positivity)]
      ring
    have e_P1b :
        Real.log (Real.sqrt ((n:ℝ) / ((j:ℝ) * ((n-j:ℕ):ℝ))))
          = (1/2) * Real.log (n:ℝ) - (1/2) * Real.log (j:ℝ) - (1/2) * Real.log ((n:ℝ) - (j:ℝ)) := by
      rw [Real.log_sqrt (by positivity), hcast_nj,
          Real.log_div hnne (by positivity : (j:ℝ)*((n:ℝ)-(j:ℝ)) ≠ 0),
          Real.log_mul hjjne hnjne]
      ring
    have e_P2 :
        Real.log ((n:ℝ)^n / ((j:ℝ)^j * ((n-j:ℕ):ℝ)^(n-j)))
          = (n:ℝ) * Real.log (n:ℝ) - (j:ℝ) * Real.log (j:ℝ)
            - ((n:ℝ) - (j:ℝ)) * Real.log ((n:ℝ) - (j:ℝ)) := by
      rw [hcast_nj, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
          hcast_nj]
      ring
    have hnjcast_pos : (0:ℝ) < ((n-j:ℕ):ℝ) := by rw [hcast_nj]; exact hjnepos
    have hP1a_pos : (0:ℝ) < 1 / Real.sqrt (2 * Real.pi) := by positivity
    have hP1b_pos : (0:ℝ) < Real.sqrt ((n:ℝ) / ((j:ℝ) * ((n-j:ℕ):ℝ))) := by positivity
    have hP2_pos : (0:ℝ) < (n:ℝ) ^ n / ((j:ℝ) ^ j * ((n-j:ℕ):ℝ) ^ (n-j)) := by positivity
    have hP1aP1b_pos :
        (0:ℝ) < (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n:ℝ) / ((j:ℝ) * ((n-j:ℕ):ℝ))) :=
      mul_pos hP1a_pos hP1b_pos
    have hstirlingRHS_pos :
        (0:ℝ) < (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n:ℝ) / ((j:ℝ) * ((n-j:ℕ):ℝ)))
          * ((n:ℝ) ^ n / ((j:ℝ) ^ j * ((n-j:ℕ):ℝ) ^ (n-j))) := mul_pos hP1aP1b_pos hP2_pos
    have e_stirlingRHS :
        Real.log ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n:ℝ) / ((j:ℝ) * ((n-j:ℕ):ℝ)))
            * ((n:ℝ) ^ n / ((j:ℝ) ^ j * ((n-j:ℕ):ℝ) ^ (n-j))))
          = -(1/2) * Real.log (2*Real.pi) + ((1/2) * Real.log (n:ℝ) - (1/2)*Real.log (j:ℝ)
              - (1/2)*Real.log ((n:ℝ)-(j:ℝ)))
            + ((n:ℝ)*Real.log (n:ℝ) - (j:ℝ)*Real.log (j:ℝ)
              - ((n:ℝ)-(j:ℝ))*Real.log ((n:ℝ)-(j:ℝ))) := by
      rw [Real.log_mul hP1aP1b_pos.ne' hP2_pos.ne', Real.log_mul hP1a_pos.ne' hP1b_pos.ne',
          e_P1a, e_P1b, e_P2]
    have e_group :
        Real.log ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n:ℝ) / ((j:ℝ) * ((n-j:ℕ):ℝ)))
            * ((n:ℝ) ^ n / ((j:ℝ) ^ j * ((n-j:ℕ):ℝ) ^ (n-j))) * massartCj j)
          = (-(1/2) * Real.log (2*Real.pi) + ((1/2) * Real.log (n:ℝ) - (1/2)*Real.log (j:ℝ)
              - (1/2)*Real.log ((n:ℝ)-(j:ℝ)))
            + ((n:ℝ)*Real.log (n:ℝ) - (j:ℝ)*Real.log (j:ℝ) - ((n:ℝ)-(j:ℝ))*Real.log ((n:ℝ)-(j:ℝ))))
            + Real.log (massartCj j) := by
      rw [Real.log_mul hstirlingRHS_pos.ne' hCjpos.ne', e_stirlingRHS]
    have hcoeff_pos : (0:ℝ) < (n:ℝ)*ε*A^(j-1)*B^(n-j)/(n:ℝ)^n := by positivity
    have hstirlingWithCj_pos :
        (0:ℝ) < (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt ((n:ℝ) / ((j:ℝ) * ((n-j:ℕ):ℝ)))
          * ((n:ℝ) ^ n / ((j:ℝ) ^ j * ((n-j:ℕ):ℝ) ^ (n-j))) * massartCj j :=
      mul_pos hstirlingRHS_pos hCjpos
    rw [hXdef, Real.log_mul hcoeff_pos.ne' hstirlingWithCj_pos.ne', e_hcoeff, e_group]
    have hAoj : Real.log A - Real.log (j:ℝ) = Real.log (A / (j:ℝ)) :=
      (Real.log_div hApos.ne' hjjne).symm
    have hBonj : Real.log B - Real.log ((n:ℝ)-(j:ℝ)) = Real.log (B / ((n:ℝ)-(j:ℝ))) :=
      (Real.log_div hBpos.ne' hnjne).symm
    have hlogAeq : Real.log A = Real.log (n:ℝ) + Real.log (s + ε/3) := by
      rw [hA_eq, Real.log_mul hnne (by linarith [hs_pos] : (s+ε/3:ℝ) ≠ 0)]
    have hlogjeq : Real.log (j:ℝ) = Real.log (n:ℝ) + Real.log (s - 2*ε/3) := by
      rw [hj_eq, Real.log_mul hnne (by linarith [hεs2] : (s-2*ε/3:ℝ) ≠ 0)]
    have hlognjeq : Real.log ((n:ℝ)-(j:ℝ)) = Real.log (n:ℝ) + Real.log (s' + 2*ε/3) := by
      rw [hnj_eq, Real.log_mul hnne (by linarith [hε3s'] : (s'+2*ε/3:ℝ) ≠ 0)]
    have expand : ((j:ℝ)-1) * Real.log A - ((j:ℝ)*Real.log (j:ℝ)) + (((n:ℝ)-(j:ℝ))*Real.log B
        - ((n:ℝ)-(j:ℝ))*Real.log ((n:ℝ)-(j:ℝ)))
        = ((j:ℝ)*Real.log (A/(j:ℝ)) + ((n:ℝ)-(j:ℝ))*Real.log (B/((n:ℝ)-(j:ℝ)))) - Real.log A := by
      rw [← hAoj, ← hBonj]; ring
    linarith [expand, hlogAeq, hlogjeq, hlognjeq]
  ------------------------------------------------------------------
  -- Step 3: crux identity `j·log(A/j)+(n-j)·log(B/(n-j)) = -n·massartH p ε`,
  -- combined with `massartH_ge_refined` (Lemma 1.37(ii)).
  ------------------------------------------------------------------
  have hqpos : (0:ℝ) < 1 - p := by linarith [hp1]
  have hqepos : (0:ℝ) < (1 - p) - ε := by linarith [hεq]
  have hppos : (0:ℝ) < p + ε := by linarith [hp0]
  have hAq : A = (n:ℝ) * (1 - p) := by rw [hA_eq, hq_eq]
  have hjq : (j:ℝ) = (n:ℝ) * ((1 - p) - ε) := by rw [hj_eq, hqmeps]
  have hs'e_eq : s' + 2*ε/3 = p + ε := by rw [← hpe3]; ring
  have hnjp : (n:ℝ) - (j:ℝ) = (n:ℝ) * (p + ε) := by rw [hnj_eq, hs'e_eq]
  have hAoverj : A / (j:ℝ) = (1 - p) / ((1 - p) - ε) := by
    rw [hAq, hjq]; field_simp
  have hBoverNJ : B / ((n:ℝ) - (j:ℝ)) = p / (p + ε) := by
    rw [hB_eq, hnjp]; field_simp
  have e1 : Real.log (A / (j:ℝ)) = Real.log (1 - p) - Real.log ((1 - p) - ε) := by
    rw [hAoverj, Real.log_div hqpos.ne' hqepos.ne']
  have e2 : Real.log (B / ((n:ℝ) - (j:ℝ))) = Real.log p - Real.log (p + ε) := by
    rw [hBoverNJ, Real.log_div hp0.ne' hppos.ne']
  have hcrux : (j:ℝ) * Real.log (A / j) + ((n:ℝ) - (j:ℝ)) * Real.log (B / ((n:ℝ) - (j:ℝ)))
      = -(n:ℝ) * massartH p ε := by
    rw [e1, e2, hnjp, hjq]
    unfold massartH
    rw [Real.log_div hppos.ne' hp0.ne', Real.log_div hqepos.ne' hqpos.ne']
    ring
  have hHrefined := massartH_ge_refined p ε hp0 hp1 hε hεq
  rw [hpe3, hqe3, ht_eq] at hHrefined
  have hHbound : (j:ℝ) * Real.log (A / j) + ((n:ℝ) - (j:ℝ)) * Real.log (B / ((n:ℝ) - (j:ℝ)))
      ≤ -(n:ℝ) * (ε^2/(2*s'*s) + ε * massartPhi t / t) := by
    rw [hcrux]
    have hmul := mul_le_mul_of_nonneg_left hHrefined hnR.le
    nlinarith [hmul]
  have hlogXbound :
      Real.log X ≤
        Real.log ε - (1/2) * Real.log n - (1/2) * Real.log (2 * Real.pi)
          - (1/2) * Real.log (s - 2*ε/3) - (1/2) * Real.log (s' + 2*ε/3)
          - Real.log (s + ε/3)
          - (n:ℝ) * (ε^2/(2*s'*s) + ε * massartPhi t / t)
          + Real.log (massartCj j) := by
    rw [hlogX]; linarith [hHbound]
  ------------------------------------------------------------------
  -- Step 4: Real.log Y, Y := the goal's RHS.
  ------------------------------------------------------------------
  have hs'pos : 0 < s' := by rw [← hpe3]; linarith [hp0]
  have h1s_eq : 1 - s = s' := hs'_def.symm
  have h1s_pos : (0:ℝ) < 1 - s := by rw [h1s_eq]; exact hs'pos
  set Y : ℝ := (massartCj j / n) * (1 + 2*ε/(3*s')) ^ (-(1:ℝ)/2)
      * Real.exp (-(n:ℝ)*ε*massartPhi t / t + massartPsi t) * massartFLambda n ε s with hYdef
  have h1e_pos : (0:ℝ) < 1 + 2*ε/(3*s') := by positivity
  have hFpos : 0 < massartFLambda n ε s := by
    unfold massartFLambda; positivity
  have hYpos : 0 < Y := by rw [hYdef]; positivity
  have hlogF :
      Real.log (massartFLambda n ε s) =
        Real.log ε + (1/2) * Real.log n - (1/2) * Real.log (2 * Real.pi)
          - (3/2) * Real.log s - (1/2) * Real.log (1 - s)
          - (n:ℝ) * ε^2 / (2 * s * (1 - s)) := by
    have e_F1 : Real.log (ε * Real.sqrt n / Real.sqrt (2*Real.pi))
        = Real.log ε + (1/2) * Real.log (n:ℝ) - (1/2) * Real.log (2*Real.pi) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hε.ne' (by positivity),
          Real.log_sqrt hnR.le, Real.log_sqrt (by positivity : (0:ℝ) ≤ 2*Real.pi)]
      ring
    have e_F2 : Real.log (1 / (s ^ (3/2 : ℝ) * Real.sqrt (1 - s)))
        = -((3/2) * Real.log s) - (1/2) * Real.log (1 - s) := by
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
          Real.log_mul (by positivity) (by positivity), Real.log_rpow hs_pos,
          Real.log_sqrt h1s_pos.le]
      ring
    have hF1_pos : (0:ℝ) < ε * Real.sqrt n / Real.sqrt (2*Real.pi) := by positivity
    have hF2_pos : (0:ℝ) < 1 / (s ^ (3/2 : ℝ) * Real.sqrt (1 - s)) := by positivity
    unfold massartFLambda
    rw [Real.log_mul (mul_pos hF1_pos hF2_pos).ne' (Real.exp_ne_zero _), Real.log_exp,
        Real.log_mul hF1_pos.ne' hF2_pos.ne', e_F1, e_F2]
    ring
  have hCjn_pos : 0 < massartCj j / (n:ℝ) := by positivity
  have hprod1_pos : 0 < (massartCj j / n) * (1 + 2*ε/(3*s')) ^ (-(1:ℝ)/2) := by positivity
  have hprod2_pos :
      0 < (massartCj j / n) * (1 + 2*ε/(3*s')) ^ (-(1:ℝ)/2)
        * Real.exp (-(n:ℝ)*ε*massartPhi t / t + massartPsi t) := by positivity
  have hlogY :
      Real.log Y =
        (Real.log (massartCj j) - Real.log n)
          + (-(1:ℝ)/2) * Real.log (1 + 2*ε/(3*s'))
          + (-(n:ℝ)*ε*massartPhi t / t + massartPsi t)
          + Real.log (massartFLambda n ε s) := by
    rw [hYdef,
        Real.log_mul hprod2_pos.ne' hFpos.ne',
        Real.log_mul hprod1_pos.ne' (Real.exp_ne_zero _),
        Real.log_mul hCjn_pos.ne' (by positivity : ((1:ℝ) + 2*ε/(3*s')) ^ (-(1:ℝ)/2) ≠ 0),
        Real.log_div hCjpos.ne' hnR.ne',
        Real.log_rpow h1e_pos, Real.log_exp]
  ------------------------------------------------------------------
  -- Step 5: identities (a) and (b), then combine via linarith and exponentiate.
  ------------------------------------------------------------------
  -- Identity (a): log(s'+2ε/3) = log(1+2ε/(3s')) + log s'.
  have hidA : Real.log (s' + 2*ε/3) = Real.log (1 + 2*ε/(3*s')) + Real.log s' := by
    have heq : s' + 2*ε/3 = (1 + 2*ε/(3*s')) * s' := by field_simp
    rw [heq, Real.log_mul h1e_pos.ne' hs'pos.ne']
  have hlogs'_eq : Real.log s' = Real.log (1 - s) := by rw [h1s_eq]
  -- Identity (b): massartPsi t = (3/2)·log s − (1/2)·log(s−2ε/3) − log(s+ε/3).
  have hst_pos : (0:ℝ) < s - 2*ε/3 := by linarith [hεs2]
  have hidB : massartPsi t = (3/2) * Real.log s - (1/2) * Real.log (s - 2*ε/3)
      - Real.log (s + ε/3) := by
    have ht' : t = ε / (s - 2*ε/3) := by rw [htdef, hj_eq]; field_simp
    have h1t : 1 + t = (s + ε/3) / (s - 2*ε/3) := by
      rw [eq_div_iff hst_pos.ne', ht', add_mul, one_mul, div_mul_cancel₀ ε hst_pos.ne']
      ring
    have h1t3 : 1 + 2*t/3 = s / (s - 2*ε/3) := by
      have hreassoc :
          (2:ℝ) * (ε/(s-2*ε/3)) / 3 * (s-2*ε/3) = 2 * (ε/(s-2*ε/3) * (s-2*ε/3)) / 3 := by ring
      rw [eq_div_iff hst_pos.ne', ht', add_mul, one_mul, hreassoc, div_mul_cancel₀ ε hst_pos.ne']
      ring
    unfold massartPsi
    rw [h1t, h1t3, Real.log_div (by linarith [hεs2] : (0:ℝ) < s + ε/3).ne' hst_pos.ne',
        Real.log_div hs_pos.ne' hst_pos.ne']
    ring
  have hdiv_eq : (n:ℝ) * ε^2 / (2 * s * (1 - s)) = (n:ℝ) * (ε^2 / (2 * s' * s)) := by
    rw [h1s_eq]; ring
  have hXbound_expr_eq :
      (Real.log ε - (1/2) * Real.log n - (1/2) * Real.log (2 * Real.pi)
        - (1/2) * Real.log (s - 2*ε/3) - (1/2) * Real.log (s' + 2*ε/3)
        - Real.log (s + ε/3)
        - (n:ℝ) * (ε^2/(2*s'*s) + ε * massartPhi t / t)
        + Real.log (massartCj j))
      = ((Real.log (massartCj j) - Real.log n)
        + (-(1:ℝ)/2) * Real.log (1 + 2*ε/(3*s'))
        + (-(n:ℝ)*ε*massartPhi t / t + massartPsi t)
        + (Real.log ε + (1/2) * Real.log n - (1/2) * Real.log (2 * Real.pi)
            - (3/2) * Real.log s - (1/2) * Real.log (1 - s)
            - (n:ℝ) * ε^2 / (2 * s * (1 - s)))) := by
    rw [hidA, hidB, hlogs'_eq, hdiv_eq]
    ring
  have hlogXY : Real.log X ≤ Real.log Y := by
    rw [hlogY, hlogF]
    linarith [hlogXbound, hXbound_expr_eq]
  have hXY : X ≤ Y := by
    have hh := Real.exp_le_exp.mpr hlogXY
    rwa [Real.exp_log hXpos, Real.exp_log hYpos] at hh
  exact hstep1.trans hXY

end SteinGate
