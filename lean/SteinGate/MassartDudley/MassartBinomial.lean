/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 Theorem 2 : the sharp Cramér–Chernoff bound for binomial tails

**Main result.** *Encode Massart (1990), "The Tight Constant in the Dvoretzky–Kiefer–
Wolfowitz Inequality," Ann. Probab. 18(3), 1269–1283 — Theorem 2, the exact Bennett/
Bernstein-type exponential tail bound for a binomial random variable : for
`S ~ Binomial(n,p)`, `q := 1-p`, and any `0 < ε ≤ q`,*
```
  P(S - np > nε) ≤ exp(-n·ε² / (2(p+ε / 3)(q-ε / 3))).
```
*This is a genuine strengthening of both Hoeffding's and Bernstein's inequalities for the
binomial case (Massart's Comment following Theorem 2) : the denominator `2(p+ε / 3)(q-ε / 3)`
is always `≤ 2pq` with equality only as `ε → 0`, so this bound is never worse, and is
strictly sharper away from the boundary.*

**Scope.** This file formalizes Theorem 2 only, **not** Theorem 1 (the sharp DKW sup-norm
constant `P(D_n⁻ > λ) ≤ exp(-2λ²)` itself) — the paper's headline result. Theorem 1's proof
is a ~10-page argument comparing the exact discrete distribution of a random-walk hitting
time (Csáki 1974 / Smirnov 1944, an explicit combinatorial law) against the exact
Brownian-bridge crossing-time density, via a delicate Stirling-refined correction term
(the paper's Proposition 1) — none of which exists in Mathlib, and which is a substantially
larger undertaking than this file. Theorem 2 is a genuinely separable *byproduct* of that
proof (Massart's own Comment 3 + Lemma 1) : it follows from the standard Cramér–Chernoff
computation for the binomial MGF plus a single self-contained calculus lemma (Lemma 1),
with no dependence on the hitting-time machinery.

**Proof route (mirroring Massart's Comment 3 + Lemma 1 exactly).**
1. `mgf_bernoulliReal` — the moment generating function of a single Bernoulli(p) site,
   `E[e^{tX}] = (1-p) + p·e^t`.
2. `mgf_sum_bernoulliReal` — for `n` iid Bernoulli(p) sites, the MGF of the sum is
   `((1-p) + p·e^t)^n` (`ProbabilityTheory.iIndepFun_pi` + `mgf_sum_of_identDistrib`).
3. `measure_ge_le_exp_mul_mgf` (Mathlib's Chernoff bound) at the *specific* optimal tilt
   `t* = log((p+ε)q / (p(q-ε)))` (Massart's own optimal choice — the standard
   Cramér–Chernoff argument, not re-derived by calculus of variations but plugged in
   directly and its optimality confirmed algebraically) gives
   `P(S ≥ n(p+ε)) ≤ exp(-n·h(p,ε))`, where `h(p,ε) := (p+ε)log((p+ε) / p) + (q-ε)log((q-ε) / q)`
   is Massart's Cramér-transform function (Lemma 1's `h`).
4. **Lemma 1** : `h(p,ε) ≥ ε² / (2(p+ε / 3)(q-ε / 3))` — the one genuinely analytic step, via
   Massart's own identity reducing the difference to a manifestly monotone function of `ε`
   (his page-1273 computation : `h(p,ε) − ε² / (2(p+ε / 3)(q−ε / 3)) − εφ(t) / t` equals an explicit
   expression whose `ε`-derivative is `(ε³ / 9)p⁻¹(p+ε / 3)⁻² > 0` and which vanishes at `ε=0`;
   `φ(t) / t ≥ 0` since `φ` is a nonnegative function, `φ(0)=0` and `φ' > 0`).
5. Combine 3+4 to get Theorem 2.

**Reference.** P. Massart (1990), *Ann. Probab.* **18**(3), 1269–1283, Theorem 2 + Comment 3
+ Lemma 1 (pp. 1271–1273); corpus PDF `references / tight-constant.pdf` (OCR'd / read visually
this session, page images).

**File scope (2026-08-02 split).** This file contains only the Theorem 2 tail-bound chain
above — `mgf_bernoulliReal` through `massart_binomial_tail_bound` (Step 5). The much longer,
logically separate certified-numerics development towards Massart's **Lemma 2**
(`massartPsi`, `massartT`, the 86-interval rational grid, `massart_lemma2`) — needed only by
`MassartProp136*.lean` downstream, not by Theorem 2 itself — now lives in
`lean/SteinGate/MassartDudley/MassartLemma2.lean`, which imports this file. For a first reading,
stop at `massart_binomial_tail_bound`.
-/
import Mathlib
import SteinGate.Lattice.LeeYangIID

namespace SteinGate

open MeasureTheory ProbabilityTheory Real

/-! ## Step 1–2 : the MGF of a sum of iid Bernoulli sites -/

/-- **The MGF of a single Bernoulli(q) site.** `E[e^{tX}] = (1-q) + q·e^t`, the real analogue
of `charFun_bernoulliReal`. -/
lemma mgf_bernoulliReal (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    mgf id (bernoulliReal q) t = (1 - q) + q * Real.exp t := by
  rw [mgf, bernoulliReal,
    integral_add_measure
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - q)]
  simp

/-- **The MGF of a sum of `n` iid Bernoulli(p) sites** (`Measure.pi`, coordinate sum) :
`E[e^{tS}] = ((1-p) + p·e^t)^n`. -/
lemma mgf_sum_bernoulliReal (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    mgf (fun x : Fin n → ℝ => ∑ i, x i) (Measure.pi (fun _ : Fin n => bernoulliReal p)) t
      = ((1 - p) + p * Real.exp t) ^ n := by
  haveI : IsProbabilityMeasure (bernoulliReal p) := isProbabilityMeasure_bernoulliReal p hp0 hp1
  have hindep : iIndepFun (fun i (x : Fin n → ℝ) => x i)
      (Measure.pi (fun _ : Fin n => bernoulliReal p)) :=
    iIndepFun_pi (X := fun _ : Fin n => id) (fun _ => aemeasurable_id)
  have hmeas : ∀ i : Fin n, Measurable (fun x : Fin n → ℝ => x i) := fun i => measurable_pi_apply i
  have heq : (fun x : Fin n → ℝ => ∑ i, x i)
      = ∑ i : Fin n, (fun x : Fin n → ℝ => x i) := by
    funext x; simp
  rw [heq, hindep.mgf_sum hmeas]
  have hfactor : ∀ i : Fin n, mgf (fun x : Fin n → ℝ => x i)
      (Measure.pi (fun _ : Fin n => bernoulliReal p)) t = (1 - p) + p * Real.exp t := by
    intro i
    have hpm : MeasurePreserving (fun x : Fin n → ℝ => x i)
        (Measure.pi (fun _ : Fin n => bernoulliReal p)) (bernoulliReal p) :=
      measurePreserving_eval (fun _ : Fin n => bernoulliReal p) i
    have hmap : (∫ ω, Real.exp (t * (fun x : Fin n → ℝ => x i) ω)
        ∂(Measure.pi (fun _ : Fin n => bernoulliReal p)))
      = ∫ y, Real.exp (t * y) ∂(bernoulliReal p) := by
      have step := integral_map (φ := fun x : Fin n → ℝ => x i)
        (μ := Measure.pi (fun _ : Fin n => bernoulliReal p)) hpm.measurable.aemeasurable
        (f := fun y => Real.exp (t * y))
        (hpm.map_eq ▸ Measurable.aestronglyMeasurable
          (Real.measurable_exp.comp (measurable_const_mul t)))
      rw [hpm.map_eq] at step
      exact step.symm
    rw [mgf, hmap]
    exact mgf_bernoulliReal p hp0 hp1 t
  rw [Finset.prod_congr rfl fun i _ => hfactor i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ## Step 4 : Lemma 1 — the Cramér-transform lower bound

Künsch's ledger calls this "Massart's Lemma 1"; it is the one genuinely analytic
ingredient beyond the standard Chernoff / MGF machinery above. Massart's own proof
introduces two auxiliary functions :

* `massartPhi (t) := t − 3t² / (2(3+2t)) − log(1+t)`, shown nonnegative for `t ≥ 0`
  via `φ(0) = 0` and `φ'(t) = t³ / ((3+2t)²(1+t)) ≥ 0` (a clean rational derivative
  once the function is written with a single cleared denominator — the naive
  `t − t² / (2(1+2t / 3)) − log(1+t)` form is mathematically identical but its nested
  fraction makes `field_simp` / `ring` unstable on the derivative computation).
* `massartGhat (x, ε) := x log x − x log(x−ε) − 3ε² / (2(3x−2ε)) − ε`, shown
  nonnegative in `ε` for any *fixed* `x` with `0 ≤ ε < x`, via the same
  `Ghat(x,0) = 0` / `∂Ghat / ∂ε = ε³ / ((x−ε)(3x−2ε)²) ≥ 0` argument. Crucially `x` is
  held independent of `ε` during differentiation — plugging in `x = p+ε` only
  *after* establishing nonnegativity for every fixed `x` (this is the subtlety in
  Massart's own proof : differentiating the expression with `x = p+ε` substituted
  throughout would reintroduce a log term and lose the clean rational derivative).

Massart's master identity connects the two via the substitution `t = ε / (q−ε)`
(`q := 1−p`), after which the entropy function's own `log` terms cancel exactly
against `Ghat`'s and `φ`'s, leaving a purely rational leftover identity (`hrational`
below) that resolves to `1 / (q−ε / 3) = 1 + 3(p+ε / 3) / (3q−ε)`, confirmed independently
by direct algebra. -/

/-- **Massart's entropy function** `h(p,ε) = (p+ε)log((p+ε) / p) + (q-ε)log((q-ε) / q)`,
`q := 1-p` — the Cramér-transform rate function for `Bernoulli(p)`. -/
noncomputable def massartH (p ε : ℝ) : ℝ :=
  (p+ε)*Real.log ((p+ε) / p) + (1-p-ε)*Real.log ((1-p-ε) / (1-p))

/-- **The `Ghat` auxiliary function** (Massart's Prop. proof, "we set `x = p+ε`" step,
formalized with `x` kept as an independent fixed parameter — see the module-level
note on why this independence is essential). Redefined with the cleared denominator
`3ε² / (2(3x-2ε))` (`= ε² / (2(x-2ε / 3))`) for `field_simp` / `ring` stability. -/
noncomputable def massartGhat (x ε : ℝ) : ℝ :=
  x*Real.log x - x*Real.log (x-ε) - 3*ε^2 / (2*(3*x-2*ε)) - ε

/-- **The `φ` auxiliary function** (Massart's Lemma 1, eq. (2.6) / analogous — see the
module-level note). Redefined with the cleared denominator `3t² / (2(3+2t))`
(`= t² / (2(1+2t / 3))`) for `field_simp` / `ring` stability. -/
noncomputable def massartPhi (t : ℝ) : ℝ := t - 3*t^2 / (2*(3+2*t)) - Real.log (1+t)

/-- `φ`'s derivative : `φ'(t) = t³ / ((3+2t)²(1+t))`. -/
theorem massartPhi_hasDerivAt (t : ℝ) (ht : -1 < t) :
    HasDerivAt massartPhi (t^3 / ((3+2*t)^2*(1+t))) t := by
  have h1 : (2 : ℝ)*(3+2*t) ≠ 0 := by intro hc; nlinarith
  have h2 : (1 : ℝ)+t ≠ 0 := by linarith
  have hb2 : HasDerivAt (fun x : ℝ => (2 : ℝ)*(3+2*x)) (4 : ℝ) t := by
    have e0 := (hasDerivAt_id t).const_mul (2 : ℝ)
    have e1 := e0.const_add (3 : ℝ)
    have e2 := e1.const_mul (2 : ℝ)
    norm_num at e2
    exact e2
  have hb1 : HasDerivAt (fun x : ℝ => (1 : ℝ)+x) (1 : ℝ) t := (hasDerivAt_id t).const_add (1 : ℝ)
  have hp2 : HasDerivAt (fun x : ℝ => (3 : ℝ)*x^2) (3*(2*t)) t := by
    have := (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
    simpa using this
  have hderiv2 : HasDerivAt (fun x : ℝ => 3*x^2 / (2*(3+2*x)))
      ((3*(2*t)*(2*(3+2*t)) - 3*t^2*4) / (2*(3+2*t))^2) t :=
    hp2.div hb2 h1
  have hderiv3 : HasDerivAt (fun x : ℝ => Real.log (1+x)) ((1+t)⁻¹) t := by
    have := hb1.log h2
    simpa using this
  have hfinal : HasDerivAt (fun x : ℝ => x - 3*x^2 / (2*(3+2*x)) - Real.log (1+x))
      (1 - (3*(2*t)*(2*(3+2*t)) - 3*t^2*4) / (2*(3+2*t))^2 - (1+t)⁻¹) t :=
    ((hasDerivAt_id t).sub hderiv2).sub hderiv3
  have heq : (1 - (3*(2*t)*(2*(3+2*t)) - 3*t^2*4) / (2*(3+2*t))^2 - (1+t)⁻¹)
      = t^3 / ((3+2*t)^2*(1+t)) := by
    rw [show ((2 : ℝ)*(3+2*t))^2 = 4*(3+2*t)^2 from by ring]
    have hne1 : (3 : ℝ)+2*t ≠ 0 := by intro hc; apply h1; rw [hc]; ring
    have hd2 : ((3 : ℝ)+2*t)^2 ≠ 0 := pow_ne_zero 2 hne1
    set D := ((3 : ℝ)+2*t)^2 with hDdef
    have key : (1 - (3*(2*t)*(2*(3+2*t)) - 3*t^2*4) / (4*D) - (1+t)⁻¹) * (4*D*(1+t))
        = (t^3 / (D*(1+t))) * (4*D*(1+t)) := by
      field_simp
      rw [hDdef]; ring
    have h4D : (4*D*(1+t) : ℝ) ≠ 0 := by positivity
    exact mul_right_cancel₀ h4D key
  rw [heq] at hfinal
  exact hfinal

/-- **`φ(t) ≥ 0` for `t ≥ 0`** — via `φ(0) = 0` and monotonicity from the nonnegative
derivative on `[0,∞)`. -/
theorem massartPhi_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ massartPhi t := by
  have hcont : ContinuousOn massartPhi (Set.Ici (0 : ℝ)) := by
    intro x hx
    simp only [Set.mem_Ici] at hx
    exact (massartPhi_hasDerivAt x (by linarith)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ massartPhi (Set.Ioi (0 : ℝ)) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    exact (massartPhi_hasDerivAt x (by linarith)).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv massartPhi x := by
    rw [interior_Ici]
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hd := massartPhi_hasDerivAt x (by linarith)
    rw [hd.deriv]
    positivity
  have hmono : MonotoneOn massartPhi (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (by rw [interior_Ici]; exact hdiff) hderiv_nonneg
  have h0 : massartPhi 0 = 0 := by simp [massartPhi]
  have hle := hmono (Set.self_mem_Ici) (Set.mem_Ici.mpr ht) ht
  linarith [h0 ▸ hle]

/-- `Ghat`'s derivative in `ε`, for fixed `x` — `∂Ghat / ∂ε = ε³ / ((x-ε)(3x-2ε)²)`. -/
theorem massartGhat_hasDerivAt (x : ℝ) (hx : 0 < x) (ε : ℝ) (_hε0 : 0 ≤ ε) (hεx : ε < x) :
    HasDerivAt (fun e => massartGhat x e) (ε^3 / ((x-ε)*(3*x-2*ε)^2)) ε := by
  have hxεpos : 0 < x - ε := by linarith
  have hxεne : x - ε ≠ 0 := ne_of_gt hxεpos
  have h3x2ε : 0 < 3*x - 2*ε := by linarith
  have h3x2εne : (2 : ℝ)*(3*x-2*ε) ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun _ : ℝ => x*Real.log x) (0 : ℝ) ε := hasDerivAt_const ε _
  have hb1 : HasDerivAt (fun e : ℝ => x - e) (-1 : ℝ) ε := (hasDerivAt_id ε).const_sub x
  have hd2 : HasDerivAt (fun e : ℝ => x*Real.log (x-e)) (x*(-1 / (x-ε))) ε := by
    have := (hb1.log hxεne).const_mul x
    convert this using 1
  have hb2 : HasDerivAt (fun e : ℝ => (2 : ℝ)*(3*x-2*e)) (-4 : ℝ) ε := by
    have e1 : HasDerivAt (fun e : ℝ => (2 : ℝ)*e) (2 : ℝ) ε := by
      simpa using (hasDerivAt_id ε).const_mul (2 : ℝ)
    have e2 := (e1.const_sub (3*x))
    have e3 := e2.const_mul (2 : ℝ)
    norm_num at e3
    exact e3
  have hp2 : HasDerivAt (fun e : ℝ => 3*e^2) (3*(2*ε)) ε := by
    have := (hasDerivAt_pow 2 ε).const_mul (3 : ℝ)
    simpa using this
  have hd3 : HasDerivAt (fun e : ℝ => 3*e^2 / (2*(3*x-2*e)))
      ((3*(2*ε)*(2*(3*x-2*ε)) - 3*ε^2*(-4)) / (2*(3*x-2*ε))^2) ε :=
    hp2.div hb2 h3x2εne
  have hd4 : HasDerivAt (fun e : ℝ => e) (1 : ℝ) ε := hasDerivAt_id ε
  have hfinal : HasDerivAt (fun e : ℝ => x*Real.log x - x*Real.log (x-e) - 3*e^2 / (2*(3*x-2*e)) -
    e)
      (0 - x*(-1 / (x-ε)) - (3*(2*ε)*(2*(3*x-2*ε)) - 3*ε^2*(-4)) / (2*(3*x-2*ε))^2 - 1) ε :=
    ((hd1.sub hd2).sub hd3).sub hd4
  have heq : (0 - x*(-1 / (x-ε)) - (3*(2*ε)*(2*(3*x-2*ε)) - 3*ε^2*(-4)) / (2*(3*x-2*ε))^2 - 1)
      = ε^3 / ((x-ε)*(3*x-2*ε)^2) := by
    rw [show ((2 : ℝ)*(3*x-2*ε))^2 = 4*(3*x-2*ε)^2 from by ring]
    have hne1 : (3*x-2*ε) ≠ 0 := ne_of_gt h3x2ε
    have hX : (3*x-2*ε)^2 ≠ 0 := pow_ne_zero 2 hne1
    set D := (3*x-2*ε)^2 with hDdef
    have key : (0 - x*(-1 / (x-ε)) - (3*(2*ε)*(2*(3*x-2*ε)) - 3*ε^2*(-4)) / (4*D) - 1) * (4*D*(x-ε))
        = (ε^3 / ((x-ε)*D)) * (4*D*(x-ε)) := by
      field_simp
      rw [hDdef]; ring
    have h4D : (4*D*(x-ε) : ℝ) ≠ 0 := by positivity
    exact mul_right_cancel₀ h4D key
  rw [heq] at hfinal
  exact hfinal

/-- **`Ghat(x,ε) ≥ 0` for fixed `x > 0` and `0 ≤ ε < x`** — via `Ghat(x,0) = 0` and
monotonicity in `ε` from the nonnegative derivative. -/
theorem massartGhat_nonneg (x : ℝ) (hx : 0 < x) (ε : ℝ) (hε0 : 0 ≤ ε) (hεx : ε < x) :
    0 ≤ massartGhat x ε := by
  have hcont : ContinuousOn (fun e => massartGhat x e) (Set.Icc (0 : ℝ) ε) := by
    intro y hy
    simp only [Set.mem_Icc] at hy
    exact (massartGhat_hasDerivAt x hx y hy.1 (by linarith)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun e => massartGhat x e) (interior (Set.Icc (0 : ℝ) ε)) := by
    rw [interior_Icc]
    intro y hy
    simp only [Set.mem_Ioo] at hy
    exact (massartGhat_hasDerivAt x hx y hy.1.le
      (by linarith)).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ y ∈ interior (Set.Icc (0 : ℝ) ε),
      0 ≤ deriv (fun e => massartGhat x e) y := by
    rw [interior_Icc]
    intro y hy
    simp only [Set.mem_Ioo] at hy
    have hd := massartGhat_hasDerivAt x hx y hy.1.le (by linarith)
    rw [hd.deriv]
    have h1 : 0 < x - y := by linarith
    have h2 : 0 < 3*x - 2*y := by linarith
    have h3 : 0 < y := hy.1
    positivity
  have hmono : MonotoneOn (fun e => massartGhat x e) (Set.Icc (0 : ℝ) ε) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) hcont hdiff hderiv_nonneg
  have h0 : massartGhat x 0 = 0 := by simp [massartGhat]
  have hle := hmono (Set.left_mem_Icc.mpr hε0) (Set.right_mem_Icc.mpr hε0) hε0
  linarith [h0 ▸ hle]

/-- **The master identity** connecting `massartH`, `massartGhat`, and `massartPhi`
via `t = ε / (q-ε)` — Massart's Lemma 1(ii) derivation, verified independently by
direct symbolic / numeric computation before formalizing. -/
theorem massart_master_identity (p ε : ℝ) (hp0 : 0 < p) (_hp1 : p < 1) (hε0 : 0 < ε)
    (hεq : ε < 1 - p) :
    massartH p ε - ε^2 / (2*(p+ε / 3)*((1-p)-ε / 3))
      = massartGhat (p+ε) ε + ε * massartPhi (ε / ((1-p)-ε)) / (ε / ((1-p)-ε)) := by
  set q := 1 - p with hq
  have hqpos : 0 < q := by linarith
  have hqε : 0 < q - ε := by linarith
  have hpε : 0 < p + ε := by linarith
  have lemA : ε * massartPhi (ε / (q-ε)) / (ε / (q-ε))
      = ε - 3*ε^2 / (2*(3*q-ε)) + (q-ε)*(Real.log (q-ε) - Real.log q) := by
    set t := ε / (q-ε) with htdef
    have ht0 : 0 < t := by rw [htdef]; positivity
    have h1t : (1 : ℝ) + t = q / (q-ε) := by rw [htdef]; field_simp; ring
    have hlog1t : Real.log (1+t) = Real.log q - Real.log (q-ε) := by
      rw [h1t, Real.log_div (ne_of_gt hqpos) (ne_of_gt hqε)]
    have h32t : (3 : ℝ) + 2*t = (3*q-ε) / (q-ε) := by
      rw [htdef, eq_div_iff (ne_of_gt hqε)]; field_simp; ring
    have h3qε : (0 : ℝ) < 3*q - ε := by linarith
    unfold massartPhi
    rw [hlog1t, h32t]
    have htne : t ≠ 0 := ne_of_gt ht0
    have h3qεne : (3 : ℝ)*q-ε ≠ 0 := ne_of_gt h3qε
    rw [htdef]
    field_simp
    ring
  have lemB : massartGhat (p+ε) ε
      = (p+ε)*(Real.log (p+ε) - Real.log p) - ε^2 / (2*(p+ε / 3)) - ε := by
    unfold massartGhat
    have hxe : (p+ε) - ε = p := by ring
    have h3xe : 3*(p+ε) - 2*ε = 3*p+ε := by ring
    rw [hxe, h3xe]
    have hpε3 : (p+ε / 3) ≠ 0 := by intro hc; linarith [hε0]
    have h3pε : (3*p+ε) ≠ 0 := by intro hc; linarith [hp0, hε0]
    have hval : ε^2 / (2*(p+ε / 3)) = 3*ε^2 / (2*(3*p+ε)) := by
      field_simp
    rw [hval]; ring
  have hrational : ε^2 / (2*(p+ε / 3)) + 3*ε^2 / (2*(3*q-ε)) = ε^2 / (2*(p+ε / 3)*(q-ε / 3)) := by
    have h3qε : 0 < 3*q - ε := by linarith
    have hpε3 : 0 < p+ε / 3 := by linarith
    have hqε3 : 0 < q-ε / 3 := by linarith
    have key : (q - ε / 3) * (3*q - ε) = 3*(q-ε / 3)^2 := by rw [hq]; ring
    rw [div_add_div _ _ (by positivity) (by positivity), eq_div_iff (by positivity)]
    field_simp
    nlinarith [key, hq]
  have hHeq : massartH p ε
      = (p+ε)*(Real.log (p+ε) - Real.log p) + (q-ε)*(Real.log (q-ε) - Real.log q) := by
    unfold massartH
    rw [Real.log_div (ne_of_gt hpε) (ne_of_gt hp0), Real.log_div (ne_of_gt hqε) (ne_of_gt hqpos)]
  rw [hHeq, lemB, lemA]
  linarith [hrational]

/-- **Lemma 1** : `h(p,ε) ≥ ε² / (2(p+ε / 3)(q-ε / 3))`, `q = 1-p` — Massart's sharpening
of the Cramér transform bound. Combines the master identity with the two
nonnegativity results. -/
theorem massartH_ge (p ε : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) (hεq : ε < 1 - p) :
    ε^2 / (2*(p+ε / 3)*((1-p)-ε / 3)) ≤ massartH p ε := by
  set q := 1 - p with hq
  have hqpos : 0 < q := by linarith
  have hqε : 0 < q - ε := by linarith
  rw [← sub_nonneg, massart_master_identity p ε hp0 hp1 hε0 hεq]
  have h1 : 0 ≤ massartGhat (p+ε) ε := massartGhat_nonneg (p+ε) (by linarith) ε hε0.le (by linarith)
  have h2 : 0 ≤ ε * massartPhi (ε / (q-ε)) / (ε / (q-ε)) := by
    have ht0 : 0 < ε / (q-ε) := by positivity
    have hφ : 0 ≤ massartPhi (ε / (q-ε)) := massartPhi_nonneg _ ht0.le
    positivity
  linarith

/-- **Lemma 1(ii), refined form** (Massart 1990, the exact statement used by
Proposition 1 for Theorem 1 — the sharp sup-norm DKW constant) : with
`t = ε / (q-ε)`,

    h(p,ε) ≥ ε² / (2(p+ε / 3)(q-ε / 3)) + ε·φ(t) / t.

This is `massartH_ge` sharpened by *keeping* the `εφ(t) / t` term instead of
discarding it — the two proofs share the same master identity, only the final
step differs (`massartH_ge` drops `massartGhat`'s contribution as well as
keeping φ's; here we drop only `massartGhat`'s, since `massartGhat ≥ 0` is the
only piece not already present on the right). -/
theorem massartH_ge_refined (p ε : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε)
    (hεq : ε < 1 - p) :
    ε^2 / (2*(p+ε / 3)*((1-p)-ε / 3)) + ε * massartPhi (ε / ((1-p)-ε)) / (ε / ((1-p)-ε))
      ≤ massartH p ε := by
  rw [← sub_nonneg]
  have heq := massart_master_identity p ε hp0 hp1 hε0 hεq
  have h1 : 0 ≤ massartGhat (p+ε) ε := massartGhat_nonneg (p+ε) (by linarith) ε hε0.le (by linarith)
  linarith [heq]

/-! ## Step 5 : Theorem 2 — the sharp Cramér-Chernoff binomial tail bound -/

/-- **Massart 1990, Theorem 2.** For `n` iid Bernoulli(p) sites (as coordinates of
`Measure.pi (fun _ : Fin n => bernoulliReal p)`, occupation count
`S := ∑ i, x i`), any `0 < ε` with `ε < 1-p` (a strict form of `ε ≤ q`; the boundary
case `ε = q` needs a separate continuity argument not included here, see the
module docstring), and `q := 1-p` :
```
  P(S ≥ n(p+ε)) ≤ exp(-n·ε² / (2(p+ε / 3)(q-ε / 3))).
```
The proof : Mathlib's Chernoff bound (`measure_ge_le_exp_mul_mgf`) at the optimal
tilt `t* = log((p+ε)q / (p(q-ε)))` gives `P(S≥n(p+ε)) ≤ exp(-n·h(p,ε))` (the
standard Cramér-Chernoff computation, Massart's Comment 3); `massartH_ge` (Lemma 1)
then gives the sharper bound. -/
theorem massart_binomial_tail_bound (n : ℕ) (p ε : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 < ε) (hεq : ε < 1 - p) :
    (Measure.pi (fun _ : Fin n => bernoulliReal p)).real
        {x : Fin n → ℝ | (n : ℝ)*(p+ε) ≤ ∑ i, x i}
      ≤ Real.exp (-(n : ℝ) * (ε^2 / (2*(p+ε / 3)*((1-p)-ε / 3)))) := by
  set q := 1 - p with hq
  have hqpos : 0 < q := by linarith
  have hqε : 0 < q - ε := by linarith
  have hpε : 0 < p + ε := by linarith
  haveI : IsProbabilityMeasure (bernoulliReal p) :=
    isProbabilityMeasure_bernoulliReal p hp0.le hp1.le
  set μ := Measure.pi (fun _ : Fin n => bernoulliReal p) with hμ
  set S : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i with hS
  set tstar := Real.log ((p+ε)*q / (p*(q-ε))) with htstar
  have hratio_pos : 0 < (p+ε)*q / (p*(q-ε)) := by positivity
  have htstar_nonneg : 0 ≤ tstar := by
    rw [htstar]
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hpε hqpos, mul_pos hp0 hqε]
  -- integrability of exp(t*·S) via the a.e. {0,1}-support of each coordinate
  have hae_coord : ∀ i : Fin n, ∀ᵐ x ∂μ, x i = 0 ∨ x i = 1 := by
    intro i
    have hpm := measurePreserving_eval (fun _ : Fin n => bernoulliReal p) i
    have h := ae_bernoulliReal_zero_or_one p
    rw [← hpm.map_eq] at h
    exact (ae_map_iff hpm.measurable.aemeasurable measurableSet_zero_or_one).mp h
  have hae_all : ∀ᵐ x ∂μ, ∀ i, x i = 0 ∨ x i = 1 := (ae_all_iff).mpr hae_coord
  have hSmeas : Measurable S := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hint : Integrable (fun x => Real.exp (tstar * S x)) μ := by
    have hbound : ∀ᵐ x ∂μ, Real.exp (tstar * S x) ≤ Real.exp (tstar*n) := by
      filter_upwards [hae_all] with x hx
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ htstar_nonneg
      calc S x ≤ ∑ _i : Fin n, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            rcases hx i with h0 | h1
            · rw [h0]; norm_num
            · rw [h1]
        _ = n := by simp
    exact Integrable.mono' (integrable_const (Real.exp (tstar*n)))
      (Real.measurable_exp.comp ((measurable_const_mul tstar).comp hSmeas)).aestronglyMeasurable
      (hbound.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hx)
  -- Chernoff bound at t = tstar
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := μ) (X := S) ((n : ℝ)*(p+ε)) htstar_nonneg hint
  -- compute the MGF at tstar and the resulting exponent
  have hmgfS : mgf S μ tstar = ((1-p)+p*Real.exp tstar)^n := mgf_sum_bernoulliReal n p hp0.le hp1.le
    tstar
  have hexp_tstar : Real.exp tstar = (p+ε)*q / (p*(q-ε)) := Real.exp_log hratio_pos
  have hmgfval : (1-p)+p*Real.exp tstar = q / (q-ε) := by
    rw [hexp_tstar, ← hq]; field_simp; ring
  have hexponent : -tstar*(p+ε) + Real.log ((1-p)+p*Real.exp tstar) = -massartH p ε := by
    rw [hmgfval]
    have hHeq : massartH p ε
        = (p+ε)*(Real.log (p+ε) - Real.log p) + (q-ε)*(Real.log (q-ε) - Real.log q) := by
      unfold massartH
      rw [Real.log_div (ne_of_gt hpε) (ne_of_gt hp0), Real.log_div (ne_of_gt hqε) (ne_of_gt hqpos)]
    rw [hHeq, htstar]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (ne_of_gt hpε) (ne_of_gt hqpos),
      Real.log_mul (ne_of_gt hp0) (ne_of_gt hqε), Real.log_div (ne_of_gt hqpos) (ne_of_gt hqε)]
    ring
  calc μ.real {x | (n : ℝ)*(p+ε) ≤ S x}
      ≤ Real.exp (-tstar * ((n : ℝ)*(p+ε))) * mgf S μ tstar := hchernoff
    _ = Real.exp ((n : ℝ)*(-tstar*(p+ε) + Real.log ((1-p)+p*Real.exp tstar))) := by
        rw [hmgfS]
        have hpos : (0 : ℝ) < (1-p)+p*Real.exp tstar := by rw [hmgfval]; positivity
        have hstep : ((1-p)+p*Real.exp tstar)^n
            = Real.exp ((n : ℝ)*Real.log ((1-p)+p*Real.exp tstar)) := by
          rw [Real.exp_nat_mul, Real.exp_log hpos]
        rw [hstep, ← Real.exp_add]
        congr 1
        ring
    _ = Real.exp ((n : ℝ)*(-massartH p ε)) := by rw [hexponent]
    _ ≤ Real.exp (-(n : ℝ) * (ε^2 / (2*(p+ε / 3)*((1-p)-ε / 3)))) := by
        apply Real.exp_le_exp.mpr
        have := massartH_ge p ε hp0 hp1 hε0 hεq
        nlinarith [this]


end SteinGate
