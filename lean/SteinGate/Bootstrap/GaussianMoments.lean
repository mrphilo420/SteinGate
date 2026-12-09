/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Gaussian Fourth Moment and the Unconditional Gaussian Bootstrap

Lean 4 artifact for the paper "A spatial Cramér–von Mises test for
independence of random fields".

Mathlib (v4.30.0-rc1) provides the mean, variance, and `MemLp` of
`gaussianReal`, but no fourth-moment formula.  This file derives

$$\int x^4 \,d\mathcal{N}(0,1)(x) \;=\; 3$$

by differentiating the Gaussian characteristic function
$\psi(t) = e^{-t^2/2}$ four times (the moment-differentiability theorem
turns $\psi^{(4)}(0) = 3$ into $i^4 \mathbb{E}[X^4] = 3$), and uses it
to discharge the last hypothesis of the bootstrap theorems of
`BootstrapSum.lean`.  Keystones:

* `iteratedDeriv_four_G` — $\psi^{(4)}(0) = 3$.
* `integral_pow_four_gaussianReal` — $\int x^4 \,d\mathcal{N}(0,1) = 3$.
* `integral_sq_gaussianReal` — $\int x^2 \,d\mathcal{N}(0,1) = 1$.
* `variance_sq_sub_one_gaussianReal` — $\mathrm{Var}(x^2 - 1) = 2$ under
  $\mathcal{N}(0,1)$ (the variance of a centered $\chi^2_1$ variable).
* `gaussian_bootRem_chebyshev` — **Theorem S4's truncation bound for the actual Gaussian
  bootstrap $\xi_j = Z_j^2 - 1$, with no remaining moment hypotheses**: for
  pairwise-independent $Z_j$ with $\mathrm{law}(Z_j) = \mathcal{N}(0,1)$,
  $\mathbb{P}(\varepsilon \le |\sum_{j \in [B, J)} c_j (Z_j^2 - 1)|) \le
  \mathrm{remainderVar}(B) / \varepsilon^2$.
-/
import Mathlib
import SteinGate.Bootstrap.BootstrapSum

namespace SteinGate

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

/-! ## The derivative ladder of $\psi(t) = e^{-t^2/2}$ -/

/--
**Standard Gaussian characteristic function.** *$G(t) := e^{-t^2/2}$ as a complex-valued
function of a real variable* — the standard Gaussian $\psi(t) = \mathbb{E}[e^{itX}]$ for
$X \sim \mathcal{N}(0,1)$.
-/
noncomputable def G : ℝ → ℂ := fun t => Complex.exp (-((t : ℂ) ^ 2 / 2))

/--
**$G$ is the charFun of `gaussianReal 0 1`.** *Pointwise identity
`charFun (gaussianReal 0 1) t = G(t) = e^{-t^2/2}$.* Used to substitute $G$ for
`charFun` in `iteratedDeriv_charFun_zero`.
-/
lemma charFun_gaussian_eq_G : charFun (gaussianReal 0 1) = G := by
  funext t
  rw [charFun_gaussianReal]
  unfold G
  congr 1
  push_cast
  ring

private lemma hasDerivAt_coe (t : ℝ) :
    HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
  simpa using (hasDerivAt_id ((t : ℝ) : ℂ)).comp_ofReal

lemma hasDerivAt_G (t : ℝ) : HasDerivAt G (-(t : ℂ) * G t) t := by
  have hin : HasDerivAt (fun s : ℝ => -((s : ℂ) ^ 2 / 2)) (-(t : ℂ)) t := by
    have := (((hasDerivAt_pow 2 (((t : ℝ)) : ℂ)).div_const 2).neg).comp_ofReal
    simpa using this
  have h := hin.cexp
  convert h using 1 <;> first | rfl | (unfold G; ring)

lemma hasDerivAt_G1 (t : ℝ) :
    HasDerivAt (fun u : ℝ => -(u : ℂ) * G u) (((t : ℂ) ^ 2 - 1) * G t) t := by
  have h := ((hasDerivAt_coe t).neg).mul (hasDerivAt_G t)
  convert h using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring) | ring

lemma hasDerivAt_G2 (t : ℝ) :
    HasDerivAt (fun u : ℝ => ((u : ℂ) ^ 2 - 1) * G u)
      ((3 * (t : ℂ) - (t : ℂ) ^ 3) * G t) t := by
  have hp : HasDerivAt (fun u : ℝ => ((u : ℂ) ^ 2 - 1)) (2 * (t : ℂ)) t := by
    have := ((hasDerivAt_coe t).pow 2).sub_const 1
    convert this using 1 <;> first | rfl | (funext x; ring) | (push_cast; ring)
  have h := hp.mul (hasDerivAt_G t)
  convert h using 1 <;> first | rfl | (simp only [Pi.neg_apply, Pi.mul_apply]; ring) | ring

lemma hasDerivAt_G3 (t : ℝ) :
    HasDerivAt (fun u : ℝ => (3 * (u : ℂ) - (u : ℂ) ^ 3) * G u)
      ((3 - 6 * (t : ℂ) ^ 2 + (t : ℂ) ^ 4) * G t) t := by
  have hp : HasDerivAt (fun u : ℝ => (3 * (u : ℂ) - (u : ℂ) ^ 3))
      (3 - 3 * (t : ℂ) ^ 2) t := by
    have h3 := (hasDerivAt_coe t).const_mul (3 : ℂ)
    have hc := (hasDerivAt_coe t).pow 3
    have := h3.sub hc
    convert this using 1 <;> first | rfl | (funext x; ring) | (push_cast; ring)
  have h := hp.mul (hasDerivAt_G t)
  convert h using 1 <;> first | rfl | (simp only [Pi.neg_apply, Pi.mul_apply]; ring) | ring

/--
**Fourth derivative of $G$ at zero.** *$\psi^{(4)}(0) = G^{(4)}(0) = 3$ — the
characteristic-function value at the fourth derivative, computed via the closed-form
derivative ladder $G^{(k)}(t) = p_k(t) G(t)$ with $p_4(t) = 3 - 6t^2 + t^4$.*

**Sketch:** Compute $G'(t) = -t G(t)$, $G''(t) = (t^2 - 1) G(t)$,
$G'''(t) = (3t - t^3) G(t)$, $G^{(4)}(t) = (3 - 6t^2 + t^4) G(t)$ by repeated
application of the product rule and the derivative of $G$. Evaluating at $t = 0$ gives
$G^{(4)}(0) = (3 - 0 + 0) \cdot e^0 = 3$.

**Reference.** Standard table of Gaussian-moment derivatives; cf. Lukacs (1970),
*Characteristics of Distributions*, Theorem 2.3.2.
-/
lemma iteratedDeriv_four_G : iteratedDeriv 4 G 0 = 3 := by
  have e1 : deriv G = fun u : ℝ => -(u : ℂ) * G u :=
    funext fun u => (hasDerivAt_G u).deriv
  have e2 : deriv (fun u : ℝ => -(u : ℂ) * G u)
      = fun u : ℝ => ((u : ℂ) ^ 2 - 1) * G u :=
    funext fun u => (hasDerivAt_G1 u).deriv
  have e3 : deriv (fun u : ℝ => ((u : ℂ) ^ 2 - 1) * G u)
      = fun u : ℝ => (3 * (u : ℂ) - (u : ℂ) ^ 3) * G u :=
    funext fun u => (hasDerivAt_G2 u).deriv
  have e4 : deriv (fun u : ℝ => (3 * (u : ℂ) - (u : ℂ) ^ 3) * G u)
      = fun u : ℝ => (3 - 6 * (u : ℂ) ^ 2 + (u : ℂ) ^ 4) * G u :=
    funext fun u => (hasDerivAt_G3 u).deriv
  have h4 : iteratedDeriv 4 G = deriv (iteratedDeriv 3 G) := iteratedDeriv_succ
  have h3 : iteratedDeriv 3 G = deriv (iteratedDeriv 2 G) := iteratedDeriv_succ
  have h2 : iteratedDeriv 2 G = deriv (iteratedDeriv 1 G) := iteratedDeriv_succ
  have h1 : iteratedDeriv 1 G = deriv G := iteratedDeriv_one
  have : iteratedDeriv 4 G
      = fun u : ℝ => (3 - 6 * (u : ℂ) ^ 2 + (u : ℂ) ^ 4) * G u := by
    rw [h4, h3, h2, h1, e1, e2, e3, e4]
  rw [this]
  unfold G
  norm_num

/-! ## Moments of `N(0,1)` -/

/--
**The Gaussian fourth moment.** *$\int x^4 \,d\mathcal{N}(0,1)(x) = 3$ — the variance of
a $\chi^2_1$ random variable in disguise.*

**Sketch:** Since $X \sim \mathcal{N}(0,1)$ is in $L^4$, the moment-differentiability
theorem of characteristic functions (Lukacs 1970, Thm 2.3.2) gives
$i^4 \mathbb{E}[X^4] = \psi^{(4)}(0) = G^{(4)}(0) = 3$. Since $i^4 = 1$,
$\mathbb{E}[X^4] = 3$.

**Reference.** Feller, *Vol. II*, §IV.4 (moments of the normal distribution).
-/
theorem integral_pow_four_gaussianReal :
    ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have hL4 : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    exact_mod_cast (memLp_id_gaussianReal (4 : ℝ≥0) :
      MemLp id _ (gaussianReal 0 1))
  have h := iteratedDeriv_charFun_zero (μ := gaussianReal 0 1) (n := 4) hL4
  rw [charFun_gaussian_eq_G, iteratedDeriv_four_G] at h
  have hI4 : (I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [hI4, one_mul] at h
  exact_mod_cast h.symm

/--
**The Gaussian second moment.** *$\int x^2 \,d\mathcal{N}(0,1)(x) = 1$ — direct from
$\mathrm{Var}[Z] = 1$ and $\mathbb{E}[Z] = 0$.*
-/
theorem integral_sq_gaussianReal :
    ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := by
    rw [variance_id_gaussianReal]
    simp
  rw [variance_eq_integral aemeasurable_id] at hvar
  simpa [integral_id_gaussianReal] using hvar

private lemma integrable_pow_gaussian (n : ℕ) (hn : n ≠ 0) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have hLn : MemLp id ((n : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    exact_mod_cast (memLp_id_gaussianReal (n : ℝ≥0) :
      MemLp id _ (gaussianReal 0 1))
  have h := hLn.integrable_norm_rpow (by exact_mod_cast hn) (by simp)
  apply h.congr'
  · exact ((measurable_id.pow_const n).aestronglyMeasurable)
  · filter_upwards with x
    simp only [id_eq, ENNReal.toReal_natCast, Real.rpow_natCast,
      Real.norm_eq_abs, abs_pow, abs_abs]

/--
**Variance of $Z^2 - 1$ under $\mathcal{N}(0,1)$.** *$\mathrm{Var}(Z^2 - 1) = 2$ — the
well-known variance of a centered $\chi^2_1$ random variable.*

**Sketch:** First, $\mathbb{E}[Z^2 - 1] = 1 - 1 = 0$ (`integral_sq_gaussianReal`). So
$\mathrm{Var}(Z^2 - 1) = \mathbb{E}[(Z^2 - 1)^2]$. Expanding:
$(Z^2 - 1)^2 = Z^4 - 2 Z^2 + 1$. Taking expectations with $\mathbb{E}[Z^4] = 3$
(`integral_pow_four_gaussianReal`) and $\mathbb{E}[Z^2] = 1$ gives $3 - 2 + 1 = 2$.

**Reference.** Feller, *Vol. II*, §V.8 (moments of $\chi^2$).
-/
theorem variance_sq_sub_one_gaussianReal :
    Var[fun x : ℝ => x ^ 2 - 1; gaussianReal 0 1] = 2 := by
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    integrable_pow_gaussian 2 (by norm_num)
  have hint4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) :=
    integrable_pow_gaussian 4 (by norm_num)
  have hmean : ∫ x, (x ^ 2 - 1) ∂(gaussianReal 0 1) = 0 := by
    rw [integral_sub hint2 (integrable_const 1), integral_sq_gaussianReal]
    simp
  rw [variance_eq_integral (by fun_prop), hmean]
  have hexp : (fun x : ℝ => (x ^ 2 - 1 - 0) ^ 2)
      = fun x : ℝ => x ^ 4 - 2 * x ^ 2 + 1 := by
    funext x; ring
  have hsub : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) (gaussianReal 0 1) :=
    hint4.sub (hint2.const_mul 2)
  rw [hexp, integral_add hsub (integrable_const 1),
    integral_sub hint4 (hint2.const_mul 2), integral_pow_four_gaussianReal,
    integral_const_mul, integral_sq_gaussianReal]
  norm_num

/-! ## The unconditional Gaussian bootstrap (Theorem S4 discharge) -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section RandomVariable

variable {X : Ω → ℝ} (hXm : Measurable X)
  (hmap : P.map X = gaussianReal 0 1)

omit [IsProbabilityMeasure P] in
include hXm hmap in
/--
**Centered pushforward.** *A standard-Gaussian variable has $\mathbb{E}[X^2 - 1] = 0$.*
By the change-of-variables formula with $\mathbb{P}\circ X^{-1} = \mathcal{N}(0,1)$ and
$\mathbb{E}[Z^2] = 1$ (`integral_sq_gaussianReal`).
-/
lemma integral_sq_sub_one_eq_zero : ∫ ω, ((X ω) ^ 2 - 1) ∂P = 0 := by
  have h := integral_map (μ := P) (f := fun x : ℝ => x ^ 2 - 1)
    hXm.aemeasurable (by fun_prop)
  rw [hmap] at h
  rw [← h]
  rw [integral_sub (integrable_pow_gaussian 2 (by norm_num)) (integrable_const 1),
    integral_sq_gaussianReal]
  simp

omit [IsProbabilityMeasure P] in
include hXm hmap in
/--
**Square-integrability of $X^2 - 1$.** *A standard-Gaussian variable satisfies
$X^2 - 1 \in L^2(\mathbb{P})$.* Since $(X^2 - 1)^2 = X^4 - 2 X^2 + 1$ and
$\mathbb{E}[Z^4] = 3$, $\mathbb{E}[Z^2] = 1$ under $\mathcal{N}(0,1)$, the second moment
is $3 - 2 + 1 = 2 < \infty$.
-/
lemma memLp_sq_sub_one : MemLp (fun ω => (X ω) ^ 2 - 1) 2 P := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hg : Integrable (fun x : ℝ => (x ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
    have hexp : (fun x : ℝ => (x ^ 2 - 1) ^ 2)
        = fun x : ℝ => x ^ 4 - 2 * x ^ 2 + 1 := by
      funext x; ring
    rw [hexp]
    exact ((integrable_pow_gaussian 4 (by norm_num)).sub
      ((integrable_pow_gaussian 2 (by norm_num)).const_mul 2)).add
      (integrable_const 1)
  have h := (integrable_map_measure (μ := P) (f := X)
    (g := fun x : ℝ => (x ^ 2 - 1) ^ 2) (by fun_prop)
    hXm.aemeasurable).mp (by rwa [hmap])
  exact h

omit [IsProbabilityMeasure P] in
include hXm hmap in
/--
**Variance pushforward.** *A standard-Gaussian variable has $\mathrm{Var}(X^2 - 1) = 2$.*
Variance commutes with pushforwards via `variance_map`, so this follows from
`variance_sq_sub_one_gaussianReal`.
-/
lemma variance_sq_sub_one : Var[fun ω => (X ω) ^ 2 - 1; P] = 2 := by
  have h := variance_map (μ := P) (X := fun x : ℝ => x ^ 2 - 1) (Y := X)
    (by rw [hmap]; fun_prop) hXm.aemeasurable
  rw [hmap, variance_sq_sub_one_gaussianReal] at h
  exact h.symm

end RandomVariable

/--
**Theorem S4, unconditional Gaussian bootstrap truncation bound.** *For
pairwise-independent standard Gaussians $Z_j$ (the paper's bootstrap replicates) and
$\xi_j = Z_j^2 - 1$:*

$$\mathbb{P}\Bigl(\varepsilon \le \Bigl|\sum_{j \in [B, J)} c_j (Z_j^2 - 1)\Bigr|\Bigr)
\;\le\; \frac{\mathrm{remainderVar}(B)}{\varepsilon^2}.$$

Every moment hypothesis of `BootstrapSum.lean` is now discharged from
$\mathrm{law}(Z_j) = \mathcal{N}(0,1)$ alone:

* **$Z_j^2 - 1 \in L^2$**: `memLp_sq_sub_one`, from
  $\mathbb{E}[(Z_j^2 - 1)^2] = 2 < \infty$.
* **Centering**: $\mathbb{E}[Z_j^2 - 1] = 0$, by `integral_sq_sub_one_eq_zero`.
* **Pairwise independence**: composes with measurable maps $\cdot^2 - 1$ from
  independence of $Z_i, Z_j$.
* **$\mathrm{Var}(Z_j^2 - 1) = 2$**: `variance_sq_sub_one`, by pushforward from
  `variance_sq_sub_one_gaussianReal`.

The conclusion follows from the Chebyshev inequality (`bootRem_chebyshev` in `BootstrapSum.lean`).

**Reference.** Chebyshev (1867); Feller (1971), *Vol. II*, §V.7–V.8.
-/
theorem gaussian_bootRem_chebyshev
    (Z : ℕ → Ω → ℝ) (hZm : ∀ j, Measurable (Z j))
    (hdist : ∀ j, P.map (Z j) = gaussianReal 0 1)
    (hindep : Pairwise fun i j => IndepFun (Z i) (Z j) P)
    (B J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |bootRem (fun j ω => (Z j ω) ^ 2 - 1) B J ω|} ≤
      ENNReal.ofReal (remainderVar B / ε ^ 2) := by
  apply bootRem_chebyshev
  · exact fun j => memLp_sq_sub_one (hZm j) (hdist j)
  · exact fun j => integral_sq_sub_one_eq_zero (hZm j) (hdist j)
  · intro i j hij
    exact (hindep hij).comp ((measurable_id.pow_const 2).sub_const 1)
      ((measurable_id.pow_const 2).sub_const 1)
  · exact fun j => variance_sq_sub_one (hZm j) (hdist j)
  · exact hε

end SteinGate
