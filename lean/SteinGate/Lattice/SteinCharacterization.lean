/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Bolthausen's Lemma 2, analytic core: the Stein identity characterizes N(0,1)

Lean 4 artifact for the paper
"A spatial Cramér–von Mises test for independence of random fields";
roadmap item **M1** towards Bolthausen's (1982) CLT for stationary
mixing random fields.

Bolthausen's proof of the CLT rests on his Lemma 2: if probability
measures `ν_n` have bounded second moments and
`∫ (iλ − x) e^{iλx} dν_n → 0` for every `λ`, then `ν_n ⇒ N(0,1)`.
This file formalises the **fixed-measure characterization** at its
heart:

* `integrable_charFun_kernel`, `integrable_mul_charFun_kernel` —
  integrability of `e^{iλx}` and `x e^{iλx}`;
* `eq_gaussianReal_of_stein_identity` — **if an integrable probability
  measure `μ` on ℝ satisfies the Stein identity
  `∫ (iλ − x) e^{iλx} dμ = 0` for all `λ`, then `μ = N(0,1)`.**

Proof: the identity forces the characteristic function to solve
`ψ′(λ) = −λ ψ(λ)` (via `iteratedDeriv_charFun`), so
`ψ(λ) e^{λ²/2}` has zero derivative, is constant `= ψ(0) = 1`, giving
`ψ(λ) = e^{−λ²/2} = charFun(N(0,1))(λ)`; conclude with
`Measure.ext_of_charFun`.

The remaining step of Lemma 2 — tightness from bounded second moments
plus passage of the identity to subsequential weak limits — is the
outstanding part of M1; with this file and mathlib's Lévy continuity
theorem (`ProbabilityMeasure.tendsto_iff_tendsto_charFun`) it reduces
to a compactness/uniform-integrability argument.
-/
import Mathlib

namespace SteinGate

open MeasureTheory Filter Complex
open scoped ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/--
**Integrability of the charFun kernel.** *The function $x \mapsto e^{i\lambda x}$ is
integrable against any probability measure $\mu$ for every $\lambda : \mathbb{R}$.*
This is because $|e^{i\lambda x}| = 1$ and the integrand is a.e.-strongly-measurable
as the composition of continuous functions; dominated convergence against the
constant `1` supplies the integrability certificate.
-/
lemma integrable_charFun_kernel (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (t * x * I)) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
  · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards with x
    have : ((t : ℂ) * (x : ℂ)) * I = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

/--
**Integrability of $x \cdot e^{i\lambda x}$.** *When $\mu$ has a first absolute moment,
$x \mapsto x \cdot e^{i\lambda x}$ is integrable against $\mu$ for every
$\lambda : \mathbb{R}$.* Because $|x \cdot e^{i\lambda x}| = |x|$ and
$\int |x|\,d\mu < \infty$ (from `MemLp id 1 μ`), the result follows from the
integrability of $|x|$ and a.e.-measurability of the kernel.
-/
lemma integrable_mul_charFun_kernel (hL1 : MemLp id 1 μ) (t : ℝ) :
    Integrable (fun x : ℝ => (x : ℂ) * Complex.exp (t * x * I)) μ := by
  have hid : Integrable (fun x : ℝ => x) μ := hL1.integrable le_rfl
  apply Integrable.mono' hid.norm
  · exact (Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards with x
    have h1 : ((t : ℂ) * (x : ℂ)) * I = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real]

/--
**Stein identity characterizes $\mathcal{N}(0,1)$ (Bolthausen 1982, Lemma 2
fixed-measure core).** *Let $\mu$ be a probability measure on $\mathbb{R}$ with a
first moment. If*
$$\int_{\mathbb{R}} (i\lambda - x)\,e^{i\lambda x}\,d\mu(x) \;=\; 0 \qquad
\forall\,\lambda \in \mathbb{R},$$
*then $\mu = \mathcal{N}(0, 1)$.*

**Sketch.** Let $\psi := \mathrm{charFun}\,\mu$. The Stein identity rearranges (via
linearity) to $\int x\,e^{i\lambda x}\,d\mu = i\lambda\,\psi(\lambda)$. By
moment-differentiability (one moment suffices),
$\psi'(\lambda) = i \int x\,e^{i\lambda x}\,d\mu = i \cdot i\lambda\,\psi(\lambda) =
-\lambda\,\psi(\lambda)$. The integrating factor
$g(\lambda) := \psi(\lambda)\,e^{\lambda^2/2}$ then has
$g'(\lambda) = (\psi'(\lambda) + \lambda\,\psi(\lambda))\,e^{\lambda^2/2} = 0$, so $g$
is constant. Evaluating at $\lambda = 0$: $g(0) = \psi(0) = 1$, hence
$\psi(\lambda) = e^{-\lambda^2/2}$. The Lévy continuity theorem (mathlib
`Measure.ext_of_charFun`) identifies $\mu$ as $\mathcal{N}(0, 1)$ via
`charFun_gaussianReal`.

**Reference.** Bolthausen (1982), *Ann. Probab.* **10**(4), 1047–1050, Lemma 2 (p. 1048); Lukacs
(1970), Theorem 2.3.2.
-/
theorem eq_gaussianReal_of_stein_identity (hL1 : MemLp id 1 μ)
    (hstein : ∀ t : ℝ,
      ∫ x : ℝ, ((t : ℂ) * I - (x : ℂ)) * Complex.exp (t * x * I) ∂μ = 0) :
    μ = ProbabilityTheory.gaussianReal 0 1 := by
  have hL1' : MemLp id ((1 : ℕ) : ℝ≥0∞) μ := by exact_mod_cast hL1
  set ψ : ℝ → ℂ := charFun μ with hψ_def
  -- ψ is differentiable (one moment suffices)
  have hψdiff : Differentiable ℝ ψ := by
    have h := contDiff_charFun (μ := μ) (n := 1) hL1'
    exact h.differentiable (by norm_cast)
  -- the Stein identity rewrites the first-moment integral
  have hxint : ∀ t : ℝ, ∫ x : ℝ, (x : ℂ) * Complex.exp (t * x * I) ∂μ
      = (t : ℂ) * I * ψ t := by
    intro t
    have h0 := hstein t
    have hsplit : ∫ x : ℝ, ((t : ℂ) * I - (x : ℂ)) * Complex.exp (t * x * I) ∂μ
        = (t : ℂ) * I * (∫ x : ℝ, Complex.exp (t * x * I) ∂μ)
          - ∫ x : ℝ, (x : ℂ) * Complex.exp (t * x * I) ∂μ := by
      have hfun : (fun x : ℝ => ((t : ℂ) * I - (x : ℂ)) * Complex.exp (t * x * I))
          = fun x : ℝ => (t : ℂ) * I * Complex.exp (t * x * I)
            - (x : ℂ) * Complex.exp (t * x * I) := by
        funext x; ring
      rw [hfun, integral_sub ((integrable_charFun_kernel t).const_mul _)
        (integrable_mul_charFun_kernel hL1 t)]
      congr 1
      exact integral_const_mul _ _
    rw [hsplit] at h0
    rw [hψ_def, charFun_apply_real]
    linear_combination -h0
  -- hence ψ solves the ODE ψ' = −t ψ
  have hψderiv : ∀ t : ℝ, deriv ψ t = -(t : ℂ) * ψ t := by
    intro t
    have h := iteratedDeriv_charFun (μ := μ) (n := 1) (t := t) hL1'
    rw [iteratedDeriv_one] at h
    rw [hψ_def, h]
    simp only [pow_one]
    rw [hxint t]
    have : I * ((t : ℂ) * I * ψ t) = (I * I) * (t : ℂ) * ψ t := by ring
    rw [this, Complex.I_mul_I]
    ring
  -- the integrating factor g(t) = ψ(t) e^{t²/2} is constant
  set g : ℝ → ℂ := fun t => ψ t * Complex.exp ((t : ℂ) ^ 2 / 2) with hg_def
  have hexp_hd : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => Complex.exp ((s : ℂ) ^ 2 / 2))
      (Complex.exp ((t : ℂ) ^ 2 / 2) * t) t := by
    intro t
    have hin : HasDerivAt (fun z : ℂ => z ^ 2 / 2) (t : ℂ) (t : ℝ) := by
      have := (hasDerivAt_pow 2 ((t : ℝ) : ℂ)).div_const 2
      simpa using this
    have hreal : HasDerivAt (fun s : ℝ => ((s : ℂ) ^ 2 / 2)) (t : ℂ) t :=
      hin.comp_ofReal
    exact hreal.cexp
  have hg_hd : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hψ_hd : HasDerivAt ψ (-(t : ℂ) * ψ t) t := by
      have h := (hψdiff t).hasDerivAt
      rwa [hψderiv t] at h
    have h := hψ_hd.mul (hexp_hd t)
    convert h using 1 <;> first | rfl | ring
  have hg_const : ∀ t : ℝ, g t = g 0 := by
    intro t
    exact is_const_of_deriv_eq_zero
      (fun s => ((hg_hd s).differentiableAt))
      (fun s => (hg_hd s).deriv) t 0
  -- evaluate the constant: g(0) = ψ(0) = 1
  have hψ0 : ψ 0 = 1 := by
    rw [hψ_def, charFun_zero]
    simp
  have hg0 : g 0 = 1 := by
    rw [hg_def]
    simp [hψ0]
  -- so ψ(t) = e^{−t²/2}
  have hψ_eq : ∀ t : ℝ, ψ t = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    intro t
    have h := (hg_const t).trans hg0
    rw [hg_def] at h
    simp only at h
    rw [Complex.exp_neg]
    field_simp at h ⊢
    linear_combination h
  -- identify with the Gaussian characteristic function
  apply Measure.ext_of_charFun
  funext t
  rw [← hψ_def] at *
  rw [hψ_eq t, ProbabilityTheory.charFun_gaussianReal]
  push_cast
  ring_nf

end SteinGate
