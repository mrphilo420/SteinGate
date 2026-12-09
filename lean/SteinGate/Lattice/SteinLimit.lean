/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Bolthausen's Lemma 2, in full: the Stein limit theorem

Lean 4 artifact for the paper
"A spatial Cramér–von Mises test for independence of random fields";
roadmap item **M1**, completed.

**Theorem** (`tendsto_gaussian_of_steinDefect`): let `ν n` be probability
measures on ℝ with uniformly bounded first absolute moments.  If the
*Stein defect*

    ε_n(s) := ∫ (is − x) e^{isx} dν_n(x)  →  0   for every `s`,

then `ν n ⇒ N(0,1)` weakly.

This is Bolthausen (1982), Lemma 2 — with a twist that removes his
tightness/subsequence step entirely.  Writing `ψ_n = charFun (ν n)` and
`g_n(s) = ψ_n(s) e^{s²/2}`, the product rule gives
`g_n′(s) = −i ε_n(s) e^{s²/2}`, so by the fundamental theorem of
calculus

    ψ_n(t) = (1 − i ∫₀ᵗ ε_n(s) e^{s²/2} ds) · e^{−t²/2} .

The integrand is dominated on `[0,t]` by the constant
`(|t| + C) e^{t²/2}` (uniformly in `n`, by the moment bound), so
dominated convergence sends the integral to `0`, giving
`ψ_n(t) → e^{−t²/2}` pointwise — and mathlib's **Lévy continuity
theorem** (`ProbabilityMeasure.tendsto_of_tendsto_charFun`) concludes.
Note only *first* moments are needed, slightly weakening Bolthausen's
second-moment hypothesis.

Contents:
* `steinDefect`, `norm_steinDefect_le`, `continuous_steinDefect`;
* `steinDefect_eq_deriv` — `ε(s) = isψ(s) + iψ′(s)`;
* `hasDerivAt_charFun_mul_exp` — `g′(s) = −i ε(s) e^{s²/2}`;
* `charFun_eq_one_sub_integral` — the integral equation for `ψ`;
* `tendsto_charFun_gaussian_of_steinDefect` — pointwise charFun limit;
* `tendsto_gaussian_of_steinDefect` — **weak convergence to N(0,1)**.
-/
import Mathlib
import SteinGate.Lattice.SteinCharacterization

namespace SteinGate

open MeasureTheory Filter Complex Topology intervalIntegral
open scoped ENNReal

/--
**Stein defect (definition).** *For a measure $\mu$ on $\mathbb{R}$ and frequency
$s \in \mathbb{R}$, the Stein defect is*
$$\varepsilon(s) \;:=\; \int_{\mathbb{R}} (is - x)\,e^{isx}\,d\mu(x).$$
*It vanishes identically iff $\mu$ satisfies the Stein identity.* This is the central
object of the file: the M1 milestone turns the pointwise vanishing
$\varepsilon_n(s) \to 0$ into weak convergence $\nu_n \Rightarrow \mathcal{N}(0,1)$ via
the integrating-factor identity in `hasDerivAt_charFun_mul_exp` and the
fundamental-theorem-of-calculus integration in `charFun_eq_one_sub_integral`.
-/
noncomputable def steinDefect (μ : Measure ℝ) (s : ℝ) : ℂ :=
  ∫ x : ℝ, ((s : ℂ) * I - (x : ℂ)) * Complex.exp (s * x * I) ∂μ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/--
**Defect integrand integrability (S1a).** *The Stein-defect integrand
$x \mapsto ((s : \mathbb{C}) \cdot i - (x : \mathbb{C})) \cdot e^{isx}$ is
$\mu$-integrable for every $s : \mathbb{R}$ when $\mu$ has a first moment.* Split:
$e^{isx}$ has $|e^{isx}| = 1$ so its product with the bounded coefficient
$(s : \mathbb{C}) \cdot i$ is integrable; the remaining term $-x \cdot e^{isx}$ is
integrable since $|x e^{isx}| = |x|$ and $\int |x|\,d\mu < \infty$.
-/
lemma integrable_steinDefect_integrand (hL1 : MemLp id 1 μ) (s : ℝ) :
    Integrable (fun x : ℝ => ((s : ℂ) * I - (x : ℂ)) * Complex.exp (s * x * I)) μ := by
  have hfun : (fun x : ℝ => ((s : ℂ) * I - (x : ℂ)) * Complex.exp (s * x * I))
      = fun x : ℝ => (s : ℂ) * I * Complex.exp (s * x * I)
        - (x : ℂ) * Complex.exp (s * x * I) := by
    funext x; ring
  rw [hfun]
  exact ((integrable_charFun_kernel s).const_mul _).sub
    (integrable_mul_charFun_kernel hL1 s)

/--
**Quantitative defect bound (S1b).** *If $\mu$ has a first moment, then
$\|\varepsilon(s)\| \le |s| + \int |x|\,d\mu(x)$.* Three steps: (i) Bochner triangle
inequality
$\|\varepsilon(s)\| \le \int \|((s:\mathbb{C})i - (x:\mathbb{C}))e^{isx}\|\,d\mu$; (ii)
pointwise
$\|((s:\mathbb{C})i - (x:\mathbb{C}))e^{isx}\| = \|(s:\mathbb{C})i - (x:\mathbb{C})\| \le
|s| + |x|$ since $\|e^{isx}\| = 1$; (iii) integrate
$\int (|s| + |x|)\,d\mu = |s| + \int |x|\,d\mu$.
-/
lemma norm_steinDefect_le (hL1 : MemLp id 1 μ) (s : ℝ) :
    ‖steinDefect μ s‖ ≤ |s| + ∫ x, |x| ∂μ := by
  have habs : Integrable (fun x : ℝ => |x|) μ := by
    simpa [id] using (hL1.integrable le_rfl).norm
  calc ‖steinDefect μ s‖
      ≤ ∫ x, ‖((s : ℂ) * I - (x : ℂ)) * Complex.exp (s * x * I)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, (|s| + |x|) ∂μ := by
        apply integral_mono (integrable_steinDefect_integrand hL1 s).norm
          ((integrable_const _).add habs)
        intro x
        have hcast : ((s : ℂ) * (x : ℂ)) * I = ((s * x : ℝ) : ℂ) * I := by
          push_cast; ring
        calc ‖((s : ℂ) * I - (x : ℂ)) * Complex.exp (s * x * I)‖
            = ‖(s : ℂ) * I - (x : ℂ)‖ * ‖Complex.exp (s * x * I)‖ := norm_mul _ _
          _ = ‖(s : ℂ) * I - (x : ℂ)‖ := by
              rw [hcast, Complex.norm_exp_ofReal_mul_I, mul_one]
          _ ≤ ‖(s : ℂ) * I‖ + ‖(x : ℂ)‖ := norm_sub_le _ _
          _ = |s| + |x| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = |s| + ∫ x, |x| ∂μ := by
        rw [integral_add (integrable_const _) habs, MeasureTheory.integral_const]
        simp

/--
**Defect = characteristic-function rewrite.** *If $\mu$ has a first moment, then
$\varepsilon(s) = is\,\psi(s) - \int x\,e^{isx}\,d\mu$ with
$\psi := \mathrm{charFun}\,\mu$.* Splitting the integrand
$(is - x)e^{isx} = is\,e^{isx} - x\,e^{isx}$ and pulling the constant through the
integral gives the first piece as $(s:\mathbb{C})\,i\,\psi(s)$; the second piece is the
first-moment integral.
-/
lemma steinDefect_eq (hL1 : MemLp id 1 μ) (s : ℝ) :
    steinDefect μ s = (s : ℂ) * I * charFun μ s
      - ∫ x : ℝ, (x : ℂ) * Complex.exp (s * x * I) ∂μ := by
  unfold steinDefect
  rw [charFun_apply_real]
  have hfun : (fun x : ℝ => ((s : ℂ) * I - (x : ℂ)) * Complex.exp (s * x * I))
      = fun x : ℝ => (s : ℂ) * I * Complex.exp (s * x * I)
        - (x : ℂ) * Complex.exp (s * x * I) := by
    funext x; ring
  rw [hfun, integral_sub ((integrable_charFun_kernel s).const_mul _)
    (integrable_mul_charFun_kernel hL1 s)]
  congr 1
  exact integral_const_mul _ _

/--
**Defect–charFun–deriv relation (S2).** *Let $\psi := \mathrm{charFun}\,\mu$. Then
$\varepsilon(s) = is\,\psi(s) + i\,\psi'(s)$.* Combine `steinDefect_eq` with the
moment-differentiability identity $\psi'(s) = i \int x\,e^{isx}\,d\mu$ (one moment
suffices); the cross-terms collapse by $i^2 = -1$.

**Reference.** Lukacs (1970), *Characteristics of Distributions*, Theorem 2.3.2.
-/
lemma steinDefect_eq_deriv (hL1 : MemLp id 1 μ) (s : ℝ) :
    steinDefect μ s = (s : ℂ) * I * charFun μ s + I * deriv (charFun μ) s := by
  have hL1' : MemLp id ((1 : ℕ) : ℝ≥0∞) μ := by exact_mod_cast hL1
  have hd : deriv (charFun μ) s
      = I * ∫ x : ℝ, (x : ℂ) * Complex.exp (s * x * I) ∂μ := by
    have h := iteratedDeriv_charFun (μ := μ) (n := 1) (t := s) hL1'
    rw [iteratedDeriv_one] at h
    rw [h]
    simp [pow_one]
  rw [steinDefect_eq hL1 s, hd]
  have : I * (I * ∫ x : ℝ, (x : ℂ) * Complex.exp (s * x * I) ∂μ)
      = (I * I) * ∫ x : ℝ, (x : ℂ) * Complex.exp (s * x * I) ∂μ := by ring
  rw [this, Complex.I_mul_I]
  ring

/--
**Stein defect continuity.** *The Stein defect
$\varepsilon(s) = \int (is - x)\,e^{isx}\,d\mu(x)$ is a continuous function of $s$ when
$\mu$ has a finite first absolute moment.* Rewrite as
$\varepsilon(s) = is\,\psi(s) + i\,\psi'(s)$ (via `steinDefect_eq_deriv`); the
characteristic function $\psi$ is $\mathcal{C}^1$ (one moment suffices), so
$s \mapsto is\,\psi(s) + i\,\psi'(s)$ is continuous.

**Sketch.** The integrand $(s, x) \mapsto (is - x) e^{isx}$ is jointly continuous in
$(s, x)$ with $L^1(\mu)$-domination $\|(is - x)e^{isx}\| \le |s| + |x|$; dominated
convergence gives continuity. The Lean proof uses the closed-form
$\varepsilon = is\,\psi + i\,\psi'$ and the $C^1$-regularity of $\psi$ under the
first-moment hypothesis.
-/
lemma continuous_steinDefect (hL1 : MemLp id 1 μ) :
    Continuous (steinDefect μ) := by
  have hL1' : MemLp id ((1 : ℕ) : ℝ≥0∞) μ := by exact_mod_cast hL1
  have hC1 : ContDiff ℝ 1 (charFun μ) := by
    exact_mod_cast contDiff_charFun (μ := μ) (n := 1) hL1'
  have heq : steinDefect μ = fun s : ℝ =>
      (s : ℂ) * I * charFun μ s + I * deriv (charFun μ) s :=
    funext fun s => steinDefect_eq_deriv hL1 s
  rw [heq]
  fun_prop (disch := exact hC1.continuous_deriv_one)

/--
**Integrating-factor derivative identity (S3).** *For $g(s) := \psi(s)\,e^{s^2/2}$, we
have $g'(s) = -i\,\varepsilon(s)\,e^{s^2/2}$.* By the product rule
$g'(s) = \psi'(s)\,e^{s^2/2} + \psi(s)\cdot s\,e^{s^2/2}$; substituting
$\psi'(s) = -i\,\varepsilon(s) - s\,\psi(s)$ (from `steinDefect_eq_deriv`) collapses the
linear-in-$\psi$ pieces and leaves $-i\,\varepsilon(s)\,e^{s^2/2}$.
-/
lemma hasDerivAt_charFun_mul_exp (hL1 : MemLp id 1 μ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => charFun μ u * Complex.exp ((u : ℂ) ^ 2 / 2))
      (-I * steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)) s := by
  have hL1' : MemLp id ((1 : ℕ) : ℝ≥0∞) μ := by exact_mod_cast hL1
  have hC1 : ContDiff ℝ 1 (charFun μ) := by
    exact_mod_cast contDiff_charFun (μ := μ) (n := 1) hL1'
  have hψ_hd : HasDerivAt (charFun μ) (deriv (charFun μ) s) s :=
    ((hC1.differentiable (by norm_num)) s).hasDerivAt
  have hexp_hd : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) ^ 2 / 2))
      (Complex.exp ((s : ℂ) ^ 2 / 2) * s) s := by
    have hin : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2 / 2) (s : ℂ) s := by
      convert ((hasDerivAt_pow 2 ((s : ℝ) : ℂ)).div_const 2).comp_ofReal using 1
      · ring
    have hout := hin.cexp
    simpa only [Function.comp_def] using hout
  have h := hψ_hd.mul hexp_hd
  convert h using 1 <;>
    first
      | rfl
      | (rw [steinDefect_eq_deriv hL1 s]; ring_nf; rw [Complex.I_sq]; ring)

/--
**Integral equation for the characteristic function (S4).** *For every $t \in \mathbb{R}$,*
$$\psi(t) \;=\; \Bigl(1 - i \int_0^{t} \varepsilon(s)\,e^{s^2/2}\,ds\Bigr) \cdot e^{-t^2/2}.$$
*This is the load-bearing identity of the file:* it converts the pointwise convergence
$\varepsilon_n(s) \to 0$ into the pointwise charFun convergence
$\psi_n(t) \to e^{-t^2/2}$ via dominated convergence in
`tendsto_charFun_gaussian_of_steinDefect`, which then upgrades to weak convergence
$\nu_n \Rightarrow \mathcal{N}(0,1)$ via Lévy in `tendsto_gaussian_of_steinDefect`.

**Sketch.** By `hasDerivAt_charFun_mul_exp` the integrating factor
$g(s) = \psi(s)\,e^{s^2/2}$ has derivative $-i\,\varepsilon(s)\,e^{s^2/2}$; the
fundamental theorem of calculus gives
$g(t) - g(0) = \int_0^t -i\,\varepsilon(s)\,e^{s^2/2}\,ds$. Since $\psi(0) = 1$ and
$e^{0} = 1$, $g(0) = 1$, and rearrangement yields the stated identity.
-/
lemma charFun_eq_one_sub_integral (hL1 : MemLp id 1 μ) (t : ℝ) :
    charFun μ t =
      (1 - I * ∫ s in (0 : ℝ)..t, steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2))
        * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  have hcont : Continuous fun s : ℝ =>
      -I * steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2) := by
    have h1 := continuous_steinDefect hL1
    fun_prop
  have hftc : ∫ s in (0 : ℝ)..t,
        -I * steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)
      = charFun μ t * Complex.exp ((t : ℂ) ^ 2 / 2)
        - charFun μ 0 * Complex.exp ((0 : ℂ) ^ 2 / 2) := by
    have := integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => charFun μ u * Complex.exp ((u : ℂ) ^ 2 / 2))
      (fun s _ => hasDerivAt_charFun_mul_exp hL1 s)
      (hcont.intervalIntegrable 0 t)
    simpa using this
  have hψ0 : charFun μ 0 = 1 := by rw [charFun_zero]; simp
  have hpull : ∫ s in (0 : ℝ)..t,
        -I * steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)
      = -I * ∫ s in (0 : ℝ)..t,
          steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2) := by
    have harr : ∀ s : ℝ, -I * steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)
        = -I * (steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)) :=
      fun s => by ring
    simp_rw [harr]
    exact intervalIntegral.integral_const_mul _ _
  rw [hpull, hψ0] at hftc
  have hE : Complex.exp ((t : ℂ) ^ 2 / 2) ≠ 0 := Complex.exp_ne_zero _
  have hsimp : (1 : ℂ) * Complex.exp ((0 : ℂ) ^ 2 / 2) = 1 := by simp
  rw [hsimp] at hftc
  rw [Complex.exp_neg]
  field_simp
  linear_combination -hftc

/--
**Dawson-integral bound.** For $x \ge 0$,
$$e^{-x^2/2} \int_0^x e^{u^2/2}\,du \le \min(x, 1).$$
-/
lemma dawson_integral_le_min {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(x ^ 2 / 2)) * ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) ≤ min x 1 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => Real.exp (u ^ 2 / 2)) volume a b :=
    fun a b => (by fun_prop : Continuous fun u : ℝ => Real.exp (u ^ 2 / 2)).intervalIntegrable a b
  have hle_x : Real.exp (-(x ^ 2 / 2)) * ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) ≤ x := by
    have hmono : ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) ≤
        ∫ _u in (0 : ℝ)..x, Real.exp (x ^ 2 / 2) := by
      apply intervalIntegral.integral_mono_on hx (hint 0 x) intervalIntegrable_const
      intro u hu
      apply Real.exp_le_exp.mpr
      have hu2 : u ^ 2 ≤ x ^ 2 := by nlinarith [hu.1, hu.2]
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc Real.exp (-(x ^ 2 / 2)) * ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2)
        ≤ Real.exp (-(x ^ 2 / 2)) * (x * Real.exp (x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ = x * (Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2)) := by ring
      _ = x * Real.exp (-(x ^ 2 / 2) + x ^ 2 / 2) := by rw [← Real.exp_add]
      _ = x := by simp
  apply le_min hle_x
  by_cases hx1 : x ≤ 1
  · exact hle_x.trans hx1
  · have hxgt : 1 ≤ x := le_of_not_ge hx1
    have hsplit : ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) =
        (∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (u ^ 2 / 2)) +
          ∫ u in (1 : ℝ)..x, Real.exp (u ^ 2 / 2) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 x)).symm
    have h01 : ∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (u ^ 2 / 2) ≤ Real.exp (1 / 2) := by
      have hmono : ∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (u ^ 2 / 2) ≤
          ∫ _u in (0 : ℝ)..(1 : ℝ), Real.exp (1 / 2) := by
        apply intervalIntegral.integral_mono_on zero_le_one (hint 0 1) intervalIntegrable_const
        intro u hu
        apply Real.exp_le_exp.mpr
        have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        linarith
      simpa using hmono
    have h1x : ∫ u in (1 : ℝ)..x, Real.exp (u ^ 2 / 2) ≤
        Real.exp (x ^ 2 / 2) - Real.exp (1 / 2) := by
      have hint_u : IntervalIntegrable (fun u : ℝ => u * Real.exp (u ^ 2 / 2)) volume 1 x :=
        (by fun_prop : Continuous fun u : ℝ => u * Real.exp (u ^ 2 / 2)).intervalIntegrable 1 x
      have hmono : ∫ u in (1 : ℝ)..x, Real.exp (u ^ 2 / 2) ≤
          ∫ u in (1 : ℝ)..x, u * Real.exp (u ^ 2 / 2) := by
        apply intervalIntegral.integral_mono_on hxgt (hint 1 x) hint_u
        intro u hu
        have hpos : 0 ≤ Real.exp (u ^ 2 / 2) := (Real.exp_pos _).le
        nlinarith [hu.1]
      have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) x,
          HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) (u * Real.exp (u ^ 2 / 2)) u := by
        intro u _
        have hin : HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := by
          convert (hasDerivAt_pow 2 u).div_const 2 using 1
          ring
        simpa [mul_comm] using hin.exp
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_u
      rw [hftc] at hmono
      norm_num at hmono
      exact hmono
    have hsum : ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) ≤ Real.exp (x ^ 2 / 2) := by
      rw [hsplit]
      linarith
    calc Real.exp (-(x ^ 2 / 2)) * ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2)
        ≤ Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = Real.exp (-(x ^ 2 / 2) + x ^ 2 / 2) := (Real.exp_add _ _).symm
      _ = 1 := by simp

/--
**Quantitative characteristic-function bound from the Stein defect.** If $\mu$ has a finite
first absolute moment and $\|\varepsilon_\mu(s)\| \le B$ for all $s$ between $0$ and $t$,
then
$$\|\psi_\mu(t) - e^{-t^2/2}\| \le \min(|t|, 1) \cdot B.$$
-/
theorem norm_charFun_sub_gaussian_le_min (hL1 : MemLp id 1 μ) (t : ℝ)
    {B : ℝ} (hB : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖steinDefect μ s‖ ≤ B) :
    ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ min |t| 1 * B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 Set.left_mem_uIcc)
  have hrep := charFun_eq_one_sub_integral hL1 t
  have hdiff : charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2)) =
      -I * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        ∫ s in (0 : ℝ)..t, steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2) := by
    rw [hrep]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hexp_norm : ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-(t ^ 2 / 2)) := by
    rw [Complex.norm_exp]
    congr 1
    rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [hexp_norm]
  have hint_bound : ‖∫ s in (0 : ℝ)..t, steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)‖ ≤
      B * ∫ u in (0 : ℝ)..|t|, Real.exp (u ^ 2 / 2) := by
    have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        ‖steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)‖ ≤ B * Real.exp (s ^ 2 / 2) := by
      intro s hs
      rw [norm_mul]
      have hes : ‖Complex.exp ((s : ℂ) ^ 2 / 2)‖ = Real.exp (s ^ 2 / 2) := by
        rw [Complex.norm_exp]
        congr 1
        rw [show ((s : ℂ) ^ 2 / 2) = ((s ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      rw [hes]
      exact mul_le_mul_of_nonneg_right (hB s hs) (Real.exp_pos _).le
    have hcont_f : Continuous fun s : ℝ =>
        steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2) :=
      (continuous_steinDefect hL1).mul (by fun_prop)
    have hcont_g : Continuous fun s : ℝ => B * Real.exp (s ^ 2 / 2) := by fun_prop
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      calc ‖∫ s in (0 : ℝ)..t, steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)‖
          ≤ ∫ s in (0 : ℝ)..t, ‖steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in (0 : ℝ)..t, B * Real.exp (s ^ 2 / 2) := by
            apply intervalIntegral.integral_mono_on ht (hcont_f.norm.intervalIntegrable 0 t)
              (hcont_g.intervalIntegrable 0 t)
            intro s hs
            exact hpt s (Set.uIcc_of_le ht ▸ hs)
        _ = B * ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2 / 2) :=
            intervalIntegral.integral_const_mul B _
    · rw [abs_of_nonpos ht]
      have hsymm : ∫ s in (0 : ℝ)..t, steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2) =
          -(∫ s in t..(0 : ℝ), steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)) :=
        intervalIntegral.integral_symm t 0
      rw [hsymm, norm_neg]
      have hcomp : ∫ s in t..(0 : ℝ), B * Real.exp (s ^ 2 / 2) =
          ∫ u in (0 : ℝ)..(-t), B * Real.exp (u ^ 2 / 2) := by
        have h := intervalIntegral.integral_comp_neg (fun s : ℝ => B * Real.exp (s ^ 2 / 2))
          (a := t) (b := 0)
        simpa [neg_zero, neg_sq] using h
      calc ‖∫ s in t..(0 : ℝ), steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)‖
          ≤ ∫ s in t..(0 : ℝ), ‖steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in t..(0 : ℝ), B * Real.exp (s ^ 2 / 2) := by
            apply intervalIntegral.integral_mono_on ht (hcont_f.norm.intervalIntegrable t 0)
              (hcont_g.intervalIntegrable t 0)
            intro s hs
            exact hpt s (Set.uIcc_comm 0 t ▸ Set.uIcc_of_le ht ▸ hs)
        _ = ∫ u in (0 : ℝ)..(-t), B * Real.exp (u ^ 2 / 2) := hcomp
        _ = B * ∫ u in (0 : ℝ)..(-t), Real.exp (u ^ 2 / 2) :=
            intervalIntegral.integral_const_mul B _
  calc Real.exp (-(t ^ 2 / 2)) *
        ‖∫ s in (0 : ℝ)..t, steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)‖
      ≤ Real.exp (-(t ^ 2 / 2)) * (B * ∫ u in (0 : ℝ)..|t|, Real.exp (u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hint_bound (Real.exp_pos _).le
    _ = (Real.exp (-(|t| ^ 2 / 2)) * ∫ u in (0 : ℝ)..|t|, Real.exp (u ^ 2 / 2)) * B := by
        rw [sq_abs]
        ring
    _ ≤ min |t| 1 * B :=
        mul_le_mul_of_nonneg_right (dawson_integral_le_min (abs_nonneg t)) hB0

section Sequence

/--
**Pointwise charFun convergence (Theorem 6, analytic part).** *Probability measures
$\nu_n$ on $\mathbb{R}$ with uniformly bounded first absolute moments
($\sup_n \int |x|\,d\nu_n \le C$) whose Stein defects vanish pointwise
($\varepsilon_n(s) \to 0$ for every $s$) satisfy $\psi_n(t) \to e^{-t^2/2}$ for every
$t$.*

**Sketch.** Apply `charFun_eq_one_sub_integral` to each $\nu_n$ to write
$\psi_n(t) = (1 - i \int_0^t \varepsilon_n(s)\,e^{s^2/2}\,ds)\cdot e^{-t^2/2}$. The
correction integral $I_n(t) := \int_0^t \varepsilon_n(s)\,e^{s^2/2}\,ds$ is dominated by
$(|t| + C)\,e^{t^2/2}$ uniformly in $n$ and $s \in [0, t]$ (via `norm_steinDefect_le`),
so dominated convergence gives $I_n(t) \to 0$; therefore $\psi_n(t) \to e^{-t^2/2}$.
-/
theorem tendsto_charFun_gaussian_of_steinDefect
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (h1 : ∀ n, MemLp id 1 (ν n))
    {C : ℝ} (hC : ∀ n, ∫ x, |x| ∂(ν n) ≤ C)
    (hstein : ∀ s : ℝ, Tendsto (fun n => steinDefect (ν n) s) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n => charFun (ν n) t) atTop
      (𝓝 (Complex.exp (-((t : ℂ) ^ 2 / 2)))) := by
  -- dominated convergence for the correction integral
  have habs_bound : ∀ n s, s ∈ Set.uIoc (0 : ℝ) t →
      ‖steinDefect (ν n) s * Complex.exp ((s : ℂ) ^ 2 / 2)‖
        ≤ (|t| + C) * Real.exp (t ^ 2 / 2) := by
    intro n s hs
    have hmem : min (0 : ℝ) t < s ∧ s ≤ max 0 t := hs
    have hst : |s| ≤ |t| := by
      rw [abs_le]
      constructor
      · have h1 : -|t| ≤ min (0 : ℝ) t :=
          le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)
        linarith [hmem.1]
      · have h2 : max (0 : ℝ) t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
        linarith [hmem.2]
    have hsq : s ^ 2 ≤ t ^ 2 := by
      nlinarith [sq_abs s, sq_abs t, abs_nonneg s, abs_nonneg t, hst]
    have hCn : (0:ℝ) ≤ C := le_trans (integral_nonneg fun x => abs_nonneg x) (hC n)
    calc ‖steinDefect (ν n) s * Complex.exp ((s : ℂ) ^ 2 / 2)‖
        = ‖steinDefect (ν n) s‖ * ‖Complex.exp ((s : ℂ) ^ 2 / 2)‖ := norm_mul _ _
      _ ≤ (|s| + C) * Real.exp (s ^ 2 / 2) := by
          apply mul_le_mul
          · exact le_trans (norm_steinDefect_le (h1 n) s)
              (by linarith [hC n])
          · rw [Complex.norm_exp]
            apply le_of_eq
            congr 1
            rw [show ((s : ℂ) ^ 2 / 2) = ((s ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_re]
          · exact norm_nonneg _
          · have := abs_nonneg s
            linarith
      _ ≤ (|t| + C) * Real.exp (t ^ 2 / 2) := by
          apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
            (by positivity) (by positivity)
  have hint : Tendsto (fun n => ∫ s in (0 : ℝ)..t,
      steinDefect (ν n) s * Complex.exp ((s : ℂ) ^ 2 / 2)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, (0 : ℂ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => (|t| + C) * Real.exp (t ^ 2 / 2))
    · filter_upwards with n
      exact ((continuous_steinDefect (h1 n)).mul
        (by fun_prop : Continuous fun s : ℝ =>
          Complex.exp ((s : ℂ) ^ 2 / 2))).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with s
      exact habs_bound n s
    · exact intervalIntegrable_const
    · filter_upwards with s _
      simpa using (hstein s).mul_const (Complex.exp ((s : ℂ) ^ 2 / 2))
  rw [intervalIntegral.integral_zero] at hint
  -- assemble via the integral equation
  have heq : ∀ n, charFun (ν n) t =
      (1 - I * ∫ s in (0 : ℝ)..t,
        steinDefect (ν n) s * Complex.exp ((s : ℂ) ^ 2 / 2))
      * Complex.exp (-((t : ℂ) ^ 2 / 2)) :=
    fun n => charFun_eq_one_sub_integral (h1 n) t
  simp only [heq]
  have hlim : Tendsto (fun n =>
      (1 - I * ∫ s in (0 : ℝ)..t,
        steinDefect (ν n) s * Complex.exp ((s : ℂ) ^ 2 / 2))
      * Complex.exp (-((t : ℂ) ^ 2 / 2))) atTop
      (𝓝 ((1 - I * 0) * Complex.exp (-((t : ℂ) ^ 2 / 2)))) :=
    (tendsto_const_nhds.sub ((hint.const_mul I))).mul_const _
  simpa using hlim

/--
**Bolthausen's Lemma 2 (M1, complete).** *Probability measures $\nu_n$ on $\mathbb{R}$
with uniformly bounded first absolute moments whose Stein defects vanish pointwise
converge weakly to the standard Gaussian, $\nu_n \Rightarrow \mathcal{N}(0,1)$.*
Combine `tendsto_charFun_gaussian_of_steinDefect` (pointwise
$\psi_n(t) \to e^{-t^2/2}$) with mathlib's Lévy continuity theorem
(`ProbabilityMeasure.tendsto_of_tendsto_charFun`); the limit $e^{-t^2/2}$ is the
characteristic function of $\mathcal{N}(0,1)$, identified via
`ProbabilityTheory.charFun_gaussianReal`.

**Why this is stronger than Bolthausen's original.** Bolthausen (1982) assumed bounded
**second** moments and required a tightness/subsequence argument; this proof uses only
bounded **first** moments (a weakening) and removes the tightness/subsequence step
entirely (the integrating-factor + FTC gives a direct integral equation, and dominated
convergence gives the pointwise limit without subsequence extraction).

**Reference.** Bolthausen (1982), *Ann. Probab.* **10**(4), 1047–1050, Lemma 2 (p. 1048); Feller
(1971), Vol. II, Theorem XV.6.1 (Lévy continuity theorem).
-/
theorem tendsto_gaussian_of_steinDefect
    (ν : ℕ → ProbabilityMeasure ℝ)
    (h1 : ∀ n, MemLp id 1 (ν n : Measure ℝ))
    {C : ℝ} (hC : ∀ n, ∫ x, |x| ∂(ν n : Measure ℝ) ≤ C)
    (hstein : ∀ s : ℝ,
      Tendsto (fun n => steinDefect (ν n : Measure ℝ) s) atTop (𝓝 0)) :
    Tendsto ν atTop (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
      ProbabilityMeasure ℝ)) := by
  apply MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have h := tendsto_charFun_gaussian_of_steinDefect
    (fun n => (ν n : Measure ℝ)) h1 hC hstein t
  convert h using 2
  change charFun (ProbabilityTheory.gaussianReal 0 1) t = _
  rw [ProbabilityTheory.charFun_gaussianReal]
  congr 1
  push_cast
  ring

/--
**Pointwise charFun convergence under compact-uniform Stein-defect vanishing.**
When $\varepsilon_n(s) \to 0$ uniformly on compact intervals $[0, t]$, each fixed $\nu_n$ only
needs a finite first absolute moment (no uniform bound $\sup_n \int |x|\,d\nu_n < \infty$ is
required).
-/
theorem tendsto_charFun_gaussian_of_steinDefect_uniform
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (h1 : ∀ n, MemLp id 1 (ν n))
    (t : ℝ)
    (B : ℕ → ℝ) (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ n s, s ∈ Set.uIcc (0 : ℝ) t → ‖steinDefect (ν n) s‖ ≤ B n) :
    Tendsto (fun n => charFun (ν n) t) atTop
      (𝓝 (Complex.exp (-((t : ℂ) ^ 2 / 2)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _)
    (fun n => norm_charFun_sub_gaussian_le_min (h1 n) t (hbound n)) ?_
  simpa using hB.const_mul (min |t| 1)

/--
**Compact-uniform Stein limit theorem (no uniform moment bound).**
If each $\nu_n$ has a finite first absolute moment and its Stein defect converges to $0$
uniformly on every compact interval, then $\nu_n \Rightarrow \mathcal{N}(0,1)$.
-/
theorem tendsto_gaussian_of_steinDefect_uniform
    (ν : ℕ → ProbabilityMeasure ℝ)
    (h1 : ∀ n, MemLp id 1 (ν n : Measure ℝ))
    (hunif : ∀ t : ℝ, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ n s, s ∈ Set.uIcc (0 : ℝ) t → ‖steinDefect (ν n : Measure ℝ) s‖ ≤ B n) :
    Tendsto ν atTop (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
      ProbabilityMeasure ℝ)) := by
  apply MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  rcases hunif t with ⟨B, hB, hbound⟩
  have h := tendsto_charFun_gaussian_of_steinDefect_uniform
    (fun n => (ν n : Measure ℝ)) h1 t B hB hbound
  convert h using 2
  change charFun (ProbabilityTheory.gaussianReal 0 1) t = _
  rw [ProbabilityTheory.charFun_gaussianReal]
  congr 1
  push_cast
  ring

end Sequence

end SteinGate
