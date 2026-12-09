/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-H5: a quantitative (Berry–Esseen-type) layer on the Stein–blocking CLT

This file begins the quantitative refinement of the qualitative Stein limit
theorem (`SteinGate.tendsto_gaussian_of_steinDefect`).  Where that
result only sends the Stein defect to `0`, here we *keep* the defect bound and
turn it into an explicit characteristic-function-distance estimate.

The cornerstone is the already-proved integral identity
`charFun_eq_one_sub_integral`:

    ψ(t) = (1 − i ∫₀ᵗ ε(s) e^{s²/2} ds) · e^{−t²/2},

so that  ψ(t) − e^{−t²/2} = (−i ∫₀ᵗ ε(s) e^{s²/2} ds) · e^{−t²/2}.

## Roadmap (see research_02/SB-H5/LEAN_STRATEGY.md)
* **M5a — `charFun_sub_gaussian_le`**: the abstract CF-distance bound. ✔
* **M5b — `charFun_sub_gaussian_le_poly_integral`**: plug in a polynomial bound
  `‖ε(s)‖ ≤ M + b₁ s + (b₂/2) s²` on the defect. ✔
* **M5c — `charFun_sub_gaussian_le_cubic` / `…_cubic_symm`**: evaluate the integral
  to the explicit polynomial bound `M|t| + (b₁/2)t² + (b₂/6)|t|³` (Corollary A′). ✔
* **M5d — Esseen smoothing ⇒ Kolmogorov distance.** Superseded for lattice
  measures by M5d′ and *not formalized* — recorded as a documented alternate route
  (Fejér kernel / Dirichlet integral / smoothed CDF inversion; Esseen 1945, Feller
  Vol. II, Bhattacharya–Rao 1986). See the "Alternate route" appendix below. ✗
* **M5d′ — lattice local-CLT route** (Lebowitz–Pittel–Ruelle–Speer 2016, §3;
  needs no sinc kernel, no Dirichlet integral, no CDF↔CF relation). ✔
  - `latticeInversion` — finite Fourier inversion `μ{m} = (1/2π)∫_{-π}^π ψ_μ e^{-itm}`. ✔
  - `latticeMass_le_integral_norm_charFun` — the trivial `‖·‖` bound. ✔
  - `gaussianDensity_eq_inversion` + Gaussian-density comparison + `(T,π)` tail. ✔
* **M5e — lattice endpoints** (cubic CF-distance ⇒ explicit closed form). ✔
  - `latticeMass_sub_gaussianDensity_le_explicit_cubic` (standard-normal target). ✔
  - General-variance rescaling `…_sigma` (`N(0,σ²)` target for the integer field
    sum) through `latticeMass_sub_gaussianDensity_le_explicit_cubic_sigma`. ✔
  - Asymptotic rate extraction.  Substituting the per-`n` lattice
    constants and the balance `m_n ≍ |F|^{1/9}` into the closed
    form, the dominant blocking constant is `b_2 ≍ |F|^{-1/18}`
    (closed-form, `Z2.sum_integral_YT_sq_le`), giving the honest
    lattice local-CLT rate `b_2^{1/4} ≍ |F|^{-1/72}` (optimized)
    or `b_2^{1/3} ≍ |F|^{-1/54}` (route-matching).  ✔
    (`lean/SteinGate/LatticeCLT/LatticeRate.lean`,
    `honest_rate_exponents`, lines 374--377.)  The research-plan
    target `|F|^{-5/27}` is retracted: it assumed `b_2 ≍ |F|^{-5/9}`,
    which the formalized blocking constants do not exhibit.
-/
import Mathlib
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import SteinGate.Lattice.SteinLimit

namespace SteinGate

open MeasureTheory Complex intervalIntegral ProbabilityTheory
open scoped ComplexConjugate

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/--
**Modulus of a real exponential.** *$\|e^{(s^2/2 : \mathbb{C})}\| = e^{s^2/2}$ — the
exponent is real, so the complex exponential has modulus equal to the ordinary real
exponential.* Used throughout `BerryEsseen.lean` to convert `‖cexp (↑(s²/2))‖` into the
real-valued factor `Real.exp (s²/2)`. Proof: `Complex.norm_exp` collapses `cexp z` to
`Real.exp z.re`, then `((s : ℂ) ^ 2 / 2).re = s²/2`.
-/
lemma norm_cexp_sq_half (s : ℝ) :
    ‖Complex.exp ((s : ℂ) ^ 2 / 2)‖ = Real.exp (s ^ 2 / 2) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show ((s : ℂ) ^ 2 / 2) = (((s ^ 2 / 2 : ℝ)) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/--
**Modulus of the Gaussian factor.** *$\|e^{-(t^2/2 : \mathbb{C})}\| = e^{-t^2/2}$ — the
standard Gaussian characteristic function $t \mapsto e^{-t^2/2}$ has real modulus
$e^{-t^2/2}$.* Companion of `norm_cexp_sq_half`; needed when extracting the real Gaussian
factor out of a norm bound.
-/
lemma norm_cexp_neg_sq_half (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-t ^ 2 / 2) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show (-((t : ℂ) ^ 2 / 2)) = (((-t ^ 2 / 2 : ℝ)) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/--
**Theorem A (M5a).** *For a probability measure $\mu$ on $\mathbb{R}$ with a first moment,
the characteristic-function distance to the standard Gaussian is controlled by the
integrated Stein defect:*
$$\|\psi_\mu(t) - e^{-t^2/2}\| \;\le\; e^{-t^2/2} \cdot
\Bigl|\int_0^t \|\varepsilon(s)\|\,e^{s^2/2}\,ds\Bigr|,$$
*where $\varepsilon = \mathrm{steinDefect}\,\mu$.* Sketch: start from the
integrating-factor identity `charFun_eq_one_sub_integral` to obtain
$\psi(t) - e^{-t^2/2} = (-i \int_0^t \varepsilon(s) e^{s^2/2}\,ds) \cdot e^{-t^2/2}$, then
take norms and apply `norm_cexp_neg_sq_half` together with the integral norm bound.
-/
theorem charFun_sub_gaussian_le (hL1 : MemLp id 1 μ) (t : ℝ) :
    ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
      ≤ Real.exp (-t ^ 2 / 2)
        * |∫ s in (0 : ℝ)..t, ‖steinDefect μ s‖ * Real.exp (s ^ 2 / 2)| := by
  rw [charFun_eq_one_sub_integral hL1 t]
  set J : ℂ := ∫ s in (0 : ℝ)..t, steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)
    with hJ
  have hEq : (1 - I * J) * Complex.exp (-((t : ℂ) ^ 2 / 2))
        - Complex.exp (-((t : ℂ) ^ 2 / 2))
      = (-I * J) * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by ring
  rw [hEq]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
  rw [norm_cexp_neg_sq_half t, mul_comm (‖J‖) (Real.exp (-t ^ 2 / 2))]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  calc ‖J‖
      ≤ |∫ s in (0 : ℝ)..t,
          ‖steinDefect μ s * Complex.exp ((s : ℂ) ^ 2 / 2)‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
    _ = |∫ s in (0 : ℝ)..t, ‖steinDefect μ s‖ * Real.exp (s ^ 2 / 2)| := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        simp only [norm_mul, norm_cexp_sq_half]

/--
**M5b (polynomial defect bound).** *If the Stein defect satisfies the polynomial envelope
$\|\varepsilon(s)\| \le M + b_1 s + (b_2/2) s^2$ for $s \ge 0$ (the form delivered by the
master blocking bound `norm_steinDefect_map_le`), then for $t \ge 0$:*
$$\|\psi_\mu(t) - e^{-t^2/2}\| \;\le\; e^{-t^2/2} \cdot
\int_0^t (M + b_1 s + (b_2/2)\,s^2)\,e^{s^2/2}\,ds.$$
*Sketch:* specialize M5a to the polynomial bound, drop the outer `|\cdot|` (the LHS
integral is nonneg), and apply `intervalIntegral.integral_mono_on` after checking
interval-integrability of both integrands.
-/
theorem charFun_sub_gaussian_le_poly_integral (hL1 : MemLp id 1 μ)
    {M b₁ b₂ : ℝ}
    (hpoly : ∀ s, 0 ≤ s → ‖steinDefect μ s‖ ≤ M + b₁ * s + b₂ / 2 * s ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
      ≤ Real.exp (-t ^ 2 / 2)
        * ∫ s in (0 : ℝ)..t, (M + b₁ * s + b₂ / 2 * s ^ 2) * Real.exp (s ^ 2 / 2) := by
  refine (charFun_sub_gaussian_le hL1 t).trans ?_
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖steinDefect μ s‖ * Real.exp (s ^ 2 / 2) :=
    intervalIntegral.integral_nonneg ht
      (fun s _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
  rw [abs_of_nonneg hnn]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply intervalIntegral.integral_mono_on ht
  · exact ((continuous_steinDefect hL1).norm.mul
      (by fun_prop : Continuous fun s : ℝ => Real.exp (s ^ 2 / 2))).intervalIntegrable 0 t
  · exact (by fun_prop : Continuous fun s : ℝ =>
      (M + b₁ * s + b₂ / 2 * s ^ 2) * Real.exp (s ^ 2 / 2)).intervalIntegrable 0 t
  · intro s hs
    exact mul_le_mul_of_nonneg_right (hpoly s hs.1) (Real.exp_nonneg _)

/--
**M5c (Corollary A′, cubic endpoint).** *Under the polynomial defect bound with nonneg
coefficients $M, b_1, b_2 \ge 0$, the characteristic-function distance admits the fully
explicit cubic bound*
$$\|\psi_\mu(t) - e^{-t^2/2}\| \;\le\; M\,t + \tfrac{b_1}{2}\,t^2 + \tfrac{b_2}{6}\,t^3,
\qquad t \ge 0.$$
*As $M, b_1, b_2 \to 0$ (the lattice rate conditions), this $\to 0$ uniformly on every
compact $[0, T]$, quantifying the qualitative
`tendsto_charFun_gaussian_of_steinDefect`. Sketch:* step 1, drop the Gaussian weight using
$e^{(s^2 - t^2)/2} \le 1$ on $[0, t]$; step 2, evaluate the polynomial integral via
`intervalIntegral.integral_eq_sub_of_hasDerivAt` with antiderivative
$Ms + (b_1/2)s^2 + (b_2/6)s^3$.
-/
theorem charFun_sub_gaussian_le_cubic (hL1 : MemLp id 1 μ)
    {M b₁ b₂ : ℝ} (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hpoly : ∀ s, 0 ≤ s → ‖steinDefect μ s‖ ≤ M + b₁ * s + b₂ / 2 * s ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
      ≤ M * t + b₁ / 2 * t ^ 2 + b₂ / 6 * t ^ 3 := by
  refine (charFun_sub_gaussian_le_poly_integral hL1 hpoly ht).trans ?_
  -- Step 1: drop the Gaussian weight using e^{(s²−t²)/2} ≤ 1 on [0,t].
  have h1 : Real.exp (-t ^ 2 / 2)
        * ∫ s in (0 : ℝ)..t, (M + b₁ * s + b₂ / 2 * s ^ 2) * Real.exp (s ^ 2 / 2)
      ≤ ∫ s in (0 : ℝ)..t, (M + b₁ * s + b₂ / 2 * s ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht
    · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-t ^ 2 / 2)
        * ((M + b₁ * s + b₂ / 2 * s ^ 2) * Real.exp (s ^ 2 / 2))).intervalIntegrable 0 t
    · exact (by fun_prop : Continuous fun s : ℝ =>
        M + b₁ * s + b₂ / 2 * s ^ 2).intervalIntegrable 0 t
    · intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith [hs.2]
      have hgs : 0 ≤ M + b₁ * s + b₂ / 2 * s ^ 2 := by positivity
      calc Real.exp (-t ^ 2 / 2) * ((M + b₁ * s + b₂ / 2 * s ^ 2) * Real.exp (s ^ 2 / 2))
          = (M + b₁ * s + b₂ / 2 * s ^ 2) * Real.exp (-t ^ 2 / 2 + s ^ 2 / 2) := by
            rw [Real.exp_add]; ring
        _ ≤ (M + b₁ * s + b₂ / 2 * s ^ 2) * 1 := by
            apply mul_le_mul_of_nonneg_left _ hgs
            rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
            exact Real.exp_le_exp.mpr (by linarith [hsq])
        _ = M + b₁ * s + b₂ / 2 * s ^ 2 := by ring
  refine h1.trans (le_of_eq ?_)
  -- Step 2: evaluate the polynomial integral via the antiderivative.
  have hF : ∀ x : ℝ,
      HasDerivAt (fun s => M * s + b₁ / 2 * s ^ 2 + b₂ / 6 * s ^ 3)
        (M + b₁ * x + b₂ / 2 * x ^ 2) x := by
    intro x
    have h1' : HasDerivAt (fun s : ℝ => M * s) M x := by
      simpa using (hasDerivAt_id x).const_mul M
    have h2' : HasDerivAt (fun s : ℝ => b₁ / 2 * s ^ 2) (b₁ * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (b₁ / 2)
      convert h using 1 <;> first | rfl | (push_cast; ring)
    have h3' : HasDerivAt (fun s : ℝ => b₂ / 6 * s ^ 3) (b₂ / 2 * x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).const_mul (b₂ / 6)
      convert h using 1 <;> first | rfl | (push_cast; ring)
    exact (h1'.add h2').add h3'
  have hint : IntervalIntegrable (fun s : ℝ => M + b₁ * s + b₂ / 2 * s ^ 2) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ => M + b₁ * s + b₂ / 2 * s ^ 2).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hint]
  ring

/--
**M5c-symm (symmetric envelope cubic).** *Under the symmetric polynomial defect bound
$\|\varepsilon(s)\| \le M + b_1 |s| + (b_2/2) s^2$ for all $s \in \mathbb{R}$ (the form
delivered by the master blocking bound `norm_steinDefect_map_le`, whose RHS
$|s| \cdot A_1 + (s^2/2) \cdot A_2 + A_3$ is already symmetric in $s$), the
characteristic-function distance admits the symmetric cubic bound*
$$\|\psi_\mu(t) - e^{-t^2/2}\| \;\le\; M\,|t| + \tfrac{b_1}{2}\,t^2 + \tfrac{b_2}{6}\,|t|^3,
\qquad t \in \mathbb{R}.$$
*This is the lattice-band-friendly counterpart of `charFun_sub_gaussian_le_cubic` (which
only handles $t \ge 0$); the absolute-value envelope is the natural input for the M5e band
integral $\int_{-\pi}^{\pi} \|\psi - e^{-t^2/2}\|$.*

*Sketch.* The bound is symmetric under $t \mapsto -t$: the LHS picks up a complex
conjugation (since $\psi(-t) = \overline{\psi(t)}$) that disappears in the norm, and the
RHS already depends on $|t|$ and $t^2$. Split by the sign of $t$ and apply
`charFun_sub_gaussian_le_cubic` on the nonneg argument (which is $t$ if $t \ge 0$, else
$-t$).
-/
theorem charFun_sub_gaussian_le_cubic_symm (hL1 : MemLp id 1 μ)
    {M b₁ b₂ : ℝ} (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hpoly : ∀ s : ℝ, ‖steinDefect μ s‖ ≤ M + b₁ * |s| + b₂ / 2 * s ^ 2)
    (t : ℝ) :
    ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
      ≤ M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3 := by
  -- Helper: `‖ψ(t) − e^{−t²/2}‖ = ‖ψ(−t) − e^{−t²/2}‖`.
  -- Strategy: convert the LHS into `‖conj(ψ(u) - e^{-u²/2})‖` (via
  -- `charFun_neg` + `conj_sub`) and use `norm_conj` to get the RHS.
  have hconj : ∀ u : ℝ,
      ‖charFun μ u - Complex.exp (-((u : ℂ) ^ 2 / 2))‖
        = ‖charFun μ (-u) - Complex.exp (-((u : ℂ) ^ 2 / 2))‖ := by
    intro u
    -- Sub-goal 1: `conj(ψ(u) - e^{-u²/2}) = conj(ψ(u)) - e^{-u²/2}` —
    -- i.e. the Gaussian is real, so `conj(↑(Real.exp -)) = ↑(Real.exp -)`.
    -- The cleanest proof goes through `(Real.exp x : ℂ) = cexp (↑x)`
    -- (so the imaginary part is `0`) and `conj(↑r) = ↑r`.
    have hgauss_eq : Complex.exp (-((u : ℂ) ^ 2 / 2))
        = ((Real.exp (-(u ^ 2 / 2))) : ℝ) := by
      -- Rewrite the exponent `-(↑u^2/2)` as `↑(-(u^2/2))`, then apply
      -- `← Complex.ofReal_exp` to convert `cexp (↑x)` to `↑(Real.exp x)`.
      push_cast
      ring
    have hgauss_real : conj (Complex.exp (-((u : ℂ) ^ 2 / 2)))
        = Complex.exp (-((u : ℂ) ^ 2 / 2)) := by
      rw [hgauss_eq, Complex.conj_ofReal]
    -- Sub-goal 2: the `map_sub` identity for `conj`.
    have hsub : conj (charFun μ u - Complex.exp (-((u : ℂ) ^ 2 / 2)))
        = conj (charFun μ u) - conj (Complex.exp (-((u : ℂ) ^ 2 / 2))) :=
      RingHom.map_sub (starRingEnd ℂ) (charFun μ u) (Complex.exp (-((u : ℂ) ^ 2 / 2)))
    -- Combine: apply `charFun_neg` on the LHS to convert `ψ(-u)` to `conj(ψ(u))`,
    -- then turn the LHS's Gaussian into its conjugate (via `← hgauss_real`),
    -- pull `conj` inside the subtraction (via `← hsub`), and finally strip the
    -- conjugation via `norm_conj`.
    rw [← Complex.norm_conj, hsub, ← charFun_neg, hgauss_real]
  -- The RHS is `M·|−t| + (b₁/2)·(−t)² + (b₂/6)·|−t|³ = M·|t| + (b₁/2)·t² + (b₂/6)·|t|³`.
  have hRHS_neg : M * |(-t : ℝ)| + b₁ / 2 * ((-t : ℝ)) ^ 2 + b₂ / 6 * |(-t : ℝ)| ^ 3
      = M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3 := by
    simp [abs_neg]
  -- Split by sign of `t` and apply the cubic.
  rcases lt_or_ge t 0 with htneg | htpos
  · -- `t < 0`: rewrite LHS using `hconj`, then convert `|(-t)|` → `-t`
    -- (via `abs_of_neg htneg`) and `|(-t)|³` → `(-t)³` to match the cubic.
    rw [hconj, ← hRHS_neg]
    -- For `t < 0`, we need to convert the goal to match the cubic's output.
    -- The cubic, applied at `-t ≥ 0`, gives
    -- `‖ψ(-t) - cexp(-↑(-t)²/2)‖ ≤ M·(-t) + b₁/2·(-t)² + b₂/6·(-t)³`.
    -- The goal (after `hconj, ← hRHS_neg`) is
    -- `‖ψ(-t) - cexp(-↑t²/2)‖ ≤ M·|-t| + b₁/2·(-t)² + b₂/6·|-t|³`.
    -- Three equalities bridge them: `|-t| = -t`, `|-t|³ = (-t)³`, `↑(-t)² = ↑t²`.
    have hAbsNeg : |(-t : ℝ)| = -t := abs_of_nonneg (neg_nonneg.mpr (le_of_lt htneg))
    have hAbs3 : |(-t : ℝ)| ^ 3 = (-t) ^ 3 := by
      rw [abs_of_nonneg (neg_nonneg.mpr (le_of_lt htneg))]
    have hGauss2 : (↑(-t : ℝ) : ℂ) ^ 2 = (↑t : ℂ) ^ 2 := by
      rw [show (↑(-t : ℝ) : ℂ) = -(↑t : ℂ) from by push_cast; ring]
      ring
    -- Apply each equality precisely:
    rw [hAbsNeg, ← hGauss2]
    refine charFun_sub_gaussian_le_cubic hL1 hM hb₁ hb₂ (fun s hs => ?_) (t := -t)
      (neg_nonneg.mpr (le_of_lt htneg))
    have hs' : (0 : ℝ) ≤ s := hs
    have hEq : (M + b₁ * |s| + b₂ / 2 * s ^ 2)
        = (M + b₁ * s + b₂ / 2 * s ^ 2) := by rw [abs_of_nonneg hs']
    exact hEq ▸ hpoly s
  · -- `t ≥ 0`: apply the cubic directly. The hypothesis `hpoly s` gives
    -- `‖ε s‖ ≤ M + b₁·|s| + (b₂/2)·s²`; for `s ≥ 0` this is `M + b₁·s + (b₂/2)·s²`.
    -- For `t ≥ 0`: `|t| = t` and `|t|³ = t³`, so the cubic's `M·t + b₁/2·t² + b₂/6·t³`
    -- matches the goal's `M·|t| + b₁/2·t² + b₂/6·|t|³`.
    have htAbs : |t| = t := abs_of_nonneg htpos
    rw [show (M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3)
        = (M * t + b₁ / 2 * t ^ 2 + b₂ / 6 * t ^ 3) from by
        rw [htAbs]]
    exact charFun_sub_gaussian_le_cubic hL1 hM hb₁ hb₂
      (fun s hs => by
        have hEq : (M + b₁ * |s| + b₂ / 2 * s ^ 2)
            = (M + b₁ * s + b₂ / 2 * s ^ 2) := by rw [abs_of_nonneg hs]
        simpa [hEq] using hpoly s)
      htpos

/-! ## Alternate route (documented, not formalized): Esseen's smoothing inequality

The lattice local-CLT route formalized below (§ M5d′ / M5e) is **self-contained**:
for an integer-supported measure the characteristic function `ψ_μ` is `2π`-periodic,
so the point mass `μ{m}` is recovered *exactly* by the finite Fourier integral
`(1/2π) ∫_{-π}^{π} ψ_μ(t) e^{-itm} dt` (`latticeInversion`), and the Gaussian
comparison needs only the cubic CF-distance bound on `[-π,π]` plus an elementary
Gaussian tail. This is precisely the route of **Lebowitz, Pittel, Ruelle & Speer**,
*Central limit theorems, Lee–Yang zeros, and graph-counting polynomials*,
J. Combin. Theory Ser. A **141** (2016) 147–183, §3: their Lemma 3.10
(`|ψ̃(t)| ≤ exp(-(4/π²) t² W(X))` on `[-π,π]`), Lemma 3.11 (the cubic estimate
`|ψ̃(t) - e^{-t² Var/2}| ≤ 24·Var·|t|³ e^{-t²Var/2}`), and the `I₁/I₂/I₃` split at
truncation `T = (4·Var)^{-1/3}` giving the period tail `24/√(2π·Var)` (their
eq. 3.27). These are exactly what the `…_eq_sigma / …_le_sigma /
…_le_explicit_cubic_sigma` lemmas below formalize, `sorry`-free.

For a **general (non-lattice)** target one cannot invert on a finite period, and the
classical device is instead **Esseen's smoothing inequality** (C.-G. Esseen,
*Fourier analysis of distribution functions*, Acta Math. 77 (1945) 1–125; W. Feller,
*An Introduction to Probability Theory and Its Applications*, Vol. II, Wiley 1971,
Ch. XVI.3; R.N. Bhattacharya & R.R. Rao, *Normal Approximation and Asymptotic
Expansions*, Wiley 1976 / Krieger 1986, Thm 12.4; see also Shorack & Wellner,
*Empirical Processes with Applications to Statistics*, Appendix A, Thm A.6). One
smooths the CDF difference `F_μ - F_ν` against the **Fejér kernel**
`K_T(x) = (T/2π)·sinc²(Tx/2)` — whose Fourier transform is the triangular window
`(1 - |t|/T)₊` — bounds the *smoothed* difference by a truncated CF-distance integral
via Fourier inversion of the band-limited difference, and recovers the original
difference by monotone recovery (the `2·sup` step) at the cost of an `O(1/T)`
truncation error, yielding the **Kolmogorov-distance** bound

    d_K(μ, ν) ≤ (1/π) ∫_{-T}^{T} ‖(ψ_μ(t) - ψ_ν(t)) / t‖ dt + 24/(T·√(2π)).

An earlier draft of this file pursued that route (definitions `kolmogorovDist`,
`esseenTailModulus`, `fejerKernel`, `smoothedCdf`, and lemmas
`kolmogorovDist_le_smoothing_integral`, `esseen_smoothing`, …). Its three
load-bearing analytic gaps — the only steps not reducible to existing Mathlib —
were carried as `sorry` and are recorded here as the substance of the alternate
route:

* **Dirichlet integral** `∫_ℝ sinc²(x) dx = π` (the Fejér-kernel normalization
  `∫ K_T = 1`). Reduces, by parts with `v = -1/x`, to the Dirichlet integral
  `∫ sin(2x)/x = π`, itself the Laplace/Feynman method built on
  `∫₀^∞ e^{-sx} sin x dx = 1/(1+s²)` (the one piece actually completed; see git
  history). Mathlib has `integrable_sinc` for finite measures but not this value.

* **Smoothed Fourier-inversion** bound
  `|(F_μ - F_ν) ⋆ K_T (x)| ≤ (1/2π) ∫_{-T}^{T} ‖(ψ_μ - ψ_ν)/t‖ dt`. Requires the
  CDF↔CF "integration-by-parts" relation `∫ e^{itx} d(F_μ - F_ν) = (ψ_μ - ψ_ν)(t)`
  (no direct Mathlib lemma) and a Fubini swap of the convolution and inversion
  integrals (model: `integral_charFun_Icc` in
  `Mathlib/MeasureTheory/Measure/IntegralCharFun.lean`).

* **Monotone-recovery + truncation** step
  `|F_μ - F_ν|(x) ≤ 2·sup_y |(F_μ - F_ν) ⋆ K_T (y)| + 24/(T·√(2π))`, valid when the
  comparison measure has a density bounded by the Gaussian peak `1/√(2π)` (Feller
  II, Ch. XVI.3; the regularity hypothesis `cdfLipGaussianPeak`).

Because the present project targets the **integer-lattice field sum**, the entire
smoothing route is *superseded* by the LPRS lattice inversion: there is no
Fejér/sinc kernel, no Dirichlet integral, no CDF↔CF relation, and no
monotone-recovery `sup`. It is therefore documented here rather than carried as
`sorry`-bearing Lean; the previous code (including the completed
`integral_Ioi_exp_neg_mul_sin` and `integral_fejerKernel_eq_one`, modulo the
Dirichlet value) remains in version control should a non-lattice target ever
require the Kolmogorov-distance form.
-/

/-! ## M5d′ — lattice local-CLT route (Lebowitz–Pittel–Ruelle–Speer 2016, eq. 3.24)

For an **integer-supported** probability measure the characteristic function is
`2π`-periodic, so the Fourier inversion recovering the point mass `μ{m}` is the
*finite* integral `(1/2π) ∫_{-π}^{π} ψ_μ(t) e^{-itm} dt` — **no sinc kernel, no
Dirichlet integral, no Lévy/CDF inversion**. The local probability is then
compared to the Gaussian density and the difference splits (eq. 3.24) into two
exponential CF-tail terms (over `T ≤ |t| ≤ π` resp. `|t| ≥ T`) plus the `[-T,T]`
CF-distance integral controlled by M5c (`charFun_sub_gaussian_le_cubic`). It uses
elementary inputs only — replacing the classical Esseen smoothing route (now
documented in the "Alternate route" appendix above) — and lands directly on the
M5e lattice endpoint.

Progress:
* `intervalIntegral_exp_int_mul_I` — period orthogonality. ✔
* `latticeInversion` — the finite Fourier inversion `μ{m} = (1/2π)∫_{-π}^{π} ψ_μ e^{-itm}`
  (Fubini + indicator collapse, no `sorry`). ✔
* `latticeMass_le_integral_norm_charFun` — the trivial `‖·‖` bound
  `μ{m} ≤ (1/2π)∫_{-π}^{π} ‖ψ_μ‖`, the elementary half of the eq. 3.24 split. ✔
* `gaussianDensity_eq_inversion` — full-line Gaussian Fourier inversion
  `(1/√2π)e^{-m²/2} = (1/2π)∫_ℝ e^{-t²/2}e^{-itm}` (via `integral_cexp_quadratic`). ✔
* `latticeMass_sub_gaussianDensity_eq` — the eq. 3.24 identity itself:
  `μ{m} − φ(m) = (1/2π)∫_{-π}^{π}(ψ_μ − e^{-t²/2})e^{-itm} − (1/2π)∫_{|t|>π} e^{-t²/2}e^{-itm}`. ✔
* `latticeMass_sub_gaussianDensity_le` — the `‖·‖` (Kolmogorov-style) bound:
  `|μ{m} − φ(m)| ≤ (1/2π)∫_{-π}^{π}‖ψ_μ − e^{-t²/2}‖ + (1/2π)∫_{|t|>π} e^{-t²/2}`. ✔
* `gaussian_tail_Ioi`/`gaussian_tail_Iic`/`gaussian_tail_compl_le` — the Gaussian
  period-tail estimate `∫_{|t|>π} e^{-t²/2} ≤ (2/π)e^{-π²/2}` (improper FTC + reflection). ✔
* `latticeMass_sub_gaussianDensity_le_explicit` — the closed-form M5e input:
  `|μ{m} − φ(m)| ≤ (1/2π)∫_{-π}^{π}‖ψ_μ − e^{-t²/2}‖ + (1/π²)e^{-π²/2}`. ✔
* M5e cubic endpoints: `charFun_sub_gaussian_le_band_cubic` feeds M5c into the band
  integral, and `latticeMass_sub_gaussianDensity_le_explicit_cubic` is the closed
  form (standard-normal target). ✔
* General-variance rescaling (`…_eq_sigma`, `…_le_sigma`, `…_le_explicit_sigma`,
  `charFun_sub_gaussian_sigma_le_band_cubic`, `…_le_explicit_cubic_sigma`) — the
  `N(0,σ²)` endpoint for the integer field sum. ✔
* Honest asymptotic rate.  Substituting the per-`n` lattice
  constants and the balance `m_n ≍ |F|^{1/9}` into the closed form
  gives `b_2 ≍ |F|^{-1/18}` and the rate `b_2^{1/4} ≍ |F|^{-1/72}`
  (optimized) or `b_2^{1/3} ≍ |F|^{-1/54}` (route-matching).
  Closed-form derivation and exponent locking:
  `lean/SteinGate/LatticeCLT/LatticeRate.lean`, `honest_rate_exponents`
  (lines 374--377).  The research-plan target `|F|^{-5/27}` is
  retracted; it assumed `b_2 ≍ |F|^{-5/9}`, which the formalized
  constants do not support.  ✔ -/

/--
**Period orthogonality.** *For a nonzero integer $k$, $\int_{-\pi}^{\pi} e^{ikt}\,dt = 0$
(the $k = 0$ case gives $2\pi$).* Building block of the lattice Fourier inversion:
$e^{ik\pi} = e^{-ik\pi}$ for integer $k$, since they differ by $e^{k \cdot 2\pi i} = 1$.
Proof: integrate the imaginary-axis exponential via `integral_exp_mul_complex` (using
$(kI) \cdot (-π) - (kI) \cdot π = -2\pi k I$) and collapse the resulting
$e^{(-k) \cdot 2\pi i} = 1$ factor.
-/
lemma intervalIntegral_exp_int_mul_I {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (t : ℂ) * I) = 0 := by
  have hc : ((k : ℂ) * I) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  simp_rw [show ∀ t : ℝ, (k : ℂ) * (t : ℂ) * I = ((k : ℂ) * I) * (t : ℂ) from fun t => by ring]
  rw [integral_exp_mul_complex hc]
  have e1 : Complex.exp ((k : ℂ) * I * ((-Real.pi : ℝ) : ℂ))
          = Complex.exp ((k : ℂ) * I * ((Real.pi : ℝ) : ℂ)) := by
    rw [show (k : ℂ) * I * ((-Real.pi : ℝ) : ℂ)
          = (k : ℂ) * I * ((Real.pi : ℝ) : ℂ) + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-k), mul_one]
  rw [e1, sub_self, zero_div]

/--
**Lattice measure (carrier predicate).** *$\mu$ is supported on the integer lattice
$\mathbb{Z} \subseteq \mathbb{R}$ — i.e., $\mu$-almost every $x$ equals some
$(n : \mathbb{R})$ for an integer $n \in \mathbb{Z}$.* Used to instantiate the LPRS
local-CLT comparison: integer support makes the characteristic function $2\pi$-periodic,
so point masses are recovered by finite Fourier inversion over a single period.
-/
def IsLatticeMeasure (μ : Measure ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ n : ℤ, x = (n : ℝ)

/--
**Lattice Fourier inversion (LPRS 2016, Lemma 3.10 component).** *For an
integer-supported probability measure $\mu$ and any $m \in \mathbb{Z}$,*
$$\mu\{m\} \;= \; \frac{1}{2\pi} \int_{-\pi}^{\pi} \psi_\mu(t)\,e^{-itm}\,dt.$$
*Sketch.* Fold $\psi_\mu(t) \cdot e^{-itm}$ into a single joint $\mu$-integral
(`hcombine`); the integrand has constant norm $1$ on the finite product
$[-\pi, \pi] \times \mu$, hence is integrable (`hint`), and Fubini swaps
$dt \leftrightarrow d\mu$. The inner $\int_{-\pi}^{\pi} e^{it(x-m)}\,dt$ evaluates to
$2\pi$ if $x = m$ and $0$ otherwise via `intervalIntegral_exp_int_mul_I` (using $h\mu$:
$x = n \in \mathbb{Z}$, so $x - m \in \mathbb{Z}$); integrating the resulting indicator
collapses the outer integral to $2\pi \cdot \mu\{m\}$, and the $1/(2\pi)$ prefactor
cancels.
-/
lemma latticeInversion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsLatticeMeasure μ) (m : ℤ) :
    ((μ.real {(m : ℝ)} : ℝ) : ℂ)
      = (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi,
          charFun μ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)) := by
  have h2pi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- combine `ψ_μ(t)·e^{-itm}` into a single `μ`-integral of `e^{it(x-m)}`.
  have hcombine : ∀ t : ℝ, charFun μ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I))
      = ∫ x, Complex.exp ((t : ℂ) * ((x : ℂ) - (m : ℂ)) * I) ∂μ := by
    intro t
    calc charFun μ t * Complex.exp (-((m : ℂ) * (t : ℂ) * I))
        = (∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * I) ∂μ)
            * Complex.exp (-((m : ℂ) * (t : ℂ) * I)) := by rw [charFun_apply_real]
      _ = ∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * I)
            * Complex.exp (-((m : ℂ) * (t : ℂ) * I)) ∂μ :=
          (MeasureTheory.integral_mul_const _ _).symm
      _ = ∫ x, Complex.exp ((t : ℂ) * ((x : ℂ) - (m : ℂ)) * I) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          change Complex.exp ((t : ℂ) * (x : ℂ) * I) * Complex.exp (-((m : ℂ) * (t : ℂ) * I))
              = Complex.exp ((t : ℂ) * ((x : ℂ) - (m : ℂ)) * I)
          rw [← Complex.exp_add]; congr 1; ring
  -- the joint integrand has constant norm `1`, hence is integrable (Fubini input).
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,
      Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    exact measure_Ioc_lt_top
  have hint : Integrable (Function.uncurry fun (t x : ℝ) =>
      Complex.exp ((t : ℂ) * ((x : ℂ) - (m : ℂ)) * I))
      ((volume.restrict (Set.uIoc (-Real.pi) Real.pi)).prod μ) := by
    rw [← integrable_norm_iff (by fun_prop)]
    suffices h : (fun p : ℝ × ℝ => ‖Function.uncurry (fun (t x : ℝ) =>
        Complex.exp ((t : ℂ) * ((x : ℂ) - (m : ℂ)) * I)) p‖) = fun _ => (1 : ℝ) by
      rw [h]; exact integrable_const 1
    ext p
    rw [← Prod.mk.eta (p := p), Function.uncurry_apply_pair,
      show (p.1 : ℂ) * ((p.2 : ℂ) - (m : ℂ)) * I = ((p.1 * (p.2 - m) : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  -- the inner period integral is `2π` at `x = m` and `0` elsewhere on the lattice.
  have hFae : (fun x : ℝ => ∫ t in (-Real.pi)..Real.pi,
        Complex.exp ((t : ℂ) * ((x : ℂ) - (m : ℂ)) * I))
      =ᵐ[μ] fun x => (2 * Real.pi : ℂ) * Set.indicator {(m : ℝ)} (fun _ => (1 : ℂ)) x := by
    filter_upwards [hμ] with x hx
    obtain ⟨n, rfl⟩ := hx
    have hrw : (fun t : ℝ => Complex.exp ((t : ℂ) * (((n : ℝ) : ℂ) - (m : ℂ)) * I))
        = fun t : ℝ => Complex.exp (((n - m : ℤ) : ℂ) * (t : ℂ) * I) := by
      ext t
      rw [show (t : ℂ) * (((n : ℝ) : ℂ) - (m : ℂ)) * I = ((n - m : ℤ) : ℂ) * (t : ℂ) * I by
        push_cast; ring]
    rw [hrw]
    by_cases hnm : n = m
    · subst hnm
      simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Set.indicator_of_mem (Set.mem_singleton _)]
      -- goal: `(Real.pi - -Real.pi) • 1 = ↑(2 * Real.pi * 1)`
      rw [show (Real.pi - -Real.pi : ℝ) = 2 * Real.pi by ring]
      -- goal: `(2 * Real.pi) • 1 = ↑(2 * Real.pi * 1)`
      change ((2 * Real.pi : ℝ) • (1 : ℂ)) = ((2 : ℝ) • Real.pi : ℂ) * (1 : ℂ)
      simp [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    · have hk : n - m ≠ 0 := sub_ne_zero.mpr hnm
      have hnot : ((n : ℝ)) ∉ ({(m : ℝ)} : Set ℝ) := by
        simp only [Set.mem_singleton_iff]; exact_mod_cast hnm
      rw [intervalIntegral_exp_int_mul_I hk, Set.indicator_of_notMem hnot, mul_zero]
  -- Outer assembly: fold `ψ_μ(t)·e^{-itm}` into the joint `μ`-integral (`hcombine`),
  -- swap `dt`↔`dμ` by Fubini (`hint` supplies integrability), collapse the inner
  -- period integral via the case analysis (`hFae`), and integrate the indicator.
  simp_rw [hcombine]
  rw [intervalIntegral_integral_swap hint, integral_congr_ae hFae]
  -- Goal: `↑(μ.real {m}) = 1/(2π) * ∫ a, 2π * {m}.indicator (fun _ => 1) a ∂μ`.
  -- Fold the constant `2π` into the indicator, then integrate the indicator.
  simp_rw [← Set.indicator_const_mul, mul_one]
  rw [integral_indicator_const _ (measurableSet_singleton _)]
  -- `μ.real {m} • (2π) = ↑(μ.real {m}) * (2π)` holds by `rfl` (`Complex.real_smul`);
  -- rewrite it via `change` (the module-path smul is defeq but not syntactically
  -- the instance `Complex.real_smul` keys on).
  change (↑(μ.real {(m : ℝ)}) : ℂ)
      = 1 / (2 * (Real.pi : ℂ)) * ((↑(μ.real {(m : ℝ)}) : ℂ) * (2 * (Real.pi : ℂ)))
  have hpi2 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero h2pi
  field_simp

/-- **Trivial lattice bound (LPRS 2016, eq. 3.24 elementary half).** *For an
integer-supported probability measure $\mu$, the point mass $\mu\{m\}$ is controlled by
the integrated characteristic-function modulus over a single period:*
$$\mu\{m\} \;\le\; \frac{1}{2\pi} \int_{-\pi}^{\pi} \|\psi_\mu(t)\|\,dt.$$
*Sketch.* $\mu\{m\} = \|\uparrow(\mu\{m\})\|$ (mass is $\ge 0$), then the inversion
identity `latticeInversion`, $\|1/(2\pi)\| = 1/(2\pi)$, the interval-integral triangle
inequality, and $\|e^{-itm}\| = 1$. Combined with the $[-T, T]$ CF-distance integral
(controlled by M5c) and the Gaussian local density, this yields the local rate without
any sinc kernel.
-/
lemma latticeMass_le_integral_norm_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsLatticeMeasure μ) (m : ℤ) :
    μ.real {(m : ℝ)} ≤ (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, ‖charFun μ t‖ := by
  have hπ : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hpos : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have h1 : (μ.real {(m : ℝ)} : ℝ) = ‖((μ.real {(m : ℝ)} : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h1, latticeInversion μ hμ m, norm_mul,
    show ((1 : ℂ) / (2 * (Real.pi : ℂ))) = (((1 / (2 * Real.pi) : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hpos]
  refine mul_le_mul_of_nonneg_left
    (le_trans (intervalIntegral.norm_integral_le_integral_norm hπ) (le_of_eq ?_)) hpos
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [norm_mul,
    show Complex.exp (-((m : ℂ) * (t : ℂ) * I)) = Complex.exp (((-( (m : ℝ) * t) : ℝ)) * I) by
      push_cast; ring_nf,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Gaussian density Fourier inversion (general `σ`).** *For the centred Gaussian
`N(0, σ²)` with `σ > 0`, the density value at the integer `m` is recovered from its
characteristic function `e^{−σ²t²/2}` by full-line inversion:*
$$\sigma^{-1}(2\pi)^{-1/2} e^{-m^2/(2\sigma^2)}
  = \frac{1}{2\pi}\int_{\mathbb{R}} e^{-\sigma^2 t^2/2}\,e^{-itm}\,dt.$$
*Proof.* Fold the two exponentials into a single quadratic `cexp(b t² + c t)` with
`b = -σ²/2`, `c = -im`, and evaluate by `integral_cexp_quadratic`; the closed form
`(π / -b)^{1/2}·e^{-c²/4b} = (2π/σ²)^{1/2} e^{-m²/2σ²}` collapses to the density after
`√(2π/σ²) = √(2π)/σ`. -/
lemma gaussianCharFun_inversion {σ : ℝ} (hσ : 0 < σ) (m : ℤ) :
    (((σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ)
      = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
          Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
            * Complex.exp (-((m : ℂ) * (t : ℂ) * I)) := by
  set b : ℂ := (((-(σ ^ 2) / 2 : ℝ)) : ℂ) with hb_def
  have hbre : b.re < 0 := by rw [hb_def, Complex.ofReal_re]; nlinarith [pow_pos hσ 2]
  have hquad : (fun t : ℝ => Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
        * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
      = fun t : ℝ => Complex.exp (b * (t : ℂ) ^ 2 + (-(m : ℂ) * I) * (t : ℂ) + 0) := by
    funext t
    rw [← Complex.exp_add]
    congr 1
    rw [hb_def]; push_cast; ring
  rw [hquad, integral_cexp_quadratic hbre (-(m : ℂ) * I) 0]
  have hnegb : -b = (((σ ^ 2 / 2 : ℝ)) : ℂ) := by rw [hb_def]; push_cast; ring
  have hσc : ((σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  -- the `(π / -b)^{1/2}` factor as a real square root
  have hrpow : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)
      = ((Real.sqrt (2 * Real.pi / σ ^ 2) : ℝ) : ℂ) := by
    rw [hnegb,
      show (Real.pi : ℂ) / (((σ ^ 2 / 2 : ℝ)) : ℂ) = (((2 * Real.pi / σ ^ 2 : ℝ)) : ℂ) by
        push_cast; ring,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  -- the `e^{-c²/4b}` factor as the real Gaussian value
  have hexp : Complex.exp (0 - (-(m : ℂ) * I) ^ 2 / (4 * b))
      = ((Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
    have harg : (0 : ℂ) - (-(m : ℂ) * I) ^ 2 / (4 * b)
        = (((-(m : ℝ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
      rw [hb_def, show (-(m : ℂ) * I) ^ 2 = -((m : ℂ)) ^ 2 by rw [mul_pow, Complex.I_sq]; ring]
      push_cast
      field_simp
      ring
    rw [harg, ← Complex.ofReal_exp]
  -- the square-root quotient and the scalar identity
  have hsqrtdiv : Real.sqrt (2 * Real.pi / σ ^ 2) = Real.sqrt (2 * Real.pi) / σ := by
    rw [show (2 * Real.pi / σ ^ 2) = (2 * Real.pi) * (σ⁻¹) ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ σ⁻¹),
      div_eq_mul_inv]
  have hscalar : σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
      = 1 / (2 * Real.pi) * (Real.sqrt (2 * Real.pi) / σ) := by
    set s := Real.sqrt (2 * Real.pi) with hs
    have hrpos : 0 < s := hs ▸ Real.sqrt_pos.mpr (by positivity)
    have hr2 : s * s = 2 * Real.pi := hs ▸ Real.mul_self_sqrt (by positivity)
    rw [← hr2]; field_simp
  rw [hrpow, hexp,
    show (1 : ℂ) / (2 * (Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ)) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj, hsqrtdiv, hscalar]
  ring

/-- **Gaussian one-sided period tail.** *For `σ > 0`,*
$\int_{\pi}^{\infty} e^{-\sigma^2 t^2/2}\,dt \le (\sigma^2\pi)^{-1} e^{-\sigma^2\pi^2/2}$.
*Proof.* On `(π, ∞)`, `1 ≤ t/π`, so the integrand is dominated by `(t/π)e^{-σ²t²/2}`,
whose `Ioi`-integral is `(σ²π)^{-1} e^{-σ²π²/2}` by the FTC with antiderivative
`-(σ²)^{-1} e^{-σ²t²/2}` (tending to `0`). -/
lemma gaussian_tail_Ioi_le {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Set.Ioi Real.pi, Real.exp (-(σ ^ 2 * t ^ 2) / 2)
      ≤ (1 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
  have hπ := Real.pi_pos
  have hb : (0 : ℝ) < σ ^ 2 / 2 := by positivity
  have hExpArg : ∀ x : ℝ, -(σ ^ 2 / 2) * x ^ 2 = -(σ ^ 2 * x ^ 2) / 2 := fun x => by ring
  -- antiderivative `F t = -(1/σ²) e^{-σ²t²/2}`, with `F' t = t e^{-σ²t²/2}`.
  set F : ℝ → ℝ := fun t => -(1 / σ ^ 2) * Real.exp (-(σ ^ 2 * t ^ 2) / 2) with hF
  have hderiv : ∀ t : ℝ, HasDerivAt F (t * Real.exp (-(σ ^ 2 * t ^ 2) / 2)) t := by
    intro t
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hg : HasDerivAt (fun s : ℝ => -(σ ^ 2 * s ^ 2) / 2) (-(σ ^ 2) * t) t := by
      have h : HasDerivAt (fun s : ℝ => -(σ ^ 2) / 2 * s ^ 2) (-(σ ^ 2) / 2 * (2 * t)) t :=
        hp.const_mul (-(σ ^ 2) / 2)
      have e1 : (fun s : ℝ => -(σ ^ 2) / 2 * s ^ 2) = fun s : ℝ => -(σ ^ 2 * s ^ 2) / 2 := by
        funext s; ring
      have e2 : -(σ ^ 2) / 2 * (2 * t) = -(σ ^ 2) * t := by ring
      rw [e1, e2] at h
      exact h
    have h := (hg.exp).const_mul (-(1 / σ ^ 2))
    have e : -(1 / σ ^ 2) * (Real.exp (-(σ ^ 2 * t ^ 2) / 2) * (-(σ ^ 2) * t))
        = t * Real.exp (-(σ ^ 2 * t ^ 2) / 2) := by field_simp
    rw [e] at h
    rw [hF]
    exact h
  have hcont : ContinuousWithinAt F (Set.Ici Real.pi) Real.pi :=
    (hderiv Real.pi).continuousAt.continuousWithinAt
  have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun t : ℝ => t ^ 2) Filter.atTop Filter.atTop := by
      simpa using tendsto_pow_atTop (n := 2) two_ne_zero
    have hmul : Filter.Tendsto (fun t : ℝ => σ ^ 2 / 2 * t ^ 2) Filter.atTop Filter.atTop :=
      hpow.const_mul_atTop hb
    have h0 : Filter.Tendsto (fun t : ℝ => -(σ ^ 2 * t ^ 2) / 2) Filter.atTop Filter.atBot := by
      have h := Filter.tendsto_neg_atBot_iff.mpr hmul
      exact h.congr (fun t => by ring)
    have := (Real.tendsto_exp_atBot.comp h0).const_mul (-(1 / σ ^ 2))
    simpa [hF] using this
  have hint_deriv : IntegrableOn (fun t : ℝ => t * Real.exp (-(σ ^ 2 * t ^ 2) / 2))
      (Set.Ioi Real.pi) := by
    refine (integrable_mul_exp_neg_mul_sq hb).integrableOn.congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    simp only [hExpArg]
  have hFTC : ∫ t in Set.Ioi Real.pi, t * Real.exp (-(σ ^ 2 * t ^ 2) / 2) = 0 - F Real.pi :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun x _ => hderiv x) hint_deriv hlim
  -- comparison: `e^{-σ²t²/2} ≤ (t/π)e^{-σ²t²/2}` on `(π, ∞)`.
  have hmono : ∫ t in Set.Ioi Real.pi, Real.exp (-(σ ^ 2 * t ^ 2) / 2)
      ≤ ∫ t in Set.Ioi Real.pi, (1 / Real.pi) * (t * Real.exp (-(σ ^ 2 * t ^ 2) / 2)) := by
    have hintL : IntegrableOn (fun t : ℝ => Real.exp (-(σ ^ 2 * t ^ 2) / 2))
        (Set.Ioi Real.pi) := by
      refine (integrable_exp_neg_mul_sq hb).integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp only [hExpArg]
    refine setIntegral_mono_on hintL (hint_deriv.const_mul _) measurableSet_Ioi (fun t ht => ?_)
    have ht' : Real.pi < t := ht
    have hge : (1 : ℝ) ≤ t / Real.pi :=
      (one_le_div hπ).mpr ht'.le
    have hexp_pos : 0 < Real.exp (-(σ ^ 2 * t ^ 2) / 2) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_right hge hexp_pos.le
    rw [one_mul] at this
    calc Real.exp (-(σ ^ 2 * t ^ 2) / 2) ≤ t / Real.pi * Real.exp (-(σ ^ 2 * t ^ 2) / 2) := this
      _ = 1 / Real.pi * (t * Real.exp (-(σ ^ 2 * t ^ 2) / 2)) := by ring
  calc ∫ t in Set.Ioi Real.pi, Real.exp (-(σ ^ 2 * t ^ 2) / 2)
      ≤ ∫ t in Set.Ioi Real.pi, (1 / Real.pi) * (t * Real.exp (-(σ ^ 2 * t ^ 2) / 2)) := hmono
    _ = (1 / Real.pi) * ∫ t in Set.Ioi Real.pi, t * Real.exp (-(σ ^ 2 * t ^ 2) / 2) := by
        rw [MeasureTheory.integral_const_mul]
    _ = (1 / Real.pi) * (0 - F Real.pi) := by rw [hFTC]
    _ = (1 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
        have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
        rw [hF]; field_simp; ring

/-- **Gaussian two-sided period tail.** *The complement of one lattice period
`(-π, π]` carries Gaussian mass at most `2(σ²π)^{-1} e^{-σ²π²/2}`.* By evenness the
left tail equals the right tail of `gaussian_tail_Ioi_le`. -/
lemma gaussian_tail_compl_le {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ, Real.exp (-(σ ^ 2 * t ^ 2) / 2)
      ≤ (2 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
  have hπ := Real.pi_pos
  have hb : (0 : ℝ) < σ ^ 2 / 2 := by positivity
  have hExpArg : ∀ x : ℝ, -(σ ^ 2 / 2) * x ^ 2 = -(σ ^ 2 * x ^ 2) / 2 := fun x => by ring
  have hintG : Integrable (fun t : ℝ => Real.exp (-(σ ^ 2 * t ^ 2) / 2)) := by
    refine (integrable_exp_neg_mul_sq hb).congr ?_
    filter_upwards with x using by rw [hExpArg x]
  have hset : (Set.Ioc (-Real.pi) Real.pi)ᶜ = Set.Iic (-Real.pi) ∪ Set.Ioi Real.pi := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
      not_and_or, not_lt, not_le]
  have hdisj : Disjoint (Set.Iic (-Real.pi)) (Set.Ioi Real.pi) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [Set.mem_Iic] at hx
    rw [Set.mem_Ioi] at hx'
    linarith [Real.pi_pos]
  have hsymm : ∫ t in Set.Iic (-Real.pi), Real.exp (-(σ ^ 2 * t ^ 2) / 2)
      = ∫ t in Set.Ioi Real.pi, Real.exp (-(σ ^ 2 * t ^ 2) / 2) := by
    have h := integral_comp_neg_Iic (-Real.pi) (fun x => Real.exp (-(σ ^ 2 * x ^ 2) / 2))
    simp only [neg_neg] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Iic (fun x _ => ?_)
    simp only [neg_sq]
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hintG.integrableOn hintG.integrableOn, hsymm,
    show (2 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2)
      = (1 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2)
        + (1 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) from by ring]
  gcongr <;> exact gaussian_tail_Ioi_le hσ

/-- **Step 1.5: the explicit M5e lattice local-CLT inversion endpoint (general `σ²`).**
The local-CLT deviation of an integer-supported `ν` from the `N(0, σ²)` density is
controlled by the single-period CF-distance integral plus the Gaussian period tail:

    |ν{m} − σ⁻¹(√2π)⁻¹e^{−m²/2σ²}|
      ≤ (1/2π)·∫_{−π}^{π}‖ψ_ν(t) − e^{−σ²t²/2}‖dt + (1/(σ²π²))·e^{−σ²π²/2}.

This is the base input consumed by the cubic endpoint (Step 4′); it composes the
lattice inversion `latticeInversion` with the Gaussian inversion
`gaussianCharFun_inversion`, splits the Gaussian integral over the period and its
complement, and bounds the complement by `gaussian_tail_compl_le`. -/
theorem latticeMass_sub_gaussianDensity_le_explicit_sigma (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hμ : IsLatticeMeasure ν) {σ : ℝ} (hσ : 0 < σ) (m : ℤ) :
    |ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2))|
      ≤ (1 / (2 * Real.pi))
          * (∫ t in (-Real.pi)..Real.pi,
              ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖)
        + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
  have hπ : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hpos : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  -- `f t = e^{-σ²t²/2}·e^{-imt}` is globally integrable (a quadratic complex exponential).
  set b : ℂ := (((-(σ ^ 2) / 2 : ℝ)) : ℂ) with hb_def
  have hbre : b.re < 0 := by rw [hb_def, Complex.ofReal_re]; nlinarith [pow_pos hσ 2]
  have hquad : (fun t : ℝ => Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
        * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
      = fun t : ℝ => Complex.exp (b * (t : ℂ) ^ 2 + (-(m : ℂ) * I) * (t : ℂ) + 0) := by
    funext t; rw [← Complex.exp_add]; congr 1; rw [hb_def]; push_cast; ring
  have hfint : Integrable (fun t : ℝ => Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
        * Complex.exp (-((m : ℂ) * (t : ℂ) * I))) := by
    rw [hquad]; exact integrable_cexp_quadratic' hbre _ _
  have hEnorm : ∀ t : ℝ, ‖Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖ = 1 := by
    intro t
    rw [show Complex.exp (-((m : ℂ) * (t : ℂ) * I))
        = Complex.exp (((-( (m : ℝ) * t) : ℝ)) * I) by push_cast; ring_nf,
      Complex.norm_exp_ofReal_mul_I]
  have hGnorm : ∀ t : ℝ, ‖Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖
      = Real.exp (-(σ ^ 2 * t ^ 2) / 2) := by
    intro t
    rw [show -((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) = (((-(σ ^ 2 * t ^ 2) / 2 : ℝ)) : ℂ) by
        push_cast; ring, Complex.norm_exp, Complex.ofReal_re]
  have hLat := latticeInversion ν hμ m
  have hGauss := gaussianCharFun_inversion hσ m
  have hsplit : (∫ t : ℝ, Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
        * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
      = (∫ t in (-Real.pi)..Real.pi, Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
            * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
        + ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ, Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
            * Complex.exp (-((m : ℂ) * (t : ℂ) * I)) := by
    rw [← MeasureTheory.integral_add_compl (s := Set.Ioc (-Real.pi) Real.pi)
        measurableSet_Ioc hfint, intervalIntegral.integral_of_le hπ]
  have hccont : Continuous (fun t : ℝ => charFun ν t
      * Complex.exp (-((m : ℂ) * (t : ℂ) * I))) := continuous_charFun.mul (by fun_prop)
  have hgcont : Continuous (fun t : ℝ => Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
      * Complex.exp (-((m : ℂ) * (t : ℂ) * I))) := by fun_prop
  have hIsub : (∫ t in (-Real.pi)..Real.pi,
        (charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))
          * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
      = (∫ t in (-Real.pi)..Real.pi, charFun ν t * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
        - ∫ t in (-Real.pi)..Real.pi, Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
            * Complex.exp (-((m : ℂ) * (t : ℂ) * I)) := by
    rw [← intervalIntegral.integral_sub (hccont.intervalIntegrable _ _)
        (hgcont.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    ring
  have hdev : ((ν.real {(m : ℝ)}
        - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)
      = (1 / (2 * (Real.pi : ℂ)))
          * ((∫ t in (-Real.pi)..Real.pi,
                (charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))
                  * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
              - ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
                  Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
                    * Complex.exp (-((m : ℂ) * (t : ℂ) * I))) := by
    rw [Complex.ofReal_sub, hLat, hGauss, hsplit, hIsub]; ring
  have hnorm_main : ‖∫ t in (-Real.pi)..Real.pi,
        (charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))
          * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖
      ≤ ∫ t in (-Real.pi)..Real.pi,
          ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ := by
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm hπ) (le_of_eq ?_)
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [norm_mul, hEnorm t, mul_one]
  have hnorm_tail : ‖∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
        Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖
      ≤ (2 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    refine le_trans (le_of_eq ?_) (gaussian_tail_compl_le hσ)
    refine setIntegral_congr_fun (by measurability) (fun t _ => ?_)
    rw [norm_mul, hEnorm t, mul_one, hGnorm t]
  rw [show |ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
        * Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2))|
      = ‖((ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
        * Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs], hdev, norm_mul,
    show ((1 : ℂ) / (2 * (Real.pi : ℂ))) = (((1 / (2 * Real.pi) : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hpos]
  calc (1 / (2 * Real.pi))
        * ‖(∫ t in (-Real.pi)..Real.pi,
              (charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))
                * Complex.exp (-((m : ℂ) * (t : ℂ) * I)))
            - ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
                Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
                  * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖
      ≤ (1 / (2 * Real.pi)) * (‖∫ t in (-Real.pi)..Real.pi,
              (charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))
                * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖
            + ‖∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
                Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
                  * Complex.exp (-((m : ℂ) * (t : ℂ) * I))‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (1 / (2 * Real.pi)) * ((∫ t in (-Real.pi)..Real.pi,
              ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖)
            + (2 / (σ ^ 2 * Real.pi)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2)) := by
        gcongr
    _ = (1 / (2 * Real.pi)) * (∫ t in (-Real.pi)..Real.pi,
            ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖)
        + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by ring

/-- **Step 1.5 (standard normal).** The `σ = 1` specialization of
`latticeMass_sub_gaussianDensity_le_explicit_sigma`, the base endpoint consumed by
the standard-normal cubic endpoint (Step 4). -/
theorem latticeMass_sub_gaussianDensity_le_explicit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsLatticeMeasure μ) (m : ℤ) :
    |μ.real {(m : ℝ)} - (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / 2)|
      ≤ (1 / (2 * Real.pi))
          * (∫ t in (-Real.pi)..Real.pi, ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖)
        + (1 / Real.pi ^ 2) * Real.exp (-Real.pi ^ 2 / 2) := by
  have h := latticeMass_sub_gaussianDensity_le_explicit_sigma μ hμ one_pos m
  simpa only [Complex.ofReal_one, one_pow, one_mul, inv_one, mul_one] using h

/-- **Step 2: closed-form band integral of the symmetric cubic envelope.**
For any coefficients `M, b₁, b₂`, the integral of
`M·|t| + (b₁/2)·t² + (b₂/6)·|t|³` over `[-π, π]` evaluates to
`M·π² + (b₁/3)·π³ + (b₂/12)·π⁴`. The proof splits the band at `0`, resolves
`|t| = ±t` on each half, then evaluates by the fundamental theorem of calculus
with antiderivative `±(M/2)·s² + (b₁/6)·s³ ± (b₂/24)·s⁴`. (Nonnegativity of the
coefficients is not needed for this exact evaluation; it enters only in the
downstream `integral_mono_on` bound of Step 3.) -/
lemma integral_poly_abs_cubic_symm_le_closed
    {M b₁ b₂ : ℝ} :
    (∫ t in (-Real.pi)..Real.pi, M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3)
      = M * Real.pi ^ 2 + b₁ / 3 * Real.pi ^ 3 + b₂ / 12 * Real.pi ^ 4 := by
  -- Continuity of the (absolute-value) band integrand and of the two
  -- sign-resolved polynomial integrands on `[0, π]` and `[−π, 0]`.
  have hcontAbs : Continuous (fun t : ℝ => M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3) :=
    ((continuous_const.mul continuous_abs).add
      (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_abs.pow 3))
  have hcont01 : Continuous (fun t : ℝ => M * t + b₁ / 2 * t ^ 2 + b₂ / 6 * t ^ 3) :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_pow 3))
  have hcontM0 : Continuous (fun t : ℝ => M * (-t) + b₁ / 2 * t ^ 2 + b₂ / 6 * (-t) ^ 3) :=
    ((continuous_const.mul continuous_neg).add
      (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_neg.pow 3))
  -- Antiderivative on `[0, π]`: `F₁(s) = (M/2)s² + (b₁/6)s³ + (b₂/24)s⁴`.
  have hderiv01 : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ => M / 2 * s ^ 2 + b₁ / 6 * s ^ 3 + b₂ / 24 * s ^ 4)
        (M * x + b₁ / 2 * x ^ 2 + b₂ / 6 * x ^ 3) x := by
    intro x _
    have h := (((hasDerivAt_pow 2 x).const_mul (M / 2)).add
        ((hasDerivAt_pow 3 x).const_mul (b₁ / 6))).add
        ((hasDerivAt_pow 4 x).const_mul (b₂ / 24))
    convert h using 1 <;> first | rfl | (push_cast; ring)
  -- Antiderivative on `[−π, 0]`: `F₂(s) = −(M/2)s² + (b₁/6)s³ − (b₂/24)s⁴`.
  have hderivM0 : ∀ x ∈ Set.uIcc (-Real.pi) (0 : ℝ),
      HasDerivAt (fun s : ℝ => -(M / 2) * s ^ 2 + b₁ / 6 * s ^ 3 + -(b₂ / 24) * s ^ 4)
        (M * (-x) + b₁ / 2 * x ^ 2 + b₂ / 6 * (-x) ^ 3) x := by
    intro x _
    have h := (((hasDerivAt_pow 2 x).const_mul (-(M / 2))).add
        ((hasDerivAt_pow 3 x).const_mul (b₁ / 6))).add
        ((hasDerivAt_pow 4 x).const_mul (-(b₂ / 24)))
    convert h using 1 <;> first | rfl | (push_cast; ring)
  -- Split the band at `0`.
  have hsplit : (∫ t in (-Real.pi)..Real.pi, M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3)
      = (∫ t in (-Real.pi)..(0 : ℝ), M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3)
        + ∫ t in (0 : ℝ)..Real.pi, M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcontAbs.intervalIntegrable _ _) (hcontAbs.intervalIntegrable _ _)).symm
  -- Resolve `|t| = t` on `[0, π]` and `|t| = -t` on `[−π, 0]`.
  have hcongr01 : (∫ t in (0 : ℝ)..Real.pi, M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3)
      = ∫ t in (0 : ℝ)..Real.pi, M * t + b₁ / 2 * t ^ 2 + b₂ / 6 * t ^ 3 := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi)] at ht
    rw [abs_of_nonneg ht.1]
  have hcongrM0 : (∫ t in (-Real.pi)..(0 : ℝ), M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3)
      = ∫ t in (-Real.pi)..(0 : ℝ), M * (-t) + b₁ / 2 * t ^ 2 + b₂ / 6 * (-t) ^ 3 := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : (-Real.pi : ℝ) ≤ 0)] at ht
    rw [abs_of_nonpos ht.2]
  -- Evaluate both halves via the fundamental theorem of calculus and combine.
  rw [hsplit, hcongr01, hcongrM0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv01 (hcont01.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderivM0 (hcontM0.intervalIntegrable _ _)]
  ring

/-- **Step 3: cubic band-integral bound.** Integrating the symmetric envelope
`charFun_sub_gaussian_le_cubic_symm` over the lattice period `[-π, π]` and using
the closed-form evaluation of Step 2, the single-period CF-distance integral is
bounded by the closed cubic form

    ∫_{-π}^{π} ‖ψ_μ(t) − e^{−t²/2}‖ dt ≤ M·π² + (b₁/3)·π³ + (b₂/12)·π⁴.

The pointwise envelope is supplied by Step 1; integrability of the LHS comes from
continuity of `charFun μ` and of the Gaussian factor, and the RHS integrand is the
continuous absolute-value polynomial evaluated in Step 2. -/
theorem charFun_sub_gaussian_le_band_cubic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hL1 : MemLp id 1 μ) {M b₁ b₂ : ℝ} (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hpoly : ∀ s : ℝ, ‖steinDefect μ s‖ ≤ M + b₁ * |s| + b₂ / 2 * s ^ 2) :
    (∫ t in (-Real.pi)..Real.pi, ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖)
      ≤ M * Real.pi ^ 2 + b₁ / 3 * Real.pi ^ 3 + b₂ / 12 * Real.pi ^ 4 := by
  have hπ : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hgaussCont : Continuous (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2 / 2))) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.pow 2).div_const 2).neg
  have hintLHS : IntervalIntegrable
      (fun t : ℝ => ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖) volume (-Real.pi) Real.pi :=
    (continuous_charFun.sub hgaussCont).norm.intervalIntegrable _ _
  have hcontAbs : Continuous (fun t : ℝ => M * |t| + b₁ / 2 * t ^ 2 + b₂ / 6 * |t| ^ 3) :=
    ((continuous_const.mul continuous_abs).add
      (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_abs.pow 3))
  rw [← integral_poly_abs_cubic_symm_le_closed (M := M) (b₁ := b₁) (b₂ := b₂)]
  refine intervalIntegral.integral_mono_on hπ hintLHS (hcontAbs.intervalIntegrable _ _) ?_
  intro t _
  exact charFun_sub_gaussian_le_cubic_symm hL1 hM hb₁ hb₂ hpoly t

/-- **Step 4: the explicit M5e lattice local-CLT rate (cubic form).**
Composing the M5e input `latticeMass_sub_gaussianDensity_le_explicit` with the
cubic band bound of Step 3 yields a fully closed-form, `sorry`-free control of the
point-mass/density deviation of an integer-supported probability measure:

    |μ{m} − φ(m)| ≤ (1/2π)·(M·π² + (b₁/3)·π³ + (b₂/12)·π⁴) + (1/π²)·e^{−π²/2}.

This is the lattice endpoint with no sinc kernel, no Fourier inversion of the CDF,
and no CDF↔CF parts relation. Substituting the per-`n` lattice constants
`(M, b₁, b₂) = (A₃(n), A₁(n), A₂(n))` and Cor 1.2's balance `m_n ≍ |F|^{1/9}`
gives the dominant blocking constant `b_2 ≍ |F|^{-1/18}` and the honest
lattice local-CLT rate `|F|^{-1/72}` (optimized) or `|F|^{-1/54}`
(route-matching); see `lean/SteinGate/LatticeCLT/LatticeRate.lean`,
`honest_rate_exponents`.  (The retracted research-plan target
`|F|^{-5/27}` assumed `b_2 ≍ |F|^{-5/9}`, which these constants do
not exhibit.) -/
theorem latticeMass_sub_gaussianDensity_le_explicit_cubic (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : IsLatticeMeasure μ) (hL1 : MemLp id 1 μ)
    {M b₁ b₂ : ℝ} (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hpoly : ∀ s : ℝ, ‖steinDefect μ s‖ ≤ M + b₁ * |s| + b₂ / 2 * s ^ 2) (m : ℤ) :
    |μ.real {(m : ℝ)} - (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / 2)|
      ≤ (1 / (2 * Real.pi))
          * (M * Real.pi ^ 2 + b₁ / 3 * Real.pi ^ 3 + b₂ / 12 * Real.pi ^ 4)
        + (1 / Real.pi ^ 2) * Real.exp (-Real.pi ^ 2 / 2) := by
  refine (latticeMass_sub_gaussianDensity_le_explicit μ hμ m).trans ?_
  have hband := charFun_sub_gaussian_le_band_cubic μ hL1 hM hb₁ hb₂ hpoly
  have hcoef : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  linarith [mul_le_mul_of_nonneg_left hband hcoef]

/-- **Step 3′: cubic band bound for the rescaled (`N(0,σ²)`) Gaussian.**
If the *standardized* law `ν.map (σ⁻¹·)` (the law of `W/σ` when `ν` is the law of
the integer field sum `W`) satisfies the symmetric cubic CF-distance bound against
the standard Gaussian `e^{−u²/2}`, then `ν` satisfies the σ-scaled cubic bound
against `e^{−σ²t²/2}`, and its band integral evaluates in closed form:

    ∫_{−π}^{π} ‖ψ_ν(t) − e^{−σ²t²/2}‖ dt
      ≤ (Mσ)·π² + (b₁σ²/3)·π³ + (b₂σ³/12)·π⁴.

The bridge is the charFun scaling relation `ψ_ν(t) = ψ_{ν∘(σ⁻¹·)⁻¹}(σt)`
(`charFun_map_mul`): at `u = σt` the standardized cubic envelope becomes the
σ-scaled envelope `Mσ·|t| + (b₁σ²/2)·t² + (b₂σ³/6)·|t|³`, integrated via
`integral_poly_abs_cubic_symm_le_closed`. -/
theorem charFun_sub_gaussian_sigma_le_band_cubic (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {σ : ℝ} (hσ : 0 < σ) {M b₁ b₂ : ℝ} (_hM : 0 ≤ M) (_hb₁ : 0 ≤ b₁) (_hb₂ : 0 ≤ b₂)
    (hcubic : ∀ u : ℝ,
      ‖charFun (ν.map (fun x => σ⁻¹ * x)) u - Complex.exp (-((u : ℂ) ^ 2 / 2))‖
        ≤ M * |u| + b₁ / 2 * u ^ 2 + b₂ / 6 * |u| ^ 3) :
    (∫ t in (-Real.pi)..Real.pi,
        ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖)
      ≤ M * σ * Real.pi ^ 2 + b₁ * σ ^ 2 / 3 * Real.pi ^ 3 + b₂ * σ ^ 3 / 12 * Real.pi ^ 4 := by
  have hπ : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hσne : (σ : ℝ) ≠ 0 := hσ.ne'
  have hgaussCont : Continuous (fun t : ℝ => Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).div_const 2).neg
  have hintLHS : IntervalIntegrable
      (fun t : ℝ => ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖)
        volume (-Real.pi) Real.pi :=
    (continuous_charFun.sub hgaussCont).norm.intervalIntegrable _ _
  have hcontAbs : Continuous (fun t : ℝ =>
      M * σ * |t| + b₁ * σ ^ 2 / 2 * t ^ 2 + b₂ * σ ^ 3 / 6 * |t| ^ 3) :=
    ((continuous_const.mul continuous_abs).add
      (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_abs.pow 3))
  have hpt : ∀ t : ℝ, ‖charFun ν t - Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖
      ≤ M * σ * |t| + b₁ * σ ^ 2 / 2 * t ^ 2 + b₂ * σ ^ 3 / 6 * |t| ^ 3 := by
    intro t
    have hrel : charFun ν t = charFun (ν.map (fun x => σ⁻¹ * x)) (σ * t) := by
      rw [charFun_map_mul]; congr 1; field_simp
    rw [hrel, show -((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) = -(((σ * t : ℝ) : ℂ) ^ 2 / 2) by
      push_cast; ring]
    refine (hcubic (σ * t)).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos hσ]; ring
  rw [← integral_poly_abs_cubic_symm_le_closed (M := M * σ) (b₁ := b₁ * σ ^ 2) (b₂ := b₂ * σ ^ 3)]
  refine intervalIntegral.integral_mono_on hπ hintLHS (hcontAbs.intervalIntegrable _ _) ?_
  intro t _
  exact hpt t

/-- **Step 4′: the explicit general-`σ²` lattice local-CLT rate (cubic form).**
Composing the rescaled M5e input `latticeMass_sub_gaussianDensity_le_explicit_sigma`
with the σ-scaled cubic band bound (Step 3′) gives the fully closed-form, sorry-free
control of the point-mass/`N(0,σ²)`-density deviation:

    |ν{m} − σ⁻¹(√2π)⁻¹e^{−m²/2σ²}|
      ≤ (1/2π)·(Mσ·π² + (b₁σ²/3)·π³ + (b₂σ³/12)·π⁴) + (1/(σ²π²))·e^{−σ²π²/2}.

This is the local-CLT endpoint for the integer field sum `W` (`ν = μ.map W`,
variance `σ²`): the standardized cubic constants `(M, b₁, b₂)` are the per-`n`
lattice constants `(A₃, A₁, A₂)`, and substituting `m_n ≍ |F|^{1/9}` gives
the dominant blocking constant `b_2 ≍ |F|^{-1/18}` and the honest lattice
local-CLT rate `|F|^{-1/72}` (optimized) or `|F|^{-1/54}` (route-matching);
see `lean/SteinGate/LatticeCLT/LatticeRate.lean`, `honest_rate_exponents`.
(The retracted research-plan target `|F|^{-5/27}` assumed
`b_2 ≍ |F|^{-5/9}`, which these constants do not support.) -/
theorem latticeMass_sub_gaussianDensity_le_explicit_cubic_sigma (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hμ : IsLatticeMeasure ν) {σ : ℝ} (hσ : 0 < σ)
    {M b₁ b₂ : ℝ} (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hcubic : ∀ u : ℝ,
      ‖charFun (ν.map (fun x => σ⁻¹ * x)) u - Complex.exp (-((u : ℂ) ^ 2 / 2))‖
        ≤ M * |u| + b₁ / 2 * u ^ 2 + b₂ / 6 * |u| ^ 3) (m : ℤ) :
    |ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2))|
      ≤ (1 / (2 * Real.pi))
          * (M * σ * Real.pi ^ 2 + b₁ * σ ^ 2 / 3 * Real.pi ^ 3 + b₂ * σ ^ 3 / 12 * Real.pi ^ 4)
        + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
  refine (latticeMass_sub_gaussianDensity_le_explicit_sigma ν hμ hσ m).trans ?_
  have hband := charFun_sub_gaussian_sigma_le_band_cubic ν hσ hM hb₁ hb₂ hcubic
  have hcoef : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  linarith [mul_le_mul_of_nonneg_left hband hcoef]

end SteinGate
