/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Well-definedness of the limiting variance σ²_W(h) (Theorem 2)

Lean 4 artifact for the paper
"A spatial Cramér–von Mises test for independence of random fields".

Theorem 2 (`thm:gauss-limit`) asserts the limit
`√n (T_n - E T_n) →ᵈ N(0, σ²_W(h))` with

    σ²_W(h) = ∫_{[0,1]²} W(u) W(v) [∫_{ℝ²} γ(t, F⁻¹(u), F⁻¹(v)) ψ_h(t) dt] du dv.

The theorem's parenthetical claim — "Theorem 1 guarantees the inner
integrability; the outer integral converges because `W` is bounded and `γ`
is bounded by Lemma 1" — is exactly what this file formalises:

* `inner_integrable`      — `t ↦ γ(t) ψ_h(t)` is integrable on `ℝ²`
  whenever `γ` is integrable (Theorem 1) and `ψ_h = K_h ⋆ K_h` is a.e.
  measurable and bounded;
* `inner_integral_bound`  — the inner integral is bounded:
  `|∫ γ ψ_h| ≤ M_ψ ∫ |γ|`;
* `outer_integrable`      — any a.e.-measurable, uniformly bounded
  integrand on the bounded square `[0,1]²` is integrable there, so the
  outer `du dv` integral of `σ²_W(h)` is finite.

Together these show `σ²_W(h)` is a well-defined finite constant.
-/
import Mathlib
import SteinGate.Lattice.Integrability

namespace SteinGate

open MeasureTheory Set Real

/--
**Inner integrability of $\sigma^2_W(h)$ (Lemma 1).** *If
$\gamma : \mathbb{R}^2 \to \mathbb{R}$ is Lebesgue-integrable (Theorem 1 of the paper)
and the kernel autocorrelation $\psi$ is a.e.-measurable and uniformly bounded by
$M_{\psi}$, then the product $t \mapsto \psi(t)\,\gamma(t)$ is integrable on
$\mathbb{R}^2$.* This is Hölder in disguise:
$|\psi(t)\,\gamma(t)| \le M_{\psi}\,|\gamma(t)|$ with $\gamma \in L^1(\mathbb{R}^2)$,
and the a.e.-measurability of $\psi \cdot \gamma$ follows from the a.e.-measurability
of $\psi$ and the measurability of $\gamma$.

**Reference.** Hölder's inequality $\|fg\|_1 \le \|f\|_\infty\,\|g\|_1$ for
$f \in L^\infty$, $g \in L^1$.
-/
theorem inner_integrable {γ ψ : Plane → ℝ}
    (hγ : Integrable γ (volume : Measure Plane))
    (hψ : AEStronglyMeasurable ψ (volume : Measure Plane))
    {Mψ : ℝ} (hb : ∀ t, |ψ t| ≤ Mψ) :
    Integrable (fun t => ψ t * γ t) (volume : Measure Plane) :=
  hγ.bdd_mul hψ (ae_of_all _ fun t => by
    simpa [Real.norm_eq_abs] using hb t)

/--
**Bound on the inner integral of $\sigma^2_W(h)$ (Lemma 2).** *Under the same
hypotheses as `inner_integrable`,
$\bigl|\int_{\mathbb{R}^2} \psi(t)\,\gamma(t)\,dt\bigr| \le M_{\psi}
\int_{\mathbb{R}^2} |\gamma(t)|\,dt$.*

**Sketch.** Chain three standard inequalities:
1. $|\int f| \le \int |f|$ (Bochner triangle inequality);
2. $|\psi(t)\,\gamma(t)| \le M_{\psi}\,|\gamma(t)|$ pointwise;
3. $\int M_{\psi}\,|\gamma(t)|\,dt = M_{\psi} \int |\gamma(t)|\,dt$.

**Reference.** Rudin, *Real and Complex Analysis*, Theorem 6.12 (Bochner integral
triangle inequality).
-/
theorem inner_integral_bound {γ ψ : Plane → ℝ}
    (hγ : Integrable γ (volume : Measure Plane))
    (hψ : AEStronglyMeasurable ψ (volume : Measure Plane))
    {Mψ : ℝ} (hb : ∀ t, |ψ t| ≤ Mψ) :
    |∫ t, ψ t * γ t| ≤ Mψ * ∫ t, |γ t| := by
  have hMψ : 0 ≤ Mψ := le_trans (abs_nonneg _) (hb 0)
  have h1 : |∫ t, ψ t * γ t| ≤ ∫ t, |ψ t * γ t| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := (volume : Measure Plane))
        (fun t => ψ t * γ t)
  have h2 : ∫ t, |ψ t * γ t| ≤ ∫ t, Mψ * |γ t| := by
    apply integral_mono ((inner_integrable hγ hψ hb).abs) (hγ.abs.const_mul Mψ)
    intro t
    change |ψ t * γ t| ≤ Mψ * |γ t|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)
  have h3 : ∫ t, Mψ * |γ t| = Mψ * ∫ t, |γ t| := by
    exact integral_const_mul Mψ _
  linarith

/--
**Outer integrability of $\sigma^2_W(h)$ (Lemma 3).** *Let $F : [0,1]^2 \to \mathbb{R}$
be Lebesgue-a.e.-measurable on $[0,1]^2$ and uniformly bounded by $S$. Then $F$ is
integrable on $[0,1]^2$.* Applied to the outer integrand
$(u, v) \mapsto W(u)\,W(v)\,I(u, v)$ (bounded because $W$ is bounded and, by
`inner_integral_bound` with the uniform Theorem-1 domination, $I$ is uniformly
bounded).

**Sketch.** A function on a set of finite Lebesgue measure is integrable iff it is
measurable and essentially bounded. Here $\mathrm{vol}([0,1]^2) = 1 < \infty$ and
$|F| \le S$ a.e., so $F \in L^1([0,1]^2)$ and $\int_{[0,1]^2} |F| \le S$.

**Reference.** Folland, *Real Analysis*, Proposition 3.7 (bounded measurable on a
finite-measure set is integrable).
-/
theorem outer_integrable {F : ℝ × ℝ → ℝ}
    (hF : AEStronglyMeasurable F
      ((volume : Measure (ℝ × ℝ)).restrict (Icc 0 1 ×ˢ Icc 0 1)))
    {S : ℝ} (hS : ∀ p, |F p| ≤ S) :
    IntegrableOn F (Icc 0 1 ×ˢ Icc 0 1) (volume : Measure (ℝ × ℝ)) := by
  refine ⟨hF, HasFiniteIntegral.restrict_of_bounded S ?_ ?_⟩
  · exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  · exact ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hS p

end SteinGate
