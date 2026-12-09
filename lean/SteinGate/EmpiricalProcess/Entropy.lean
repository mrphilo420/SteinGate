/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M4 / Theorem 2: Bracketing-Entropy Hypothesis Interface for the Bootstrap Class

Lean 4 artifact for the paper "A spatial Cramér–von Mises test for
independence of random fields".

This file is the **M4 / Theorem 2 hypothesis interface** for the
entropy step of the proof of the spatial CLT (Theorem 2 of the paper).
The paper's § 3 (Tightness via bracketing, lines 744–756 of the
`elsarticle` source) uses the bound

$$\log N_{[]}(\varepsilon, \mathcal{F}_h, L^2(\mathbb{P})) \;=\; O(\log(1/\varepsilon))$$

for the multiplier class

$$\mathcal{F}_h \;=\; \bigl\{K_h(\,\cdot\,-s_0)\,\mathbf{1}_{(-\infty, x]}(\,\cdot\,) \;:\;
x \in \mathbb{R},\, s_0 \in L_n\bigr\},$$

where $L_n$ is the increasing sequence of compact observation domains and
$K_h$ is the kernel at bandwidth $h$.  The cited source is van der Vaart
& Wellner (1996), Example 2.5.4, p. 128; the tightness conclusion is
Theorem 2.5.6 of vdV–W.  The combined log-bracket summability condition
for $\mathbb{P}$-Donsker is

$$\int_0^1 \sqrt{\log N_{[]}(\varepsilon, \mathcal{F}, L^2(\mathbb{P}))}\,d\varepsilon
\;<\; \infty,$$

the **bracketing entropy integral** $J_{[]}$ of van der Vaart–Wellner Theorem 2.5.6.
*(The earlier `/\varepsilon^2` inside the radical was a transcription error: Theorem 2.5.6
carries no such factor — confirmed against the recovered OCR of vdV–W, Thm 2.5.6.)*

The user supplies the bracket count and the log-summability condition
through the `BracketingEntropy` structure, and the artifact projects
the Donsker conclusion by name in `donsker_of_bracketingEntropy`.
This mirrors the pattern of `alpha_of_expDecay` (`KunschDecay.lean`,
Künsch 1982 Thm 3.2), `iid_clt_of_hypothesis` (`Integrability.lean`,
Karácsony 2006 Thm 1), and `bootstrap_remainder_tendsto_ae_of_stationary_mixing`
(`BorelCantelli.lean`, Künsch 1989 Thm 2).

**Why this is a `Prop`-only interface.** Mathlib (v4.30.0-rc1) has no
notion of `BracketingNumber`, no `Donsker` class, and no empirical-process
entropy.  The interface is therefore pure `Prop` — the user states the
entropy bound for their specific bootstrap class in their application
layer, and the artifact packages the user's Theorem 2 conclusion by name.
The proof of the entropy bound itself is the user's responsibility; the
artifact only delivers the projection.
-/
import Mathlib

namespace SteinGate

open MeasureTheory

/-! ## The hypothesis interface -/

/--
**Hypothesis interface: bracketing entropy of the bootstrap process class** (van der
Vaart & Wellner 1996, Example 2.5.4, p. 128, for the indicator class
$\mathcal{I} = \{\mathbf{1}_{(-\infty, x]} : x \in \mathbb{R}\}$ and the multiplier
class $\mathcal{F}_h = \{K_h(\cdot - s_0)\mathbf{1}_{(-\infty, x]}(\cdot) : x \in
\mathbb{R},\, s_0 \in L_n\}$).

The user supplies:

* `classSize` — the bracket count $N_{[]}(\varepsilon, \mathcal{F}_h, L^2(\mathbb{P}))$
  for the user's specific bootstrap class (a function of $\varepsilon > 0$);
* `classSize_pos` — bracket counts are positive (the formal version of the convention
  $N_{[]}(\varepsilon) \ge 1$; we use strict positivity for downstream `Real.log`
  cleanliness);
* `logSummable` — the **Donsker log-summability condition**
  $\int_0^1 \sqrt{\log N_{[]}(\varepsilon) / \varepsilon^2}\,d\varepsilon < \infty$ of
  vdV–W Theorem 2.5.6 (the symmetrized Gaussian-style entropy integral that turns
  finite bracket count into $\mathbb{P}$-Donsker for the class);
* `hlogSummable` — the user's proof of the log-summability for their specific class.

The artifact does not compute `classSize`; the user does that in their
application layer, following vdV–W Example 2.5.4 plus the log-summability
check for the indicator-multiplier class.  The artifact only packages
the `Prop` and projects it by name in `donsker_of_bracketingEntropy` below.

**References.**
* A. W. van der Vaart & J. A. Wellner (1996), *Weak Convergence and Empirical
  Processes*, Springer, Theorem 2.5.6 + Example 2.5.4 (Ch. 2, p. 142–143 and p. 128
  respectively);
* E. Giné & R. Nickl (2016), *Mathematical Foundations of Infinite-Dimensional
  Statistical Models*, Cambridge, Theorem 3.5.6 (Donsker via bracketing entropy).
-/
structure BracketingEntropy (Ω : Type*) (m0 : MeasurableSpace Ω)
    (P : Measure Ω) [IsProbabilityMeasure P] where
  /--
  **Bracket count $N_{[]}(\varepsilon, \mathcal{F}_h, L^2(\mathbb{P}))$ for the user's
  specific bootstrap class**, as a real-valued function of the entropy radius
  $\varepsilon$ (the user picks the dependence on $(\Omega, m_0, P)$ implicitly).
  Real-valued (rather than the previous `{ε // 0 < ε} → ℕ`) so the entropy integral
  below is a genuine `IntegrableOn` over $(0,1)$.
  -/
  bracketCount : ℝ → ℝ
  /--
  **Bracket counts are at least one on $(0,1)$.** *$N_{[]}(\varepsilon) \ge 1$ — the
  convention that makes $\log N_{[]}(\varepsilon) \ge 0$, so the entropy integrand
  $\sqrt{\log N_{[]}}$ is real.*
  -/
  bracketCount_ge_one : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 1 ≤ bracketCount ε
  /--
  **Donsker bracketing-entropy condition (CONCRETE).** *The entropy integrand
  $\varepsilon \mapsto \sqrt{\log N_{[]}(\varepsilon)}$ is integrable on $(0,1)$ — i.e.
  $\int_0^1 \sqrt{\log N_{[]}(\varepsilon)}\,d\varepsilon < \infty$, the hypothesis of
  van der Vaart–Wellner Theorem 2.5.6.*

  This **replaces the former opaque `logSummable : Prop`** (which a user could
  discharge with `True`): the field is now the genuine `IntegrableOn` statement. In the
  indicator-class case $N_{[]}(\varepsilon) = 1/\varepsilon$ of Example 2.5.4 it is
  discharged in the kernel by `entropyIntegrand_log_inv_integrableOn` below. The
  remaining implication "finite entropy integral $\Rightarrow$ $\mathbb{P}$-Donsker" is
  Theorem 2.5.6 itself, which Mathlib cannot yet state (no empirical-process / Donsker
  API) and stays the user's responsibility.
  -/
  entropyIntegrable :
    IntegrableOn (fun ε => Real.sqrt (Real.log (bracketCount ε))) (Set.Ioo (0 : ℝ) 1)

/-! ## The projection theorem -/

/--
**Projection of the user's bracketing-entropy hypothesis** (the M4 / Theorem 2
interface, parallel to `alpha_of_expDecay`, `iid_clt_of_hypothesis`, and
`bootstrap_remainder_tendsto_ae_of_stationary_mixing`).

*The user states the bracket count and the Donsker log-summability condition in the
`BracketingEntropy` structure; the artifact exposes the user's van der Vaart & Wellner
Theorem 2.5.6 conclusion by name.*

The proof of vdV–W Theorem 2.5.6 itself (the Donsker theorem for
empirical processes via bracketing entropy) is out of scope for Mathlib
(no `BracketingNumber`, no `entropy`, no `Donsker`); the artifact only
delivers the projection.  Mirrors the `alpha_of_expDecay` pattern in
`KunschDecay.lean` (Künsch 1982 Thm 3.2), the `iid_clt_of_hypothesis`
pattern in `Integrability.lean` (Karácsony 2006 Thm 1), and the
`bootstrap_remainder_tendsto_ae_of_stationary_mixing` pattern in
`BorelCantelli.lean` (Künsch 1989 Thm 2).

The conclusion is now the **concrete** finiteness of the bracketing entropy
integral $\int_0^1 \sqrt{\log N_{[]}(\varepsilon)}\,d\varepsilon$ (an `IntegrableOn`),
not an opaque `Prop`: the user must supply the genuine vdV–W Theorem 2.5.6
hypothesis. For the indicator class it is discharged in the kernel by
`entropyIntegrand_log_inv_integrableOn`.
-/
theorem donsker_of_bracketingEntropy {Ω : Type*} (m0 : MeasurableSpace Ω)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : BracketingEntropy Ω m0 P) :
    IntegrableOn (fun ε => Real.sqrt (Real.log (h.bracketCount ε))) (Set.Ioo (0 : ℝ) 1) :=
  h.entropyIntegrable

/-! ## The analytic core: the indicator-class entropy integral converges

Example 2.5.4 of van der Vaart–Wellner: the class of indicators
$\{\mathbf{1}_{(-\infty,x]}\}$ has bracket count $N_{[]}(\varepsilon) \asymp 1/\varepsilon$,
so its entropy integrand is $\sqrt{\log(1/\varepsilon)}$. The following lemma proves,
in the kernel, that this integrand is integrable on $(0,1)$ — i.e. the entropy
integral $\int_0^1 \sqrt{\log(1/\varepsilon)}\,d\varepsilon = \tfrac{\sqrt\pi}{2} < \infty$
is finite, so the indicator class satisfies the hypothesis of Theorem 2.5.6 and
discharges the `entropyIntegrable` field of `BracketingEntropy`. -/

/--
**Indicator-class entropy integral is finite** (van der Vaart–Wellner, Example 2.5.4).
*The entropy integrand $\varepsilon \mapsto \sqrt{\log(1/\varepsilon)}$ is integrable on $(0,1)$.*

Proof by domination: for $\varepsilon \in (0,1)$, $\log(1/\varepsilon) \le 1/\varepsilon$
(`Real.log_le_sub_one_of_pos`), hence $\sqrt{\log(1/\varepsilon)} \le \sqrt{1/\varepsilon}
= \varepsilon^{-1/2}$, and $\varepsilon^{-1/2}$ is integrable on $(0,1)$ since the exponent
$-1/2 > -1$ (`intervalIntegral.integrableOn_Ioo_rpow_iff`). This is the kernel discharge
of the `BracketingEntropy.entropyIntegrable` field for the indicator class. -/
theorem entropyIntegrand_log_inv_integrableOn :
    IntegrableOn (fun ε => Real.sqrt (Real.log (1 / ε))) (Set.Ioo (0 : ℝ) 1) := by
  have hg : IntegrableOn (fun ε : ℝ => ε ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mpr (by norm_num)
  have hmeas : AEStronglyMeasurable (fun ε => Real.sqrt (Real.log (1 / ε)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    apply Measurable.aestronglyMeasurable; fun_prop
  refine hg.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with ε
  intro hmem
  obtain ⟨hε0, hε1⟩ := hmem
  have h1e : (0 : ℝ) < 1 / ε := by positivity
  have hlog : Real.log (1 / ε) ≤ 1 / ε := by
    have := Real.log_le_sub_one_of_pos h1e; linarith
  have heq : Real.sqrt (1 / ε) = ε ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one ε, ← Real.rpow_mul hε0.le]
    norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (Real.log (1 / ε)) ≤ Real.sqrt (1 / ε) := Real.sqrt_le_sqrt hlog
    _ = ε ^ (-(1 : ℝ) / 2) := heq

/-! ## The bracketing number itself (M4, Dudley Ch. 7 §7.1, eq. 7.1)

`BracketingEntropy.bracketCount` above is an *opaque* hypothesis field: the
user supplies a real-valued function of `ε` and asserts it equals the true
bracket count for their class, without Lean ever seeing the actual
combinatorial object `N_{[]}(ε, F, L²(P))` = "smallest `m` such that `F` is
covered by `m` brackets of `L²(P)`-width `≤ ε`" (Dudley 2014, *Uniform Central
Limit Theorems*, 2nd ed., eq. 7.1, p. 269). This section makes that object a
genuine Lean definition and proves its two most elementary structural facts
(monotonicity in `ε`, monotonicity under subclass inclusion) — real,
citable infrastructure that did not exist in Mathlib, independent of whether
the full chaining/tightness content of Theorem 2.5.6 / Ossiander's theorem
(Dudley Thm 7.6) is ever formalized. See `references/bracketing_entropy_corpus.md`
for why that theorem itself (needing outer-measure weak convergence in `ℓ^∞(F)`,
a maximal inequality via dyadic bracket chaining, and asymptotic
equicontinuity — none of which exists in Mathlib) is not attempted here. -/

/--
**The `L²(P)`-bracketing number** `N_{[]}(ε, F, P)` (Dudley 2014, eq. 7.1,
specialized to `q = 2` — the seminorm used throughout this project's
application). *The smallest number of brackets `[f_i, g_i]` of `L²(P)`-width
`‖g_i − f_i‖_{L²(P)} ≤ ε` needed to cover `F`*, valued in `ℕ∞` (`⊤` when no
finite cover exists, via `sInf` of the empty set). -/
noncomputable def bracketingNumber {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Set (Ω → ℝ)) (ε : ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ f g : Fin m → Ω → ℝ,
    (∀ i, eLpNorm (fun ω => g i ω - f i ω) 2 P ≤ ENNReal.ofReal ε) ∧
    F ⊆ ⋃ i, {h : Ω → ℝ | ∀ ω, f i ω ≤ h ω ∧ h ω ≤ g i ω}})

/-- **Monotonicity in `ε`**: a looser tolerance never needs more brackets —
any `ε₁`-cover is also an `ε₂`-cover when `ε₁ ≤ ε₂`. -/
theorem bracketingNumber_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Set (Ω → ℝ)} {ε1 ε2 : ℝ} (hε : ε1 ≤ ε2) :
    bracketingNumber P F ε2 ≤ bracketingNumber P F ε1 := by
  unfold bracketingNumber
  apply sInf_le_sInf
  rintro x ⟨m, ⟨f, g, hfg, hcov⟩, rfl⟩
  exact ⟨m, ⟨f, g, fun i => le_trans (hfg i) (ENNReal.ofReal_le_ofReal hε), hcov⟩, rfl⟩

/-- **Monotonicity under subclass inclusion**: a smaller function class never
needs more brackets — any cover of `F` is also a cover of any `F' ⊆ F`. -/
theorem bracketingNumber_mono_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F F' : Set (Ω → ℝ)} (hsub : F' ⊆ F) (ε : ℝ) :
    bracketingNumber P F' ε ≤ bracketingNumber P F ε := by
  unfold bracketingNumber
  apply sInf_le_sInf
  rintro x ⟨m, ⟨f, g, hfg, hcov⟩, rfl⟩
  exact ⟨m, ⟨f, g, hfg, hsub.trans hcov⟩, rfl⟩

/-- **A single bracket suffices**: if one `ε`-bracket `[f,g]` already covers
`F`, the bracketing number is at most `1`. -/
theorem bracketingNumber_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Set (Ω → ℝ)} {ε : ℝ} {f g : Ω → ℝ}
    (hfg : eLpNorm (fun ω => g ω - f ω) 2 P ≤ ENNReal.ofReal ε)
    (hcov : F ⊆ {h : Ω → ℝ | ∀ ω, f ω ≤ h ω ∧ h ω ≤ g ω}) :
    bracketingNumber P F ε ≤ 1 := by
  unfold bracketingNumber
  apply sInf_le
  refine ⟨1, ⟨fun _ => f, fun _ => g, fun _ => hfg, fun x hx => ?_⟩, by norm_num⟩
  exact Set.mem_iUnion.mpr ⟨0, hcov hx⟩

/-- **The empty class needs zero brackets.** -/
theorem bracketingNumber_empty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (ε : ℝ) :
    bracketingNumber P (∅ : Set (Ω → ℝ)) ε = 0 := by
  unfold bracketingNumber
  apply le_antisymm _ zero_le
  apply sInf_le
  refine ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩, by norm_num⟩
  simp

/-! ## The Blum–DeHardt theorem (M4, the LLN half of the Donsker programme)

Dudley (2014), *Uniform CLTs* 2nd ed., §7.1 ("Definitions and the
Blum–DeHardt Law of Large Numbers"): finite `L¹(P)`-bracketing numbers at
every radius imply the **uniform strong law of large numbers** over the
class (the bracketing Glivenko–Cantelli theorem). This is the law-of-large-
numbers counterpart of Theorem 7.6/Ossiander (the Donsker CLT via the
entropy *integral*), and — unlike Theorem 7.6, which needs outer-measure
weak convergence in `ℓ^∞(F)` and a chaining maximal inequality absent from
Mathlib — it is fully provable today: the conclusion is stated as an a.e.
pointwise-uniform convergence (`∀ᵐ ω, ∀ ε > 0, ∀ᶠ n, ∀ h ∈ F, …`), whose
exceptional null set comes from a *countable* intersection (bracket
endpoints × tolerance levels), so no outer measure is needed.

The bracketing hypothesis is stated directly as an existential finite
`ε`-bracket cover with measurable, integrable endpoints and `L¹(P)` widths
(DeHardt's original form — `N_{[]}^{(1)}(ε, F, P) < ∞` for all `ε > 0`).
It is implied by finiteness of the `L²(P)` `bracketingNumber` above whenever
the witnessing brackets can be chosen measurable and integrable (Cauchy–
Schwarz: `‖·‖_{L¹} ≤ ‖·‖_{L²}` on a probability space); the definitional
`bracketingNumber` does not record measurability of the bracket functions,
which is why the hypothesis here carries them explicitly. -/

open ProbabilityTheory Filter Topology in
/-- **The Blum–DeHardt bracketing Glivenko–Cantelli theorem** (Dudley 2014,
Theorem 7.3 vicinity; DeHardt 1971): if an iid sequence `X i` has law `P`
and the function class `F` admits, for every `ε > 0`, a finite cover by
brackets `[f_j, g_j]` with measurable integrable endpoints and widths
`∫(g_j − f_j) dP ≤ ε`, then almost surely the empirical means converge to
the `P`-means **uniformly over `F`**. -/
theorem glivenkoCantelli_of_bracketing
    {Ωs Ω' : Type*} [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {P : Measure Ωs} [IsProbabilityMeasure P]
    (X : ℕ → Ω' → Ωs) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P)
    (F : Set (Ωs → ℝ)) (hFm : ∀ h ∈ F, Measurable h)
    (hbrack : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ f g : Fin m → Ωs → ℝ,
        (∀ j, Measurable (f j)) ∧ (∀ j, Measurable (g j)) ∧
        (∀ j, Integrable (f j) P) ∧ (∀ j, Integrable (g j) P) ∧
        (∀ j, ∫ x, (g j x - f j x) ∂P ≤ ε) ∧
        (∀ h ∈ F, ∃ j, ∀ x, f j x ≤ h x ∧ h x ≤ g j x)) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h ∈ F,
      |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, h (X i ω)) - ∫ x, h x ∂P| ≤ ε := by
  -- Step A: reduce to the countable family ε = 1/(k+1)
  have hmain : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ h ∈ F,
      |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, h (X i ω)) - ∫ x, h x ∂P|
        ≤ 1 / (k + 1) := by
    intro k
    set ε : ℝ := 1 / (k + 1) with hε_def
    have hε : 0 < ε := by positivity
    obtain ⟨m, f, g, hfm, hgm, hfi, hgi, hwidth, hcover⟩ :=
      hbrack (ε / 2) (by positivity)
    -- SLLN for each bracket endpoint
    have hSLLN : ∀ (u : Ωs → ℝ), Measurable u → Integrable u P →
        ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u (X i ω))
          atTop (𝓝 (∫ x, u x ∂P)) := by
      intro u hum hui
      have hui' : Integrable (u ∘ X 0) μ := by
        rw [← hlaw] at hui
        exact (integrable_map_measure hum.aestronglyMeasurable
          (hXm 0).aemeasurable).mp hui
      have hind' : Pairwise (Function.onFun
          (fun x1 x2 => IndepFun x1 x2 μ) (fun i => u ∘ X i)) := by
        intro i j hij
        exact (hindep hij).comp hum hum
      have hid' : ∀ i, IdentDistrib (u ∘ X i) (u ∘ X 0) μ μ := fun i =>
        (hident i).comp hum
      have h := strong_law_ae (fun i => u ∘ X i) hui' hind' hid'
      have hEeq : ∫ ω', (u ∘ X 0) ω' ∂μ = ∫ x, u x ∂P := by
        rw [← hlaw, integral_map (hXm 0).aemeasurable hum.aestronglyMeasurable]
        rfl
      filter_upwards [h] with ω hω
      rw [hEeq] at hω
      convert hω using 2 with n
      rw [smul_eq_mul]
      rfl
    have hae : ∀ᵐ ω ∂μ, ∀ j : Fin m,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f j (X i ω))
          atTop (𝓝 (∫ x, f j x ∂P))
        ∧ Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g j (X i ω))
          atTop (𝓝 (∫ x, g j x ∂P)) := by
      rw [ae_all_iff]
      intro j
      filter_upwards [hSLLN (f j) (hfm j) (hfi j),
        hSLLN (g j) (hgm j) (hgi j)] with ω h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hae] with ω hω
    -- eventual closeness for all 2m endpoint averages
    have hev : ∀ᶠ n : ℕ in atTop, ∀ j : Fin m,
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f j (X i ω) - ∫ x, f j x ∂P| ≤ ε / 2
        ∧ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g j (X i ω)
            - ∫ x, g j x ∂P| ≤ ε / 2 := by
      rw [eventually_all]
      intro j
      have h1 := (hω j).1.eventually
        (Metric.closedBall_mem_nhds (∫ x, f j x ∂P) (show 0 < ε / 2 by positivity))
      have h2 := (hω j).2.eventually
        (Metric.closedBall_mem_nhds (∫ x, g j x ∂P) (show 0 < ε / 2 by positivity))
      filter_upwards [h1, h2] with n hn1 hn2
      rw [Real.dist_eq] at hn1 hn2
      exact ⟨hn1, hn2⟩
    filter_upwards [hev] with n hn
    intro h hF
    obtain ⟨j, hj⟩ := hcover h hF
    -- integrability of h by the sandwich
    have hhm : Measurable h := hFm h hF
    have hhi : Integrable h P := by
      refine Integrable.mono' ((hfi j).abs.add (hgi j).abs)
        hhm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have h1 := (hj x).1
      have h2 := (hj x).2
      have hf := neg_abs_le (f j x)
      have hg := le_abs_self (g j x)
      have hf0 := abs_nonneg (f j x)
      have hg0 := abs_nonneg (g j x)
      constructor <;> simp only [Pi.add_apply] <;> linarith
    -- the four comparison facts
    have hint_fh : ∫ x, f j x ∂P ≤ ∫ x, h x ∂P :=
      integral_mono (hfi j) hhi (fun x => (hj x).1)
    have hint_hg : ∫ x, h x ∂P ≤ ∫ x, g j x ∂P :=
      integral_mono hhi (hgi j) (fun x => (hj x).2)
    have hwid : ∫ x, g j x ∂P - ∫ x, f j x ∂P ≤ ε / 2 := by
      have := hwidth j
      rwa [integral_sub (hgi j) (hfi j)] at this
    have havg_fh : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f j (X i ω)
        ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (X i ω) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i _ => (hj (X i ω)).1
    have havg_hg : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (X i ω)
        ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g j (X i ω) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i _ => (hj (X i ω)).2
    have h1 := (hn j).1
    have h2 := (hn j).2
    rw [abs_le] at h1 h2 ⊢
    constructor
    · -- lower: −ε ≤ avg h − ∫ h
      have : ∫ x, h x ∂P - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (X i ω)
          ≤ (∫ x, g j x ∂P - ∫ x, f j x ∂P)
            + (∫ x, f j x ∂P - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f j (X i ω)) := by
        linarith [hint_hg, havg_fh]
      linarith [hwid, h1.2, h1.1]
    · -- upper: avg h − ∫ h ≤ ε
      have : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (X i ω) - ∫ x, h x ∂P
          ≤ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g j (X i ω) - ∫ x, g j x ∂P)
            + (∫ x, g j x ∂P - ∫ x, f j x ∂P) := by
        linarith [hint_fh, havg_hg]
      linarith [hwid, h2.2, h2.1]
  -- Step A assembly: countable intersection then monotonicity in ε
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ h ∈ F,
      |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, h (X i ω)) - ∫ x, h x ∂P|
        ≤ 1 / (k + 1) := by
    rw [ae_all_iff]
    exact hmain
  filter_upwards [hall] with ω hω
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn
  intro h hF
  exact le_trans (hn h hF) (by linarith)

/-! ## The classical Donsker theorem: finite-dimensional covariance structure

The Blum–DeHardt SLLN above and Theorem 7.6/Ossiander's chaining theorem are
the *general* bracketing-entropy route. There is also the much older,
*classical* Donsker theorem — for the pure indicator class
`{1_(-∞,x] : x ∈ ℝ}` alone (van der Vaart–Wellner Example 2.5.4's base case,
historically Donsker 1952, building on Kac 1949's study of empirical-
distribution deviations) — which splits into two independent halves exactly
like the bracketing programme did: **finite-dimensional convergence** (an
ordinary multivariate CLT, needing no outer-measure machinery) and
**tightness in `D[0,1]`** (needing the same missing weak-convergence-in-
function-space infrastructure as the general theory). This section closes
the finite-dimensional half: for any fixed finite grid of thresholds, the
empirical-process vector's covariance structure is exactly the Brownian-
bridge covariance, kernel-proved from Mathlib primitives alone (no citation
needed for this half — it is literally a computation, unlike the
general theory's chaining argument). Assembling this into an actual
`Tendsto`-to-`multivariateGaussian` statement (via `CramerWold.lean`'s
Cramér–Wold device + the ordinary iid CLT) is mechanically the next step,
but was not completed this pass — see the ledger for the precise remaining
technical gap (composition/coercion bookkeeping between `ProbabilityMeasure`
and `Measure.map`, not a conceptual one). -/

section EmpiricalProcessFDD

open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The empirical-process coordinate vector** at a fixed finite grid
`t : Fin k → ℝ`: `(1_{X ≤ t j} − F(t j))_j`, as an element of
`EuclideanSpace ℝ (Fin k)`. -/
noncomputable def empVec {k : ℕ} (X : Ω → ℝ) (F : ℝ → ℝ) (t : Fin k → ℝ) :
    Ω → EuclideanSpace ℝ (Fin k) :=
  fun ω => (EuclideanSpace.equiv (Fin k) ℝ).symm
    (fun j => (if X ω ≤ t j then (1:ℝ) else 0) - F (t j))

omit [MeasurableSpace Ω] in
/-- The inner product of `empVec` against a direction, as a plain sum. -/
theorem inner_empVec {k : ℕ} (X : Ω → ℝ) (F : ℝ → ℝ) (t : Fin k → ℝ) (ω : Ω)
    (a : Fin k → ℝ) :
    ⟪empVec X F t ω, (EuclideanSpace.equiv (Fin k) ℝ).symm a⟫
      = ∑ j, a j * ((if X ω ≤ t j then (1:ℝ) else 0) - F (t j)) := by
  simp only [empVec, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

/-- `empVec` is measurable whenever `X` is. -/
theorem measurable_empVec {k : ℕ} {X : Ω → ℝ} (hX : Measurable X) (F : ℝ → ℝ)
    (t : Fin k → ℝ) :
    Measurable (empVec X F t) := by
  unfold empVec
  apply Measurable.comp (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable
  apply measurable_pi_lambda
  intro j
  exact (measurable_const.ite (measurableSet_le hX measurable_const) measurable_const).sub
    measurable_const

omit [IsProbabilityMeasure μ] in
theorem integral_indicator_le_eq_F {X : Ω → ℝ} (hX : Measurable X) (x : ℝ) :
    ∫ ω, (if X ω ≤ x then (1:ℝ) else 0) ∂μ = (μ {ω | X ω ≤ x}).toReal := by
  have heq : (fun ω => (if X ω ≤ x then (1:ℝ) else 0))
      = Set.indicator {ω | X ω ≤ x} (fun _ => (1:ℝ)) := by
    funext ω
    by_cases h : X ω ≤ x <;> simp [h]
  rw [heq, integral_indicator_const 1 (measurableSet_le hX measurable_const)]
  simp [Measure.real]

omit [IsProbabilityMeasure μ] in
theorem integral_indicator_mul_le_eq_F_min {X : Ω → ℝ} (hX : Measurable X) (x y : ℝ) :
    ∫ ω, (if X ω ≤ x then (1:ℝ) else 0) * (if X ω ≤ y then (1:ℝ) else 0) ∂μ
      = (μ {ω | X ω ≤ min x y}).toReal := by
  have heq : (fun ω => (if X ω ≤ x then (1:ℝ) else 0) * (if X ω ≤ y then (1:ℝ) else 0))
      = (fun ω => (if X ω ≤ min x y then (1:ℝ) else 0)) := by
    funext ω
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      by_cases h1 : X ω ≤ x
      · have h2 : X ω ≤ y := h1.trans h
        simp [h1, h2]
      · simp [h1]
    · rw [min_eq_right h]
      by_cases h2 : X ω ≤ y
      · have h1 : X ω ≤ x := h2.trans h
        simp [h1, h2]
      · simp [h2]
  rw [heq, integral_indicator_le_eq_F hX]

/-- **The Brownian-bridge covariance matrix** for a CDF `F` at grid `t`:
`S i j = F(min(t i, t j)) − F(t i)F(t j)`. -/
noncomputable def empCov {k : ℕ} (F : ℝ → ℝ) (t : Fin k → ℝ) (i j : Fin k) : ℝ :=
  F (min (t i) (t j)) - F (t i) * F (t j)

/-- **The finite-dimensional covariance identity for the classical empirical
process** (van der Vaart–Wellner Example 2.5.4's base indicator class): for
an `X`-observation with CDF `F` and any finite grid `t`, the projected
empirical-process coordinate `Σ_j a_j(1_{X≤t_j} − F(t_j))` is mean zero, with
second moment exactly the quadratic form of the Brownian-bridge covariance
matrix `empCov`. This is the entire *content* needed for the finite-
dimensional half of the classical Donsker theorem — combined with the
ordinary multivariate CLT (`CramerWold.tendsto_multivariateGaussian_of_
forall_scalar_clt`), it gives convergence of the fdds to the right Gaussian
vector for any iid sample; only tightness in `D[0,1]` (needing the missing
outer-measure weak-convergence machinery) remains beyond this. -/
theorem variance_inner_empVec {k : ℕ} {X : Ω → ℝ} (hXm : Measurable X) (F : ℝ → ℝ)
    (hF : ∀ x, F x = (μ {ω | X ω ≤ x}).toReal) (t : Fin k → ℝ) (a : Fin k → ℝ) :
    ∫ ω, (∑ j, a j * ((if X ω ≤ t j then (1:ℝ) else 0) - F (t j))) ∂μ = 0
    ∧ ∫ ω, (∑ j, a j * ((if X ω ≤ t j then (1:ℝ) else 0) - F (t j))) ^ 2 ∂μ
        = ∑ i, ∑ j, a i * a j * empCov F t i j := by
  set Z : Fin k → Ω → ℝ := fun j ω =>
    (if X ω ≤ t j then (1:ℝ) else 0) - F (t j) with hZdef
  have hZbdd : ∀ j ω, |Z j ω| ≤ 2 := by
    intro j ω
    rw [hZdef]
    have hF0 : (0:ℝ) ≤ F (t j) := by rw [hF]; exact ENNReal.toReal_nonneg
    have hF1 : F (t j) ≤ 1 := by
      rw [hF, show (1:ℝ) = (1:ENNReal).toReal by simp]
      exact ENNReal.toReal_mono (by simp) prob_le_one
    dsimp only
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hZmeas : ∀ j, Measurable (Z j) := by
    intro j
    rw [hZdef]
    exact (measurable_const.ite (measurableSet_le hXm measurable_const)
      measurable_const).sub measurable_const
  have hZint : ∀ j, Integrable (Z j) μ :=
    fun j => Integrable.mono' (integrable_const 2) (hZmeas j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hZbdd j ω)
  have hZZint : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) μ := by
    intro i j
    apply Integrable.mono' (integrable_const 4) ((hZmeas i).mul (hZmeas j)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, show (Z i * Z j) ω = Z i ω * Z j ω from rfl, abs_mul]
    calc |Z i ω| * |Z j ω| ≤ 2 * 2 :=
          mul_le_mul (hZbdd i ω) (hZbdd j ω) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hindi : ∀ j, Integrable (fun ω : Ω => (if X ω ≤ t j then (1:ℝ) else 0)) μ :=
    fun j => Integrable.mono' (integrable_const (1:ℝ))
      ((measurable_const.ite (measurableSet_le hXm measurable_const)
        measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hZi : ∀ j, ∫ ω, Z j ω ∂μ = 0 := by
    intro j
    rw [hZdef]
    dsimp only
    rw [integral_sub (hindi j) (integrable_const _)]
    simp [integral_indicator_le_eq_F hXm, hF]
  have hZZi : ∀ i j, ∫ ω, Z i ω * Z j ω ∂μ = empCov F t i j := by
    intro i j
    have hexp : ∀ ω, Z i ω * Z j ω
        = ((if X ω ≤ t i then (1:ℝ) else 0) * (if X ω ≤ t j then (1:ℝ) else 0)
          - F (t j) * (if X ω ≤ t i then (1:ℝ) else 0))
          - F (t i) * (if X ω ≤ t j then (1:ℝ) else 0) + F (t i) * F (t j) := by
      intro ω
      rw [hZdef]
      dsimp only
      ring
    simp_rw [hexp]
    have hi1 : Integrable (fun ω : Ω => (if X ω ≤ t i then (1:ℝ) else 0)
        * (if X ω ≤ t j then (1:ℝ) else 0)) μ := by
      apply Integrable.mono' (integrable_const (1:ℝ))
      · exact (((measurable_const.ite (measurableSet_le hXm measurable_const)
          measurable_const)).mul (measurable_const.ite
          (measurableSet_le hXm measurable_const) measurable_const)).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs]
        split_ifs <;> norm_num
    have hi2 : Integrable (fun ω : Ω => (if X ω ≤ t i then (1:ℝ) else 0)) μ := hindi i
    have hi3 : Integrable (fun ω : Ω => (if X ω ≤ t j then (1:ℝ) else 0)) μ := hindi j
    have hi12 : Integrable (fun ω : Ω => (if X ω ≤ t i then (1:ℝ) else 0)
        * (if X ω ≤ t j then (1:ℝ) else 0)
        - F (t j) * (if X ω ≤ t i then (1:ℝ) else 0)) μ :=
      hi1.sub (hi2.const_mul (F (t j)))
    have hi123 : Integrable (fun ω : Ω => ((if X ω ≤ t i then (1:ℝ) else 0)
        * (if X ω ≤ t j then (1:ℝ) else 0)
        - F (t j) * (if X ω ≤ t i then (1:ℝ) else 0))
        - F (t i) * (if X ω ≤ t j then (1:ℝ) else 0)) μ :=
      hi12.sub (hi3.const_mul (F (t i)))
    rw [integral_add hi123 (integrable_const _),
      integral_sub hi12 (hi3.const_mul (F (t i))),
      integral_sub hi1 (hi2.const_mul (F (t j))),
      integral_const_mul, integral_const_mul,
      integral_indicator_le_eq_F hXm, integral_indicator_le_eq_F hXm,
      integral_indicator_mul_le_eq_F_min hXm]
    simp only [integral_const, smul_eq_mul, probReal_univ, ← hF]
    unfold empCov
    ring
  refine ⟨?_, ?_⟩
  · rw [integral_finsetSum Finset.univ (fun j _ => (hZint j).const_mul (a j))]
    simp_rw [integral_const_mul, hZi]
    simp only [mul_zero, Finset.sum_const_zero]
  · have hpt : ∀ ω, (∑ j, a j * Z j ω) ^ 2
        = ∑ i, ∑ j, (a i * Z i ω) * (a j * Z j ω) := by
      intro ω
      rw [sq, Finset.sum_mul_sum]
    change ∫ ω, (∑ j, a j * Z j ω) ^ 2 ∂μ = ∑ i, ∑ j, a i * a j * empCov F t i j
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
      (fun j _ => ((hZZint i j).const_mul (a i)).const_mul (a j) |>.congr
        (Filter.Eventually.of_forall fun ω => by ring)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ (fun j _ => ((hZZint i j).const_mul (a i)).const_mul (a j)
      |>.congr (Filter.Eventually.of_forall fun ω => by ring))]
    apply Finset.sum_congr rfl
    intro j _
    have hrw : (fun ω => a i * Z i ω * (a j * Z j ω))
        = (fun ω => a i * a j * (Z i ω * Z j ω)) := by
      funext ω; ring
    rw [hrw, integral_const_mul, hZZi i j]

end EmpiricalProcessFDD

end SteinGate
