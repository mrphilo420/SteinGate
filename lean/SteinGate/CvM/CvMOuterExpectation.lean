/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Outer expectation

Part §3.A of the outer-probability framework design
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`):
van der Vaart & Wellner's (1996, §1.9) **outer expectation** `E*`, the infimum of `∫ H dμ`
over measurable majorants `H ≥ f` — needed because the finite-`n` CvM empirical process has
discontinuous sample paths and is not expected to be Borel-measurable into a nice function
space, so weak convergence must be phrased via outer (not ordinary) expectation of test
functionals.

**What's already free in mathlib, so not redefined here:** *outer probability* `P*` of a
possibly non-measurable *event* is already exactly `μ s` for arbitrary `s : Set Ω` — every
`Measure` is built from an `OuterMeasure` (Carathéodory construction), and
`measure_eq_iInf : μ s = ⨅ (t ⊇ s) (_ : MeasurableSet t), μ t` confirms this directly. Only
the *function*-level outer expectation (this file) is new; `MeasureTheory.lintegral` itself
approximates a possibly non-measurable function from *below* (the wrong, "inner" direction).
-/
import Mathlib

namespace SteinGate

open MeasureTheory Filter
open scoped ENNReal

/-- **Outer expectation** (van der Vaart & Wellner 1996, §1.9): the infimum of `∫ H dμ` over
measurable majorants `H ≥ f`. For measurable `f`, agrees with the ordinary `lintegral`
(`outerExpectation_eq_lintegral_of_measurable`); for non-measurable `f`, this is the *upper*
envelope construction, dual to (and generally larger than) `lintegral μ f` itself, which
approximates `f` from *below* by simple functions regardless of measurability. -/
noncomputable def outerExpectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (H : Ω → ℝ≥0∞) (_ : Measurable H) (_ : f ≤ H), ∫⁻ x, H x ∂μ

theorem outerExpectation_le_lintegral_of_measurable_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f H : Ω → ℝ≥0∞} (hH : Measurable H) (hfH : f ≤ H) :
    outerExpectation μ f ≤ ∫⁻ x, H x ∂μ := by
  unfold outerExpectation
  exact iInf_le_of_le H (iInf_le_of_le hH (iInf_le_of_le hfH le_rfl))

theorem le_outerExpectation_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ≥0∞)
    (c : ℝ≥0∞) :
    c ≤ outerExpectation μ f ↔ ∀ H : Ω → ℝ≥0∞, Measurable H → f ≤ H → c ≤ ∫⁻ x, H x ∂μ := by
  unfold outerExpectation
  simp [le_iInf_iff]

theorem outerExpectation_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω → ℝ≥0∞}
    (hfg : f ≤ g) : outerExpectation μ f ≤ outerExpectation μ g := by
  rw [le_outerExpectation_iff] at *
  intro H hHmeas hgH
  exact outerExpectation_le_lintegral_of_measurable_ge μ hHmeas (hfg.trans hgH)

theorem outerExpectation_eq_lintegral_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    outerExpectation μ f = ∫⁻ x, f x ∂μ := by
  apply le_antisymm
  · exact outerExpectation_le_lintegral_of_measurable_ge μ hf le_rfl
  · rw [le_outerExpectation_iff]
    intro H hHmeas hfH
    exact lintegral_mono hfH

theorem outerExpectation_le_of_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} {C : ℝ≥0∞} (hf : ∀ ω, f ω ≤ C) :
    outerExpectation μ f ≤ C := by
  calc outerExpectation μ f ≤ ∫⁻ _x, C ∂μ :=
        outerExpectation_le_lintegral_of_measurable_ge μ measurable_const hf
    _ = C := by simp

/-- **Real-valued outer expectation**, for a bounded (by `C ≥ 0`) real-valued function: shift
`f` up by `C` to land in `ℝ≥0∞`, apply `outerExpectation`, shift back. -/
noncomputable def outerExpectationReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (C : ℝ) : ℝ :=
  (outerExpectation μ (fun ω => ENNReal.ofReal (f ω + C))).toReal - C

theorem outerExpectationReal_eq_integral_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (_hC : 0 ≤ C) (hbound : ∀ ω, |f ω| ≤ C) :
    outerExpectationReal μ f C = ∫ x, f x ∂μ := by
  unfold outerExpectationReal
  have hmeasshift : Measurable (fun ω => ENNReal.ofReal (f ω + C)) :=
    (ENNReal.measurable_ofReal).comp (hf.add_const C)
  rw [outerExpectation_eq_lintegral_of_measurable μ hmeasshift]
  have hnn : ∀ ω, 0 ≤ f ω + C := fun ω => by
    have := (abs_le.mp (hbound ω)).1; linarith
  have hbdd : ∀ ω, f ω + C ≤ 2 * C := fun ω => by
    have := (abs_le.mp (hbound ω)).2; linarith
  have hf_integrable : Integrable f μ := by
    apply Integrable.of_bound hf.aestronglyMeasurable C
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact hbound ω
  have hintegrable : Integrable (fun ω => f ω + C) μ := hf_integrable.add (integrable_const C)
  rw [← ofReal_integral_eq_lintegral_ofReal hintegrable (Filter.Eventually.of_forall hnn)]
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn)]
  rw [integral_add hf_integrable (integrable_const C), integral_const]
  simp

/-- **`E*[𝟙_A] = P*(A)`** (van der Vaart & Wellner's standard fact connecting outer expectation
of an indicator to outer measure of the underlying, possibly non-measurable, set) — for
*arbitrary* `s : Set Ω`, `μ s` already means `P*(s)` (via `measure_eq_iInf`). -/
theorem outerExpectation_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Set Ω) :
    outerExpectation μ (s.indicator (fun _ => (1:ℝ≥0∞))) = μ s := by
  apply le_antisymm
  · rw [measure_eq_iInf]
    rw [le_iInf_iff]
    intro t
    rw [le_iInf_iff]
    intro hst
    rw [le_iInf_iff]
    intro htmeas
    have hind_le : s.indicator (fun _ => (1:ℝ≥0∞)) ≤ t.indicator (fun _ => (1:ℝ≥0∞)) :=
      Set.indicator_le_indicator_of_subset hst (by simp)
    calc outerExpectation μ (s.indicator (fun _ => (1:ℝ≥0∞)))
        ≤ ∫⁻ x, t.indicator (fun _ => (1:ℝ≥0∞)) x ∂μ :=
          outerExpectation_le_lintegral_of_measurable_ge μ (measurable_const.indicator htmeas)
            hind_le
      _ = μ t := by rw [lintegral_indicator htmeas]; simp
  · rw [le_outerExpectation_iff]
    intro H hHmeas hsH
    set t : Set Ω := {ω | 1 ≤ H ω} with htdef
    have htmeas : MeasurableSet t := hHmeas measurableSet_Ici
    have hst : s ⊆ t := by
      intro ω hω
      have := hsH ω
      simp only [Set.indicator_of_mem hω] at this
      exact this
    have hHt : t.indicator (fun _ => (1:ℝ≥0∞)) ≤ H := by
      intro ω
      rw [Set.indicator_apply]
      split_ifs with h
      · exact h
      · exact bot_le
    calc μ s ≤ μ t := measure_mono hst
      _ = ∫⁻ x, t.indicator (fun _ => (1:ℝ≥0∞)) x ∂μ := by rw [lintegral_indicator htmeas]; simp
      _ ≤ ∫⁻ x, H x ∂μ := lintegral_mono hHt

/-- **`E*[c + k·𝟙_A] ≤ c + k·P*(A)`** for arbitrary `A`, `c k : ℝ≥0∞`, in a probability
measure — the specific bound the outer-probability combinator theorem's step 5 needs
(splitting a pointwise "good event / bad event" bound into an outer-expectation bound), via
`exists_measurable_superset` supplying an exact measurable envelope of `A` (not just an
infimum-approximating sequence). -/
theorem outerExpectation_const_add_const_mul_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) (c k : ℝ≥0∞) :
    outerExpectation μ (fun ω => c + k * s.indicator (fun _ => (1:ℝ≥0∞)) ω) ≤ c + k * μ s := by
  obtain ⟨t, hst, htmeas, htmeasure⟩ := exists_measurable_superset μ s
  have hHmeas : Measurable (fun ω => c + k * t.indicator (fun _ => (1:ℝ≥0∞)) ω) :=
    measurable_const.add (measurable_const.mul (measurable_const.indicator htmeas))
  have hle : (fun ω => c + k * s.indicator (fun _ => (1:ℝ≥0∞)) ω)
      ≤ (fun ω => c + k * t.indicator (fun _ => (1:ℝ≥0∞)) ω) := by
    intro ω
    have hind := Set.indicator_le_indicator_of_subset hst (by simp)
      (f := fun _ => (1:ℝ≥0∞)) ω
    have hmul : k * s.indicator (fun _ => (1:ℝ≥0∞)) ω ≤ k * t.indicator (fun _ => (1:ℝ≥0∞)) ω := by
      gcongr
    exact add_le_add (le_refl c) hmul
  calc outerExpectation μ (fun ω => c + k * s.indicator (fun _ => (1:ℝ≥0∞)) ω)
      ≤ ∫⁻ ω, (c + k * t.indicator (fun _ => (1:ℝ≥0∞)) ω) ∂μ :=
        outerExpectation_le_lintegral_of_measurable_ge μ hHmeas hle
    _ = c + k * μ t := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul _ (measurable_const.indicator htmeas), lintegral_indicator htmeas]
        simp
    _ = c + k * μ s := by rw [htmeasure]

/-- **Subadditivity of outer expectation.** For any `H1 ≥ f`, `H2 ≥ g` measurable,
`H1 + H2` is a valid majorant for `f + g`, so the infimum over `f + g`'s majorants is at
most `∫⁻H1 + ∫⁻H2` for every such pair — hence at most the sum of the two separate
infima. Needed by the outer-probability combinator's final ε-assembly (Step 8) to combine
outer-expectation bounds from different steps via a genuine triangle inequality. -/
theorem outerExpectation_add_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ≥0∞) :
    outerExpectation μ (fun ω => f ω + g ω) ≤ outerExpectation μ f + outerExpectation μ g := by
  have hkey : ∀ (H1 : Ω → ℝ≥0∞), Measurable H1 → f ≤ H1 →
      ∀ (H2 : Ω → ℝ≥0∞), Measurable H2 → g ≤ H2 →
        outerExpectation μ (fun ω => f ω + g ω) ≤ ∫⁻ x, H1 x ∂μ + ∫⁻ x, H2 x ∂μ := by
    intro H1 hH1meas hfH1 H2 hH2meas hgH2
    rw [← lintegral_add_left hH1meas H2]
    apply outerExpectation_le_lintegral_of_measurable_ge μ (hH1meas.add hH2meas)
    intro ω
    exact add_le_add (hfH1 ω) (hgH2 ω)
  unfold outerExpectation
  rw [ENNReal.iInf_add]
  apply le_iInf; intro H1
  rw [ENNReal.iInf_add]
  apply le_iInf; intro hH1meas
  rw [ENNReal.iInf_add]
  apply le_iInf; intro hfH1
  rw [ENNReal.add_iInf]
  apply le_iInf; intro H2
  rw [ENNReal.add_iInf]
  apply le_iInf; intro hH2meas
  rw [ENNReal.add_iInf]
  apply le_iInf; intro hgH2
  exact hkey H1 hH1meas hfH1 H2 hH2meas hgH2

/-- **`outerExpectationReal` is Lipschitz-monotone w.r.t. the outer expectation of the
pointwise gap.** For bounded `f, g`, `E*[f] ≤ E*[g] + E*[|f - g|]` — the real-valued
triangle-inequality building block the combinator's ε-assembly needs, derived from
`outerExpectation_mono` (`f ≤ g + |f-g|` pointwise) plus `outerExpectation_add_le`. -/
theorem outerExpectationReal_le_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f g : Ω → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hf : ∀ ω, |f ω| ≤ C) (hg : ∀ ω, |g ω| ≤ C) :
    outerExpectationReal μ f C
      ≤ outerExpectationReal μ g C
        + (outerExpectation μ (fun ω => ENNReal.ofReal |f ω - g ω|)).toReal := by
  unfold outerExpectationReal
  have hstep1 : (fun ω => ENNReal.ofReal (f ω + C))
      ≤ (fun ω => ENNReal.ofReal (g ω + C) + ENNReal.ofReal |f ω - g ω|) := by
    intro ω
    show ENNReal.ofReal (f ω + C) ≤ ENNReal.ofReal (g ω + C) + ENNReal.ofReal |f ω - g ω|
    rw [← ENNReal.ofReal_add (by linarith [(abs_le.mp (hg ω)).1]) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    linarith [le_abs_self (f ω - g ω)]
  have hmono := outerExpectation_mono μ hstep1
  have hadd := outerExpectation_add_le μ (fun ω => ENNReal.ofReal (g ω + C))
    (fun ω => ENNReal.ofReal |f ω - g ω|)
  have htotal : outerExpectation μ (fun ω => ENNReal.ofReal (f ω + C))
      ≤ outerExpectation μ (fun ω => ENNReal.ofReal (g ω + C))
        + outerExpectation μ (fun ω => ENNReal.ofReal |f ω - g ω|) := hmono.trans hadd
  have hfin1 : outerExpectation μ (fun ω => ENNReal.ofReal (g ω + C)) ≤ ENNReal.ofReal (2 * C) :=
    outerExpectation_le_of_bound μ (fun ω => by
      apply ENNReal.ofReal_le_ofReal
      linarith [(abs_le.mp (hg ω)).2])
  have hfin2 : outerExpectation μ (fun ω => ENNReal.ofReal |f ω - g ω|) ≤ ENNReal.ofReal (2 * C) :=
    outerExpectation_le_of_bound μ (fun ω => by
      apply ENNReal.ofReal_le_ofReal
      have h1 := hf ω; have h2 := hg ω
      calc |f ω - g ω| ≤ |f ω| + |g ω| := abs_sub _ _
        _ ≤ 2 * C := by linarith)
  have hne1 : outerExpectation μ (fun ω => ENNReal.ofReal (g ω + C)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin1
  have hne2 : outerExpectation μ (fun ω => ENNReal.ofReal |f ω - g ω|) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin2
  have htoreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) htotal
  rw [ENNReal.toReal_add hne1 hne2] at htoreal
  linarith [htoreal]

/-- **The generic "good event / bad event" composition-gap bound.** If `A, B : Ω → ℝ` differ
by at most `ρ` outside `bad`, and `g` maps `ρ`-close inputs to `ε`-close outputs while being
bounded by `C`, then `E*|g(A) - g(B)| ≤ ε + 2C·P*(bad)`. Factors out the repeated
"pointwise `ε + 2C·𝟙_bad` domination, then `outerExpectation_const_add_const_mul_indicator_le`"
pattern used by the outer-probability combinator theorem's own good/bad-event splits
(`CvMOuterWeakConvergence.lean`'s β1/β3 blocks), so raw clipping, raw grid error, and limit
grid error can all reuse it uniformly. -/
theorem outerExpectation_comp_gap_le_of_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} {bad : Set Ω} {ρ ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hAB : ∀ ω, ω ∉ bad → |A ω - B ω| ≤ ρ)
    (g : ℝ → ℝ) (hg_bdd : ∀ x, |g x| ≤ C)
    (hg_uc : ∀ x y, |x - y| ≤ ρ → |g x - g y| ≤ ε) :
    outerExpectation μ (fun ω => ENNReal.ofReal |g (A ω) - g (B ω)|)
      ≤ ENNReal.ofReal ε + ENNReal.ofReal (2 * C) * μ bad := by
  classical
  have hpt : ∀ ω, |g (A ω) - g (B ω)| ≤ ε + 2 * C * bad.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      have h1 := hg_bdd (A ω)
      have h2 := hg_bdd (B ω)
      have h3 : |g (A ω) - g (B ω)| ≤ |g (A ω)| + |g (B ω)| := abs_sub _ _
      linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      exact hg_uc _ _ (hAB ω hω)
  have hmono : outerExpectation μ (fun ω => ENNReal.ofReal |g (A ω) - g (B ω)|)
      ≤ outerExpectation μ
          (fun ω => ENNReal.ofReal (ε + 2 * C * bad.indicator (fun _ => (1 : ℝ)) ω)) :=
    outerExpectation_mono μ (fun ω => ENNReal.ofReal_le_ofReal (hpt ω))
  have heq : (fun ω => ENNReal.ofReal (ε + 2 * C * bad.indicator (fun _ => (1 : ℝ)) ω))
      = (fun ω => ENNReal.ofReal ε
          + ENNReal.ofReal (2 * C) * bad.indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
    funext ω
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with h
    · rw [ENNReal.ofReal_add hε (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp
    · simp
  rw [heq] at hmono
  exact hmono.trans (outerExpectation_const_add_const_mul_indicator_le μ bad
    (ENNReal.ofReal ε) (ENNReal.ofReal (2 * C)))

/-- **The `outerExpectationReal`-difference form** of `outerExpectation_comp_gap_le_of_event`,
via the same `outerExpectationReal_le_add` two-direction bookkeeping
`CvMOuterWeakConvergence.lean`'s β1/β3 blocks use inline — factored out here so the
quadratic-limit assembly's raw-clip/raw-grid/limit-grid gaps can each invoke it directly. -/
theorem outerExpectationReal_dist_le_of_comp_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} (bad : Set Ω) {ρ ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hAB : ∀ ω, ω ∉ bad → |A ω - B ω| ≤ ρ)
    (g : ℝ → ℝ) (hg_bdd : ∀ x, |g x| ≤ C)
    (hg_uc : ∀ x y, |x - y| ≤ ρ → |g x - g y| ≤ ε) :
    |outerExpectationReal μ (fun ω => g (A ω)) C - outerExpectationReal μ (fun ω => g (B ω)) C|
      ≤ ε + 2 * C * (μ bad).toReal := by
  have hgap := outerExpectation_comp_gap_le_of_event μ hε hC hAB g hg_bdd hg_uc
  have hne : μ bad ≠ ⊤ := measure_ne_top μ bad
  have hrw : ENNReal.ofReal ε + ENNReal.ofReal (2 * C) * μ bad
      = ENNReal.ofReal (ε + 2 * C * (μ bad).toReal) := by
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 2 * C),
      ← ENNReal.ofReal_add hε (by positivity), ENNReal.ofReal_toReal hne]
  rw [hrw] at hgap
  have htoreal : (outerExpectation μ (fun ω => ENNReal.ofReal |g (A ω) - g (B ω)|)).toReal
      ≤ ε + 2 * C * (μ bad).toReal := by
    have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := ε + 2 * C * (μ bad).toReal)) hgap
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hab := outerExpectationReal_le_add μ (fun ω => g (A ω)) (fun ω => g (B ω)) C hC
    (fun ω => hg_bdd _) (fun ω => hg_bdd _)
  have hba := outerExpectationReal_le_add μ (fun ω => g (B ω)) (fun ω => g (A ω)) C hC
    (fun ω => hg_bdd _) (fun ω => hg_bdd _)
  have habs_eq : (fun ω => ENNReal.ofReal |g (B ω) - g (A ω)|)
      = (fun ω => ENNReal.ofReal |g (A ω) - g (B ω)|) := by
    funext ω; rw [abs_sub_comm]
  rw [habs_eq] at hba
  rw [abs_le]
  constructor
  · linarith [hba, htoreal]
  · linarith [hab, htoreal]

end SteinGate
