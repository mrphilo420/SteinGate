/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M4 foundation: the function-level measurable envelope `f*` (Hoffmann-Jørgensen (2.1)–(2.3))

**Main result.** *For an arbitrary (not necessarily measurable) function `f : Ω → ℝ≥0∞` on a
probability space, there exists a measurable function `f*` with `f ≤ f*` everywhere that is
a.e.-minimal among measurable a.e.-majorants of `f` — the **measurable envelope** (measurable
cover) of `f`, Hoffmann-Jørgensen (1985) §2, eqs. (2.1)–(2.3); equivalently van der
Vaart–Wellner (1996), Lemma 1.2.1. Moreover the outer probability of every exceedance set of
`f` equals the ordinary probability of the corresponding exceedance set of `f*`
(vdV–W Lemma 1.2.3-style identity), and `∫⁻ f*` realizes the outer integral
`inf {∫⁻ g : g measurable, f ≤ g}`.*

**What this closes.** This is the *function*-level measurable-envelope construction that
`OuterProbability.lean` explicitly did **not** build ("the `f*`, `f_*` for an arbitrary
real-valued `f`, Hoffmann-Jørgensen's (2.1)–(2.3) … remains open"), and that both
`Symmetrization.lean` ("the genuinely uncountable-index, outer-probability generalization
needs the *function*-level measurable envelope … that remains open") and `AndersenDobric.lean`
("plus the function-level measurable envelope … to make the outer-probability bookkeeping
fully rigorous for a genuinely uncountable `T`") name as the open foundation of M4's
residual (c). With `measurableEnvelope`, the non-measurable sup-functional
`ω ↦ ⨆ s : T, ‖g ω s‖ₑ` of a process over an *uncountable* index set `T` acquires a canonical
measurable proxy whose ordinary exceedance probabilities *equal* the outer probabilities of
the original sup — see `outerProb_exists_abs_lt_eq_measure_envelope`, stated in exactly the
`{ω | ∃ s : T, a < |g ω s|}` set shape that `AndersenDobric.lean`'s chaining step and
`Symmetrization.lean`'s tail sets use.

**Construction** (vdV–W Lemma 1.2.1's proof, adapted to `ℝ≥0∞`): compress with the strictly
antitone bounded map `ψ(x) = (1+x)⁻¹` (the `ℝ≥0∞` analogue of vdV–W's `arctan`), *maximize*
`∫⁻ ψ∘g` over the (nonempty: `g = ⊤`) family of measurable everywhere-majorants `g ≥ f`,
extract a maximizing sequence (`exists_seq_tendsto_sSup`), and take `f* := ⨅ n, gₙ`. Since
`ψ` maps infima to suprema *algebraically* in `ℝ≥0∞` (`ENNReal.add_iInf` + `ENNReal.inv_iInf`
— no topology needed), monotone convergence along the running minima identifies
`∫⁻ ψ∘f*` with the supremum, and a.e.-minimality follows from the integral-equality argument:
any competitor `g` yields the majorant `min f* g'` (with `g'` an everywhere-corrected version
of `g`), whose `ψ`-integral cannot exceed the supremum, forcing `ψ∘min f* g' = ψ∘f*` a.e.
and hence `f* ≤ g` a.e. by strict antitonicity (injectivity) of `ψ`.

**Keystones.**
- `exists_measurableEnvelope` / `measurableEnvelope` — existence and the chosen envelope:
  measurable, everywhere `≥ f`, a.e.-minimal among measurable a.e.-majorants (HJ (2.1),
  vdV–W Lemma 1.2.1).
- `measurableEnvelope_unique` — a.e. uniqueness.
- `outerProb_setOf_lt_eq_measure_envelope` — `P*(f > a) = P(f* > a)` for every threshold
  `a` (HJ (2.2) / vdV–W Lemma 1.2.3(i)-style identity), connecting to
  `OuterProbability.lean`'s `outerProb`.
- `lintegral_measurableEnvelope` — `∫⁻ f* = inf {∫⁻ g : g measurable majorant}`, i.e. `∫⁻ f*`
  *is* the outer integral `E*f` (HJ (2.3)).
- `measurableEnvelope_mono`, `measurableEnvelope_add_le`, `measurableEnvelope_max` — the
  envelope calculus (monotonicity, subadditivity, and `(f ⊔ g)* = f* ⊔ g*` a.e.).
- `outerProb_exists_abs_lt_eq_measure_envelope` — the consumer-facing bridge: for a process
  `g : Ω → T → ℝ` over an arbitrary (uncountable) index `T`, the outer probability of
  `{ω | ∃ s, a < |g ω s|}` equals the ordinary probability that the measurable envelope of
  the sup-functional exceeds `a`.

**References.**
- J. Hoffmann-Jørgensen (1985), "The Law of Large Numbers for Non-Measurable and
  Non-Separable Random Elements," *Astérisque* **131**, 299–356, §2, (2.1)–(2.3).
- A. W. van der Vaart, J. A. Wellner (1996), *Weak Convergence and Empirical Processes*,
  Springer, Lemma 1.2.1 (existence of the measurable cover) and Lemma 1.2.3.
-/
import Mathlib
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory Set Filter
open scoped ENNReal

/-! ## The compression map `ψ(x) = (1+x)⁻¹`

The `ℝ≥0∞` analogue of vdV–W's `arctan`: a strictly antitone, bounded, measurable map that
turns the (possibly infinite-integral) minimization over majorants into a maximization of a
functional bounded by `1`, and — crucially — maps infima to suprema by pure `ℝ≥0∞` algebra. -/

/-- **The compression map** `ψ(x) = (1+x)⁻¹ : ℝ≥0∞ → ℝ≥0∞`. Strictly antitone (hence
injective), bounded by `1`, measurable, and mapping infima to suprema — the bounded
order-reversing transport that makes the envelope construction work without any integrability
hypothesis on `f`. -/
noncomputable def envCompress (x : ℝ≥0∞) : ℝ≥0∞ := (1 + x)⁻¹

/-- `ψ` is strictly antitone: `x < y ⟹ ψ(y) < ψ(x)`. -/
theorem envCompress_strictAnti : StrictAnti envCompress := fun _ _ hxy =>
  ENNReal.inv_lt_inv' (ENNReal.add_lt_add_left ENNReal.one_ne_top hxy)

/-- `ψ` is injective (from strict antitonicity on the linear order `ℝ≥0∞`). -/
theorem envCompress_injective : Function.Injective envCompress :=
  envCompress_strictAnti.injective

/-- `ψ` is bounded by `1`: `(1+x)⁻¹ ≤ 1`. -/
theorem envCompress_le_one (x : ℝ≥0∞) : envCompress x ≤ 1 :=
  ENNReal.inv_le_one.mpr le_self_add

/-- `ψ` is measurable. -/
theorem measurable_envCompress : Measurable envCompress :=
  (measurable_id.const_add 1).inv

/-- **`ψ` maps infima to suprema, algebraically**: `ψ(⨅ i, f i) = ⨆ i, ψ(f i)`. This is pure
`ℝ≥0∞` lattice algebra (`ENNReal.add_iInf` + `ENNReal.inv_iInf`) — no continuity or
monotone-convergence argument is needed at the pointwise level. -/
theorem envCompress_iInf {ι : Sort*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    envCompress (⨅ i, f i) = ⨆ i, envCompress (f i) := by
  simp only [envCompress, ENNReal.add_iInf, ENNReal.inv_iInf]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The `ψ`-compressed integral of any function is at most `1` on a probability space —
the boundedness that replaces vdV–W's integrability bookkeeping. -/
theorem lintegral_envCompress_le_one (g : Ω → ℝ≥0∞) :
    ∫⁻ ω, envCompress (g ω) ∂μ ≤ 1 := by
  calc ∫⁻ ω, envCompress (g ω) ∂μ ≤ ∫⁻ _, 1 ∂μ :=
        lintegral_mono fun ω => envCompress_le_one (g ω)
    _ = 1 := by simp

/-! ## Existence of the measurable envelope (HJ (2.1) / vdV–W Lemma 1.2.1) -/

/-- **Existence of the measurable envelope** (Hoffmann-Jørgensen (2.1); van der Vaart–Wellner
Lemma 1.2.1). *For an arbitrary — not necessarily measurable — `f : Ω → ℝ≥0∞` on a probability
space there is a measurable `F` with `f ≤ F` everywhere such that `F ≤ g` a.e. for **every**
measurable `g` with `f ≤ g` a.e.* The proof maximizes `∫⁻ ψ∘g` over measurable
everywhere-majorants (`ψ = envCompress`), takes a maximizing sequence, and sets
`F = ⨅ n, gₙ`; a.e.-minimality follows from the integral-equality argument via the strict
antitonicity of `ψ`. -/
theorem exists_measurableEnvelope (f : Ω → ℝ≥0∞) :
    ∃ F : Ω → ℝ≥0∞, Measurable F ∧ (∀ ω, f ω ≤ F ω) ∧
      ∀ g : Ω → ℝ≥0∞, Measurable g → (∀ᵐ ω ∂μ, f ω ≤ g ω) → ∀ᵐ ω ∂μ, F ω ≤ g ω := by
  classical
  -- The family of measurable everywhere-majorants and the compressed integral functional.
  set M : Set (Ω → ℝ≥0∞) := {g | Measurable g ∧ ∀ ω, f ω ≤ g ω}
  set J : (Ω → ℝ≥0∞) → ℝ≥0∞ := fun g => ∫⁻ ω, envCompress (g ω) ∂μ
  have htop_mem : (fun _ => (⊤ : ℝ≥0∞)) ∈ M := ⟨measurable_const, fun _ => le_top⟩
  have hne : (J '' M).Nonempty := ⟨_, Set.mem_image_of_mem J htop_mem⟩
  -- A maximizing sequence for `sSup (J '' M)`.
  obtain ⟨u, hu_mono, hu_tendsto, hu_mem⟩ :=
    exists_seq_tendsto_sSup hne (OrderTop.bddAbove (J '' M))
  have hu_mem' : ∀ n, ∃ x, x ∈ M ∧ J x = u n := fun n => hu_mem n
  choose g hgM hgJ using hu_mem'
  -- The candidate envelope and the running minima.
  set F : Ω → ℝ≥0∞ := fun ω => ⨅ n, g n ω
  have hF_meas : Measurable F := Measurable.iInf fun n => (hgM n).1
  have hF_ge : ∀ ω, f ω ≤ F ω := fun ω => le_iInf fun n => (hgM n).2 ω
  set G : ℕ → Ω → ℝ≥0∞ := fun n ω => ⨅ k : Fin (n + 1), g (k : ℕ) ω
  have hG_meas : ∀ n, Measurable (G n) := fun _ => Measurable.iInf fun k => (hgM (k : ℕ)).1
  have hG_mem : ∀ n, G n ∈ M := fun n =>
    ⟨hG_meas n, fun ω => le_iInf fun k => (hgM (k : ℕ)).2 ω⟩
  have hG_le : ∀ n ω, G n ω ≤ g n ω := fun n ω => by
    simpa using iInf_le (fun k : Fin (n + 1) => g (k : ℕ) ω) (Fin.last n)
  have hG_anti : Antitone G := by
    intro n m hnm ω
    exact le_iInf fun k =>
      iInf_le_of_le ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.succ_le_succ hnm)⟩ le_rfl
  -- `F` is the infimum of the running minima.
  have hF_eq : ∀ ω, F ω = ⨅ n, G n ω := fun ω =>
    le_antisymm (le_iInf fun n => le_iInf fun k => iInf_le (fun m => g m ω) (k : ℕ))
      (le_iInf fun n => (iInf_le (fun m => G m ω) n).trans (hG_le n ω))
  -- Pointwise, `ψ∘F` is the (monotone) supremum of `ψ∘Gₙ` — pure algebra.
  have hpsi_F : ∀ ω, envCompress (F ω) = ⨆ n, envCompress (G n ω) := fun ω => by
    rw [hF_eq ω, envCompress_iInf]
  have hpsi_mono : Monotone fun n => fun ω => envCompress (G n ω) := fun n m hnm ω =>
    envCompress_strictAnti.antitone (hG_anti hnm ω)
  -- The key identity: `J F = sSup (J '' M)`.
  have hJF : J F = sSup (J '' M) := by
    have h1 : J F = ⨆ n, J (G n) := by
      calc J F = ∫⁻ ω, ⨆ n, envCompress (G n ω) ∂μ := lintegral_congr fun ω => hpsi_F ω
        _ = ⨆ n, J (G n) :=
            lintegral_iSup (fun n => measurable_envCompress.comp (hG_meas n)) hpsi_mono
    have h2 : ∀ n, J (G n) ≤ sSup (J '' M) := fun n => le_sSup ⟨G n, hG_mem n, rfl⟩
    have h3 : ∀ n, u n ≤ J (G n) := fun n => by
      rw [← hgJ n]
      exact lintegral_mono fun ω => envCompress_strictAnti.antitone (hG_le n ω)
    have h4 : sSup (J '' M) = ⨆ n, u n :=
      tendsto_nhds_unique hu_tendsto (tendsto_atTop_iSup hu_mono)
    exact le_antisymm (by rw [h1]; exact iSup_le h2) (by rw [h4, h1]; exact iSup_mono h3)
  refine ⟨F, hF_meas, hF_ge, ?_⟩
  -- A.e.-minimality against an arbitrary measurable a.e.-majorant `g₀`.
  intro g₀ hg₀_meas hg₀_ae
  obtain ⟨N, hsubN, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hg₀_ae)
  -- Correct `g₀` to an everywhere-majorant by sending the bad null set to `⊤`.
  set g' : Ω → ℝ≥0∞ := N.piecewise (fun _ => (⊤ : ℝ≥0∞)) g₀ with hg'
  have hg'_meas : Measurable g' := Measurable.piecewise hN_meas measurable_const hg₀_meas
  have hg'_mem : g' ∈ M := by
    refine ⟨hg'_meas, fun ω => ?_⟩
    by_cases hω : ω ∈ N
    · rw [hg', Set.piecewise_eq_of_mem _ _ _ hω]; exact le_top
    · have hfg : f ω ≤ g₀ ω := by
        by_contra hcon
        exact hω (hsubN hcon)
      rwa [hg', Set.piecewise_eq_of_notMem _ _ _ hω]
  -- The competitor `min F g'` is itself a majorant with a no-larger `ψ`-integral.
  set h : Ω → ℝ≥0∞ := fun ω => min (F ω) (g' ω) with hh
  have hh_meas : Measurable h := hF_meas.min hg'_meas
  have hh_mem : h ∈ M := ⟨hh_meas, fun ω => le_min (hF_ge ω) (hg'_mem.2 ω)⟩
  have hpsi_le : ∀ ω, envCompress (F ω) ≤ envCompress (h ω) := fun ω =>
    envCompress_strictAnti.antitone (min_le_left _ _)
  have hJh : J h = J F :=
    le_antisymm ((le_sSup (Set.mem_image_of_mem J hh_mem)).trans_eq hJF.symm)
      (lintegral_mono hpsi_le)
  -- Equal finite integrals of comparable functions force a.e. equality.
  have hsub_zero : ∫⁻ ω, (envCompress (h ω) - envCompress (F ω)) ∂μ = 0 := by
    have hkey := lintegral_sub' (μ := μ) (f := fun ω => envCompress (h ω))
      (g := fun ω => envCompress (F ω))
      (measurable_envCompress.comp hF_meas).aemeasurable
      (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_envCompress_le_one μ F))
      (ae_of_all _ hpsi_le)
    rw [hkey]
    exact tsub_eq_zero_iff_le.mpr hJh.le
  have hae : ∀ᵐ ω ∂μ, envCompress (h ω) - envCompress (F ω) = 0 :=
    (lintegral_eq_zero_iff ((measurable_envCompress.comp hh_meas).sub
      (measurable_envCompress.comp hF_meas))).mp hsub_zero
  have hN_ae : ∀ᵐ ω ∂μ, ω ∉ N := by
    rw [ae_iff]
    simpa using hN_null
  filter_upwards [hae, hN_ae] with ω hω hωN
  -- `ψ(h) = ψ(F)` a.e. ⟹ `h = F` a.e. ⟹ `F ≤ g'` a.e. ⟹ `F ≤ g₀` off `N`.
  have hpsi_eq : envCompress (h ω) = envCompress (F ω) :=
    le_antisymm (tsub_eq_zero_iff_le.mp hω) (hpsi_le ω)
  have hhF : h ω = F ω := envCompress_injective hpsi_eq
  have hFg' : F ω ≤ g' ω := by
    rw [← hhF]
    exact min_le_right _ _
  rwa [hg', Set.piecewise_eq_of_notMem _ _ _ hωN] at hFg'

/-! ## The measurable envelope and its defining properties -/

/-- **The measurable envelope** `f*` of an arbitrary `f : Ω → ℝ≥0∞` (Hoffmann-Jørgensen
(2.1)–(2.3); vdV–W Lemma 1.2.1): a canonical measurable majorant of `f`, a.e.-minimal among
measurable a.e.-majorants, unique up to a.e. equality (`measurableEnvelope_unique`). -/
noncomputable def measurableEnvelope (f : Ω → ℝ≥0∞) : Ω → ℝ≥0∞ :=
  (exists_measurableEnvelope μ f).choose

/-- The measurable envelope is measurable. -/
theorem measurable_measurableEnvelope (f : Ω → ℝ≥0∞) :
    Measurable (measurableEnvelope μ f) :=
  (exists_measurableEnvelope μ f).choose_spec.1

/-- The measurable envelope dominates `f` *everywhere* (not merely a.e.). -/
theorem le_measurableEnvelope (f : Ω → ℝ≥0∞) (ω : Ω) :
    f ω ≤ measurableEnvelope μ f ω :=
  (exists_measurableEnvelope μ f).choose_spec.2.1 ω

/-- **A.e.-minimality** (the defining property of the envelope): the envelope is a.e. below
every measurable a.e.-majorant of `f`. -/
theorem measurableEnvelope_le_ae (f g : Ω → ℝ≥0∞) (hg : Measurable g)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) :
    ∀ᵐ ω ∂μ, measurableEnvelope μ f ω ≤ g ω :=
  (exists_measurableEnvelope μ f).choose_spec.2.2 g hg hfg

/-- **A.e. uniqueness of the measurable envelope**: any measurable everywhere-majorant of `f`
that is a.e.-minimal among measurable a.e.-majorants agrees a.e. with `measurableEnvelope`. -/
theorem measurableEnvelope_unique {f F : Ω → ℝ≥0∞} (hF_meas : Measurable F)
    (hF_ge : ∀ ω, f ω ≤ F ω)
    (hF_min : ∀ g : Ω → ℝ≥0∞, Measurable g → (∀ᵐ ω ∂μ, f ω ≤ g ω) → ∀ᵐ ω ∂μ, F ω ≤ g ω) :
    F =ᵐ[μ] measurableEnvelope μ f := by
  have h1 := hF_min (measurableEnvelope μ f) (measurable_measurableEnvelope μ f)
    (ae_of_all _ (le_measurableEnvelope μ f))
  have h2 := measurableEnvelope_le_ae μ f F hF_meas (ae_of_all _ hF_ge)
  filter_upwards [h1, h2] with ω ha hb
  exact le_antisymm ha hb

/-! ## Outer probability through the envelope (HJ (2.2) / vdV–W Lemma 1.2.3) -/

/-- **`P*(f > a) = P(f* > a)`** (Hoffmann-Jørgensen (2.2); vdV–W Lemma 1.2.3-style identity):
the outer probability of every exceedance set of an arbitrary `f` equals the *ordinary*
probability of the corresponding exceedance set of its measurable envelope. This is the exact
mechanism by which the non-measurable tail sets of Ossiander's / Andersen–Dobric's
outer-probability arguments acquire an equivalent, genuinely measurable form. -/
theorem outerProb_setOf_lt_eq_measure_envelope (f : Ω → ℝ≥0∞) (a : ℝ≥0∞) :
    outerProb μ {ω | a < f ω} = μ {ω | a < measurableEnvelope μ f ω} := by
  classical
  apply le_antisymm
  · exact measure_mono fun ω hω => lt_of_lt_of_le hω (le_measurableEnvelope μ f ω)
  · -- Reverse: cap the envelope at `a` off the measurable hull `B` of `{a < f}`.
    set B : Set Ω := toMeasurable μ {ω | a < f ω} with hB
    have hBmeas : MeasurableSet B := measurableSet_toMeasurable μ _
    set h : Ω → ℝ≥0∞ :=
      B.piecewise (measurableEnvelope μ f) (fun ω => min (measurableEnvelope μ f ω) a) with hh
    have hh_meas : Measurable h :=
      Measurable.piecewise hBmeas (measurable_measurableEnvelope μ f)
        ((measurable_measurableEnvelope μ f).min measurable_const)
    have hh_ge : ∀ ω, f ω ≤ h ω := by
      intro ω
      by_cases hω : ω ∈ B
      · rw [hh, Set.piecewise_eq_of_mem _ _ _ hω]
        exact le_measurableEnvelope μ f ω
      · have hfa : f ω ≤ a := not_lt.mp fun hcon => hω (subset_toMeasurable μ _ hcon)
        rw [hh, Set.piecewise_eq_of_notMem _ _ _ hω]
        exact le_min (le_measurableEnvelope μ f ω) hfa
    have hle := measurableEnvelope_le_ae μ f h hh_meas (ae_of_all _ hh_ge)
    have hsub : {ω | a < measurableEnvelope μ f ω} ≤ᵐ[μ] B := by
      filter_upwards [hle] with ω hω hmem
      by_contra hB'
      rw [hh, Set.piecewise_eq_of_notMem _ _ _ hB'] at hω
      exact absurd hmem (not_lt.mpr (hω.trans (min_le_right _ _)))
    calc μ {ω | a < measurableEnvelope μ f ω} ≤ μ B := measure_mono_ae hsub
      _ = μ {ω | a < f ω} := by rw [hB]; exact measure_toMeasurable _

/-! ## The outer integral (HJ (2.3)) -/

/-- **`∫⁻ f*` is the outer integral of `f`** (Hoffmann-Jørgensen (2.3)): the Lebesgue integral
of the envelope realizes `inf {∫⁻ g : g measurable, f ≤ g}` — the natural "upper integral" of
a non-measurable `f`. -/
theorem lintegral_measurableEnvelope (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, measurableEnvelope μ f ω ∂μ =
      ⨅ (g : Ω → ℝ≥0∞) (_ : Measurable g) (_ : ∀ ω, f ω ≤ g ω), ∫⁻ ω, g ω ∂μ := by
  apply le_antisymm
  · exact le_iInf fun g => le_iInf fun hg => le_iInf fun hfg =>
      lintegral_mono_ae (measurableEnvelope_le_ae μ f g hg (ae_of_all _ hfg))
  · exact iInf_le_of_le (measurableEnvelope μ f)
      (iInf_le_of_le (measurable_measurableEnvelope μ f)
        (iInf_le_of_le (le_measurableEnvelope μ f) le_rfl))

/-! ## Envelope calculus -/

/-- **Monotonicity**: `f₁ ≤ f₂ ⟹ f₁* ≤ f₂*` a.e. -/
theorem measurableEnvelope_mono {f₁ f₂ : Ω → ℝ≥0∞} (h : ∀ ω, f₁ ω ≤ f₂ ω) :
    ∀ᵐ ω ∂μ, measurableEnvelope μ f₁ ω ≤ measurableEnvelope μ f₂ ω :=
  measurableEnvelope_le_ae μ f₁ _ (measurable_measurableEnvelope μ f₂)
    (ae_of_all _ fun ω => (h ω).trans (le_measurableEnvelope μ f₂ ω))

/-- **Subadditivity**: `(f + g)* ≤ f* + g*` a.e. -/
theorem measurableEnvelope_add_le (f g : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂μ, measurableEnvelope μ (fun ω => f ω + g ω) ω ≤
      measurableEnvelope μ f ω + measurableEnvelope μ g ω :=
  measurableEnvelope_le_ae μ _ _
    ((measurable_measurableEnvelope μ f).add (measurable_measurableEnvelope μ g))
    (ae_of_all _ fun ω =>
      add_le_add (le_measurableEnvelope μ f ω) (le_measurableEnvelope μ g ω))

/-- **The envelope of a maximum**: `(f ⊔ g)* = f* ⊔ g*` a.e. — the two-function case of the
lattice property that lets envelopes commute with the finite maxima appearing in chaining
arguments. -/
theorem measurableEnvelope_max (f g : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂μ, measurableEnvelope μ (fun ω => max (f ω) (g ω)) ω =
      max (measurableEnvelope μ f ω) (measurableEnvelope μ g ω) := by
  have hle : ∀ᵐ ω ∂μ, measurableEnvelope μ (fun ω => max (f ω) (g ω)) ω ≤
      max (measurableEnvelope μ f ω) (measurableEnvelope μ g ω) :=
    measurableEnvelope_le_ae μ _ _
      ((measurable_measurableEnvelope μ f).max (measurable_measurableEnvelope μ g))
      (ae_of_all _ fun ω =>
        max_le_max (le_measurableEnvelope μ f ω) (le_measurableEnvelope μ g ω))
  have hf := measurableEnvelope_mono μ (f₁ := f) (f₂ := fun ω => max (f ω) (g ω))
    fun ω => le_max_left _ _
  have hg := measurableEnvelope_mono μ (f₁ := g) (f₂ := fun ω => max (f ω) (g ω))
    fun ω => le_max_right _ _
  filter_upwards [hle, hf, hg] with ω h1 h2 h3
  exact le_antisymm h1 (max_le h2 h3)

/-! ## The consumer-facing bridge: sup-processes over uncountable index sets

`AndersenDobric.lean` and `Symmetrization.lean` phrase their tail events in the shape
`{ω | ∃ s : T, a < |g ω s|}` for a process `g : Ω → T → ℝ` over a possibly-uncountable `T` —
precisely the sets that are non-measurable in general and forced them into outer probability.
The two lemmas below identify these sets with exceedance sets of the `ℝ≥0∞`-valued
sup-functional `ω ↦ ⨆ s, ‖g ω s‖ₑ` and then, via the envelope, with *ordinary* probabilities
of a genuinely measurable event. -/

omit [MeasurableSpace Ω] in
/-- The exceedance event of a sup-process in its `∃`-form equals the exceedance event of the
`ℝ≥0∞`-valued sup-functional: `{∃ s, a < |g ω s|} = {ofReal a < ⨆ s, ‖g ω s‖ₑ}` (`a ≥ 0`). -/
theorem setOf_exists_abs_lt_eq {T : Type*} (g : Ω → T → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    {ω | ∃ s : T, a < |g ω s|} = {ω | ENNReal.ofReal a < ⨆ s : T, ‖g ω s‖ₑ} := by
  ext ω
  simp only [Set.mem_ofPred_eq, lt_iSup_iff]
  have hkey : ∀ s : T, a < |g ω s| ↔ ENNReal.ofReal a < ‖g ω s‖ₑ := fun s => by
    rw [← Real.norm_eq_abs, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha]
  exact exists_congr hkey

/-- **The M4 bridge**: for a process `g : Ω → T → ℝ` over an *arbitrary* (in particular
uncountable) index set `T` and a threshold `a ≥ 0`, the **outer** probability of the
sup-exceedance event equals the **ordinary** probability that the measurable envelope of the
sup-functional exceeds `a`. This converts the non-measurable tail sets of
`AndersenDobric.lean`'s chaining step and `Symmetrization.lean`'s symmetrization inequality
into honest measurable events, with *equality* (not just an estimate) of probabilities —
the function-level Hoffmann-Jørgensen bookkeeping both files flagged as the open gap. -/
theorem outerProb_exists_abs_lt_eq_measure_envelope {T : Type*} (g : Ω → T → ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    outerProb μ {ω | ∃ s : T, a < |g ω s|}
      = μ {ω | ENNReal.ofReal a <
          measurableEnvelope μ (fun ω => ⨆ s : T, ‖g ω s‖ₑ) ω} := by
  rw [setOf_exists_abs_lt_eq g ha]
  exact outerProb_setOf_lt_eq_measure_envelope μ (fun ω => ⨆ s : T, ‖g ω s‖ₑ)
    (ENNReal.ofReal a)

end SteinGate
