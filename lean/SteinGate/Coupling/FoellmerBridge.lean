/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# M2c dependent case: the Föllmer covariance-estimate → `alphaMixCoef` bridge

**Main result.** *Narrow the named residual of M2c (obligation #3 of `OPEN_OBLIGATIONS.md`) —
the dependent / genuinely-Gibbs (Dobrushin-uniqueness) case — from the bespoke `hraw` covariance
bound assumed by `DobrushinDecay.lean`'s bilateral bridge to **Föllmer (1982)'s actual published
covariance estimate** (eq 1.6 / 0.3), by kernel-proving the indicator-oscillation specialization
that connects Föllmer's general-function theorem to the project's `alphaMixCoef`.*

`Phase 1` (`ExpDecayIID.lean`, commit `83dea26`) closed the **iid** base case of M2c:
disjoint site σ-algebras are independent under `Measure.pi`, so the α-coefficient is exactly `0`
and Künsch 1982 Thm 3.2's exponential bound is vacuous. The **dependent** case — where `α > 0` and
the bound `α(σ(X_A), σ(X_B)) ≤ C·exp(−c·dist(A,B))` is non-trivial — is the genuine content of
Künsch's theorem. `DobrushinDecay.lean` already kernel-proves the entire *mechanism*
(`DobrushinContraction` → Föllmer's D-resolvent `Dsum` → the bilateral bridge
`expDecay_finset_of_dobrushinContraction_follmer`) conditional on a single named hypothesis
`hraw`, a bespoke abstract covariance bound. This file replaces that bespoke `hraw` with Föllmer's
actual covariance estimate as the named interface hypothesis, kernel-proving everything in
between.

## What is kernel-proved here

* **Part 1 — coordinate-independence.** On the Gibbs configuration space `Ω = Plane → ℝ` with the
  coordinate field `eval a ω = ω a`, the site σ-algebra `fieldSigma eval A` equals
  `comap (restrict A) MeasurableSpace.pi` (the σ-algebra of preimages under the coordinate
  restriction `ω ↦ ω|_A`). Consequently an indicator `1_E` with `E ∈ fieldSigma eval A` depends only
  on the coordinates of `A`: `x = y` on `A ⟹ 1_E x = 1_E y`. This is the support-collapse fact
  Föllmer's oscillation `δᵢ(1_E) = 0` for `i ∉ A` needs.
* **Part 2 — `oscAt` (Föllmer's `δᵢ`), ENNReal form.** The per-site oscillation
  `oscAt i f = ⨆(x,y agree off i) |f x − f y|`, in `ℝ≥0∞` (project convention: dodge `tsum`
  summability side-conditions; `⊥ = 0` in ENNReal). Indicator lemmas: `oscAt i (1_E) ≤ 1`, and
  `oscAt i (1_E) = 0` for `i ∉ A` when `E ∈ fieldSigma eval A` (Part 1).
* **Part 3 — `Cov(1_E, 1_F) = indicatorCov E F`.** Mathlib's `covariance` (centered-product
  integral) specialized to indicators equals the project's `indicatorCov`
  (`μ.real(E∩F) − μ.real E · μ.real F`), via `covariance_eq_sub` + `integral_indicator_one`.
* **Part 4 — the bridge.** From Föllmer's general-function covariance estimate (the named
  hypothesis) the indicator specialization + support-collapse + the `¼`-drop + the `csSup`-lift
  produce exactly the `hraw` shape:
  `alphaMixCoef (fieldSigma eval A) (fieldSigma eval B) ≤ ∑ k∈B, (∑' i:A, Dsum γ i k).toReal`.
* **Part 5 — composition.** Feeding the bridge as `hraw` into the existing
  `expDecay_finset_of_dobrushinContraction_follmer` yields the dependent-case `ExpDecayMixing`
  instance, conditional on Föllmer's hypothesis + a `DobrushinContraction`.

## Honest scope boundary

The genuinely-deep piece kept as the named hypothesis is **Föllmer (1982) eq 1.6** itself — the
covariance estimate `|Cov_μ(f,g)| ≤ ¼·Σᵢ Σₖ δᵢ(f)·D_ik·δₖ(g)`. Its proof (Föllmer's Lemma 2.3,
an induction over coordinates) requires the DLR conditional probabilities `μ_i(·|x)` (eq 1.1-1.3)
— genuinely-Gibbs structure Mathlib has no formalism for. It is interfaced by name, exactly as
`le_expDecay` (Dobrushin uniqueness), `arc_condition` (Lee–Yang), and `BracketResidualHypothesis`
(bracketing) are interfaced in their respective files: a finite, checkable, named hypothesis
carrying the deep external result, with the genuinely-provable indicator-oscillation specialization
kernel-proved on top. This file does **not** prove Föllmer's Lemma 2.3, does **not** construct a
Gibbs measure, and does **not** verify DLR conditionals.

**Reference.** H. Föllmer (1982), "A covariance estimate for Gibbs measures," *J. Funct.
Anal.* **46**, 387–395, eq 1.6 / 0.3, Lemma 2.3, DLR eq 1.1-1.3.
-/
import Mathlib
import SteinGate.Lattice.Mixing
import SteinGate.Lattice.FieldCovariance
import SteinGate.RioMixingCovariance.DobrushinDecay
import SteinGate.RioMixingCovariance.ExpDecayIID

namespace SteinGate

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

-- The `if ω ∈ E` of `ind01` (and the `split_ifs`/`by_cases` on membership throughout) needs a
-- Decidable instance for arbitrary set-membership on the uncountable configuration space; the
-- project-wide convention (cf. `ExpDecayIID.lean`) is a namespace-local `Classical.propDecidable`,
-- which keeps the `Decidable` obligation out of theorem statements (vs. `open scoped Classical`).
attribute [local instance] Classical.propDecidable

/-! ## Setup: the Gibbs configuration space and the coordinate field

The dependent (genuinely-Gibbs) case lives on the product configuration space `Ω = Plane → ℝ`
with the coordinate field `eval a ω = ω a`. The support-collapse lemma (Part 1) is intrinsic to
this coordinate-projection setup: for a *general* field `X` the oscillation-support claim is
false. The coordinate restriction `restrict A ω = ω|_A` is the map through which every
`fieldSigma eval A`-measurable set factors. -/

/-- The Gibbs configuration space: real-valued spin configurations on the plane. -/
abbrev ConfigSpace : Type := Plane → ℝ

/-- The coordinate field `eval a ω = ω a` (the canonical projection at site `a`). -/
abbrev evalField (a : Plane) (ω : ConfigSpace) : ℝ := ω a

/-- **Coordinate restriction to a site set.** `restrict A ω = ω|_A` is the projection of a
configuration onto its coordinates in `A`; every `fieldSigma eval A`-measurable set is a preimage
under this map (Part 1). -/
def restrict (A : Set Plane) (ω : ConfigSpace) : A → ℝ := fun a => ω (a : Plane)

/-- The `0`/`1` indicator `1_E` as a real-valued function on configurations. Noncomputable
because `ω ∈ E` is undecidable on the uncountable configuration space. -/
noncomputable def ind01 (E : Set ConfigSpace) : ConfigSpace → ℝ := fun ω => if ω ∈ E then 1 else 0

/-! ## Part 1: `fieldSigma eval A = comap (restrict A) MeasurableSpace.pi`

and coordinate-independence

The site σ-algebra generated by the coordinate field on `A` equals the σ-algebra of preimages under
the coordinate restriction `restrict A`. This is the crux: it makes `measurableSet_comap`
(`MeasurableSet[comap f m] s ↔ ∃ s', MeasurableSet[m] s' ∧ f ⁻¹' s' = s`, by `rfl`) available, so an
indicator `1_E` with `E ∈ fieldSigma eval A` factors through `restrict A` and hence depends only on
the coordinates of `A`. -/

/-- **The site σ-algebra is the preimage σ-algebra of the coordinate restriction.**
`fieldSigma eval A = comap (restrict A) MeasurableSpace.pi`. Each direction is an `iSup` reindex:
LHS `⨆ (a:Plane)(ha : a∈A), comap (eval a) borel` ≤ RHS via
`comap (eval a) = comap (restrict A) (comap (eval ⟨a,ha⟩) _)` (`comap_comp`) and
`comap (eval ⟨a,ha⟩) _ ≤ MeasurableSpace.pi` (a component of the `iSup`); RHS ≤ LHS via
`comap_iSup` + `comap_comp` reducing to `⨆ (b:A), comap (eval (b:Plane)) _`, each a component of
the LHS `iSup₂` (via `le_iSup₂`). -/
theorem fieldSigma_eq_comap_restrict (A : Set Plane) :
    fieldSigma (fun a ω => ω a) A =
      MeasurableSpace.comap (restrict A) MeasurableSpace.pi := by
  apply le_antisymm
  · -- fieldSigma eval A ≤ comap (restrict A) MeasurableSpace.pi
    unfold fieldSigma
    apply iSup₂_le
    intro a ha
    -- canonicalize the beta-redex `((fun a ω => ω a) a)` to `(fun ω => ω a)`
    change MeasurableSpace.comap (fun ω : ConfigSpace => ω a) inferInstance ≤
      MeasurableSpace.comap (restrict A) MeasurableSpace.pi
    -- `(fun ω => ω a) = (fun b => b ⟨a,ha⟩) ∘ restrict A` by definition of `restrict`
    have heq : (fun ω : ConfigSpace => ω a) =
        (fun (b : A → ℝ) => b ⟨a, ha⟩) ∘ restrict A := by funext ω; rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (le_iSup (fun b : A => MeasurableSpace.comap (fun (x : A → ℝ) => x b) inferInstance)
        ⟨a, ha⟩)
  · -- comap (restrict A) MeasurableSpace.pi ≤ fieldSigma eval A
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro b
    rw [MeasurableSpace.comap_comp]
    -- `((fun x => x b) ∘ restrict A) ω = (restrict A ω) b = ω (b:Plane)` definitionally
    change MeasurableSpace.comap (fun ω : ConfigSpace => ω (b : Plane)) inferInstance ≤
      fieldSigma (fun a ω => ω a) A
    unfold fieldSigma
    exact le_iSup₂
      (f := fun (a : Plane) (_ : a ∈ A) =>
        MeasurableSpace.comap (fun (ω : ConfigSpace) => ω a) inferInstance)
      (i := (b : Plane)) (j := b.prop)

/-- **Coordinate-independence of `fieldSigma eval A`-measurable indicators.** If `E ∈ fieldSigma
eval A` and two configurations agree on the coordinates of `A`, then `1_E x = 1_E y`: by
`fieldSigma_eq_comap_restrict` and `measurableSet_comap`, `E = (restrict A) ⁻¹' F` for some
`MeasurableSpace.pi`-measurable `F`, so membership `x ∈ E` is equivalent to `restrict A x ∈ F`;
since `restrict A x = restrict A y` (agreement on `A`), the two memberships coincide and the
indicators agree. This is the support-collapse fact Föllmer's `δᵢ(1_E) = 0` for `i ∉ A` requires. -/
theorem indicatorField_eq_of_agree_on (A : Set Plane)
    (E : Set ConfigSpace) (hE : MeasurableSet[fieldSigma (fun a ω => ω a) A] E)
    (x y : ConfigSpace) (hxy : ∀ a ∈ A, x a = y a) :
    ind01 E x = ind01 E y := by
  rw [fieldSigma_eq_comap_restrict A] at hE
  obtain ⟨F, _hF, hEF⟩ := MeasurableSpace.measurableSet_comap.mp hE
  have hrest : restrict A x = restrict A y := by
    funext a; exact hxy (a : Plane) a.prop
  have hiff : x ∈ E ↔ y ∈ E := by
    rw [← hEF]; simp only [Set.mem_preimage, hrest]
  unfold ind01
  by_cases hx : x ∈ E
  · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (hiff.not.mp hx)]

/-! ## Part 2: `oscAt` — Föllmer's per-site oscillation `δᵢ` (ENNReal form)

`oscAt i f = ⨆(x,y agree off i) |f x − f y|`, the oscillation of `f` at site `i` (Föllmer's
`δᵢ(f)`). ENNReal-valued throughout (project convention): the `if`-filter inside the `⨆` makes
non-agreeing pairs contribute `0`, so the supremum over all pairs equals the supremum over the
agreeing-off-`i` pairs. -/

/-- **Per-site oscillation `δᵢ(f)`** (Föllmer 1982 eq 0.2): the supremum of `|f x − f y|` over
pairs `x, y` that agree off site `i`. ENNReal form: non-agreeing pairs contribute `0` (the
`else` branch), agreeing pairs contribute `ENNReal.ofReal |f x − f y|`; the `⨆` over all pairs
is thus the supremum over the agreeing-off-`i` pairs. -/
noncomputable def oscAt (i : Plane) (f : ConfigSpace → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ConfigSpace) (y : ConfigSpace),
    if (∀ j, j = i ∨ x j = y j) then ENNReal.ofReal |f x - f y| else 0

/-- **Indicator oscillation is at most one.** `oscAt i (1_E) ≤ 1`: every pair contributes at most
`1` (the indicator values are in `{0,1}`, so `|1_E x − 1_E y| ≤ 1`; the `else` branch contributes
`0 ≤ 1`), and the supremum of values `≤ 1` is `≤ 1`. -/
theorem oscAt_indicator_le_one (i : Plane) (E : Set ConfigSpace) :
    oscAt i (ind01 E) ≤ 1 := by
  unfold oscAt
  apply iSup₂_le
  intro x y
  by_cases hagree : ∀ j, j = i ∨ x j = y j
  · simp only [ite_eq_left hagree]
    have hle : |ind01 E x - ind01 E y| ≤ 1 := by
      unfold ind01
      split_ifs <;> simp
    exact_mod_cast hle
  · simp only [ite_eq_right hagree]
    exact bot_le

/-- **Indicator oscillation vanishes off the field support.** For `E ∈ fieldSigma eval A` and
`i ∉ A`, `oscAt i (1_E) = 0`: any pair agreeing off `i` agrees on `A` (since `i ∉ A`), so
`indicatorField_eq_of_agree_on` makes `1_E x = 1_E y` and the `if`-`then` branch contributes
`ENNReal.ofReal 0 = 0`; the `else` branch is also `0`; the supremum of all-`0` terms is `0`. -/
theorem oscAt_indicator_eq_zero_of_fieldSigma (A : Set Plane) (i : Plane) (hi : i ∉ A)
    (E : Set ConfigSpace) (hE : MeasurableSet[fieldSigma (fun a ω => ω a) A] E) :
    oscAt i (ind01 E) = 0 := by
  apply le_antisymm
  · unfold oscAt
    apply iSup₂_le
    intro x y
    by_cases hagree : ∀ j, j = i ∨ x j = y j
    · -- x, y agree off i; since i ∉ A they agree on A, so 1_E x = 1_E y
      have hxy : ∀ a ∈ A, x a = y a := by
        intro a ha
        have hne : a ≠ i := fun he => hi (he ▸ ha)
        exact (hagree a).resolve_left hne
      have heq : ind01 E x = ind01 E y :=
        indicatorField_eq_of_agree_on A E hE x y hxy
      simp only [ite_eq_left hagree, heq, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact le_refl _
    · simp only [ite_eq_right hagree]
      exact bot_le
  · exact bot_le

/-! ## Part 3: `Cov(1_E, 1_F) = indicatorCov μ E F` — the real-level identity

Mathlib's `ProbabilityTheory.covariance` is the centered-product integral `∫(X−μ[X])(Y−μ[Y])`;
under `MemLp 2` + `IsProbabilityMeasure` it expands as `covariance_eq_sub`:
`cov[X,Y] = μ[X*Y] − μ[X]·μ[Y]`. For indicators this is exactly the project's
`indicatorCov μ E F = μ.real(E∩F) − μ.real E · μ.real F` (`Frechet.lean`), via
`ind01 E = E.indicator 1`, `ind01 E * ind01 F = ind01 (E ∩ F)`, and
`integral_indicator_one : ∫ E.indicator 1 ∂μ = μ.real E`. The `MemLp 2` side-condition is
discharged by `memLp_indicator_const` (bounded `0/1` under a probability measure). -/

section Part3

variable (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]

/-- **`ind01 E` is the `Set.indicator 1 E`.** Bridges the file's `if ω ∈ E then 1 else 0` form to
Mathlib's `Set.indicator`, unlocking `integral_indicator_one` and `memLp_indicator_const`. -/
lemma ind01_eq_indicator (E : Set ConfigSpace) :
    ind01 E = E.indicator (1 : ConfigSpace → ℝ) := by
  funext ω; simp [Set.indicator_apply, ind01]

/-- **Product of indicators is the indicator of the intersection.** `1_E · 1_F = 1_{E∩F}`:
at each `ω`, the product is `1` iff both memberships hold. -/
lemma ind01_mul_ind01 (E F : Set ConfigSpace) :
    ind01 E * ind01 F = ind01 (E ∩ F) := by
  funext ω
  simp only [ind01, Pi.mul_apply]
  split_ifs <;> simp_all [mem_inter_iff]

/-- **`ind01 E` is `MemLp 2` under a probability measure.** Bounded `0/1` ⟹ integrable; the
indicator-const lemma discharges it via `memLp_indicator_const` (`μ E ≠ ⊤` from
`IsProbabilityMeasure` ⟹ `IsFiniteMeasure`). -/
lemma ind01_memLp (E : Set ConfigSpace) (hE : MeasurableSet E) :
    MemLp (ind01 E) 2 μ := by
  rw [ind01_eq_indicator]
  exact memLp_indicator_const 2 hE.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ E))

/-- **`Cov(1_E, 1_F) = indicatorCov μ E F`.** The centered covariance of two indicators equals the
project's `indicatorCov`: by `covariance_eq_sub` it is `μ[1_E·1_F] − μ[1_E]·μ[1_F]`; the product
is `1_{E∩F}` and `∫ 1_G ∂μ = μ.real G` (`integral_indicator_one`), recovering
`μ.real(E∩F) − μ.real E · μ.real F = indicatorCov μ E F`. -/
theorem covariance_indicator_eq_indicatorCov (E F : Set ConfigSpace)
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    covariance (ind01 E) (ind01 F) μ = indicatorCov μ E F := by
  rw [covariance_eq_sub (ind01_memLp μ E hE) (ind01_memLp μ F hF),
    ind01_mul_ind01 E F]
  have hEF : MeasurableSet (E ∩ F) := hE.inter hF
  have h1 : μ[ind01 (E ∩ F)] = μ.real (E ∩ F) := by
    rw [ind01_eq_indicator, integral_indicator_one hEF]
  have h2 : μ[ind01 E] = μ.real E := by
    rw [ind01_eq_indicator, integral_indicator_one hE]
  have h3 : μ[ind01 F] = μ.real F := by
    rw [ind01_eq_indicator, integral_indicator_one hF]
  rw [h1, h2, h3]
  rfl

end Part3

/-! ## Part 4: the named Föllmer (1982) eq 1.6 hypothesis + the indicator-oscillation bridge

The genuinely-deep external result — Föllmer's covariance estimate `|Cov_μ(f,g)| ≤
¼·Σᵢₖ δᵢ(f)·D_ik·δₖ(g)` (eq 1.6 / 0.3), proved via Lemma 2.3's coordinate induction over the
DLR conditional probabilities `μ_i(·|x)` (eq 1.1-1.3) — is interfaced here as a single named
hypothesis `FoellmerCovarianceHypothesis`. Everything *between* that hypothesis and the project's
`alphaMixCoef` is kernel-proved:

  * **Specialize** to `f = 1_E`, `g = 1_F` (bounded `0/1`, measurable);
  * **Part 2 support-collapse** — `δᵢ(1_E) = oscAt i (1_E) = 0` for `i ∉ A` (≤ 1 for `i ∈ A`),
    same for `1_F` / `B` — kills every off-support term of Föllmer's double sum;
  * **drop the `¼`** (`¼·X ≤ X` for `X ≥ 0`);
  * **`csSup`-lift** — the uniform per-pair bound `|indicatorCov E F| ≤ Σ_{k∈B}(Σ'_{i:A}D).toReal`
    over all `(E,F)` lifts to `alphaMixCoef ≤ same` (the exact `hraw` shape the bilateral bridge
    `expDecay_finset_of_dobrushinContraction_follmer` consumes). -/

/-- **Föllmer (1982) eq 1.6 — the genuinely-Gibbs covariance estimate** (named interface
hypothesis). For bounded measurable `f, g : ConfigSpace → ℝ` (with `|f|, |g| ≤ 1`, the
normalization that makes the integrability / `MemLp 2` side-condition of `covariance`
dischargeable), `|Cov_μ(f, g)| ≤ ¼ · Σᵢₖ δᵢ(f) · D_ik · δₖ(g)`, where `δᵢ(f) = oscAt i f` (the
per-site oscillation, Part 2) and `D` is Föllmer's resolvent (the project's `Dsum`). The proof
(Föllmer's Lemma 2.3, an induction over coordinates using the DLR conditional probabilities
`μ_i(·|x)`, eq 1.1-1.3) is genuinely-Gibbs content Mathlib has no formalism for; it is interfaced
by name, on the same footing as `le_expDecay` (Dobrushin uniqueness), the Lee–Yang arc condition,
and the bracket-residual. -/
structure FoellmerCovarianceHypothesis
    (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]
    (D : Plane → Plane → ℝ≥0∞) where
  /-- **Föllmer's covariance bound** (eq 1.6 / 0.3, ENNReal form). The `¼` is a gift (dropped in
  the bridge via `¼·X ≤ X`); the genuinely-external content is Föllmer's Lemma 2.3 (the DLR
  conditional-probability coordinate induction behind it). -/
  hfoellmer : ∀ (f g : ConfigSpace → ℝ),
    Measurable f → Measurable g →
    (∀ ω, |f ω| ≤ 1) → (∀ ω, |g ω| ≤ 1) →
    ENNReal.ofReal |covariance f g μ| ≤
      ENNReal.ofReal (1/4 : ℝ) * ∑' (i : Plane) (k : Plane), oscAt i f * D i k * oscAt k g

/-- **Each coordinate `eval a` is `MeasurableSpace.pi`-measurable** (the coordinate projection of
the product σ-algebra), via `measurable_pi_apply`. -/
theorem eval_measurable_pi (a : Plane) :
    @Measurable ConfigSpace ℝ MeasurableSpace.pi inferInstance (fun ω => ω a) :=
  @measurable_pi_apply Plane (fun _ => ℝ) (fun _ => inferInstance) a

/-- **`fieldSigma eval A` is a sub-σ-algebra of `MeasurableSpace.pi`** (each coordinate is
`pi`-measurable), via `fieldSigma_le`. This is the `mB ≤ m0` hypothesis the `alphaMixCoef`
machinery and the `alphaMixCoef_le_quarter` bound need. -/
theorem fieldSigma_eval_le_pi (A : Set Plane) :
    fieldSigma (fun a ω => ω a) A ≤ MeasurableSpace.pi :=
  @fieldSigma_le ConfigSpace Plane MeasurableSpace.pi (fun a ω => ω a)
    (fun a => eval_measurable_pi a) A

/-- **`ind01 E` is `MeasurableSpace.pi`-measurable** when `E` is `pi`-measurable: it is the
`Set.indicator 1 E`, and an indicator of a measurable set against the constant-`1` function is
measurable. -/
theorem ind01_measurable (E : Set ConfigSpace) (hE : MeasurableSet E) :
    @Measurable ConfigSpace ℝ MeasurableSpace.pi inferInstance (ind01 E) := by
  rw [ind01_eq_indicator E]
  exact Measurable.indicator measurable_const hE

/-- **`|ind01 E| ≤ 1`** — the indicator values are in `{0, 1}`. -/
theorem abs_ind01_le_one (E : Set ConfigSpace) (ω : ConfigSpace) :
    |ind01 E ω| ≤ 1 := by
  unfold ind01
  split_ifs <;> simp

/-- **The ENNReal double-tsum collapse** (Föllmer's `Σᵢ Σₖ` reindexed to the support subtype form
the bilateral bridge consumes). The indicator-restricted double tsum over `Plane × Plane` —
`A.indicator 1 i * D i k * (↑B).indicator 1 k`, which is `D i k` on `i ∈ A ∧ k ∈ ↑B` and `0`
off-support — reindexes to `∑ k ∈ B, ∑' (i : A), D i k`: commute the sums (so `k` is outer), peel
the `k`-factor `((↑B).indicator 1 k)` out of the inner `i`-sum, collapse the inner `i`-sum to the
`A`-subtype tsum (`tsum_subtype`), and the outer `k`-sum to the `B`-finset sum
(`Finset.tsum_subtype`). The `↥B`/`↑(↑B : Set Plane)` subtype coincidence is via `SetLike.coe`
(`x ∈ (↑B : Set Plane)` is defeq to `x ∈ B`). -/
lemma tsum_indicator_collapse
    (D : Plane → Plane → ℝ≥0∞) (A : Set Plane) (B : Finset Plane) :
    ∑' (i : Plane) (k : Plane),
        A.indicator (fun _ => (1 : ℝ≥0∞)) i * D i k *
        (↑B : Set Plane).indicator (fun _ => (1 : ℝ≥0∞)) k
    = ∑ k ∈ B, ∑' (i : A), D (i : Plane) k := by
  rw [ENNReal.tsum_comm,
    ← Finset.tsum_subtype' B (fun k => ∑' (i : A), D (i : Plane) k),
    tsum_subtype (↑B : Set Plane) (fun k => ∑' (i : A), D (i : Plane) k)]
  -- Goal: ∑' k, ∑' i, A.indicator 1 i * D i k * (↑B).indicator 1 k
  --     = ∑' k, (↑B).indicator (fun k => ∑' (i:A), D i k) k
  congr 1
  ext k
  -- per-k slice:
  simp only [Set.indicator_apply]
  by_cases hk : k ∈ (↑B : Set Plane)
  · -- k ∈ ↑B: RHS = ∑'(i:A), D i k;  LHS = ∑' i, A.indicator 1 i * D i k * 1
    simp only [ite_eq_left hk, mul_one]
    -- (if a ∈ A then 1 else 0) * D a k = A.indicator (D · k) a, pointwise
    have hpt : (fun a => (if a ∈ A then (1 : ℝ≥0∞) else 0) * D a k)
        = A.indicator (fun a => D a k) := by
      ext a
      by_cases ha : a ∈ A <;> simp [ha]
    rw [hpt]
    -- ∑' a, A.indicator (D · k) a = ∑' (i : A), D i k  (tsum_subtype, reversed)
    exact (tsum_subtype A (fun i => D (i : Plane) k)).symm
  · -- k ∉ ↑B: RHS = 0;  LHS = ∑' i, A.indicator 1 i * D i k * 0 = 0
    simp only [ite_eq_right hk, mul_zero]
    exact tsum_zero

set_option maxHeartbeats 800000 in
-- reason for change: the `csSup_le` + Föllmer-hypothesis specialization chain elaborates
-- several nested ENNReal rewrites.
/-- **The bridge: Föllmer eq 1.6 ⟹ `alphaMixCoef ≤ Σ_{k∈B}(Σ'_{i:A}Dsum).toReal`** (the `hraw`
shape the bilateral bridge consumes). Kernel-proves the indicator specialization + support
collapse + `¼`-drop + `csSup`-lift on top of the named Föllmer hypothesis. The `dAB`/`hdAB`
hypotheses supply the `Dsum ⊥`-freeness (`Dsum_subset_ne_top`) needed for the `toReal` conversion
of the ENNReal bound. -/
theorem alphaMixCoef_le_foellmer_bridge
    (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A : Set Plane) (B : Finset Plane) (dAB : ℝ)
    (hdAB : ∀ i ∈ A, ∀ k ∈ B, dAB ≤ h.d i k)
    (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]
    (hfoellmer : FoellmerCovarianceHypothesis μ
      (Dsum (fun a b => ENNReal.ofReal (h.γ a b)))) :
    @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) A) (fieldSigma (fun a ω => ω a) (↑B : Set Plane))
    ≤ ∑ k ∈ B, (∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal := by
  -- Föllmer's D-resolvent (the `D` of eq 1.6), as an ENNReal kernel.
  set D : Plane → Plane → ℝ≥0∞ := Dsum (fun a b => ENNReal.ofReal (h.γ a b))
  -- The support-indicators: 1 on A (resp. ↑B), 0 off — upper bounds for the per-site oscillations
  -- of `1_E` (resp. `1_F`) by Part 2 (`oscAt = 0` off the field support, `≤ 1` on it).
  set gA : Plane → ℝ≥0∞ := fun i => A.indicator (fun _ => 1) i
  set gB : Plane → ℝ≥0∞ := fun k => (↑B : Set Plane).indicator (fun _ => 1) k
  -- The ENNReal bound `Y = Σ_{k∈B} Σ'_{i:A} D i k`, whose `.toReal` is the bridge's RHS.
  set Y : ℝ≥0∞ := ∑ k ∈ B, ∑' (i : A), D (i : Plane) k with hYeq
  -- (1) `csSup_le` — nonempty witness `∅, ∅`, then a uniform per-pair bound.
  apply csSup_le
  · refine ⟨|@indicatorCov ConfigSpace MeasurableSpace.pi μ ∅ ∅|, ∅, ∅,
      @MeasurableSet.empty ConfigSpace (fieldSigma (fun a ω => ω a) A),
      @MeasurableSet.empty ConfigSpace (fieldSigma (fun a ω => ω a) (↑B : Set Plane)), rfl⟩
  -- (2) Per-pair bound: for `E ∈ fieldSigma eval A`, `F ∈ fieldSigma eval B`,
  -- `|indicatorCov E F| ≤ Y.toReal`.
  rintro r ⟨E, F, hE, hF, rfl⟩
  -- Convert `fieldSigma`-measurability to `pi`-measurability (for Part 3 + the Föllmer
  -- hypothesis). `MeasurableSpace`'s `≤` is *defined* as
  -- `∀ s, MeasurableSet[m₁] s → MeasurableSet[m₂] s`, so a proof of `fieldSigma ≤ pi` applies
  -- directly as a function on the measurable-set proof.
  have hEpi : MeasurableSet E := (fieldSigma_eval_le_pi A) E hE
  have hFpi : MeasurableSet F := (fieldSigma_eval_le_pi (↑B : Set Plane)) F hF
  -- `|indicatorCov E F| = |Cov(1_E, 1_F)|` (Part 3).
  have hcov : |indicatorCov μ E F| = |covariance (ind01 E) (ind01 F) μ| := by
    rw [covariance_indicator_eq_indicatorCov μ E F hEpi hFpi]
  rw [hcov]
  -- Föllmer eq 1.6 specialized to `1_E`, `1_F`:
  have hfoell :=
    hfoellmer.hfoellmer (ind01 E) (ind01 F)
      (ind01_measurable E hEpi) (ind01_measurable F hFpi)
      (abs_ind01_le_one E) (abs_ind01_le_one F)
  -- hfoell : ENNReal.ofReal |covariance (1_E)(1_F) μ|
  --   ≤ ¼ * ∑' i k, oscAt i (1_E) * D i k * oscAt k (1_F)
  -- Collapse the double sum: oscAt i (1_E) ≤ gA i, oscAt k (1_F) ≤ gB k (Part 2).
  have hgA : ∀ i, oscAt i (ind01 E) ≤ gA i := by
    intro i
    by_cases hi : i ∈ A
    · simp only [gA, Set.indicator_of_mem hi]
      exact oscAt_indicator_le_one i E
    · simp only [gA, Set.indicator_of_notMem hi]
      exact (oscAt_indicator_eq_zero_of_fieldSigma A i hi E hE).symm ▸ le_refl _
  have hgB : ∀ k, oscAt k (ind01 F) ≤ gB k := by
    intro k
    by_cases hk : k ∈ (↑B : Set Plane)
    · simp only [gB, Set.indicator_of_mem hk]
      exact oscAt_indicator_le_one k F
    · simp only [gB, Set.indicator_of_notMem hk]
      exact
        (oscAt_indicator_eq_zero_of_fieldSigma (↑B : Set Plane) k hk F hF).symm ▸ le_refl _
  -- ∑' i k, oscAt * D * oscAt ≤ ∑' i k, gA * D * gB  (termwise: oscAt ≤ gA, oscAt ≤ gB)
  have hsum_le : ∑' (i : Plane) (k : Plane), oscAt i (ind01 E) * D i k * oscAt k (ind01 F)
      ≤ ∑' (i : Plane) (k : Plane), gA i * D i k * gB k := by
    apply ENNReal.tsum_le_tsum
    intro i
    apply ENNReal.tsum_le_tsum
    intro k
    exact mul_le_mul' (mul_le_mul' (hgA i) (le_refl (D i k))) (hgB k)
  -- ∑' i k, gA * D * gB = Y  (the ENNReal bound). `gA`/`gB` unfold (via `set`) to the
  -- `A`- / `(↑B)`-indicators, so this is exactly `tsum_indicator_collapse`.
  have hsum_eq : ∑' (i : Plane) (k : Plane), gA i * D i k * gB k = Y :=
    tsum_indicator_collapse D A B
  -- ¼ * (...) ≤ (...)  via ENNReal.ofReal (1/4) ≤ 1
  have hquarter : ENNReal.ofReal (1/4 : ℝ) ≤ (1 : ℝ≥0∞) := by
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  -- ENNReal.ofReal |cov| ≤ ¼ * ∑' ... ≤ 1 * ∑' ... = ∑' ... = Y
  have hbound : ENNReal.ofReal |covariance (ind01 E) (ind01 F) μ| ≤ Y := by
    calc ENNReal.ofReal |covariance (ind01 E) (ind01 F) μ|
        ≤ ENNReal.ofReal (1/4 : ℝ) *
            ∑' (i : Plane) (k : Plane), oscAt i (ind01 E) * D i k * oscAt k (ind01 F)
            := hfoell
      _ ≤ ENNReal.ofReal (1/4 : ℝ) * ∑' (i : Plane) (k : Plane), gA i * D i k * gB k
            := mul_le_mul_right hsum_le (ENNReal.ofReal (1/4 : ℝ))
      _ ≤ (1 : ℝ≥0∞) * ∑' (i : Plane) (k : Plane), gA i * D i k * gB k
            := mul_le_mul_left hquarter _
      _ = ∑' (i : Plane) (k : Plane), gA i * D i k * gB k := one_mul _
      _ = Y := hsum_eq
  -- Föllmer's ENNReal-cast weighted-Dobrushin row-sum bound (shared with the singleton- and
  -- finset-scoped bridges in DobrushinDecay.lean).
  have hwdle : ∀ b, (∑' a, ENNReal.ofReal (h.γ a b)
      * ENNReal.ofReal (Real.exp (h.lam * h.d a b))) ≤ ENNReal.ofReal h.beta :=
    ennreal_weighted_dobrushin_of_real h.γ h.γ_nonneg h.d h.lam (h.summable_weighted)
      h.weighted_dobrushin
  have hβENN : ENNReal.ofReal h.beta < 1 := ENNReal.ofReal_lt_one.mpr h.beta_lt_one
  -- Each column-tsum `∑' i:A, D i k` is finite (Dsum ⊥-freeness via Dsum_subset_ne_top),
  -- using `dAB ≤ h.d i k` for every `i ∈ A` at this particular `k ∈ B`.
  have hcol_ne_top : ∀ k ∈ B, (∑' i : A, D (i : Plane) k) ≠ ⊤ := by
    intro k hk
    have hd : ∀ i ∈ A, dAB ≤ h.d i k := fun i hi => hdAB i hi k hk
    exact Dsum_subset_ne_top (fun a b => ENNReal.ofReal (h.γ a b)) h.d h.lam
      h.lam_pos.le dtri dself hβENN hwdle A k dAB hd
  -- Y ≠ ⊤ : a finite sum of finite terms.
  have hY_ne_top : Y ≠ ⊤ := by
    rw [hYeq, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
    intro k hk
    exact lt_top_iff_ne_top.mpr (hcol_ne_top k hk)
  -- |cov| = (ENNReal.ofReal |cov|).toReal ≤ Y.toReal
  have hle : |covariance (ind01 E) (ind01 F) μ| ≤ Y.toReal := by
    have heq : (ENNReal.ofReal |covariance (ind01 E) (ind01 F) μ|).toReal
        = |covariance (ind01 E) (ind01 F) μ| := ENNReal.toReal_ofReal (abs_nonneg _)
    rw [← heq]
    exact ENNReal.toReal_mono hY_ne_top hbound
  -- Y.toReal = ∑ k ∈ B, (∑' i:A, D i k).toReal  (toReal commutes with a finite sum of
  -- finite terms).
  have hYtoReal : Y.toReal = ∑ k ∈ B, (∑' i : A, D (i : Plane) k).toReal := by
    rw [hYeq, ENNReal.toReal_sum hcol_ne_top]
  rwa [hYtoReal] at hle

/-! ## Part 4': the `Set B` generalization (removing the `Finset` restriction)

`tsum_indicator_collapse` and `alphaMixCoef_le_foellmer_bridge` above are restated for an
arbitrary (possibly infinite) `B : Set Plane`, using `tsum`-over-subtype on *both* sides of the
collapse instead of `Finset.sum`. The only genuinely new ingredient an infinite `B` needs is
supplied by the caller directly: a per-site distance function `dA` and an external certificate
that the distance-weighted tail `Σ'_{k:B} exp(-λ·dA k)` is finite (`hStail`) — the Föllmer/
Dobrushin Neumann-series mechanism alone gives no such bound for infinite `B` (each *column*
`Σ'_{i:A} D i k` is finite regardless of `B`'s size, but the *outer* sum over `k ∈ B` of those
columns needs the lattice's own shell-counting geometry to converge, exactly as the file's
original scope note anticipated). -/

/-- **Set-`B` generalization of `tsum_indicator_collapse`**: the same double-tsum collapse for an
arbitrary `B : Set Plane`, using `tsum_subtype` on both the outer (`k`) and inner (`i`) sums —
no `Finset.sum` detour needed. -/
lemma tsum_indicator_collapse_set
    (D : Plane → Plane → ℝ≥0∞) (A B : Set Plane) :
    ∑' (i : Plane) (k : Plane),
        A.indicator (fun _ => (1 : ℝ≥0∞)) i * D i k *
        B.indicator (fun _ => (1 : ℝ≥0∞)) k
    = ∑' (k : B), ∑' (i : A), D (i : Plane) k := by
  rw [ENNReal.tsum_comm, tsum_subtype B (fun k => ∑' (i : A), D (i : Plane) k)]
  congr 1
  ext k
  simp only [Set.indicator_apply]
  by_cases hk : k ∈ B
  · simp only [ite_eq_left hk, mul_one]
    have hpt : (fun a => (if a ∈ A then (1 : ℝ≥0∞) else 0) * D a k)
        = A.indicator (fun a => D a k) := by
      ext a
      by_cases ha : a ∈ A <;> simp [ha]
    rw [hpt]
    exact (tsum_subtype A (fun i => D (i : Plane) k)).symm
  · simp only [ite_eq_right hk, mul_zero]
    exact tsum_zero

set_option maxHeartbeats 800000 in
-- reason for change: same `csSup_le` + Föllmer-hypothesis chain as the finite-`B` bridge, plus
-- the extra tail-bound `calc` for the outer tsum.
/-- **The bridge, for arbitrary `B : Set Plane`** (Föllmer eq 1.6 ⟹
`alphaMixCoef ≤ Σ'_{k:B}(Σ'_{i:A}Dsum).toReal`), the `Set`-general form of
`alphaMixCoef_le_foellmer_bridge`. Takes a per-site distance function `dA : Plane → ℝ` (a valid
lower bound on `d(i,k)` for `i ∈ A`, at each `k ∈ B`) and an external finite bound `S` on the
distance-weighted tail (`hStail`) to certify the outer tsum's finiteness — the genuinely new
ingredient infinite `B` needs beyond the finite-`B` case. -/
theorem alphaMixCoef_le_foellmer_bridge_set
    (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A B : Set Plane) (dA : Plane → ℝ) (hdA : ∀ k ∈ B, ∀ i ∈ A, dA k ≤ h.d i k)
    (S : ℝ) (_hS_nonneg : 0 ≤ S)
    (hStail : (∑' k : B, ENNReal.ofReal (Real.exp (-(h.lam) * dA k))) ≤ ENNReal.ofReal S)
    (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]
    (hfoellmer : FoellmerCovarianceHypothesis μ
      (Dsum (fun a b => ENNReal.ofReal (h.γ a b)))) :
    @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) A) (fieldSigma (fun a ω => ω a) B)
    ≤ (∑' k : B, ∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal := by
  set D : Plane → Plane → ℝ≥0∞ := Dsum (fun a b => ENNReal.ofReal (h.γ a b))
  set gA : Plane → ℝ≥0∞ := fun i => A.indicator (fun _ => 1) i
  set gB : Plane → ℝ≥0∞ := fun k => B.indicator (fun _ => 1) k
  set Y : ℝ≥0∞ := ∑' k : B, ∑' (i : A), D (i : Plane) k with hYeq
  apply csSup_le
  · refine ⟨|@indicatorCov ConfigSpace MeasurableSpace.pi μ ∅ ∅|, ∅, ∅,
      @MeasurableSet.empty ConfigSpace (fieldSigma (fun a ω => ω a) A),
      @MeasurableSet.empty ConfigSpace (fieldSigma (fun a ω => ω a) B), rfl⟩
  rintro r ⟨E, F, hE, hF, rfl⟩
  have hEpi : MeasurableSet E := (fieldSigma_eval_le_pi A) E hE
  have hFpi : MeasurableSet F := (fieldSigma_eval_le_pi B) F hF
  have hcov : |indicatorCov μ E F| = |covariance (ind01 E) (ind01 F) μ| := by
    rw [covariance_indicator_eq_indicatorCov μ E F hEpi hFpi]
  rw [hcov]
  have hfoell :=
    hfoellmer.hfoellmer (ind01 E) (ind01 F)
      (ind01_measurable E hEpi) (ind01_measurable F hFpi)
      (abs_ind01_le_one E) (abs_ind01_le_one F)
  have hgA : ∀ i, oscAt i (ind01 E) ≤ gA i := by
    intro i
    by_cases hi : i ∈ A
    · simp only [gA, Set.indicator_of_mem hi]
      exact oscAt_indicator_le_one i E
    · simp only [gA, Set.indicator_of_notMem hi]
      exact (oscAt_indicator_eq_zero_of_fieldSigma A i hi E hE).symm ▸ le_refl _
  have hgB : ∀ k, oscAt k (ind01 F) ≤ gB k := by
    intro k
    by_cases hk : k ∈ B
    · simp only [gB, Set.indicator_of_mem hk]
      exact oscAt_indicator_le_one k F
    · simp only [gB, Set.indicator_of_notMem hk]
      exact (oscAt_indicator_eq_zero_of_fieldSigma B k hk F hF).symm ▸ le_refl _
  have hsum_le : ∑' (i : Plane) (k : Plane), oscAt i (ind01 E) * D i k * oscAt k (ind01 F)
      ≤ ∑' (i : Plane) (k : Plane), gA i * D i k * gB k := by
    apply ENNReal.tsum_le_tsum
    intro i
    apply ENNReal.tsum_le_tsum
    intro k
    exact mul_le_mul' (mul_le_mul' (hgA i) (le_refl (D i k))) (hgB k)
  have hsum_eq : ∑' (i : Plane) (k : Plane), gA i * D i k * gB k = Y :=
    tsum_indicator_collapse_set D A B
  have hquarter : ENNReal.ofReal (1/4 : ℝ) ≤ (1 : ℝ≥0∞) :=
    ENNReal.ofReal_le_one.mpr (by norm_num)
  have hbound : ENNReal.ofReal |covariance (ind01 E) (ind01 F) μ| ≤ Y := by
    calc ENNReal.ofReal |covariance (ind01 E) (ind01 F) μ|
        ≤ ENNReal.ofReal (1/4 : ℝ) *
            ∑' (i : Plane) (k : Plane), oscAt i (ind01 E) * D i k * oscAt k (ind01 F)
            := hfoell
      _ ≤ ENNReal.ofReal (1/4 : ℝ) * ∑' (i : Plane) (k : Plane), gA i * D i k * gB k
            := mul_le_mul_right hsum_le (ENNReal.ofReal (1/4 : ℝ))
      _ ≤ (1 : ℝ≥0∞) * ∑' (i : Plane) (k : Plane), gA i * D i k * gB k
            := mul_le_mul_left hquarter _
      _ = ∑' (i : Plane) (k : Plane), gA i * D i k * gB k := one_mul _
      _ = Y := hsum_eq
  have hwdle : ∀ b, (∑' a, ENNReal.ofReal (h.γ a b)
      * ENNReal.ofReal (Real.exp (h.lam * h.d a b))) ≤ ENNReal.ofReal h.beta :=
    ennreal_weighted_dobrushin_of_real h.γ h.γ_nonneg h.d h.lam (h.summable_weighted)
      h.weighted_dobrushin
  have hβENN : ENNReal.ofReal h.beta < 1 := ENNReal.ofReal_lt_one.mpr h.beta_lt_one
  -- Each column-tsum `∑' i:A, D i k` is finite (per-site, regardless of `B`'s size).
  have hcol_ne_top : ∀ k ∈ B, (∑' i : A, D (i : Plane) k) ≠ ⊤ := fun k hk =>
    Dsum_subset_ne_top (fun a b => ENNReal.ofReal (h.γ a b)) h.d h.lam
      h.lam_pos.le dtri dself hβENN hwdle A k (dA k) (hdA k hk)
  -- The *outer* tsum over `k ∈ B` is finite, via the caller-supplied tail bound `hStail`.
  have hcol_le : ∀ k ∈ B, (∑' i : A, D (i : Plane) k)
      ≤ (1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal (Real.exp (-(h.lam) * dA k)) := fun k hk =>
    Dsum_subset_le (fun a b => ENNReal.ofReal (h.γ a b)) h.d h.lam h.lam_pos.le
      dtri dself hβENN hwdle A k (dA k) (hdA k hk)
  have hY_le : Y ≤ (1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal S := by
    calc Y = ∑' k : B, ∑' (i : A), D (i : Plane) k := hYeq
      _ ≤ ∑' k : B,
            (1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal (Real.exp (-(h.lam) * dA k)) := by
          apply ENNReal.tsum_le_tsum
          intro k
          exact hcol_le k k.2
      _ = (1 - ENNReal.ofReal h.beta)⁻¹
            * ∑' k : B, ENNReal.ofReal (Real.exp (-(h.lam) * dA k)) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ (1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal S := mul_le_mul_right hStail _
  have hY_ne_top : Y ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by
      intro heq; rw [tsub_eq_zero_iff_le] at heq; exact absurd heq (not_le.mpr hβENN)))
      ENNReal.ofReal_ne_top) hY_le
  have hle : |covariance (ind01 E) (ind01 F) μ| ≤ Y.toReal := by
    have heq : (ENNReal.ofReal |covariance (ind01 E) (ind01 F) μ|).toReal
        = |covariance (ind01 E) (ind01 F) μ| := ENNReal.toReal_ofReal (abs_nonneg _)
    rw [← heq]
    exact ENNReal.toReal_mono hY_ne_top hbound
  exact hle

/-! ## Part 5: composition — the dependent-case finite-`B` decay bound

Feeding the bridge (Part 4) as the `hraw` of the existing bilateral bridge
`expDecay_finset_of_dobrushinContraction_follmer` (`DobrushinDecay.lean`) yields the
`alphaMixCoef ≤ |B|·(1−β)⁻¹·exp(−λ·dAB)` bound — Künsch 1982 Thm 3.2's exponential decay for the
dependent / genuinely-Gibbs case, conditional on Föllmer's eq 1.6 + a `DobrushinContraction`.

**Scope note (why this is a theorem, not an `ExpDecayMixing` instance).** The `ExpDecayMixing`
structure (`KunschDecay.lean`) requires its `le_expDecay` field for *arbitrary* `A B : Set Plane`
— including infinite `B`. Every step of the Föllmer-bridge chain (Part 4's
`tsum_indicator_collapse` / `alphaMixCoef_le_foellmer_bridge`, and the `hraw` consumed by
`expDecay_finset_of_dobrushinContraction_follmer`) is inherently finite-`B`: Föllmer's resolvent
sum `Σ_{k∈B} Dsum i k` is a `Finset.sum`, not a `tsum` over a `Set Plane`, and the `ENNReal.toReal`
conversion needs the finite-sum finiteness lemmas of `DobrushinDecay.lean`
(`Dsum_subset_ne_top`/`Dsum_subset_toReal_le`). Extending this to arbitrary (possibly infinite) `B`
would need a genuinely new argument (e.g. an exhaustion-by-finite-subsets / monotone-convergence
argument on the resolvent tsum) that no file in this codebase attempts. The iid instance
(`ExpDecayIID.lean`) does not face this obstacle because independence and
`alphaMixCoef_le_quarter` both hold for arbitrary `Set Plane` directly, with no finite-sum
detour. This matches how the mechanism is actually consumed downstream: per
`DobrushinDecay.lean`'s own scope note, the Bolthausen blocking estimate only ever needs finite,
bounded-size blocks, so a finite-`B` theorem — not a full `ExpDecayMixing` instance — is the
form this result is used in. -/

set_option maxHeartbeats 800000 in
-- reason for change: the `expDecay_finset_of_dobrushinContraction_follmer` /
-- `alphaMixCoef_le_foellmer_bridge` composition's implicit-argument unification is expensive.
/-- **The dependent-case exponential-decay bound for finite `B`** (Künsch 1982 Thm 3.2, via
Föllmer's covariance estimate). For a `DobrushinContraction` `h` on `Plane`, an arbitrary site set
`A`, a *finite* site set `B`, and a block-separation lower bound `dAB` (`dAB ≤ h.d i k` for every
`i ∈ A, k ∈ B`), Föllmer's covariance hypothesis (eq 1.6, on the Gibbs measure `μ`) forces
`alphaMixCoef (fieldSigma eval A) (fieldSigma eval ↑B) ≤ |B|·(1−h.beta)⁻¹·exp(−h.lam·dAB)` —
exactly the Künsch 1982 exponential-decay conclusion, linear in `|B|` and decaying in the block
distance `dAB`. Assembled by feeding Part 4's bridge (`alphaMixCoef_le_foellmer_bridge`, which
supplies the `hraw` shape) into the existing finite-`B` bilateral bridge
`expDecay_finset_of_dobrushinContraction_follmer`. Not an `ExpDecayMixing` instance (see the scope
note above): the `ExpDecayMixing` structure demands the bound for arbitrary (possibly infinite)
`B`, which this finite-sum mechanism does not reach. -/
theorem expDecayMixing_dependent_finite
    (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A : Set Plane) (B : Finset Plane) (dAB : ℝ)
    (hdAB : ∀ i ∈ A, ∀ k ∈ B, dAB ≤ h.d i k)
    (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]
    (hfoellmer : FoellmerCovarianceHypothesis μ
      (Dsum (fun a b => ENNReal.ofReal (h.γ a b)))) :
    @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) A) (fieldSigma (fun a ω => ω a) (↑B : Set Plane))
    ≤ (B.card : ℝ) * (1 - h.beta)⁻¹ * Real.exp (-(h.lam) * dAB) := by
  have hraw : @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) A) (fieldSigma (fun a ω => ω a) (↑B : Set Plane))
      ≤ ∑ k ∈ B, (∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal :=
    alphaMixCoef_le_foellmer_bridge h dtri dself A B dAB hdAB μ hfoellmer
  exact expDecay_finset_of_dobrushinContraction_follmer
    (Ω := ConfigSpace) (μ := μ) (fun a ω => ω a) h dtri dself A B dAB hdAB hraw

/-! ## Part 6: composition — the dependent-case *arbitrary* (possibly infinite) `B` decay bound

The `Set`-general form of Part 5, closing the M2c residual flagged by the earlier scope note:
`ExpDecayMixing`'s `le_expDecay` field demands the bound for *arbitrary* `A B : Set Plane`, and
this composition reaches that generality — *conditional on* the caller supplying a per-site
distance function `dA` and a finite tail bound `S` for `Σ'_{k:B} exp(-λ·dA k)` (`hStail`). This
certificate is genuinely new content the Föllmer/Dobrushin mechanism does not supply on its own
(see `DobrushinDecay.lean`'s scope note on `expDecay_set_of_dobrushinContraction_follmer`); for a
*discrete* `B` (e.g. a lattice embedding with a positive minimum separation), it is exactly what
`KunschDecay.expDecay_poly_summable`'s shell-counting machinery is built to discharge — a
concrete such discharge is not attempted in this file. -/

set_option maxHeartbeats 800000 in
-- reason for change: the `Set`-general bridge / bilateral-bridge composition's implicit-argument
-- unification is expensive, mirroring the finite-`B` composition above.
/-- **The dependent-case exponential-decay bound for arbitrary (possibly infinite) `B`**
(Künsch 1982 Thm 3.2, via Föllmer's covariance estimate, `Set`-general form). For a
`DobrushinContraction` `h` on `Plane`, an arbitrary site set `A`, an arbitrary (possibly
infinite) site set `B`, a per-site distance function `dA` (a valid lower bound on `d(i,k)` for
every `i ∈ A`, at each `k ∈ B`), and a finite bound `S` on the distance-weighted tail
`Σ'_{k:B} exp(-λ·dA k)` (`hStail` — the genuinely new ingredient beyond the finite-`B` case),
Föllmer's covariance hypothesis forces
`alphaMixCoef (fieldSigma eval A) (fieldSigma eval B) ≤ (1-h.beta)⁻¹ · S` — no dependence on
`B`'s cardinality at all, unlike the finite-`B` bound's `|B|`-linear form. Assembled by feeding
`alphaMixCoef_le_foellmer_bridge_set`'s `hraw` shape into the `Set`-general bilateral bridge
`expDecay_set_of_dobrushinContraction_follmer`. This *is* a genuine step toward an `ExpDecayMixing`
instance (arbitrary `A`, arbitrary `B`) — what remains is discharging `hStail` for a concrete
`dA`/`S` pair that works uniformly across all `A, B`, i.e. expressing `S` as a function of a
single block-separation distance `dBlock A B` alone (the shell-counting step). -/
theorem expDecayMixing_dependent_set
    (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A B : Set Plane) (dA : Plane → ℝ) (hdA : ∀ k ∈ B, ∀ i ∈ A, dA k ≤ h.d i k)
    (S : ℝ) (hS_nonneg : 0 ≤ S)
    (hStail : (∑' k : B, ENNReal.ofReal (Real.exp (-(h.lam) * dA k))) ≤ ENNReal.ofReal S)
    (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]
    (hfoellmer : FoellmerCovarianceHypothesis μ
      (Dsum (fun a b => ENNReal.ofReal (h.γ a b)))) :
    @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) A) (fieldSigma (fun a ω => ω a) B)
    ≤ (1 - h.beta)⁻¹ * S := by
  have hraw : @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) A) (fieldSigma (fun a ω => ω a) B)
      ≤ (∑' k : B, ∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal :=
    alphaMixCoef_le_foellmer_bridge_set h dtri dself A B dA hdA S hS_nonneg hStail μ hfoellmer
  exact expDecay_set_of_dobrushinContraction_follmer
    (Ω := ConfigSpace) (μ := μ) (fun a ω => ω a) h dtri dself A B dA hdA S hS_nonneg hStail hraw

end SteinGate
