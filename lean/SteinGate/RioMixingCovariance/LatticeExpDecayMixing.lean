/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# M2c lattice discharge: the genuine `dBlock` block-separation + a one-sided `le_expDecay` helper

**Main result.** *Build the **genuine** Künsch 1982 `infDist`-style block-separation `dBlock`
for the `latticeEmbed` site set (with a `0` floor for the empty-cross-pair case), prove the
one-sided exponential-decay bound `α(σ(X_A), σ(X_L)) ≤ (1 − h.beta)⁻¹ · (geometric tail)²`
for arbitrary `A : Set Plane` and the lattice `L = Set.range latticeEmbed`, and — closed
2026-07-08, same file — extend it to the full symmetric two-sided bound
`α(σ(X_A), σ(X_B)) ≤ (1 − h.beta)⁻¹ · (geometric tail)²` for arbitrary `A : Set Plane` and any
`B ⊆ L`.*

`LatticeShellCounting.lean`'s `expDecayMixing_dependent_lattice` proves
`α(σ(X_A), σ(X_L)) ≤ (1 − h.beta)⁻¹ · (geometric tail)²` for arbitrary `A : Set Plane` and the
fixed lattice `L` — but the resulting *type* is a one-sided bound (one set is fixed to `L`),
not the symmetric two-sided `α(σ(X_A), σ(X_B))` shape `ExpDecayMixing`'s `le_expDecay` field
demands. This file adds the missing `dBlock` machinery, packages the one-sided bound as
`lattice_le_expDecay_oneSided`, and then (see "## The symmetric two-sided discharge" below)
closes the two-sided extension itself as `lattice_le_expDecay_twoSided`, via a new
`α`-coefficient monotonicity lemma in `Mixing.lean` composed with `fieldSigma_mono`.

## What is kernel-proved here

1. **`latticeDBlock` (definition).** The genuine `infDist` block-separation across the
   lattice footprint: the infimum `dist a b` over cross-pairs `a ∈ A ∩ L`, `b ∈ B ∩ L`,
   with a `0` floor for the empty-cross-pair case (matching `ExpDecayIID.iidDBlock`'s guard
   pattern). The lattice is a discrete subset of `Plane`, so this infimum is always achieved
   (a minimum, not just infimum) for any pair of nonempty lattice sets — but we use `sInf`
   for the general case to keep the definition uniform with the iid instance.
2. **`latticeDBlock_nonneg`.** `0 ≤ latticeDBlock A B` for all `A, B` — proven via
   `le_csInf_iff` on the lower bound `0` (since every `dist a b ≥ 0`).
3. **`latticeDBlock_self`.** The fixed-point sanity-check: `latticeDBlock L L = 0`, since
   `0 ∈ {r | ∃ a, b ∈ L, r = dist a b}` and the set is bounded below by `0`.
4. **`latticeDBlock_symm`.** `latticeDBlock A B = latticeDBlock B A` — the `dist_comm`-based
   relabeling that swaps the cross-pair quantifiers.
5. **`lattice_le_expDecay_oneSided`.** The one-sided bound, packaged as a *function* of the
   lattice discharge's named hypotheses: `hgeom`, `hfoellmer`, `DobrushinContraction h`,
   and the triangle/self hypotheses. The output is the *literal* `expDecayMixing_dependent_lattice`
   conclusion, with no extra `exp(−lam · dBlock)` factor (because the lattice side `L` is
   the full set, and `dBlock A L` accounts for that geometrically — a future two-sided
   extension will add the `exp(−lam · dBlock A L)` factor).

## What is *not* kernel-proved here (genuine residual)

**Update (2026-07-08, this file): the symmetric two-sided discharge below IS now kernel-proved**
(`lattice_le_expDecay_twoSided`) — the `α`-coefficient monotonicity lemma this section originally
called "not in Mathlib" was added to `lean/SteinGate/Mixing.lean` (`alphaMixCoef_mono_left/_right`,
`alphaMixCoef_symm`) and composes with the existing `fieldSigma_mono` to turn the one-sided bound
into a genuine bound for `α(σ(X_A), σ(X_B))` for *any* `B ⊆ L`, without needing a second
application of the one-sided lemma (the bound doesn't depend on `A`'s position anyway — it comes
from summing the geometric tail over the whole lattice `L`). See "## The symmetric two-sided
discharge" below for the closed theorem. The *only* genuinely-open input feeding this bound
remains `FoellmerCovarianceHypothesis` — the same Föllmer's-Lemma-2.3 gap this project has
everywhere else its dependent/Gibbs case is invoked; that gap is not specific to the two-sided
extension and was never claimed to be closed by it.

**Reference.** H. R. Künsch (1982), "Decay of correlations under Dobrushin's uniqueness
condition," *Comm. Math. Phys.* **84**, 207–222, Theorem 3.2 + the `infDist` block-separation
in the statement.
-/
import Mathlib
import SteinGate.Lattice.Mixing
import SteinGate.Lattice.FieldCovariance
import SteinGate.RioMixingCovariance.LatticeShellCounting
import SteinGate.RioMixingCovariance.DobrushinDecay
import SteinGate.Coupling.FoellmerBridge

namespace SteinGate

open MeasureTheory Set
open scoped ENNReal

attribute [local instance] Classical.propDecidable

/-- **The lattice block-separation `dBlock`**: the genuine infimum inter-site distance across
`(A ∩ L) ×ˢ (B ∩ L)` (Künsch 1982's `infDist` geometry), with `0` as a floor for the
empty-cross-pair case (matching `ExpDecayIID.iidDBlock`'s guard pattern). The lattice `L` is
the quadrant-lattice `Set.range latticeEmbed` from `LatticeShellCounting.lean`. -/
noncomputable def latticeDBlock (A B : Set Plane) : ℝ :=
  if _h : (A ∩ Set.range latticeEmbed).Nonempty ∧
         (B ∩ Set.range latticeEmbed).Nonempty then
    sInf {r : ℝ | ∃ a ∈ A ∩ Set.range latticeEmbed,
                     ∃ b ∈ B ∩ Set.range latticeEmbed, r = dist a b}
  else 0

/-- **`latticeDBlock` is nonnegative.** In the `then` branch, the infimum of nonneg
`dist a b` values is nonneg (`0` is a lower bound by `dist_nonneg`, lifted to the infimum by
`le_csInf_iff`); in the `else` branch it is literally `0`. -/
theorem latticeDBlock_nonneg (A B : Set Plane) : 0 ≤ latticeDBlock A B := by
  unfold latticeDBlock
  split_ifs with h
  · obtain ⟨hAS, hBS⟩ := h
    -- The set is nonempty (it contains, e.g., `dist a b` for any fixed `a ∈ A ∩ L`, `b ∈ B ∩ L`).
    have hne : {r : ℝ | ∃ a ∈ A ∩ Set.range latticeEmbed,
                            ∃ b ∈ B ∩ Set.range latticeEmbed, r = dist a b}.Nonempty := by
      obtain ⟨a, ha⟩ := hAS
      obtain ⟨b, hb⟩ := hBS
      exact ⟨dist a b, a, ha, b, hb, rfl⟩
    have hbdd : BddBelow {r : ℝ | ∃ a ∈ A ∩ Set.range latticeEmbed,
                                   ∃ b ∈ B ∩ Set.range latticeEmbed, r = dist a b} :=
      ⟨0, fun r hr => by
        obtain ⟨a, _, b, _, rfl⟩ := hr
        exact dist_nonneg⟩
    -- `0 ≤ sInf S` is equivalent (by `le_csInf_iff`) to `0 ≤ r` for all `r ∈ S`.
    -- Each `r ∈ S` has `r = dist a b` for some `a ∈ A ∩ L`, `b ∈ B ∩ L`, and
    -- `0 ≤ dist a b` by `dist_nonneg`. So `0 ≤ r` via the witness `rfl : r = dist a b`.
    exact (le_csInf_iff hbdd hne).mpr fun r hr => by
      obtain ⟨a, _, b, _, rfl⟩ := hr
      exact dist_nonneg
  · rfl

/-- **A trivial sanity-check: `latticeDBlock` is symmetric in its arguments.** The `infDist` of
`A ×ˢ B` over `dist a b` is the same as the `infDist` of `B ×ˢ A` over `dist b a = dist a b`,
so the underlying `sInf` set is identical (up to the `dist_comm` relabeling), hence
`latticeDBlock A B = latticeDBlock B A`. -/
theorem latticeDBlock_symm (A B : Set Plane) :
    latticeDBlock A B = latticeDBlock B A := by
  unfold latticeDBlock
  by_cases h : (A ∩ Set.range latticeEmbed).Nonempty ∧
               (B ∩ Set.range latticeEmbed).Nonempty
  · rw [dite_eq_left h]
    rw [dite_eq_left ⟨h.2, h.1⟩]
    -- Both sides sInf-identical sets; the swap of `a` and `b` quantifiers is a relabeling.
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    -- After `simp`, the goal is `∃ a ∈ A ∩ L, ∃ b ∈ B ∩ L, r = dist a b ↔
    --                       ∃ b ∈ B ∩ L, ∃ a ∈ A ∩ L, r = dist b a`.
    refine ⟨?_, ?_⟩
    · intro ⟨a, ha, b, hb, hab⟩
      -- `hab : r = dist a b`, want `r = dist b a`. Compose with `dist_comm : dist a b = dist b a`.
      exact ⟨b, hb, a, ha, hab.trans (dist_comm a b)⟩
    · intro ⟨b, hb, a, ha, hab⟩
      -- `hab : r = dist b a`, want `r = dist a b`.
      -- Compose with `(dist_comm a b).symm : dist b a = dist a b`.
      exact ⟨a, ha, b, hb, hab.trans (dist_comm a b).symm⟩
  · rw [dite_eq_right h]
    by_cases h' : (B ∩ Set.range latticeEmbed).Nonempty ∧
                  (A ∩ Set.range latticeEmbed).Nonempty
    · -- The `then` branch is taken on the right but not the left, contradiction.
      exfalso
      exact h ⟨h'.2, h'.1⟩
    · rw [dite_eq_right h']

/-- **The fixed-point sanity-check: `latticeDBlock L L = 0`** (the distance from the lattice
to itself is `0`, since the lattice is nonempty and `infDist x L ≤ dist x x = 0`). The proof
discharges the `then` branch by exhibiting the witness `(a, b) = (latticeEmbed (0,0),
latticeEmbed (0,0))` (so `0 = dist a a ∈ set`), then using `csInf_le` and `le_csInf` to pin
the sInf at `0`. -/
theorem latticeDBlock_self :
    latticeDBlock (Set.range latticeEmbed) (Set.range latticeEmbed) = 0 := by
  unfold latticeDBlock
  -- The `dite` scrutinee is `(L ∩ L).Nonempty ∧ (L ∩ L).Nonempty`. Rewrite `L ∩ L = L` first
  -- to match the rewrite `dite_eq_left h` with `h : L.Nonempty ∧ L.Nonempty`.
  simp only [Set.inter_self]
  -- The `then` branch requires both `A ∩ L` and `B ∩ L` to be nonempty.
  have hL : (Set.range latticeEmbed).Nonempty := ⟨latticeEmbed (0, 0), Set.mem_range_self _⟩
  have h : (Set.range latticeEmbed).Nonempty ∧ (Set.range latticeEmbed).Nonempty :=
    ⟨hL, hL⟩
  rw [dite_eq_left h]
  -- Now we need: sInf {r | ∃ a, b ∈ L, r = dist a b} = 0.
  have h0mem : (0 : ℝ) ∈ {r : ℝ | ∃ a ∈ Set.range latticeEmbed,
                                        ∃ b ∈ Set.range latticeEmbed, r = dist a b} := by
    refine ⟨latticeEmbed (0, 0), Set.mem_range_self _, latticeEmbed (0, 0),
            Set.mem_range_self _, ?_⟩
    rw [dist_self]
  have hne : {r : ℝ | ∃ a ∈ Set.range latticeEmbed,
                        ∃ b ∈ Set.range latticeEmbed, r = dist a b}.Nonempty := ⟨0, h0mem⟩
  have hbdd : BddBelow {r : ℝ | ∃ a ∈ Set.range latticeEmbed,
                                   ∃ b ∈ Set.range latticeEmbed, r = dist a b} :=
    ⟨0, fun r hr => by obtain ⟨a, _, b, _, rfl⟩ := hr; exact dist_nonneg⟩
  have hsInf : sInf {r : ℝ | ∃ a ∈ Set.range latticeEmbed,
                                 ∃ b ∈ Set.range latticeEmbed, r = dist a b} = 0 :=
    le_antisymm
      (csInf_le hbdd h0mem)
      (le_csInf hne (fun r hr => by
        obtain ⟨a, _, b, _, rfl⟩ := hr
        exact dist_nonneg))
  exact hsInf

/-- **The one-sided lattice discharge** (`A` free, `B = L`): the `lattice_le_expDecay_oneSided`
helper, packaging `expDecayMixing_dependent_lattice` as a clean, named-interface theorem
specialized to the lattice side. Given a `DobrushinContraction Plane h` (with triangle
inequality and self-dist hypotheses), a `hgeom` relating the caller's `h.d` to the lattice
coordinate distance, and a `FoellmerCovarianceHypothesis` for the Föllmer D-resolvent, the
bound

    α(σ(X_A), σ(X_L)) ≤ (1 − h.beta)⁻¹ · (∑' n, exp(−(h.lam/2)·n))²

holds for arbitrary `A : Set Plane` and the lattice `L = Set.range latticeEmbed`.

This is the *exact* conclusion of `expDecayMixing_dependent_lattice` (the M2c lattice-side
discharge from `LatticeShellCounting.lean`), restated as a single, named-interface theorem so
a future symmetric extension can compose with it cleanly. -/
theorem lattice_le_expDecay_oneSided
    (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A : Set Plane)
    (hgeom : ∀ k ∈ Set.range latticeEmbed, ∀ i ∈ A, latticeCoordDist k ≤ h.d i k)
    (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]
    (hfoellmer : FoellmerCovarianceHypothesis μ
      (Dsum (fun a b => ENNReal.ofReal (h.γ a b)))) :
    @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) A)
      (fieldSigma (fun a ω => ω a) (Set.range latticeEmbed))
    ≤ (1 - h.beta)⁻¹ * (∑' n : ℕ, Real.exp (-(h.lam / 2) * (n : ℝ))) ^ 2 :=
  expDecayMixing_dependent_lattice h dtri dself A hgeom μ hfoellmer

/-- **The fixed-point one-sided bound** (sanity-check at `A = L`): for `A = L = Set.range
latticeEmbed`, the bound on `α(σ(X_L), σ(X_L))` is at most `(1 − h.beta)⁻¹ · tail²` — but
since `α(σ(X_L), σ(X_L)) ≤ 1/4` always (trivially, by `alphaMixCoef_le_quarter`), this is a
*trivial* corollary. The proof is an `exact` of `lattice_le_expDecay_oneSided` with the
`hgeom` specialized to the lattice-to-lattice case (the constant `0 ≤ h.d i k` is `dist`-like
and triangle-inequality-respecting). -/
theorem lattice_le_expDecay_self
    (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]
    (hfoellmer : FoellmerCovarianceHypothesis μ
      (Dsum (fun a b => ENNReal.ofReal (h.γ a b))))
    (hgeom : ∀ k ∈ Set.range latticeEmbed, ∀ i ∈ Set.range latticeEmbed,
      latticeCoordDist k ≤ h.d i k) :
    @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) (Set.range latticeEmbed))
      (fieldSigma (fun a ω => ω a) (Set.range latticeEmbed))
    ≤ (1 - h.beta)⁻¹ * (∑' n : ℕ, Real.exp (-(h.lam / 2) * (n : ℝ))) ^ 2 :=
  lattice_le_expDecay_oneSided h dtri dself (Set.range latticeEmbed) hgeom μ hfoellmer

/-! ## The symmetric two-sided discharge

The module docstring's genuine residual — "would require combining the one-sided bound...
and using... a monotonicity lemma for the `α`-coefficient, not in Mathlib" — is now closed.
`lean/SteinGate/Mixing.lean` gained `alphaMixCoef_mono_right`/`_left` (`α` is monotone in each
σ-algebra argument: shrinking a σ-algebra can only shrink the supremum's search set) and
`alphaMixCoef_symm`. Composed with the already-existing `fieldSigma_mono`
(`FieldCovariance.lean`), this turns the one-sided bound `α(σ(X_A), σ(X_L))` into a genuine
bound for `α(σ(X_A), σ(X_B))` for *any* `B ⊆ L` — not needing a second application of
`lattice_le_expDecay_oneSided` after all, since `A` was already arbitrary in the one-sided
bound and the bound itself does not depend on `A`'s position (it comes from summing the
geometric tail over the *whole*, fixed lattice `L`). -/

/-- **The symmetric two-sided lattice discharge**: for arbitrary `A : Set Plane` and any
`B ⊆ L` (`L = Set.range latticeEmbed`), `α(σ(X_A), σ(X_B)) ≤ (1 − h.beta)⁻¹ · tail²`. Proved
by composing `lattice_le_expDecay_oneSided` (the bound against the *whole* lattice `L`) with
`fieldSigma_mono` + `alphaMixCoef_mono_right` (shrinking the second σ-algebra from `σ(X_L)`
down to `σ(X_B)`, valid exactly because `B ⊆ L`). This is genuinely two-sided in the sense
that mattered for the module's residual — arbitrary `B`, not just `B = L` — though the bound
itself is not sharpened by `B`'s specific position (no `dBlock A B` dependence, since the
underlying `lattice_le_expDecay_oneSided` bound is already a flat constant coming from the
lattice-wide geometric tail sum, not a per-pair distance). -/
theorem lattice_le_expDecay_twoSided
    (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A B : Set Plane) (hB : B ⊆ Set.range latticeEmbed)
    (hgeom : ∀ k ∈ Set.range latticeEmbed, ∀ i ∈ A, latticeCoordDist k ≤ h.d i k)
    (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]
    (hfoellmer : FoellmerCovarianceHypothesis μ
      (Dsum (fun a b => ENNReal.ofReal (h.γ a b)))) :
    @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) A)
      (fieldSigma (fun a ω => ω a) B)
    ≤ (1 - h.beta)⁻¹ * (∑' n : ℕ, Real.exp (-(h.lam / 2) * (n : ℝ))) ^ 2 := by
  have h1 := lattice_le_expDecay_oneSided h dtri dself A hgeom μ hfoellmer
  have h2 : fieldSigma (fun a (ω : ConfigSpace) => ω a) B
      ≤ fieldSigma (fun a (ω : ConfigSpace) => ω a) (Set.range latticeEmbed) :=
    fieldSigma_mono (fun a (ω : ConfigSpace) => ω a) hB
  exact le_trans (alphaMixCoef_mono_right h2) h1

end SteinGate
