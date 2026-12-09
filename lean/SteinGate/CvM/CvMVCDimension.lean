/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The VC-dimension of the CvM corner-indicator class

`OPEN_OBLIGATIONS.md` Obligation #11's tightness gap has resisted seven independent chaining
routes (naive per-level Bennett, `dudley`, raw Rademacher symmetrization, the vdV&W Thm 2.2.4
two-term split, and a direct application of Talagrand's γ₁+γ₂ generic chaining) — all failing
for the same structural reason: `cvmIncrement`'s worst-case magnitude never shrinks with
`cvmDist`, so any argument built around a *range*-based tail bound eventually loses to growing
net cardinality. The remaining credible route is van der Vaart & Wellner (1996) Theorem 2.5.2:
symmetrize first (already closed, `CvMSymmetrization.lean` + `CvMSymmetrizationBridge.lean`),
then chain the Rademacher sum *conditionally* using a covering-number bound that is **uniform
over every discrete probability measure** — not tied to any particular sample — which is
possible because `{cornerLe c a pt : pt}` (for each fixed corner `c`) is a genuine **VC class**
of index `d + 1` (van der Vaart & Wellner Example 2.6.1: "cells"/lower-left orthants in `ℝᵈ`).

This file establishes that VC-dimension bound, the combinatorial input the uniform-entropy
argument needs. It builds on Mathlib's own VC-dimension / Sauer–Shelah infrastructure
(`Mathlib.Combinatorics.SetFamily.Shatter`), rather than reproving Sauer–Shelah from scratch.

**What this closes.** `cornerFamily_vcDim_le`: for any finite sample `X : Fin N → (Fin d → ℝ)`
and any fixed corner `c`, the family of sets `{i | cornerLe c (X i) pt}` (ranging over
`pt : Fin d → ℝ`) has VC-dimension `≤ d`. Zero `sorry`.

**Proof idea.** Suppose a set `S` of `d + 1` indices were shattered. For each `i ∈ S`, the
witnessing point that excludes exactly `i` gives a coordinate `k(i)` at which `X i` is the
*strict* extremum (min or max, depending on `c k(i)`) among `{X j : j ∈ S}`. Since `S` has
`d + 1` elements mapping into the `d`-element type `Fin d`, pigeonhole gives `i ≠ i'` with
`k(i) = k(i')` — but then both `X i` and `X i'` would need to be the strict extremum at the
*same* coordinate, which is a direct contradiction (`X i k < X i' k` and `X i' k < X i k`
simultaneously). No measure theory or probability is used — this is a pure order-theoretic
combinatorial fact about lower-left orthants.

**Honest scope note.** This is the VC-dimension input only. The remaining steps toward closing
Obligation #11's tightness gap — deriving the uniform polynomial covering-number bound from
this VC-dimension via Sauer–Shelah, combining `2^d` corners into one class, the conditional
Dudley-chaining step applied to `radCvmProcessRel`, and the final wiring through
`cvmProcessRel_finiteSup_le_radCvmProcessRel` — are substantial further work, not yet started.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM

open Finset SteinGate
open scoped Classical

namespace SteinGate

/-- **The corner-`c`-indicator family**, restricted to a finite sample `X : Fin N → (Fin d → ℝ)`:
the family of subsets of `Fin N` pickable as `{i | cornerLe c (X i) pt}` for some `pt`. This is
the finite-sample trace of the (otherwise uncountable) class `{cvmInd (c, pt) : pt}`, exactly
the object VC-dimension theory needs. -/
noncomputable def cornerFamily {N d : ℕ} (c : Corner d) (X : Fin N → Fin d → ℝ) :
    Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powerset.filter
    (fun S => ∃ pt : Fin d → ℝ, ∀ i, i ∈ S ↔ cornerLe c (X i) pt)

/-- **The corner-`c`-indicator family has VC-dimension at most `d`.** Matches van der Vaart &
Wellner's classical computation for lower-left orthants (Example 2.6.1: VC-index `d + 1`, i.e.
max shattered set size `d`) — re-derived here directly for `cornerLe`, via Mathlib's own
`Finset.vcDim`/`Shatters` framework, rather than importing a general "cells in `ℝᵈ`" fact. -/
theorem cornerFamily_vcDim_le {N d : ℕ} [NeZero d] (c : Corner d) (X : Fin N → Fin d → ℝ) :
    (cornerFamily c X).vcDim ≤ d := by
  rw [Finset.vcDim]
  apply Finset.sup_le
  intro S hS
  simp only [mem_shatterer] at hS
  by_contra hcon
  push Not at hcon
  -- For each `i ∈ S`, the witness excluding `i` gives a coordinate `k(i)` at which `X i` is
  -- the strict extremum among `{X j : j ∈ S}`.
  have hwitness : ∀ i ∈ S, ∃ k : Fin d, ∀ j ∈ S, j ≠ i →
      (if c k then X i k < X j k else X j k < X i k) := by
    intro i hi0
    have hi := hi0
    have ht : S \ {i} ⊆ S := sdiff_subset
    obtain ⟨u, hu, heq⟩ := hS ht
    simp only [cornerFamily, mem_filter, mem_powerset] at hu
    obtain ⟨_, pt, hpt⟩ := hu
    have hnotle : ¬ (cornerLe c (X i) pt) := by
      have hnotin : i ∉ u := by
        intro hiu
        have hmem : i ∈ S ∩ u := mem_inter.mpr ⟨hi, hiu⟩
        rw [heq] at hmem
        simp at hmem
      rwa [hpt i] at hnotin
    unfold cornerLe at hnotle
    push Not at hnotle
    obtain ⟨k, hk⟩ := hnotle
    refine ⟨k, ?_⟩
    have hkdir : if c k then X i k < pt k else pt k < X i k := by
      split_ifs with hck
      · simp only [hck, ite_true, not_le] at hk; exact hk
      · simp only [hck, Bool.false_eq_true, ite_false, not_le] at hk; exact hk
    intro j hj hji
    have hmemu : j ∈ S ∩ u := by
      rw [heq]
      simp only [mem_sdiff, mem_singleton]
      exact ⟨hj, hji⟩
    have hju : j ∈ u := (mem_inter.mp hmemu).2
    have hcle : cornerLe c (X j) pt := (hpt j).mp hju
    unfold cornerLe at hcle
    have hjk := hcle k
    by_cases hck : c k
    · simp only [hck, ite_true] at hkdir hjk ⊢
      linarith
    · simp only [hck, Bool.false_eq_true, ite_false] at hkdir hjk ⊢
      linarith
  -- Pigeonhole: `d + 1` indices, `d`-element codomain ⟹ two share the same witness coordinate.
  choose k hk using hwitness
  have hcard : Fintype.card (Fin d) < S.card := by simpa using hcon
  have hmaps : Set.MapsTo (fun i => if h : i ∈ S then k i h else (0 : Fin d))
      (↑S) (↑(univ : Finset (Fin d))) := by
    intro i _; simp
  obtain ⟨i, hi, i', hi', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hcard) hmaps
  simp only [hi, hi', dite_eq_left] at heq
  have h1 := hk i hi i' hi' (Ne.symm hne)
  have h2 := hk i' hi' i hi hne
  rw [heq] at h1
  by_cases hck : c (k i' hi')
  · simp only [hck, ite_true] at h1 h2
    linarith
  · simp only [hck, Bool.false_eq_true, ite_false] at h1 h2
    linarith

end SteinGate
