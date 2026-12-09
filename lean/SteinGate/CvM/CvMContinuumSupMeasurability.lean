/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The continuum supremum of `cvmProcessRel` equals its rational-point supremum

`OPEN_OBLIGATIONS.md` Obligation #11's continuum-lifting step needs `ω ↦ sup_{j : CvMIndex
d} cvmProcessRel l0 n j ω` to be **measurable** — a genuine obstruction, since `CvMIndex d`
is uncountable and `cvmProcessRel` is not sample-continuous in `j` (it is a step process
built from corner indicators, so the external `SltDudley.lean` continuity-based
supremum-measurability reduction does not apply — see `CvMRationalMatch.lean`'s header).

This is the "minimal first Lean lemma" identified by the `/deep-research` +
`hypothesis-generation` pass recorded in `OPEN_OBLIGATIONS.md` (also
`reasoning_traces/tightness_research_overview.md`): van der Vaart & Wellner's Example
2.3.4 names exactly this class ("indicators of cells / lower-left orthants") as
**pointwise-measurable**, with countable dense subset the rational-coordinate corners — so
the continuum supremum equals a **countable** supremum, hence measurable, with no
continuity hypothesis at all.

**The proof is two inequalities, both already essentially available.** `≥` is trivial:
every rational-coordinate point is itself a continuum point, so its value never exceeds the
continuum supremum. `≤` is `CvMRationalApprox.lean::cvmProcessRel_le_of_ratPoint_le`,
applied with `M` taken to be the rational supremum itself: since that bound holds at every
rational point by definition of supremum, it lifts to hold at every continuum point, hence
bounds the continuum supremum too.
-/
import Mathlib
import SteinGate.CvM.CvMRationalApprox

open SteinGate

namespace SteinGate

open Set

/-! ## Boundedness of both suprema, needed for `ciSup` machinery -/

theorem cvmProcessRel_pt_bddAbove {d n : ℕ} (l0 : CvMIndex d) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) :
    BddAbove (Set.range (fun pt : Fin d → Icc (0:ℝ) 1 => cvmProcessRel l0 n (c, pt) ω)) :=
  ⟨2 * (n : ℝ).sqrt, by rintro _ ⟨pt, rfl⟩; exact (cvmProcessRel_bounded l0 n (c, pt) ω).2⟩

theorem cvmProcessRel_rat_bddAbove {d n : ℕ} (l0 : CvMIndex d) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) :
    BddAbove (Set.range (fun q : {q : Fin d → ℚ // ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1} =>
      cvmProcessRel l0 n (c, ratPoint q.1 q.2) ω)) :=
  ⟨2 * (n : ℝ).sqrt, by rintro _ ⟨q, rfl⟩; exact (cvmProcessRel_bounded l0 n (c, ratPoint q.1 q.2) ω).2⟩

/-! ## The continuum-vs-rational supremum equality, fixed corner -/

/-- **The measurability crux.** For fixed base point `l0` and fixed corner `c`, the
supremum of `cvmProcessRel l0 n (c, ·) ω` over the *continuum* of thresholds `pt : Fin d →
Icc (0:ℝ) 1` equals its supremum over the *countable* set of rational-coordinate
thresholds. The RHS is a countable supremum of measurable functions of `ω`, hence
measurable — resolving the continuum-sup measurability obstruction with no continuity
hypothesis, via van der Vaart & Wellner's pointwise-measurable-class mechanism
(Example 2.3.4) rather than `SltDudley.lean`'s continuity-based reduction. -/
theorem cvmProcessRel_continuumSup_eq_ratSup {d n : ℕ} (l0 : CvMIndex d) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Icc (0:ℝ) 1) :
    ⨆ pt : Fin d → Icc (0:ℝ) 1, cvmProcessRel l0 n (c, pt) ω
      = ⨆ q : {q : Fin d → ℚ // ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1},
          cvmProcessRel l0 n (c, ratPoint q.1 q.2) ω := by
  haveI : Nonempty {q : Fin d → ℚ // ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1} :=
    ⟨⟨fun _ => 0, fun k => by norm_num⟩⟩
  apply le_antisymm
  · -- `≤`: every continuum value is bounded by the rational supremum, via the existing
    -- rational-lifting lemma applied with `M := ` the rational supremum.
    apply ciSup_le
    intro pt
    apply cvmProcessRel_le_of_ratPoint_le l0 c pt ω hω
    intro q hq
    exact le_ciSup (cvmProcessRel_rat_bddAbove l0 c ω) ⟨q, hq⟩
  · -- `≥`: every rational point is itself a continuum point.
    apply ciSup_le
    intro q
    exact le_ciSup (cvmProcessRel_pt_bddAbove l0 c ω) (ratPoint q.1 q.2)

/-! ## The full-index-set corollary: `Corner d` is finite, so it composes for free -/

/-- **The full continuum-vs-rational supremum equality**, over all of `CvMIndex d` (both
the finitely many corners and the continuum of thresholds within each). Combines the
per-corner equality with the fact that `Corner d` is a finite type, so the sup over
`CvMIndex d = Corner d × (Fin d → Icc (0:ℝ) 1)` decomposes as a finite sup of per-corner
sups. -/
theorem cvmProcessRel_continuumSup_eq_ratSup_full {d n : ℕ} (l0 : CvMIndex d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Icc (0:ℝ) 1) :
    ⨆ j : CvMIndex d, cvmProcessRel l0 n j ω
      = ⨆ c : Corner d, ⨆ q : {q : Fin d → ℚ // ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1},
          cvmProcessRel l0 n (c, ratPoint q.1 q.2) ω := by
  have hbdd : BddAbove (Set.range (fun j : Corner d × (Fin d → Icc (0:ℝ) 1) =>
      cvmProcessRel l0 n j ω)) :=
    ⟨2 * (n : ℝ).sqrt, by rintro _ ⟨j, rfl⟩; exact (cvmProcessRel_bounded l0 n j ω).2⟩
  have hstep : ⨆ j : CvMIndex d, cvmProcessRel l0 n j ω
      = ⨆ c : Corner d, ⨆ pt : Fin d → Icc (0:ℝ) 1, cvmProcessRel l0 n (c, pt) ω :=
    ciSup_prod hbdd
  rw [hstep]
  congr 1
  funext c
  exact cvmProcessRel_continuumSup_eq_ratSup l0 c ω hω

/-! ## Measurability of the continuum supremum -/

/-- **The continuum supremum `ω ↦ sup_{j : CvMIndex d} cvmProcessRel l0 n j ω` is
measurable** — the payoff of `cvmProcessRel_continuumSup_eq_ratSup_full`: rewritten as the
rational-point supremum, it is a *countable* (finitely-many-corners × countably-many-
rationals) supremum of measurable functions of `ω`, hence measurable by
`Measurable.iSup`/`Measurable.biSup`, with no continuity hypothesis anywhere. This resolves
the continuum-sup measurability obstruction `CvMChainingAssembly.lean`'s header names as a
large undertaking if approached via `SltDudley.lean`'s continuity-based route. -/
theorem cvmProcessRel_continuumSup_measurable {d n : ℕ} (l0 : CvMIndex d)
    (hω : ∀ ω : Fin n → (Fin d → ℝ), ∀ i k, ω i k ∈ Icc (0:ℝ) 1) :
    Measurable (fun ω : Fin n → (Fin d → ℝ) => ⨆ j : CvMIndex d, cvmProcessRel l0 n j ω) := by
  have heq : (fun ω : Fin n → (Fin d → ℝ) => ⨆ j : CvMIndex d, cvmProcessRel l0 n j ω)
      = (fun ω => ⨆ c : Corner d, ⨆ q : {q : Fin d → ℚ // ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1},
          cvmProcessRel l0 n (c, ratPoint q.1 q.2) ω) := by
    funext ω
    exact cvmProcessRel_continuumSup_eq_ratSup_full l0 ω (hω ω)
  rw [heq]
  exact Measurable.iSup (fun c => Measurable.iSup
    (fun q => cvmProcessRel_meas l0 n (c, ratPoint q.1 q.2)))

end SteinGate
