/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl second term: the genuine outer-probability limit

**Continues the M4 bracket-residual chaining thread** (`GineNicklSecondTermVanishing.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`). `GineNicklSecondTermVanishing.lean` closed the algebraic and
a.e.-pointwise content of term 2's vanishing (the stopping-time construction stabilizes once a
threshold-exceedance witness is found, and its own event is a.e. eventually empty), but flagged
turning that into a genuine `outerProb → 0` *limit* statement as needing more than the a.e. fact
alone — continuity of a measure from above along a decreasing family of sets is only free when
those sets are (at least null-)measurable.

**What this file closes.** Rather than routing through `MeasurableEnvelope.lean`'s general
(and, on investigation this session, genuinely harder than expected — see the note below)
machinery for *arbitrary* non-measurable families, this file finds a sharper, more direct route:
term 2's tail event `{ω | r ≤ τ_r ω}` admits an *exact* characterization
(`stoppingTimeUpTo_ge_iff`) as "no threshold-exceedance strictly before `r`," a finite
intersection over `k ∈ [j, r)` of the single-level exceedance events. Given the natural
hypothesis that *those* single-level events are measurable (`hmeas` — completely standard in any
real instantiation, since Giné–Nickl's own oscillation `ℓ_k f` is built from a measurable
process; unlike `ell` itself, which this whole thread deliberately keeps unconstrained to match
the outer-probability generality needed for uncountable index classes), the tail event is
*honestly measurable* — a finite intersection of measurable sets — and Mathlib's ordinary
continuity-from-above (`tendsto_measure_iInter_atTop`) applies directly, no envelope machinery
needed at all. This is the resolution: the difficulty predicted in the previous file's header was
real *for an arbitrary, unconstrained oscillation process*, but term 2's specific event has an
exact finite-intersection description that sidesteps it under one mild, expected hypothesis.

**Why the pure-envelope route was investigated and set aside.** Composing per-`r` measurable
envelopes of the (0/1-valued) indicator directly runs into a genuine open step: a.e.-minimality
of `measurableEnvelope` compares against a *fixed* candidate majorant, and does not, on its own,
control how the envelope behaves as `r → ∞` relative to the underlying (possibly non-measurable)
indicator's own limit — envelopes do not automatically commute with limits over `r` the way they
do with finite max (`measurableEnvelope_max`). Closing the fully general (no measurability
anywhere) case would need a genuine "outer-probability reverse Fatou" theorem — the kind of
convergence result Hoffmann-Jørgensen's outer-expectation theory does establish in full generality,
but that is not yet built in `MeasurableEnvelope.lean` and would be a substantial addition in its
own right, not a shortcut. Given term 2's concrete shape admits the sharper direct route above
under a standard hypothesis, that deeper general theorem was not attempted here. -/
import Mathlib
import SteinGate.GineNickl.GineNicklSecondTermVanishing
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory Filter

/-- **Exact characterization of term 2's tail event**: the horizon `r` has not yet caught up to
the stopping time exactly when no level strictly before `r` (within `[j, r)`) has already
exceeded the threshold. Both directions go through `stoppingTimeUpTo_le_of_witness`/the
underlying `Nat.find` witness: a witness anywhere in `[j, r)` forces the reported stopping time
strictly below `r` (refuting `r ≤ τ_r`), and conversely, `τ_r < r` can only arise from a genuine
witness (the "not found" default is always `r + 1 > r`), and that witness necessarily lies in
`[j, r)`. -/
theorem stoppingTimeUpTo_ge_iff (ell alpha : ℕ → ℝ) (j r : ℕ) :
    r ≤ stoppingTimeUpTo ell alpha j r ↔ ∀ k ∈ Finset.Ico j r, ell k ≤ alpha k := by
  constructor
  · intro hge k hk
    simp only [Finset.mem_Ico] at hk
    by_contra hcon
    push Not at hcon
    have hle : stoppingTimeUpTo ell alpha j r ≤ k :=
      stoppingTimeUpTo_le_of_witness ell alpha hk.1 hk.2.le hcon
    omega
  · intro hall
    by_contra hcon
    push Not at hcon
    unfold stoppingTimeUpTo at hcon
    split at hcon
    · next h =>
      have hspec := Nat.find_spec h
      have hmem : Nat.find h ∈ Finset.Ico j r := by
        simp only [Finset.mem_Ico]
        exact ⟨hspec.1, hcon⟩
      have hle : ell (Nat.find h) ≤ alpha (Nat.find h) := hall _ hmem
      exact absurd hspec.2.2 (not_lt.mpr hle)
    · omega

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j : ℕ)

/-- **Term 2's tail event, in finite-intersection form.** The measurable-friendly rewriting of
`{ω | r ≤ τ_r ω}` supplied by `stoppingTimeUpTo_ge_iff`. -/
def secondTermTailEvent (r : ℕ) : Set Ω :=
  {ω | ∀ k ∈ Finset.Ico j r, ell k ω ≤ alpha k}

theorem secondTermTailEvent_eq (r : ℕ) :
    secondTermTailEvent ell alpha j r =
      {ω | r ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r} := by
  ext ω
  simp only [secondTermTailEvent, Set.mem_ofPred_eq, stoppingTimeUpTo_ge_iff]

/-- **Measurability of the tail event**, given that each single-level exceedance event is
measurable — a finite intersection of measurable sets. -/
theorem measurableSet_secondTermTailEvent (hmeas : ∀ k, Measurable (ell k)) (r : ℕ) :
    MeasurableSet (secondTermTailEvent ell alpha j r) := by
  have : secondTermTailEvent ell alpha j r =
      ⋂ k ∈ Finset.Ico j r, {ω | ell k ω ≤ alpha k} := by
    ext ω; simp [secondTermTailEvent]
  rw [this]
  exact MeasurableSet.biInter (Finset.Ico j r).countable_toSet
    (fun k _ => measurableSet_le (hmeas k) measurable_const)

/-- **Antitone**: enlarging the horizon only ever adds more constraints to the intersection. -/
theorem antitone_secondTermTailEvent : Antitone (secondTermTailEvent ell alpha j) := by
  intro r r' hrr' ω hω k hk
  simp only [Finset.mem_Ico] at hk
  exact hω k (Finset.mem_Ico.mpr ⟨hk.1, hk.2.trans_le hrr'⟩)

/-- **The tail intersection over all `r` is exactly the "no witness ever" set**, the complement
of `hfin`'s existential. -/
theorem iInter_secondTermTailEvent :
    ⋂ r, secondTermTailEvent ell alpha j r = {ω | ∀ k, j ≤ k → ell k ω ≤ alpha k} := by
  ext ω
  simp only [Set.mem_iInter, secondTermTailEvent, Set.mem_ofPred_eq, Finset.mem_Ico]
  constructor
  · intro h k hjk
    exact h (k + 1) k ⟨hjk, Nat.lt_succ_self k⟩
  · intro h r k ⟨hjk, _⟩
    exact h k hjk

/-- **The "no witness ever" set is null**, given the a.e.-finiteness hypothesis — direct
restatement of `hfin`. -/
theorem measure_iInter_secondTermTailEvent_eq_zero
    (hfin : ∀ᵐ ω ∂μ, ∃ k, j ≤ k ∧ alpha k < ell k ω) :
    μ (⋂ r, secondTermTailEvent ell alpha j r) = 0 := by
  rw [iInter_secondTermTailEvent]
  rw [ae_iff] at hfin
  convert hfin using 2
  ext ω
  push Not
  simp only [not_le]

/-- **The genuine outer-probability limit for term 2's tail event**: given the per-level
measurability hypothesis and the a.e.-finiteness hypothesis, the ordinary probability of the tail
event tends to `0` as `r → ∞` — the honest closure `GineNicklSecondTermVanishing.lean` flagged as
open , achieved via the exact finite-intersection characterization rather than general
measurable-envelope machinery. -/
theorem tendsto_measure_secondTermTailEvent
    (hmeas : ∀ k, Measurable (ell k)) (hfin : ∀ᵐ ω ∂μ, ∃ k, j ≤ k ∧ alpha k < ell k ω) :
    Tendsto (fun r => μ (secondTermTailEvent ell alpha j r)) atTop (nhds 0) := by
  have htend := tendsto_measure_iInter_atTop
    (μ := μ) (s := secondTermTailEvent ell alpha j)
    (fun r => (measurableSet_secondTermTailEvent ell alpha j hmeas r).nullMeasurableSet)
    (antitone_secondTermTailEvent ell alpha j)
    ⟨0, (measure_lt_top μ _).ne⟩
  rwa [measure_iInter_secondTermTailEvent_eq_zero μ ell alpha j hfin] at htend

/-- **Outer-probability limit for term 2's actual defining event**, `{ω | r ≤ τ_r ω}`, restated
directly in that (rather than the finite-intersection) form. -/
theorem tendsto_outerProb_secondTermEvent
    (hmeas : ∀ k, Measurable (ell k)) (hfin : ∀ᵐ ω ∂μ, ∃ k, j ≤ k ∧ alpha k < ell k ω) :
    Tendsto (fun r =>
        outerProb μ {ω | r ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r}) atTop (nhds 0) := by
  have := tendsto_measure_secondTermTailEvent μ ell alpha j hmeas hfin
  simpa only [secondTermTailEvent_eq ell alpha j, outerProb] using this

end SteinGate
