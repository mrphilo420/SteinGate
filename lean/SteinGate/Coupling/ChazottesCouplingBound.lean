/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The elementary finite maximal coupling / total-variation bound (M2c follow-up)

**Goal.** *Supply the elementary "finite alphabet" ingredient that Chazottes, Collet, Külske,
Redig (2007), "Concentration inequalities for random fields via coupling," §2.1, uses to build
their coupling matrix `D` (eqs 2–5): for two probability mass functions `P, Q : S → ℝ` on a finite
state space `S`, the maximal coupling of `P` and `Q` realizes the total-variation distance
`1 − Σₛ min(P s, Q s)`, and — the form actually consumed downstream — `|Σ P·h − Σ Q·h|` is
bounded by (twice the TV distance) times the oscillation of `h`, with no Strassen/
Kantorovich–Rubinstein machinery, no explicit joint coupling measure, and no reference to a
particular joint law: only the "subtract a reference value" zero-sum trick already used
repeatedly in this project (`FoellmerEstimate.lean`'s `dobrushinC`/`finOsc_resampleE_le`).

## What this file proves (sorry-free)

* `oscFun h` — the oscillation of `h : S → ℝ` (max over pairs `|h s − h t|`), the single-state-space
  analogue of `FoellmerEstimate.lean`'s `finOsc`.
* `tvDist P Q := (Σₛ |P s − Q s|) / 2` and `tvDist_eq_one_sub_sum_min` — the maximal-coupling
  identity `tvDist P Q = 1 − Σₛ min(P s, Q s)` for probability mass functions
  (`|a−b| = a+b−2min(a,b)` for `a, b ≥ 0`, summed and using `ΣP = ΣQ = 1`).
* `abs_sum_mul_sub_le` / `abs_sum_mul_sub_le_tvDist` — the "expectation-difference" bound
  `|Σ P·h − Σ Q·h| ≤ (Σ|P−Q|)·oscFun h = 2·tvDist(P,Q)·oscFun h`, proved directly from the
  zero-sum identity `Σ(P−Q) = 0` (no coupling measure constructed at all).

## Honest scope boundary: why the per-site *martingale-difference* bound is NOT attempted here

`ChazottesCoupling.lean` builds the martingale sequence `martExp`/`martDiff` along an enumeration
`e` of a finite index set `ι`, and the natural next target would be a per-site bound
`|martDiff p e k x g| ≤ Σ_{j>k} D_{k,j}·finOsc (e j) g` mirroring Chazottes et al.'s eq (5)
`Vᵢ(σ) ≤ (Dσ ∇g)ᵢ`.

**A naive simplification of this — `|martDiff p e k x g| ≤ finOsc (e k) g` (i.e. taking the
coupling matrix `D` to be the identity, as in the i.i.d. case) — was checked by hand before
attempting any Lean proof and found to be FALSE for a genuinely dependent `p`.** Reasoning: writing
`h(s) := avgOver p (freeSet e (k+1)) (Function.update x (e k) s) g` (the "look-ahead" conditional
expectation as a function of the value resampled at site `e k`), one has
`martDiff p e k x g = h(x (e k)) − Σₛ w(s)·h(s)` where `w(s) := ` the genuine conditional
probability of `X_{e k} = s` given `x`'s first-`k` coordinates. This is a bona fide "value minus
weighted average" difference, hence trivially bounded by `oscFun h` — but `oscFun h` itself is
**not** bounded by `finOsc (e k) g` in general: since `p` is only assumed strictly positive (no
independence, no Dobrushin/high-temperature hypothesis), conditioning on `X_{e k} = a` versus
`X_{e k} = b` can force the *later* coordinates `X_{e(k+1)}, X_{e(k+2)}, …` into arbitrarily
different distributions, so `h`'s oscillation can pick up the *full* oscillation of `g` at every
later site, not just site `e k`. (Concretely: take `p` supported on two configurations differing
at every coordinate, one selected when `X_{e k} = a`, the other when `X_{e k} = b`; then
`h(a) − h(b)` can equal `g`'s value-difference between two configurations differing everywhere,
which is bounded only by `Σ_j finOsc (e j) g`, not `finOsc (e k) g` alone.) This is exactly why
Chazottes et al. need a genuine coupling matrix `D` (built from `Pσi,a,b`, the **maximal coupling**
of the two *tail* conditional laws given `X_{e k} = a` vs. `= b`) rather than a single oscillation
term — the coupling's job is to correlate the two tail draws as much as possible so that
`D_{k,k+j}` (the probability the coupled tails still *disagree* at site `k+j`) decays, which is a
genuinely Gibbs/structural fact about `p`, not a consequence of finiteness alone.

Formalizing the *actual* coupling matrix `D` (a joint coupling of the two tail conditional laws,
maximizing agreement, then bounding `D_{k,k+j}` via the marginal TV distance of the site-`(k+j)`
laws) is a substantial further increment — essentially re-deriving `FoellmerEstimate.lean`'s
`dobrushinC`/`finOsc_resampleE_le` machinery (that file's single-site resampling analogue, itself
~150 lines) generalized to condition on an arbitrary prefix of sites rather than "all sites but
one." That generalization is **not attempted in this pass**; this file supplies only the
elementary, always-true finite-alphabet coupling/TV-distance identity that such a construction
would need as its base case, left as a clearly-flagged next increment for a future session.

**Reference.** J.-R. Chazottes, P. Collet, C. Külske, F. Redig (2007), "Concentration
inequalities for random fields via coupling," *Probab. Theory Relat. Fields* **137**, 201–225,
§2.1 (eqs 2–5).
-/
import Mathlib
import SteinGate.Coupling.ChazottesCoupling

namespace SteinGate

open scoped BigOperators

variable {S : Type*} [Fintype S] [Nonempty S]

/-! ## Oscillation of a function on a finite state space -/

/-- **The oscillation of `h : S → ℝ`**: the maximum of `|h s − h t|` over all pairs `s, t`. The
single-state-space analogue of `FoellmerEstimate.lean`'s `finOsc`. -/
noncomputable def oscFun (h : S → ℝ) : ℝ :=
  Finset.sup' (Finset.univ : Finset (S × S)) Finset.univ_nonempty (fun q => |h q.1 - h q.2|)

theorem oscFun_nonneg (h : S → ℝ) : 0 ≤ oscFun h := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  refine le_trans (abs_nonneg (h s0 - h s0)) ?_
  exact Finset.le_sup' (f := fun q : S × S => |h q.1 - h q.2|) (Finset.mem_univ (s0, s0))

/-- **`oscFun` bounds every pairwise difference.** -/
theorem abs_sub_le_oscFun (h : S → ℝ) (s t : S) : |h s - h t| ≤ oscFun h :=
  Finset.le_sup' (f := fun q : S × S => |h q.1 - h q.2|) (Finset.mem_univ (s, t))

/-! ## Total variation distance and the elementary maximal coupling identity -/

/-- **The total variation distance** between two functions `P, Q : S → ℝ`, defined as half their
`ℓ¹` distance. For probability mass functions this is the usual TV distance. -/
noncomputable def tvDist (P Q : S → ℝ) : ℝ := (∑ s : S, |P s - Q s|) / 2

omit [Nonempty S] in
theorem tvDist_nonneg (P Q : S → ℝ) : 0 ≤ tvDist P Q := by
  unfold tvDist
  have : 0 ≤ ∑ s : S, |P s - Q s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  linarith

omit [Nonempty S] in
theorem tvDist_self (P : S → ℝ) : tvDist P P = 0 := by
  unfold tvDist; simp

omit [Nonempty S] in
theorem tvDist_comm (P Q : S → ℝ) : tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [abs_sub_comm]

omit [Nonempty S] in
/-- **The elementary finite maximal coupling identity**: for two probability mass functions
`P, Q : S → ℝ`, the total variation distance equals `1 − Σₛ min(P s, Q s)` — the mass that a
maximal coupling of `P` and `Q` is forced to place off the diagonal (`Σₛ min(P s, Q s)` is exactly
the diagonal mass such a coupling realizes). Proved via the elementary identity
`|a − b| = a + b − 2·min(a,b)` for `a, b ≥ 0`, summed and normalized by `ΣP = ΣQ = 1`. No
Strassen/Kantorovich–Rubinstein machinery, and no joint coupling measure is ever constructed. -/
theorem tvDist_eq_one_sub_sum_min (P Q : S → ℝ) (_hP0 : ∀ s, 0 ≤ P s) (_hQ0 : ∀ s, 0 ≤ Q s)
    (hP1 : ∑ s : S, P s = 1) (hQ1 : ∑ s : S, Q s = 1) :
    tvDist P Q = 1 - ∑ s : S, min (P s) (Q s) := by
  have habs : ∀ s : S, |P s - Q s| = P s + Q s - 2 * min (P s) (Q s) := by
    intro s
    rcases le_total (P s) (Q s) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold tvDist
  rw [Finset.sum_congr rfl (fun s _ => habs s), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hP1, hQ1, ← Finset.mul_sum]
  ring

omit [Nonempty S] in
theorem tvDist_le_one (P Q : S → ℝ) (hP0 : ∀ s, 0 ≤ P s) (hQ0 : ∀ s, 0 ≤ Q s)
    (hP1 : ∑ s : S, P s = 1) (hQ1 : ∑ s : S, Q s = 1) : tvDist P Q ≤ 1 := by
  rw [tvDist_eq_one_sub_sum_min P Q hP0 hQ0 hP1 hQ1]
  have hsum_nonneg : 0 ≤ ∑ s : S, min (P s) (Q s) :=
    Finset.sum_nonneg fun s _ => le_min (hP0 s) (hQ0 s)
  linarith

/-! ## The expectation-difference bound consumed by concentration-inequality arguments -/

/-- **The "expectation-difference" bound**: for probability mass functions `P, Q` and any
`h : S → ℝ`, `|Σ P·h − Σ Q·h| ≤ (Σ|P−Q|)·oscFun h`. Proved directly from the zero-sum identity
`Σ(P − Q) = 0` via the "subtract a reference value" trick (the same trick used repeatedly in
`FoellmerEstimate.lean`'s `dobrushinC`/`finOsc_resampleE_le`) — no coupling measure needed. -/
theorem abs_sum_mul_sub_le (P Q h : S → ℝ) (hP1 : ∑ s : S, P s = 1) (hQ1 : ∑ s : S, Q s = 1) :
    |∑ s : S, P s * h s - ∑ s : S, Q s * h s| ≤ (∑ s : S, |P s - Q s|) * oscFun h := by
  obtain ⟨t0⟩ := (inferInstance : Nonempty S)
  have hzero : ∑ s : S, (P s - Q s) = 0 := by
    rw [Finset.sum_sub_distrib, hP1, hQ1, sub_self]
  have hexpand : ∑ s : S, P s * h s - ∑ s : S, Q s * h s
      = ∑ s : S, (P s - Q s) * (h s - h t0) := by
    have step : ∀ s : S, (P s - Q s) * (h s - h t0)
        = P s * h s - Q s * h s - (P s - Q s) * h t0 := fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => step s), Finset.sum_sub_distrib, ← Finset.sum_mul, hzero,
      zero_mul, sub_zero, Finset.sum_sub_distrib]
  rw [hexpand]
  calc |∑ s : S, (P s - Q s) * (h s - h t0)|
      ≤ ∑ s : S, |(P s - Q s) * (h s - h t0)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : S, |P s - Q s| * |h s - h t0| := by
        exact Finset.sum_congr rfl fun s _ => abs_mul _ _
    _ ≤ ∑ s : S, |P s - Q s| * oscFun h :=
        Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (abs_sub_le_oscFun h s t0) (abs_nonneg _)
    _ = (∑ s : S, |P s - Q s|) * oscFun h := by rw [Finset.sum_mul]

/-- **The expectation-difference bound, in terms of `tvDist`.** The form directly analogous to
Chazottes et al.'s use of the maximal coupling: `|Σ P·h − Σ Q·h| ≤ 2·tvDist(P,Q)·oscFun h`. -/
theorem abs_sum_mul_sub_le_tvDist (P Q h : S → ℝ) (hP1 : ∑ s : S, P s = 1)
    (hQ1 : ∑ s : S, Q s = 1) :
    |∑ s : S, P s * h s - ∑ s : S, Q s * h s| ≤ 2 * tvDist P Q * oscFun h := by
  have hb := abs_sum_mul_sub_le P Q h hP1 hQ1
  have heq : 2 * tvDist P Q = ∑ s : S, |P s - Q s| := by unfold tvDist; ring
  rw [heq]; exact hb

end SteinGate
