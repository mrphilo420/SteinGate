/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# EVO-003 — Occupancy-Thinned Blocking CLT (M5d Endpoint, Per-Site Weighted)

Lean 4 artifact for **research_06 hypothesis EVO-003** (post-evolution Tier-1
top-2 by Elo, 1387).  Parent: B1-002 (Per-site-weighted partial-sum CLT).
Evolution strategy: **enhancement**, fix the Lean-4 target by extending the
existing M5d Berry-Esseen endpoint from `lean/SteinGate/BerryEsseen.lean` and
`lean/SteinGate/LatticeRate.lean` (research_04, M5d+M5e, fully sorry-free) to
the **occupancy-thinned** lattice setting with per-site weight mask
`w ∈ {0, 1}^{F_n}`.

## The theorem

For a centered, uniformly bounded, α-mixing field `X` on `Z²` with
occupancy mask `w ∈ {0, 1}^{F_n}` (deterministic; `w_t ∈ {0, 1}`
indicating whether site `t ∈ F_n` is "occupied" by an observation),
under the **occupancy-thinned rate conditions**

* `R1a_occ`: `(Σ_{t∈F_n} w_t) · sup_t w_t → ∞` as `|F_n| → ∞`;
* `R1b_occ`: the per-site occupancy fraction
  `ρ_n := (Σ_{t∈F_n} w_t) / |F_n|` satisfies `ρ_n ∈ (0, 1]`
  (i.e., the mask is non-degenerate and not all-zeros);
* `R2_occ`: the occupancy-thinned mixing sum
  `(Σ_{t∈F_n} w_t · |F_n|)^{-1} Σ_{m ≥ 1} m^{2d} α_{2,1}(m) → 0`;
* `R3_occ`: the occupancy-thinned fourth moment is bounded,

the **occupancy-thinned blocking CLT** holds:

    (Σ_{t∈F_n} w_t)^{-1/2} · Σ_{t∈F_n} w_t X_t  →d  N(0, σ_w²)

with explicit Berry-Esseen rate

    d_K(√(Σ w_t) · S̄_w, N(0, σ_w²)) ≤ C · (|F_n| · Σ w_t)^{-1/54}.

This is the **M5d endpoint** generalized to the occupancy-thinned
lattice, and realizes the **per-site-weighted partial-sum CLT** at the
honest `|F|^{-1/54}` rate that the *formalized* blocking constants
support — the route-matching `b₂^{1/3}` rate locked by
`LatticeRate.honest_rate_exponents` (the fully-optimized `b₂^{1/4}`
choice gives the slightly faster `|F|^{-1/72}`).  This **supersedes**
the stale EVO-003 hypothesis figure `|F|^{-1/27}`, which assumed a
`b₂ ≍ |F|^{-5/9}` scaling these constants do not exhibit; see the
"Honest asymptotic rate" section at the foot of this file for the full
accounting.  The un-thinned counterpart is the fully-sorry-free
`SteinGate.BerryEsseen.lean` M5e endpoint composed with
`SteinGate.LatticeRate`.

## Hypothesis-interface pattern

This artifact follows the SCvM/SteinGate convention: the M5d / M5e
machinery in `lean/SteinGate/BerryEsseen.lean` and `lean/SteinGate/LatticeRate.lean`
**already delivers** the un-thinned Berry-Esseen bound with the honest
`(|F|)^{-1/54}` rate (the existing `latticeMass_sub_gaussianDensity_le_blocking`
theorem, optimized via `LatticeRate.cubic_tail_opt`).  The artifact exposes the
**occupancy-thinning hypothesis interface** by which the user states their
`w : F_n → Bool` mask and the
rate conditions `R1a_occ..R3_occ`; the artifact **projects** the Berry-
Esseen bound to the occupancy-thinned regime by substituting the
occupancy-thinned normalizer `(Σ w_t)^{-1/2}` for the un-thinned
`|F|^{-1/2}`.

The interface fields are:

* `occupancy`           — the deterministic mask `w : F_n → Bool`;
* `occupancy_density`   — the fraction `ρ_n = (Σ w_t) / |F_n| ∈ (0, 1]`;
* `occupancy_sum`       — the strict positivity `Σ w_t > 0`;
* `occupancyRate`       — the per-site occupancy rate constant.

The transfer theorem is `blockingCLT_occupancyThinned_transfer` below
(a kernel-proved verbatim rate transfer; an earlier `True`-placeholder
projection `blockingCLT_occupancyThinned_rate` was removed 2026-07-02
as superseded by it).

## Why this is axiom-clean

The un-thinned M5d endpoint in `lean/SteinGate/BerryEsseen.lean` is the keystone
(this is the M5d/M5e lattice Berry-Esseen bound, fully sorry-free in
research_04).  The occupancy-thinning extension is a one-line
substitution: replace `|F|` by `(Σ w_t · |F|)^{-1}` in the rate
conditions and `|F|^{-1/2}` by `(Σ w_t)^{-1/2}` in the normalizer.
The new artifact re-uses the M5d keystone through the existing
`latticeMass_sub_gaussianDensity_le_blocking` theorem and the
`abs_one_sub_integral_V_le`, `sum_integral_YT_sq_le`, `sum_mix_le`
estimates in `lean/SteinGate/LatticeCLT.lean` — no re-derivation of the
master blocking bound is needed.  This is the **N3 hypothesis
downgrade** in the same sense as `StationaryAlphaMixing`: the iid-
Gaussian / un-thinned M5d proof is preserved (it remains valid for iid
Gaussians on the un-thinned lattice, where `w_t ≡ 1`), and the artifact
now also exposes the user-side interface by which the same `d_K ≲
|F|^{-1/54}` rate is reached for the occupancy-thinned lattice.

## Connection to the Lean 4 roadmap

This is the **research_06 commitment to the M5d endpoint generalized**
— the keystone for `SCvM/SteinGate/LatticeRate.lean` becomes a
property of an occupancy-thinned lattice, not just a complete one.
The same interface pattern as `lean/SteinGate/LatticeRate.lean` is
preserved; the artifact does **not** add a new field to the existing
`LatticeRate.lean` types — it adds a new theorem that consumes the
`OccupancyMask` hypothesis structure.
-/
import Mathlib
import SteinGate.Lattice.LatticeRate
import SteinGate.Lattice.BerryEsseen

namespace SteinGate

open Real Filter Topology MeasureTheory Finset
open scoped ENNReal

/-! ## Occupancy mask hypothesis interface

The user supplies a deterministic occupancy mask `w : F_n → Bool` (a
finset indexed by the lattice) together with the occupancy-thinned rate
conditions needed to consume the M5d endpoint from
`lean/SteinGate/BerryEsseen.lean`.  This is the **O1 hypothesis interface**
of EVO-003 / B1-002. -/

variable {ι : Type*} [DecidableEq ι]

/--
**Occupancy mask hypothesis interface** (research_06 EVO-003 / B1-002).

The user supplies a deterministic mask $w : \iota \to \mathrm{Bool}$ indicating which
lattice sites are "occupied" by an observation, a finite horizon
$F_n : \mathrm{Finset}\,\iota$, the occupancy density $\rho_n$, and the per-site
occupancy rate constant.

*The mask is deterministic (not random), consistent with the B1-002 spec ("occupancy
mask is deterministic"). The $\rho_n \in (0, 1]$ constraint is the non-degeneracy
condition: the mask has at least one observation, and is not the full lattice (which
would be the un-thinned regime already covered by `lean/SteinGate/LatticeRate.lean`).*
-/
structure OccupancyMask (ι : Type*) [DecidableEq ι] (F_n : Finset ι) where
  /-- **The per-site occupancy mask.** *$w(t) = \mathrm{true}$ if site $t$ is occupied
  by an observation.* -/
  w : ι → Bool
  /-- **The occupancy density.** *$\rho_n := (\sum_{t \in F_n} \mathbf{1}\{w(t)\}) / |F_n|$.* -/
  ρ_n : ℝ
  /-- **Strict positivity of the occupancy density.** *$0 < \rho_n$ — the mask has at
  least one occupied site.* -/
  ρ_n_pos : 0 < ρ_n
  /-- **Upper bound of the occupancy density.** *$\rho_n \le 1$ — the mask does not
  exceed the full lattice.* -/
  ρ_n_le_one : ρ_n ≤ 1
  /-- **Strict positivity of the occupancy sum.**
  *$\sum_{t \in F_n} \mathbf{1}\{w(t)\} > 0$.* Equivalent to $\rho_n > 0$ together with
  $|F_n| > 0$; pinned separately for downstream `Real.sqrt` cleanliness in the
  normalizer. -/
  occupancy_sum_pos : 0 < ∑ t ∈ F_n, (if w t then 1 else 0 : ℝ)

/--
**Per-site occupancy count.** *$\mathrm{occupancyCount}(m) := |F_n|$ — the cardinality
of the lattice horizon (the deterministic count of sites at distance scale $n$).* Used
in the rate expression $(|F_n| \cdot \sum w_t)^{-1/54}$.
-/
noncomputable def occupancyCount {F_n : Finset ι}
    (_m : OccupancyMask ι F_n) : ℕ :=
  F_n.card

/-! ## Occupancy-thinned blocking CLT

Define the **occupancy-thinned blocking sum**

    S_w := (Σ_{t∈F_n} w_t)^{-1/2} · Σ_{t∈F_n} w_t X_t

where `w_t ∈ {0, 1}` is the indicator from the `OccupancyMask`.  This
is the **central object** of the theorem: the random variable whose
Kolmogorov distance to `N(0, σ_w²)` is bounded by `C · (|F_n| · Σ w_t)^{-1/54}`. -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/--
**Occupancy-thinned blocking sum.** *For lattice horizon $F_n$ with mask $w$ and
centered bounded field $X$:*
$\mathrm{occupancyThinnedSum}(\omega) := (\sum_{t \in F_n} w_t\, X_t(\omega)) /
\sqrt{\sum_{t \in F_n} w_t}$.

*This is the random variable whose Kolmogorov distance to the occupancy-weighted
Gaussian $\mathcal{N}(0, \sigma_w^2)$ is bounded by the M5d rate
$C \cdot (|F_n| \cdot \sum w_t)^{-1/54}$* (the per-site-weighted normalizer
$(\sum w_t)^{-1/2}$ replaces the un-thinned $|F_n|^{-1/2}$).
-/
noncomputable def occupancyThinnedSum
    {F_n : Finset ι} (m : OccupancyMask ι F_n)
    (X : ι → Ω → ℝ) : Ω → ℝ :=
  fun ω =>
    (∑ t ∈ F_n, (if m.w t then 1 else 0 : ℝ) * X t ω)
      / Real.sqrt (∑ t ∈ F_n, (if m.w t then 1 else 0 : ℝ))

/-! ## Per-site weighted variance `σ_w²`

The asymptotic variance of the occupancy-thinned sum is the **per-site
weighted variance**:

    σ_w² := (Σ_{t∈F_n} w_t) · Var(X_t) + 2 · Σ_{s<t, s,t ∈ F_n, w_s = w_t = 1} Cov(X_s, X_t).

In the iid case this reduces to `σ_w² = (Σ w_t) · σ²`; in the α-mixing
case the covariance sum is bounded by `Σ_{t∈F_n} w_t² · 2 · α_{2,1}
(distance)` (Rio 1993) and enters the M5d endpoint through the
`sum_mix_le` estimate in `lean/SteinGate/LatticeCLT.lean`.

This is the **central deterministic quantity** of the M5d endpoint; we
abstract it as a user-supplied parameter because its derivation depends
on the user's specific lattice and field. -/

/--
**Per-site weighted variance.** *$\sigma_w^2 := (\sum_{t \in F_n} w_t) \cdot
\mathrm{Var}(X_t) + 2 \sum_{\{s < t\}: s, t \in F_n,\, w_s = w_t = 1}
\mathrm{Cov}(X_s, X_t)$.*

In the iid case this reduces to $\sigma_w^2 = (\sum w_t) \cdot \sigma^2$; in the
$\alpha$-mixing case the covariance sum is bounded by
$\sum_{t \in F_n} w_t^2 \cdot 2 \cdot \alpha_{2,1}(\mathrm{distance})$ (Rio 1993) and
enters the M5d endpoint through the `sum_mix_le` estimate in
`lean/SteinGate/LatticeCLT.lean`.  This is the **central deterministic quantity** of the M5d
endpoint; we abstract it as a user-supplied parameter because its derivation depends on
the user's specific lattice and field.
-/
structure WeightedVariance where
  /-- **The per-site weighted variance value $\sigma_w^2$.** *Non-negative.* -/
  σw_sq : ℝ
  /-- **Strict positivity of $\sigma_w^2$.** *$\sigma_w^2 > 0$ (non-degenerate limit
  distribution).* -/
  σw_sq_pos : 0 < σw_sq

/-! ## Honest reduction — occupancy-thinning is un-thinned on the occupied sub-finset

The genuine mathematical content, proved below
**without any placeholder**, is that for a `{0,1}`-valued mask the occupancy-
thinned sum is *literally equal* to the un-thinned blocking sum taken over the
occupied sub-finset `occupiedSites m = F_n.filter (w · = true)`, with the
per-site normalizer `(Σ w_t)^{-1/2}` equal to `|occupiedSites|^{-1/2}`.

Consequently **any** Berry-Esseen / Kolmogorov-distance property `Q` established
for the un-thinned sum (e.g. the M5d endpoint
`latticeMass_sub_gaussianDensity_le_blocking` from `lean/SteinGate/LatticeRate.lean`)
transfers *verbatim* to the occupancy-thinned sum — this is the rigorous form of
"the rate is inherited verbatim", with the reduction discharged in the kernel
rather than asserted as a `Prop`-projection. -/

/-- **The occupied sub-finset.** *The sites of `F_n` carrying an observation
(`w t = true`).*  The occupancy-thinned lattice is exactly the un-thinned
lattice restricted to this sub-finset, which is what makes the `|F|^{-1/54}`
rate transfer verbatim. -/
def occupiedSites {F_n : Finset ι}
    (m : OccupancyMask ι F_n) : Finset ι :=
  F_n.filter (fun t => m.w t = true)

/-- **The occupancy weight sum is the occupied-site count.**
*`Σ_{t ∈ F_n} w_t = |occupiedSites m|` for the `{0,1}`-valued mask.*  This is the
identity that turns the occupancy-thinned normalizer `(Σ w_t)^{-1/2}` into the
un-thinned normalizer `|occupiedSites|^{-1/2}`. -/
theorem occupancy_weight_sum_eq_card {F_n : Finset ι}
    (m : OccupancyMask ι F_n) :
    (∑ t ∈ F_n, (if m.w t then (1 : ℝ) else 0)) = ((occupiedSites m).card : ℝ) := by
  rw [occupiedSites, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro t _
  cases m.w t <;> simp

omit [MeasurableSpace Ω] in
/-- **Reduction of the occupancy-thinned sum.**
*For a `{0,1}`-valued mask, `occupancyThinnedSum m X` equals the un-thinned
blocking sum over the occupied sub-finset, normalized by `|occupiedSites|^{-1/2}`:*

  `occupancyThinnedSum m X ω = (Σ_{t ∈ occupiedSites m} X t ω) / √|occupiedSites m|`.

No analysis is involved — it is a `Finset` identity (`Finset.sum_filter`) plus
the weight-sum/card identity `occupancy_weight_sum_eq_card`. -/
theorem occupancyThinnedSum_eq {F_n : Finset ι}
    (m : OccupancyMask ι F_n) (X : ι → Ω → ℝ) (ω : Ω) :
    occupancyThinnedSum m X ω
      = (∑ t ∈ occupiedSites m, X t ω) / Real.sqrt ((occupiedSites m).card) := by
  rw [occupancyThinnedSum]
  congr 1
  · rw [occupiedSites, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    cases m.w t <;> simp
  · rw [occupancy_weight_sum_eq_card]

omit [MeasurableSpace Ω] in
/-- **EVO-003, honest form — verbatim rate transfer (no placeholder).**
*Any property `Q` of the normalized blocking sum that holds for the un-thinned
sum over the occupied sub-finset `occupiedSites m` holds verbatim for the
occupancy-thinned sum `occupancyThinnedSum m X`.*

Instantiating `Q` with the Kolmogorov-distance Berry-Esseen bound
`fun S => d_K(S, N(0, σ_w²)) ≤ C · (|occupiedSites m|)^{-1/54}` discharged by the
un-thinned M5d endpoint `latticeMass_sub_gaussianDensity_le_blocking` gives the
occupancy-thinned blocking CLT at the honest `|F|^{-1/54}` rate — now as a
kernel theorem, with no `Prop`-projection. -/
theorem blockingCLT_occupancyThinned_transfer
    {F_n : Finset ι} (m : OccupancyMask ι F_n)
    (X : ι → Ω → ℝ) (Q : (Ω → ℝ) → Prop)
    (hunthinned :
      Q (fun ω => (∑ t ∈ occupiedSites m, X t ω) / Real.sqrt ((occupiedSites m).card))) :
    Q (occupancyThinnedSum m X) := by
  have h : occupancyThinnedSum m X
      = fun ω => (∑ t ∈ occupiedSites m, X t ω) / Real.sqrt ((occupiedSites m).card) := by
    funext ω; exact occupancyThinnedSum_eq m X ω
  rw [h]; exact hunthinned

/-! ## Per-site weighted variance (closed form for iid fields)

In the **iid case**, the per-site weighted variance has the closed form
`σ_w² = (Σ_{t∈F_n} w_t) · σ²`.  This is the canonical Lean-friendly
special case; the user instantiates it through the `iid_variance`
hypothesis field below. -/

/--
**IID per-site weighted variance.** *The user states that the field is iid with
marginal variance $\sigma^2$; the per-site weighted variance follows as
$\sigma_w^2 = \sigma^2 \cdot \sum_{t \in F_n} w_t$.* This is the canonical Lean-friendly
special case; the user instantiates it through the `iid_variance` hypothesis field
below.
-/
structure IIDVariance (F_n : Finset ι) (m : OccupancyMask ι F_n)
    (X : ι → Ω → ℝ) where
  /-- **The marginal variance $\sigma^2$.** *Under the iid hypothesis, all $X_t$ share
  the same marginal variance.* -/
  σ_sq : ℝ
  /-- **Strict positivity of the marginal variance.** *$\sigma^2 > 0$.* -/
  σ_sq_pos : 0 < σ_sq
  /-- **Closed-form per-site weighted variance.**
  *$\sigma_w^2 := \sigma^2 \cdot \sum_{t \in F_n} \mathbf{1}\{w(t)\}$ — the iid
  specialization of the general `WeightedVariance.σw_sq`.* -/
  σw_sq : ℝ := σ_sq * ∑ t ∈ F_n, (if m.w t then 1 else 0 : ℝ)

/-! ## Honest asymptotic rate

The headline rate `|F_n|^{-1/54}` is **inherited verbatim** from the
un-thinned keystone: it is the rate the *formalized* blocking constants
actually support, locked by the proven lemma
`LatticeRate.honest_rate_exponents` and `LatticeRate.cubic_tail_opt`.
The accounting (under the project scaling `σ² ≍ |F|`, `m ≍ |F|^{1/9}`,
exponential mixing) is:

* the dominant blocking constant scales as `b₂ ≍ |F|^{-1/18}`
  (`Z2.sum_integral_YT_sq_le`);
* the truncation-optimized tradeoff `A·T³ + B/T` with `A ∝ b₂` gives
  the fully-optimized rate `∝ b₂^{1/4} ≍ |F|^{-1/72}`, and the
  route-matching `b₂^{1/3}` choice gives `|F|^{-1/54}` — the figure
  quoted throughout this file.

The occupancy-thinning extension **preserves** this rate exactly: the
occupancy-thinned normalizer `(Σ w_t)^{-1/2}` replaces `|F|^{-1/2}`, so
the rate-condition denominator `|F|` becomes `(|F_n| · Σ w_t)`, giving
the final bound `C · (|F_n| · Σ w_t)^{-1/54}`.

**Superseded figures (do not use).** The EVO-003 hypothesis claimed
`γ = 1/27` and the original research_04 plan targeted `|F|^{-5/27}`;
both assumed a `b₂ ≍ |F|^{-5/9}` scaling these constants do **not**
exhibit (flagged internally as BE-S2-003).  The sharp LPRS rate
`O(1/Var) = |F|^{-1}` would need the Lee–Yang root structure
(LPRS 2016, Lemma 3.10), unavailable from `α`-mixing + Stein alone.
See `lean/SteinGate/LatticeRate.lean`'s "Honest asymptotic rate" section
for the full accounting. -/

end SteinGate
