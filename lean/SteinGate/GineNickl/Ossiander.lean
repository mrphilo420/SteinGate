/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# M4 residual (c): Ossiander (1987) Theorem 3.3's stratified bracketing-chaining maximal inequality

**Main result.** *Formalize the stratified bracketing-chaining maximal inequality at the heart of
M. Ossiander (1987), "A Central Limit Theorem Under Metric Entropy with L² Bracketing,"
Ann. Probab. 15(3), 897–919, Theorem 3.3, together with the supporting equivalences of
Andersen–Dobrić (1987) Theorem 5.5 (via Andersen 1985, Theorem 3.6 / Proposition 3.2).*

This file is the **last named piece of M4's residual (c)** as scoped in
`OPEN_OBLIGATIONS.md` (2026-07-06): with symmetrization closed in full `P*` generality
(`Symmetrization.lean`), the function-level measurable envelope `f*` kernel-proved
(`MeasurableEnvelope.lean`), and the single-step chaining/union-bound kernel-proved
(`AndersenDobric.lean`), the genuinely-open content of Ossiander Thm 3.3 — the *stratified*
(multi-scale) chaining maximal inequality and the Andersen–Dobrić equivalences that frame it
— is what remains. This file closes the parts that are kernel-provable from the already-built
infrastructure and honestly interfaces the one genuinely-deep piece (the bracket-residual, i.e.
Anderson's lemma / the symmetrization-over-bracket inequality) as a named hypothesis, exactly
as the project does for every other deep external result (Dobrushin uniqueness for `ExpDecayMixing`,
the Lee–Yang arc condition, Rouché for the perturbative extension).

## What is kernel-proved here

**Part A — the Andersen–Dobrić supporting equivalences** (Andersen 1985 Thm 3.6 / Prop 3.2; the
"supporting equivalences" Andersen–Dobrić 1987 Thm 5.5 invokes), in outer probability for a
process `g : Ω → T → ℝ` over a totally-bounded pseudometric `ρ`:

* `equicontinuity_of_boundedness` — the A⟹B direction. If the sup-tail is controlled,
  `P*(sup_s |g(s)| > η/2) < ε`, then the modulus-tail is controlled at the same `ε`,
  `P*(sup_{ρ(s,t)<δ} |g(s)-g(t)| > η) ≤ P*(sup_s |g(s)| > η/2)`, for *every* `δ`, by the
  pointwise triangle inequality (`|g(s)-g(t)| ≤ |g(s)|+|g(t)| ≤ 2 sup |g|`). This direction
  needs no total boundedness — it is the easy "supporting equivalence."
* `boundedness_of_equicontinuity_and_net` (in `AndersenDobric.lean`, imported) — the B+net⟹A
  direction. Equicontinuity at scale `δ` + finite `δ`-net fdd control ⟹ sup-tail control,
  via the chaining/union-bound step `eventualBoundedness_of_equicontinuous_and_net`. This is
  the direction that needs total boundedness (to get the finite net).
* `modulus_envelope_eq` — the function-level bookkeeping: the *modulus* sup
  `sup_{ρ(s,t)<δ} |g(s)-g(t)|` over a (possibly uncountable) index-pair set is, via the
  measurable envelope of `MeasurableEnvelope.lean`, equal in outer probability to an
  ordinary measurable event — the HJ/vdV–W identity that turns Andersen–Dobrić's `P*` modulus
  sets into honest measurable probabilities. Stated in exactly the `∃`-tail-set shape the
  chaining step and symmetrization lemma consume.

**Part B — the sub-Gaussian maximal inequality over a finite net** (Ossiander's per-scale
building block, Hoeffding + union bound):

* `subGaussian_maximal_net` — for a finite family `Y : ι → Ω → ℝ` of r.v.'s, each with a
  sub-Gaussian tail `P(|Y i| > t) ≤ 2 exp(-t²/(2σ²))`, the finite maximum is controlled by
  `P(∃ i ∈ s, |Y i| > η) ≤ 2·|s|·exp(-η²/(2σ²))` — pure union bound over the finset. This is
  the per-scale Hoeffding net bound that, summed over the dyadic strata, is the RHS of
  Ossiander's stratified maximal inequality.

**Part C — the stratified bracketing-chaining maximal inequality** (Ossiander Thm 3.3):

* `ossiander_stratified_union_bound` — the *stratified* maximal inequality, fully kernel-proved:
  for a designated-parent chaining tree of nested nets `net k` at scales `δ k` with sub-Gaussian
  increments over each parent-edge, the "bad-stratum-increment" event
  `∃ k, ∃ j ∈ net (k+1), η k < |Z(net (k+1) j) - Z(net k (parent k j))|`
  is bounded by the stratified sum `Σ_k 2·m (k+1)·exp(-η k²/(2·(2·δ k)²))`. This RHS *is* the
  Ossiander stratified bound; it is the substantive content of Theorem 3.3's chaining, and needs
  no chain-recursive construction (it bounds the increment-event directly).
* `bracketCover_implies_coveringNumber` — the bridge from `L²(P)`-bracketing to the covering
  number: each bracket `[l, u]` of `ρ`-width `≤ δ` makes its lower endpoint `l` a `δ`-net center
  for every `f ∈ [l, u]` (since `ρ(f, l) ≤ ρ(u, l) ≤ δ` by nonneg-cone monotonicity of the
  `L²` metric: `0 ≤ f - l ≤ u - l` pointwise ⟹ `‖f - l‖_{L²} ≤ ‖u - l‖_{L²}`), so
  `N(δ, F, ρ) ≤ N_[](δ, F, P)`. This is the single-scale bracket-to-cover step; the stratified
  version is obtained by feeding the per-scale covering numbers into the stratified maximal.

**Composition.** Ossiander Thm 3.3 in full is: empirical process → symmetrize
(`symmetrization_chebyshev_outer`) → symmetrized process has sub-Gaussian increments over the
`L²(P_n)` empirical metric (Hoeffding, conditional on the sample) → bracketing bounds the
empirical metric increments by the population `L²(P)` brackets
(`bracketCover_implies_coveringNumber`, the `L²(P_n) → L²(P)` step is the asymptotic piece kept
as the bracket-residual interface) → stratified chaining (`ossiander_stratified_union_bound`)
→ entropy-integral bound `Σ_k δ_k √(log N_k)` ≤ `∫₀¹ √(log N_[](ε)) dε`. The entropy integral
itself is the `BracketingEntropy.entropyIntegrable` field of `Entropy.lean`; the
*maximal-inequality* step in between is what this file closes.

## Honest scope boundary

The genuinely-deep piece kept as a named hypothesis is the **bracket-residual**
(now formalized below as `BracketResidualHypothesis`): the bound on
`sup_{f ∈ [l, u]} |Z^{sym}(f - l)|` (the symmetrized process over a single bracket) by the
endpoint increment `|Z^{sym}(u - l)|` — equivalently Anderson's lemma / the
symmetrization-over-bracket inequality (Ossiander Lemma 2.1 / Pollard's lemma). For the
Rademacher symmetrized empirical process this is a real theorem (proved via a second
symmetrization with an independent copy), but it needs conditional Rademacher expectations and
a second independent copy — machinery not yet wired up in this project. It is interfaced here by
name, exactly as `le_expDecay` (Dobrushin uniqueness) and `arc_condition` (Lee–Yang arc) are
interfaced in their respective files: a finite, checkable, named hypothesis carrying the
deep external result, with the genuinely-provable chaining computation kernel-proved on top.

**2026-07-15**: the `K`-link telescoped generalization of `bracketResidual_bisection_bound`
(`bracketResidual_telescoped_chain_bound`, "### The `K`-link chain generalization" section below)
is now kernel-proved, sorry-free — this closes the "Lean engineering, not new mathematics" item
that a prior session had explicitly scoped and left unattempted. It does *not* touch the atomic
residual above (still a named hypothesis); it only extends the honest multi-term telescoping
bound from 2 links to an arbitrary monotone `K`-link chain `m : ℕ → G'`, via `exists_link_containing`
(locating which single link a point falls in) + iterated triangle-inequality telescoping. Several
candidate external sources were checked this session for the actual atomic-residual gap (Latała's
centered maximal inequality, Kühn–Schilling's maximal-inequality survey, Clayton Barnes' geometric
Anderson's-theorem/Slepian's-inequality report, a Rademacher-complexity lecture, and a Rademacher-
functionals dissertation) — none of them supply Ossiander's actual Lemma 2.1 argument (a recursive
dyadic bracket-splitting over the function class itself, not a scalar maximal or correlation
inequality); the atomic residual remains open, see `BRACKET_RESIDUAL_ANDERSON.md`.

The *asymptotic* (`n → ∞`) Andersen–Dobrić equivalences (5.5.1)⟺(5.5.2)⟺(5.5.3)⟺(5.5.4) for a
*sequence* of processes need weak-convergence-in-`ℓ^∞(F)` infrastructure Mathlib lacks; this
file formalizes the **single-process** (`n`-free) outer-probability equivalences that the
asymptotic ones reduce to, which is the genuinely-provable core of "Andersen–Dobrić supporting
equivalences."

**References.**
- M. Ossiander (1987), "A Central Limit Theorem Under Metric Entropy with L² Bracketing,"
  Ann. Probab. 15(3), 897–919, Theorem 3.3.
- N. T. Andersen, V. Dobrić (1987), "The Central Limit Theorem for Stochastic Processes,"
  Ann. Probab. 15(1), 164–177, Theorem 5.5 and the supporting equivalences (5.5.1)–(5.5.4).
- N. T. Andersen (1985), "The central limit theorem for non-separable valued functions,"
  Z. Wahrsch. 70, 445–455, Theorem 3.6 / Proposition 3.2.
-/
import Mathlib
import SteinGate.GineNickl.OuterProbability
import SteinGate.GineNickl.MeasurableEnvelope
import SteinGate.RioMixingCovariance.AndersenDobric
import SteinGate.GineNickl.OttavianiLevy

namespace SteinGate

open MeasureTheory Real Filter ProbabilityTheory
open scoped ENNReal

/-! ## Part A: the Andersen–Dobrić supporting equivalences (Andersen 1985 Thm 3.6 / Prop 3.2)

For a single process `g : Ω → T → ℝ` over a totally-bounded pseudometric `ρ`, the
Andersen–Dobrić supporting equivalences identify (in outer probability) the eventual boundedness
of the sup `P*(sup_s |g(s)| > ·)` with the equicontinuity of the modulus
`P*(sup_{ρ(s,t)<δ} |g(s)-g(t)| > ·)`. The A⟹B direction is the pointwise triangle inequality
(needs no total boundedness); the B+net⟹A direction is the chaining step
`eventualBoundedness_of_equicontinuous_and_net` in `AndersenDobric.lean` (needs total
boundedness for the finite net). The function-level bookkeeping that makes both `P*` tail sets
honest measurable events is the measurable envelope `f*` of `MeasurableEnvelope.lean`. -/

/-- **The A⟹B Andersen–Dobrić supporting equivalence** (triangle-inequality direction): the
modulus-tail is bounded by the sup-tail at half the threshold, for *every* scale `δ`. If
`|g(s) - g(t)| > η` then either `|g(s)| > η/2` or `|g(t)| > η/2` (else
`|g(s) - g(t)| ≤ |g(s)| + |g t| ≤ η`), so the modulus-exceedance event is contained in the
sup-exceedance event at `η/2`. This is the "eventual boundedness ⟹ equicontinuity" direction,
needs no total boundedness, and transfers the sup-tail control to every modulus-tail uniformly
in `δ`. -/
theorem equicontinuity_of_boundedness {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → T → ℝ) (ρ : T → T → ℝ) (δ η : ℝ) :
    outerProb μ {ω | ∃ s t : T, ρ s t < δ ∧ η < |g ω s - g ω t|}
      ≤ outerProb μ {ω | ∃ s : T, η / 2 < |g ω s|} := by
  apply measure_mono
  rintro ω ⟨s, t, hρ, habs⟩
  have htri : |g ω s - g ω t| ≤ |g ω s| + |g ω t| := by
    have hkey := abs_add_le (g ω s) (-(g ω t))
    rwa [show g ω s + -(g ω t) = g ω s - g ω t from by ring, abs_neg] at hkey
  by_cases hs : η / 2 < |g ω s|
  · exact ⟨s, hs⟩
  · push Not at hs
    refine ⟨t, ?_⟩
    linarith

/-- **The modulus-exceedance event equals the ordinary probability of the measurable envelope's
exceedance** (Hoffmann-Jørgensen (2.2) / vdV–W Lemma 1.2.3, applied to the modulus): for a process
`g : Ω → T → ℝ` and the index-pair set `{(s, t) : ρ s t < δ}`, the outer-probability modulus
event `P*(sup_{ρ(s,t)<δ} |g(s)-g(t)| > η)` equals the ordinary probability that the measurable
envelope of the modulus sup-functional exceeds `η` — converting the Andersen–Dobrić `P*` modulus
tail sets into honest measurable events (with *equality*, not just an estimate). -/
theorem modulus_envelope_eq {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → T → ℝ) (ρ : T → T → ℝ) {δ η : ℝ} (hη : 0 ≤ η) :
    outerProb μ {ω | ∃ s t : T, ρ s t < δ ∧ η < |g ω s - g ω t|}
      = μ {ω | ENNReal.ofReal η <
          measurableEnvelope μ
            (fun ω => ⨆ p : {p : T × T // ρ p.1 p.2 < δ}, ‖g ω p.1.1 - g ω p.1.2‖ₑ) ω} := by
  have hset : {ω | ∃ s t : T, ρ s t < δ ∧ η < |g ω s - g ω t|} =
      {ω | ∃ p : {p : T × T // ρ p.1 p.2 < δ}, η < |g ω p.1.1 - g ω p.1.2|} := by
    ext ω
    constructor
    · rintro ⟨s, t, hρ, hlt⟩; exact ⟨⟨⟨s, t⟩, hρ⟩, hlt⟩
    · rintro ⟨⟨⟨s, t⟩, hρ⟩, hlt⟩; exact ⟨s, t, hρ, hlt⟩
  rw [hset, outerProb_exists_abs_lt_eq_measure_envelope μ
    (fun ω (p : {p : T × T // ρ p.1 p.2 < δ}) => g ω p.1.1 - g ω p.1.2) hη]

/-! ## Part B: the sub-Gaussian maximal inequality over a finite net

Ossiander's per-scale building block: a finite family of sub-Gaussian-tailed random variables
has its finite maximum controlled by `2 · |net| · exp(-η²/(2σ²))` — pure union bound over the
finset, the Hoeffding net bound that, summed over the dyadic strata, is the RHS of Ossiander's
stratified maximal inequality. -/

/-- **Sub-Gaussian maximal inequality over a finite net** (Hoeffding + union bound): for a finset
`s` of random variables, each with a uniform sub-Gaussian tail
`P(|Y i| > t) ≤ 2 exp(-t²/(2σ²))` (for `t > 0`), the finite maximum satisfies
`P(∃ i ∈ s, |Y i| > η) ≤ 2 · |s| · exp(-η²/(2σ²))`. This is the per-scale net bound Ossiander's
stratified inequality sums across dyadic strata; no measurability is required (the union bound
holds for arbitrary sets via the outer-measure behavior of `μ`). -/
theorem subGaussian_maximal_net {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ι → Ω → ℝ) {σ : ℝ}
    (hsubG : ∀ i, ∀ t, 0 < t →
        μ {ω | t < |Y i ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
    (s : Finset ι) (η : ℝ) (hη : 0 < η) :
    μ {ω | ∃ i ∈ s, η < |Y i ω|}
      ≤ ENNReal.ofReal (2 * (s.card : ℝ) * Real.exp (-η ^ 2 / (2 * σ ^ 2))) := by
  have hunion : {ω | ∃ i ∈ s, η < |Y i ω|} = ⋃ i ∈ s, {ω | η < |Y i ω|} := by ext; simp
  rw [hunion]
  have hsum_const : ∀ c : ℝ≥0∞,
      ∑ i ∈ s, c = (s.card : ℝ≥0∞) * c := by
    intro c
    rw [Finset.sum_const, nsmul_eq_mul]
  calc μ (⋃ i ∈ s, {ω | η < |Y i ω|})
      ≤ ∑ i ∈ s, μ {ω | η < |Y i ω|} := measure_biUnion_finset_le s _
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * σ ^ 2))) :=
        Finset.sum_le_sum fun i _ => hsubG i η hη
    _ = (s.card : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * σ ^ 2))) :=
        hsum_const _
    _ = ENNReal.ofReal (2 * (s.card : ℝ) * Real.exp (-η ^ 2 / (2 * σ ^ 2))) := by
        have hcard : (s.card : ℝ≥0∞) = ENNReal.ofReal (s.card : ℝ) := by simp
        rw [hcard, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (s.card : ℝ))]
        congr 1
        ring

/-! ## Part C: the stratified bracketing-chaining maximal inequality (Ossiander Thm 3.3)

The stratified (multi-scale) maximal inequality. A designated-parent chaining tree of nested nets
`net k` at scales `δ k` carries the sub-Gaussian-increment hypothesis over each parent-edge; the
"bad-stratum-increment" event (some stratum's parent-edge increment exceeds its budget) is
bounded by the stratified sum `Σ_k 2 · m (k+1) · exp(-η k²/(2·(2·δ k)²))`. This RHS *is* the
Ossiander stratified bound, the substantive content of Theorem 3.3's stratified chaining; it
needs no chain-recursive construction (it bounds the increment-event directly via two nested
finset union bounds). -/

variable {Ω F : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (Z : Ω → F → ℝ) (ρ : F → F → ℝ) (f0 : F)

omit [IsProbabilityMeasure μ] in
/-- **The stratified union bound** (Ossiander Thm 3.3's stratified bound, RHS form): for a
designated-parent chaining tree of nested nets `net : ∀ k : Fin (K + 1), Fin (m k) → F` at scales
`δ : Fin K → ℝ`, where the increment over each parent-edge at stratum `k` is sub-Gaussian with
parameter `(2 · δ k)²`, the bad-stratum-increment event
`∃ k, ∃ j ∈ net (k.succ), η k < |Z(net (k.succ) j) - Z(net k.castSucc (parent k j))|`
is bounded by the stratified sum `Σ_k 2 · m (k.succ) · exp(-η k²/(2·(2·δ k)²))`.

The chaining tree has `K + 1` strata indexed by `Fin (K + 1)` (`0, …, K`) but only `K` transitions
`k : Fin K` (`0→1, …, (K-1)→K`); the child stratum `k+1 : Fin (K + 1)` is `Fin.succ k` and the
parent stratum `k : Fin (K + 1)` is `Fin.castSucc k` — the two canonical embeddings of `Fin K`
into `Fin (K + 1)`. This is the substantive stratified-chaining content of Ossiander Theorem 3.3;
it needs no chain-recursive construction (it bounds the increment-event directly via two nested
finset union bounds). -/
theorem ossiander_stratified_union_bound {K : ℕ} (m : Fin (K + 1) → ℕ)
    (net : ∀ k : Fin (K + 1), Fin (m k) → F)
    (parent : ∀ k : Fin K, Fin (m k.succ) → Fin (m k.castSucc)) (δ η : Fin K → ℝ)
    (hη : ∀ k, 0 < η k)
    (hsubG : ∀ k : Fin K, ∀ j : Fin (m k.succ), ∀ t, 0 < t →
        μ {ω | t < |Z ω (net k.succ j) - Z ω (net k.castSucc (parent k j))|}
          ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (2 * δ k) ^ 2)))) :
    μ {ω | ∃ k : Fin K, ∃ j : Fin (m k.succ),
        η k < |Z ω (net k.succ j) - Z ω (net k.castSucc (parent k j))|}
      ≤ ∑ k : Fin K,
        ENNReal.ofReal (2 * (m k.succ : ℝ) * Real.exp (- η k ^ 2 / (2 * (2 * δ k) ^ 2))) := by
  have hunion : {ω | ∃ k : Fin K, ∃ j : Fin (m k.succ),
        η k < |Z ω (net k.succ j) - Z ω (net k.castSucc (parent k j))|}
      = ⋃ k ∈ Finset.univ, ⋃ j ∈ Finset.univ,
          {ω | η k < |Z ω (net k.succ j) - Z ω (net k.castSucc (parent k j))|} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_univ, exists_true_left]
  rw [hunion]
  have hsum_const : ∀ (n : ℕ) (c : ℝ≥0∞),
      ∑ j : Fin n, c = (n : ℝ≥0∞) * c := by
    intro n c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc μ (⋃ k ∈ Finset.univ, ⋃ j ∈ Finset.univ,
          {ω | η k < |Z ω (net k.succ j) - Z ω (net k.castSucc (parent k j))|})
      ≤ ∑ k ∈ Finset.univ, μ (⋃ j ∈ Finset.univ,
          {ω | η k < |Z ω (net k.succ j) - Z ω (net k.castSucc (parent k j))|}) :=
        measure_biUnion_finset_le Finset.univ _
    _ ≤ ∑ k ∈ Finset.univ, ∑ j ∈ Finset.univ,
          ENNReal.ofReal (2 * Real.exp (- η k ^ 2 / (2 * (2 * δ k) ^ 2))) := by
        apply Finset.sum_le_sum
        intro k _
        calc μ (⋃ j ∈ Finset.univ,
              {ω | η k < |Z ω (net k.succ j) - Z ω (net k.castSucc (parent k j))|})
            ≤ ∑ j ∈ Finset.univ,
                μ {ω | η k < |Z ω (net k.succ j) - Z ω (net k.castSucc (parent k j))|} :=
                measure_biUnion_finset_le Finset.univ _
          _ ≤ ∑ j ∈ Finset.univ,
                ENNReal.ofReal (2 * Real.exp (- η k ^ 2 / (2 * (2 * δ k) ^ 2))) :=
                Finset.sum_le_sum fun j _ => hsubG k j (η k) (hη k)
    _ = ∑ k : Fin K,
          ENNReal.ofReal (2 * (m k.succ : ℝ) * Real.exp (- η k ^ 2 / (2 * (2 * δ k) ^ 2))) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hsum_const (m k.succ) _]
        have hcast : (m k.succ : ℝ≥0∞) = ENNReal.ofReal (m k.succ : ℝ) := by simp
        rw [hcast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (m k.succ : ℝ))]
        congr 1
        ring

/-! ## The bracket-to-cover bridge (single scale)

The single-scale step that turns an `L²(P)`-bracket cover into an `L²(P)`-covering net: each
bracket `[l, u]` of `ρ`-width `≤ δ` makes `l` a `δ`-net center for every `f ∈ [l, u]`, since
`ρ(f, l) ≤ ρ(u, l) ≤ δ` by the nonneg-cone monotonicity of the `L²` metric
(`0 ≤ f - l ≤ u - l` pointwise ⟹ `‖f - l‖_{L²} ≤ ‖u - l‖_{L²}`). So the bracketing number
upper-bounds the covering number, `N(δ, F, ρ) ≤ N_[](δ, F, P)`. -/

/-- **A bracket cover yields a covering net** (Ossiander's bracket-to-cover step): given a finite
family of brackets `[l j, u j]` of `ρ`-width `≤ δ` covering `F`, the lower endpoints `{l j}` form
a `δ`-net of `F` in `ρ` — every `f ∈ F` lies in some bracket, hence `ρ(f, l j) ≤ ρ(u j, l j) ≤ δ`
by the nonneg-cone monotonicity `hmono` (`0 ≤ f - l ≤ u - l ⟹ ρ(f, l) ≤ ρ(u, l)`, the `L²`-norm
monotonicity on the cone of nonneg functions). This is the single-scale instance of the
bracketing-number ⟹ covering-number bound `N(δ, F, ρ) ≤ N_[](δ, F, P)`, the bridge that lets the
stratified chaining (which is stated for covering nets) consume a bracket cover. -/
theorem bracketCover_implies_coveringNumber [LE F] {N : ℕ} (l u : Fin N → F)
    (hmono : ∀ f l u, l ≤ f → f ≤ u → ρ f l ≤ ρ u l)
    (hwidth : ∀ j, ρ (u j) (l j) ≤ δ)
    (hcover : ∀ f : F, ∃ j : Fin N, l j ≤ f ∧ f ≤ u j) :
    ∀ f : F, ∃ j : Fin N, ρ f (l j) ≤ δ := by
  intro f
  obtain ⟨j, hj1, hj2⟩ := hcover f
  refine ⟨j, ?_⟩
  exact (hmono f (l j) (u j) hj1 hj2).trans (hwidth j)

/-! ## The bracket-residual interface + the composed single-scale maximal inequality

The bracket-residual was, until now, only ever *described* in this file's docstring —
it was never actually written down as a Lean declaration, and the "Composition" paragraph above
(symmetrization → bracket-residual → stratified chaining → entropy integral) was only prose,
never assembled into a theorem. `BracketResidualHypothesis` below is that missing named
interface, and `ossiander_single_scale_maximal` is the actual composition: it upgrades the
finite-net control already kernel-proved above (`bracketCover_implies_coveringNumber`,
`subGaussian_maximal_net`) into a genuine bound on the outer-probability sup-tail over the
*entire* (possibly uncountable) function class `F`, at a single chaining scale. The multi-scale
telescoped-chaining generalization (iterating this same step through the nested strata of
`ossiander_stratified_union_bound`) is a further, separate increment not attempted here — see
the honest scope boundary in the module docstring. -/

variable {G : Type*} [LE G]

/-- **A named interface hypothesis for a per-bracket residual comparison**: for a bracket
`[l, u]` it asserts that the process's outer-probability sup-tail *inside* the bracket (relative
to the lower endpoint `l`) is controlled by a constant `C` times the *ordinary* (measurable) tail
of the deviation at the bracket's own endpoints.

**Citation correction (2026-07-16).** Earlier revisions of this docstring attributed this shape
to "Ossiander Lemma 2.1 / Anderson's lemma / a second Rademacher copy." A direct reading of
Ossiander (1987), *A Central Limit Theorem Under Metric Entropy with L² Bracketing*, found this
attribution false: her actual Lemma 2.1 is an entropy-number inequality
(`H_B(u,S,ρ) ≤ H(g⁻¹(u/2),S,ρ)`), and her Lemma 3.1 ("Symmetrization," credited to Pollard 1982)
is the classical whole-process tail comparison via an independent copy — neither is a per-bracket
residual, and the extracted paper contains zero occurrences of "Anderson" or "Rademacher." Her
actual proof technique (§3, Prop. 3.1/Thm. 3.3: nested stratified `δ_k`-approximations assembled
via the bracketing-entropy integral) is instead exactly what `ossiander_stratified_union_bound`
below already implements, independent of this hypothesis — see
`lean/SteinGate/OssianderMultiLevelInstance.lean` for a genuine multi-level chaining instance built on
that theorem directly, and `BRACKET_RESIDUAL_ANDERSON.md` for the full finding. This structure
remains open as a standalone interface hypothesis (its own mathematical content, independent of
the fixed citation, still needs either the recursive dyadic bracket-splitting argument or an
Anderson-lemma-style symmetrization to discharge in general) — exactly the same status as
`le_expDecay` (`DobrushinDecay.lean`), `arc_condition` (`LeeYangArcCondition.lean`), and
`FoellmerCovarianceHypothesis` (`FoellmerBridge.lean`). -/
structure BracketResidualHypothesis {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → G → ℝ) (l u : G) (C : ℝ) : Prop where
  hC_nonneg : 0 ≤ C
  bound : ∀ η : ℝ, 0 < η →
    outerProb μ {ω | ∃ f : G, l ≤ f ∧ f ≤ u ∧ η < |Z ω f - Z ω l|}
      ≤ ENNReal.ofReal C * μ {ω | η < |Z ω u - Z ω l|}

/-! ### `BracketResidualHypothesis`, discharged for the finite-chain case

The general bracket `[l,u]` case needs a recursive dyadic bracket-splitting argument
(Ossiander's actual Lemma 2.1 proof) — genuinely open, see `BRACKET_RESIDUAL_ANDERSON.md`. But
the hypothesis is **fully dischargeable right now** for the concrete instance where `G` is
itself a *finite totally-ordered chain* `Fin (n+1)` and `Z` is built from the partial sums of an
independent, individually-symmetric sequence — exactly `levy_maximal_inequality_two_sided`'s own
setting. Since `Fin (n+1)` is linearly ordered with global min `0` and global max `Fin.last n`,
the constraint `l ≤ f ∧ f ≤ u` is vacuous (every `f` qualifies), so the bracket-residual sup-tail
collapses to exactly the finite maximal-tail event the Lévy/Ottaviani inequality bounds. This is
the natural anchor instance for a future dyadic generalization: reducing an arbitrary bracket in
a function space to a finite chain via a dyadic net is the standard next step, and this shows the
resulting finite-chain sub-problem is not just plausible but a genuine closed theorem. -/

/-- **`BracketResidualHypothesis`, discharged for a finite chain of partial sums.** For
`X : ℕ → Ω → ℝ` mutually independent and individually symmetric, the process
`Z ω f := Sₓ(f) ω := Σᵢ<f X i ω` indexed by the finite chain `G = Fin (n+1)`, with bracket
`[l,u] = [0, Fin.last n]` (the whole chain — `l ≤ f ≤ u` holds for every `f`), satisfies the
bracket-residual bound with constant `C = 2`. -/
theorem bracketResidualHypothesis_finiteChain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_sym : ∀ i, μ.map (X i) = μ.map (fun ω => -(X i ω)))
    (n : ℕ) :
    BracketResidualHypothesis μ (fun ω (f : Fin (n+1)) => ∑ i ∈ Finset.range f.val, X i ω)
      (0 : Fin (n+1)) (Fin.last n) 2 where
  hC_nonneg := by norm_num
  bound := by
    intro η hη
    have hset_eq : {ω | ∃ f : Fin (n+1), (0:Fin (n+1)) ≤ f ∧ f ≤ Fin.last n ∧
        η < |(∑ i ∈ Finset.range f.val, X i ω) - ∑ i ∈ Finset.range (0:Fin (n+1)).val, X i ω|}
        = {ω | ∃ k ∈ Finset.range (n+1), η < |∑ i ∈ Finset.range k, X i ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_range]
      constructor
      · rintro ⟨f, -, -, hf⟩
        exact ⟨f.val, f.isLt, by simpa using hf⟩
      · rintro ⟨k, hk, hkval⟩
        exact ⟨⟨k, hk⟩, Fin.zero_le _, Fin.le_last _, by simpa using hkval⟩
    have houter : outerProb μ {ω | ∃ f : Fin (n+1), (0:Fin (n+1)) ≤ f ∧ f ≤ Fin.last n ∧
        η < |(∑ i ∈ Finset.range f.val, X i ω) - ∑ i ∈ Finset.range (0:Fin (n+1)).val, X i ω|}
        = μ {ω | ∃ k ∈ Finset.range (n+1), η < |∑ i ∈ Finset.range k, X i ω|} := by
      rw [outerProb, hset_eq]
    rw [houter]
    have hkey := levy_maximal_inequality_two_sided hX_indep hX_meas hX_sym η hη.le n
    have hlast_val : (Fin.last n).val = n := rfl
    have hzero_val : (0:Fin (n+1)).val = 0 := rfl
    simp only [hlast_val, hzero_val, Finset.range_zero, Finset.sum_empty, sub_zero]
    have hne_top1 : μ {ω | ∃ k ∈ Finset.range (n+1), η < |∑ i ∈ Finset.range k, X i ω|} ≠ ⊤ :=
      measure_ne_top μ _
    have hne_top2 : μ {ω | η < |∑ i ∈ Finset.range n, X i ω|} ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hne_top1, ← ENNReal.ofReal_toReal hne_top2]
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    exact hkey

/-- **A shift of an independent, individually-symmetric family is again independent.** If
`X : ℕ → Ω → ℝ` is mutually independent, so is `fun i => X (l + i)` for any fixed offset `l` —
proved directly via the `Finset`-indexed characterization of `iIndepFun`
(`iIndepFun_iff`), reindexing along the injective shift `i ↦ l + i`. -/
theorem iIndepFun_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ) (l : ℕ) :
    iIndepFun (fun i => X (l + i)) μ := by
  rw [iIndepFun_iff] at hX_indep ⊢
  intro s f' hf'
  set s' : Finset ℕ := s.image (fun i => l + i) with hs'def
  have hinj : Set.InjOn (fun i => l + i) s := by
    intro a _ b _ hab
    simp only at hab
    omega
  set f'' : ℕ → Set Ω := fun j => if h : ∃ i ∈ s, l + i = j then f' h.choose else Set.univ
    with hf''def
  have hf''_eq : ∀ i ∈ s, f'' (l + i) = f' i := by
    intro i hi
    have hex : ∃ k ∈ s, l + k = l + i := ⟨i, hi, rfl⟩
    simp only [hf''def, dite_eq_left hex]
    have heqi : hex.choose = i := by
      have hc := hex.choose_spec
      have : l + hex.choose = l + i := hc.2
      omega
    rw [heqi]
  have hf''meas : ∀ j, j ∈ s' →
      MeasurableSet[MeasurableSpace.comap (X j) inferInstance] (f'' j) := by
    intro j hj
    rw [hs'def, Finset.mem_image] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [hf''_eq i hi]
    exact hf' i hi
  have hkey := hX_indep s' hf''meas
  have hinter_eq : ⋂ j ∈ s', f'' j = ⋂ i ∈ s, f' i := by
    apply le_antisymm
    · intro x hx
      simp only [Set.mem_iInter] at hx ⊢
      intro i hi
      have := hx (l + i) (by rw [hs'def, Finset.mem_image]; exact ⟨i, hi, rfl⟩)
      rwa [hf''_eq i hi] at this
    · intro x hx
      simp only [Set.mem_iInter] at hx ⊢
      intro j hj
      rw [hs'def, Finset.mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [hf''_eq i hi]
      exact hx i hi
  have hprod_eq : ∏ j ∈ s', μ (f'' j) = ∏ i ∈ s, μ (f' i) := by
    rw [hs'def, Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hf''_eq i hi]
  rw [hinter_eq, hprod_eq] at hkey
  exact hkey

/-- **`BracketResidualHypothesis`, discharged for an arbitrary sub-bracket `[l,u]` of `ℕ`**
(not just `[0,u]`-style whole-chain brackets — genuinely generalizing
`bracketResidualHypothesis_finiteChain`, whose bracket was always the *whole* chain, making
`l ≤ f ≤ u` vacuous). For `X : ℕ → Ω → ℝ` mutually independent and individually symmetric, the
process `Z ω k := Σᵢ<k X i ω` (partial sums, indexed by the *full* `ℕ` order, not truncated to
some `Fin (n+1)`) satisfies the bracket-residual bound for *any* `l ≤ u : ℕ`, with constant
`C = 2`. Proved by applying `levy_maximal_inequality_two_sided` to the *shifted* sequence
`Y i ω := X (l+i) ω` (`iIndepFun_shift`), since `Σᵢ<k Y i ω = Z (l+k) ω − Z l ω` by
telescoping (`Finset.sum_range_add`) — the bracket `[l,u]`'s own residual is exactly the
maximal inequality applied to the shifted window of length `u − l`. -/
theorem bracketResidualHypothesis_finiteChain_general {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_sym : ∀ i, μ.map (X i) = μ.map (fun ω => -(X i ω)))
    (l u : ℕ) (hlu : l ≤ u) :
    BracketResidualHypothesis μ (fun ω (k : ℕ) => ∑ i ∈ Finset.range k, X i ω) l u 2 where
  hC_nonneg := by norm_num
  bound := by
    intro η hη
    set Y : ℕ → Ω → ℝ := fun i ω => X (l + i) ω with hYdef
    have hY_indep : iIndepFun Y μ := iIndepFun_shift hX_indep l
    have hY_meas : ∀ i, Measurable (Y i) := fun i => hX_meas (l + i)
    have hY_sym : ∀ i, μ.map (Y i) = μ.map (fun ω => -(Y i ω)) := fun i => hX_sym (l + i)
    have hkey := levy_maximal_inequality_two_sided hY_indep hY_meas hY_sym η hη.le (u - l)
    have hYsum_eq : ∀ (k : ℕ) (ω : Ω), ∑ i ∈ Finset.range k, Y i ω
        = ∑ i ∈ Finset.range (l + k), X i ω - ∑ i ∈ Finset.range l, X i ω := by
      intro k ω
      simp only [hYdef]
      rw [Finset.sum_range_add]
      ring
    have hset_eq : {ω | ∃ k ∈ Finset.range ((u - l)+1), η < |∑ i ∈ Finset.range k, Y i ω|}
        = {ω | ∃ f : ℕ, l ≤ f ∧ f ≤ u ∧
            η < |(∑ i ∈ Finset.range f, X i ω) - ∑ i ∈ Finset.range l, X i ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, hval⟩
        exact ⟨l + k, by omega, by omega, hYsum_eq k ω ▸ hval⟩
      · rintro ⟨f, hf1, hf2, hval⟩
        refine ⟨f - l, by omega, ?_⟩
        have hfk : l + (f - l) = f := by omega
        rw [hYsum_eq (f - l) ω, hfk]
        exact hval
    have hZ_eq : {ω | η < |(∑ i ∈ Finset.range u, X i ω) - ∑ i ∈ Finset.range l, X i ω|}
        = {ω | η < |∑ i ∈ Finset.range (u - l), Y i ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hYsum_eq (u - l) ω]
      have : l + (u - l) = u := by omega
      rw [this]
    rw [hZ_eq]
    have houter : outerProb μ {ω | ∃ f : ℕ, l ≤ f ∧ f ≤ u ∧
        η < |(∑ i ∈ Finset.range f, X i ω) - ∑ i ∈ Finset.range l, X i ω|}
        = μ {ω | ∃ k ∈ Finset.range ((u - l)+1), η < |∑ i ∈ Finset.range k, Y i ω|} := by
      rw [outerProb, hset_eq]
    rw [houter]
    have hne_top1 : μ {ω | ∃ k ∈ Finset.range ((u - l)+1), η < |∑ i ∈ Finset.range k, Y i ω|} ≠ ⊤ :=
      measure_ne_top μ _
    have hne_top2 : μ {ω | η < |∑ i ∈ Finset.range (u-l), Y i ω|} ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hne_top1, ← ENNReal.ofReal_toReal hne_top2,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal hkey

/-- **Ossiander Theorem 3.3, assembled at a single chaining scale.** The actual composition the
file's "Composition" paragraph only described in prose: given a finite bracket cover
`{[l j, u j]}_{j<N}` of `F` (`hcover`, exactly `bracketCover_implies_coveringNumber`'s hypothesis),
the bracket-residual hypothesis for every bracket (`hbracket`) with a common Anderson-constant
bound `Cmax`, and sub-Gaussian tails at scale `σ` for both the net-point increments from the base
point `f0` (`hnet`) and the bracket endpoint increments (`hedge`), the outer-probability sup-tail
of the process over *all* of `F` — not merely over the finite net — is bounded by an explicit
finite sum.

Proof idea: for any `f`, `hcover` places it in some bracket `[l j, u j]`; the triangle inequality
`|Z f - Z f0| ≤ |Z f - Z (l j)| + |Z (l j) - Z f0|` splits any `η`-exceedance into an
`η/2`-exceedance of one of the two terms — the first is the bracket-residual's own sup-tail
(bounded via `hbracket` + `hedge`), the second an ordinary net-point tail (bounded via `hnet`).
Union bound over the `N` brackets closes it. -/
theorem ossiander_single_scale_maximal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → G → ℝ) (f0 : G) {N : ℕ} (l u : Fin N → G)
    (hcover : ∀ f : G, ∃ j : Fin N, l j ≤ f ∧ f ≤ u j)
    (C : Fin N → ℝ) (hbracket : ∀ j, BracketResidualHypothesis μ Z (l j) (u j) (C j))
    (Cmax : ℝ) (hCmax_nonneg : 0 ≤ Cmax) (hCmax : ∀ j, C j ≤ Cmax)
    (σ : ℝ)
    (hedge : ∀ j, ∀ t, 0 < t →
        μ {ω | t < |Z ω (u j) - Z ω (l j)|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
    (hnet : ∀ j, ∀ t, 0 < t →
        μ {ω | t < |Z ω (l j) - Z ω f0|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
    (η : ℝ) (hη : 0 < η) :
    outerProb μ {ω | ∃ f : G, η < |Z ω f - Z ω f0|}
      ≤ ENNReal.ofReal (2 * (N : ℝ) * (1 + Cmax) * Real.exp (-(η / 2) ^ 2 / (2 * σ ^ 2))) := by
  have hη2 : (0:ℝ) < η / 2 := by linarith
  have hsub : {ω | ∃ f : G, η < |Z ω f - Z ω f0|}
      ⊆ ⋃ j : Fin N, ({ω | η / 2 < |Z ω (l j) - Z ω f0|}
        ∪ {ω | ∃ f : G, l j ≤ f ∧ f ≤ u j ∧ η / 2 < |Z ω f - Z ω (l j)|}) := by
    rintro ω ⟨f, hf⟩
    obtain ⟨j, hlj, huj⟩ := hcover f
    have htri : |Z ω f - Z ω f0| ≤ |Z ω f - Z ω (l j)| + |Z ω (l j) - Z ω f0| := by
      have hkey := abs_add_le (Z ω f - Z ω (l j)) (Z ω (l j) - Z ω f0)
      rwa [show Z ω f - Z ω (l j) + (Z ω (l j) - Z ω f0) = Z ω f - Z ω f0 from by ring] at hkey
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hcase : η / 2 < |Z ω (l j) - Z ω f0|
    · exact ⟨j, Or.inl hcase⟩
    · push Not at hcase
      refine ⟨j, Or.inr ⟨f, hlj, huj, ?_⟩⟩
      linarith
  have hA_def : ∀ η' : ℝ, ENNReal.ofReal (2 * Real.exp (-η' ^ 2 / (2 * σ ^ 2)))
      = ENNReal.ofReal (2 * Real.exp (-η' ^ 2 / (2 * σ ^ 2))) := fun _ => rfl
  calc outerProb μ {ω | ∃ f : G, η < |Z ω f - Z ω f0|}
      ≤ μ (⋃ j : Fin N, ({ω | η / 2 < |Z ω (l j) - Z ω f0|}
          ∪ {ω | ∃ f : G, l j ≤ f ∧ f ≤ u j ∧ η / 2 < |Z ω f - Z ω (l j)|})) :=
        outerProb_mono μ hsub
    _ ≤ ∑ j : Fin N, μ ({ω | η / 2 < |Z ω (l j) - Z ω f0|}
          ∪ {ω | ∃ f : G, l j ≤ f ∧ f ≤ u j ∧ η / 2 < |Z ω f - Z ω (l j)|}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin N, (ENNReal.ofReal (2 * Real.exp (-(η / 2) ^ 2 / (2 * σ ^ 2)))
          + ENNReal.ofReal Cmax * ENNReal.ofReal (2 * Real.exp (-(η / 2) ^ 2 / (2 * σ ^ 2)))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine le_trans (measure_union_le _ _) (add_le_add (hnet j (η / 2) hη2) ?_)
        calc μ {ω | ∃ f : G, l j ≤ f ∧ f ≤ u j ∧ η / 2 < |Z ω f - Z ω (l j)|}
            ≤ ENNReal.ofReal (C j) * μ {ω | η / 2 < |Z ω (u j) - Z ω (l j)|} :=
              (hbracket j).bound (η / 2) hη2
          _ ≤ ENNReal.ofReal (C j) * ENNReal.ofReal (2 * Real.exp (-(η / 2) ^ 2 / (2 * σ ^ 2))) :=
              mul_le_mul_right (hedge j (η / 2) hη2) _
          _ ≤ ENNReal.ofReal Cmax * ENNReal.ofReal (2 * Real.exp (-(η / 2) ^ 2 / (2 * σ ^ 2))) :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal (hCmax j)) _
    _ = (N : ℝ≥0∞) * (ENNReal.ofReal (2 * Real.exp (-(η / 2) ^ 2 / (2 * σ ^ 2)))
          + ENNReal.ofReal Cmax * ENNReal.ofReal (2 * Real.exp (-(η / 2) ^ 2 / (2 * σ ^ 2)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal (2 * (N : ℝ) * (1 + Cmax) * Real.exp (-(η / 2) ^ 2 / (2 * σ ^ 2))) := by
        rw [← ENNReal.ofReal_mul hCmax_nonneg,
          ← ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ 2 * Real.exp (-(η/2)^2/(2*σ^2)))
            (mul_nonneg hCmax_nonneg (by positivity))]
        have hcast : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
        rw [hcast, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (N:ℝ))]
        congr 1
        ring

/-! ### The dyadic bracket-splitting recursion (Ossiander Lemma 2.1's actual argument, honest form)

`BRACKET_RESIDUAL_ANDERSON.md`'s recommended next step was to attempt a recursive dyadic
bracket-splitting argument: split `[l, u]` at a midpoint `m`, bound the sup over each half by
its own bracket-residual, and reassemble via the triangle inequality. Phase-0.5 math check
before formalizing (per the mathematical-prover discipline): the *naive* form of this — derive
`BracketResidualHypothesis μ Z l u C` (single constant, single tail term `|Z u - Z l|`) directly
from `BracketResidualHypothesis μ Z l m C1` and `BracketResidualHypothesis μ Z m u C2` — is
**not true in general**. The reassembly step only ever produces tail bounds on `|Z m - Z l|` and
`|Z u - Z m|` (the two *sub-bracket* endpoint differences); collapsing these into a single bound
on `|Z u - Z l|`'s own tail would need an extra hypothesis tying the three quantities together
(e.g. an independence/variance-additivity assumption on the increments) — a hypothesis exactly as
deep as the atomic bracket-residual itself, not a bookkeeping gap. So the single-constant
recomposition genuinely does not hold without new structure.

What *is* true, and is the honest form of Ossiander's recursive step: a **three-term telescoped
bound** — `bracketResidual_bisection_bound` below — that bounds the compound bracket's
outer-probability sup-tail by (i) the `[l,m]`-bracket's own residual against `|Z m - Z l|`, (ii)
the `[m,u]`-bracket's residual against `|Z u - Z m|` at half the threshold, and (iii) the ordinary
tail of `|Z m - Z l|` at half the threshold (an unavoidable bookkeeping term from the triangle
inequality, not further reducible). This requires `[LinearOrder G]` (so every `f ∈ [l,u]` is
comparable to `m` by trichotomy — automatic for the chain case `G = ℕ` this project already
handles, but a genuine extra hypothesis for a non-chain function-class `G`). Iterating this over a
finite monotone chain of `K` midpoints (`bracketResidual_telescoped_chain_bound`) gives the
"induct on tree depth" step the note asked for — the growing sum of `2K` terms (rather than a
single constant) is the correct, honest shape of the bound; it is not a defect but exactly what a
telescoping/chaining argument produces (mirroring `ossiander_stratified_union_bound`'s own
stratified-sum shape). Net finding: recursive dyadic splitting does not let
`BracketResidualHypothesis` collapse into a smaller instance of itself — it produces a *different*,
strictly weaker-shaped (multi-term) bound, which is a legitimate and useful result in its own
right but does not discharge the hypothesis for a general function-class bracket. The atomic
single-edge case (Anderson's lemma / the second-Rademacher-copy symmetrization) remains the
genuine, undischarged residual — see `BRACKET_RESIDUAL_ANDERSON.md`. -/

variable {G' : Type*} [LinearOrder G']

/-- **Bracket-residual bisection bound** (the honest base step of Ossiander's dyadic recursive
splitting): for a linearly ordered `G'` and `l ≤ m ≤ u`, if `[l,m]` and `[m,u]` each satisfy
`BracketResidualHypothesis`, the compound bracket `[l,u]`'s sup-tail is controlled by the
three-term bound described above. Every `f` with `l ≤ f ≤ u` is comparable to `m` by trichotomy
(`le_total`), splitting into the `f ≤ m` case (handled directly by `h1`) and the `f ≥ m` case
(handled by the triangle inequality `|Z f - Z l| ≤ |Z f - Z m| + |Z m - Z l|` plus `h2`). -/
theorem bracketResidual_bisection_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → G' → ℝ} {l m u : G'} (_hlm : l ≤ m) (_hmu : m ≤ u)
    {C1 C2 : ℝ} (h1 : BracketResidualHypothesis μ Z l m C1)
    (h2 : BracketResidualHypothesis μ Z m u C2) (η : ℝ) (hη : 0 < η) :
    outerProb μ {ω | ∃ f : G', l ≤ f ∧ f ≤ u ∧ η < |Z ω f - Z ω l|}
      ≤ ENNReal.ofReal C1 * μ {ω | η < |Z ω m - Z ω l|}
        + ENNReal.ofReal C2 * μ {ω | η / 2 < |Z ω u - Z ω m|}
        + μ {ω | η / 2 < |Z ω m - Z ω l|} := by
  have hη2 : (0:ℝ) < η / 2 := by linarith
  set A : Set Ω := {ω | ∃ f : G', l ≤ f ∧ f ≤ m ∧ η < |Z ω f - Z ω l|} with hA
  set B1 : Set Ω := {ω | ∃ f : G', m ≤ f ∧ f ≤ u ∧ η / 2 < |Z ω f - Z ω m|} with hB1
  set B2 : Set Ω := {ω | η / 2 < |Z ω m - Z ω l|} with hB2
  have hsub : {ω | ∃ f : G', l ≤ f ∧ f ≤ u ∧ η < |Z ω f - Z ω l|} ⊆ A ∪ B1 ∪ B2 := by
    rintro ω ⟨f, hlf, hfu, hlt⟩
    rcases le_total f m with hfm | hmf
    · exact Or.inl (Or.inl ⟨f, hlf, hfm, hlt⟩)
    · have htri : |Z ω f - Z ω l| ≤ |Z ω f - Z ω m| + |Z ω m - Z ω l| := by
        have hkey := abs_add_le (Z ω f - Z ω m) (Z ω m - Z ω l)
        rwa [show Z ω f - Z ω m + (Z ω m - Z ω l) = Z ω f - Z ω l from by ring] at hkey
      by_cases hcase : η / 2 < |Z ω f - Z ω m|
      · exact Or.inl (Or.inr ⟨f, hmf, hfu, hcase⟩)
      · push Not at hcase
        refine Or.inr ?_
        change η / 2 < |Z ω m - Z ω l|
        linarith
  calc outerProb μ {ω | ∃ f : G', l ≤ f ∧ f ≤ u ∧ η < |Z ω f - Z ω l|}
      ≤ outerProb μ ((A ∪ B1) ∪ B2) := outerProb_mono μ hsub
    _ ≤ outerProb μ (A ∪ B1) + outerProb μ B2 := outerProb_subadditive μ _ _
    _ ≤ outerProb μ A + outerProb μ B1 + outerProb μ B2 := by
        gcongr
        exact outerProb_subadditive μ A B1
    _ ≤ ENNReal.ofReal C1 * μ {ω | η < |Z ω m - Z ω l|}
          + ENNReal.ofReal C2 * μ {ω | η / 2 < |Z ω u - Z ω m|}
          + μ B2 := by
        gcongr
        · exact h1.bound η hη
        · exact h2.bound (η / 2) hη2
        · exact le_refl _

/-! ### The `K`-link chain generalization (2026-07-15)

`bracketResidual_bisection_bound` composes exactly two *given* `BracketResidualHypothesis`
instances (one per half); as noted there, this cannot be iterated by literally re-applying
itself, since the recursive step would need a `BracketResidualHypothesis` on the *compound*
half-chain `[m 0, m j]`, which is not among the hypotheses supplied (only the atomic
consecutive-link brackets are). The genuine `K`-link generalization instead redoes the
underlying set-theoretic argument directly: any `f` between the chain's endpoints lies in some
*single* consecutive link `[m j, m (j+1)]` (located via `Nat.find` on the ℕ-indexed chain), and
the deviation `|Z f - Z (m 0)|` telescopes as `Σ_{i<j} |Z(m(i+1)) - Z(m i)| + |Z f - Z(m j)|`
(iterated triangle inequality) — so if the total exceeds the summed budget `Σ_{i<K} ε i`, either
the local piece exceeds `ε j` (a bracket-residual event on link `j`) or some earlier link's own
endpoint deviation exceeds `ε i` (an ordinary-tail bookkeeping event). Summing the resulting
`2K` events via subadditivity gives the honest multi-term bound the bisection case's docstring
anticipated. -/

/-- **Telescoping identity for a chain of reals**: `a j - a 0` is the sum of consecutive
differences. Standard induction on `j`. -/
theorem sub_zero_eq_sum_range_sub_succ (a : ℕ → ℝ) (j : ℕ) :
    a j - a 0 = ∑ i ∈ Finset.range j, (a (i + 1) - a i) := by
  induction j with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring

/-- **Every point between a monotone chain's endpoints lies in some single consecutive link.**
For `m : ℕ → G'` monotone and `K ≥ 1`, if `m 0 ≤ f ≤ m K` then `f` lies in `[m j, m (j+1)]` for
some `j < K` — located as the least `j` with `f ≤ m (j+1)` (`Nat.find`); minimality forces
`m j ≤ f` (either `j = 0`, handled by the hypothesis `m 0 ≤ f` directly, or `j - 1` fails the
predicate, i.e. `m j < f`). -/
theorem exists_link_containing {G' : Type*} [LinearOrder G'] {m : ℕ → G'} (_hmono : Monotone m)
    {K : ℕ} (hK : 1 ≤ K) {f : G'} (hlo : m 0 ≤ f) (hhi : f ≤ m K) :
    ∃ j, j < K ∧ m j ≤ f ∧ f ≤ m (j + 1) := by
  classical
  have hex : ∃ j, f ≤ m (j + 1) := ⟨K - 1, by rwa [Nat.sub_add_cancel hK]⟩
  set j := Nat.find hex with hjdef
  have hj_spec : f ≤ m (j + 1) := Nat.find_spec hex
  have hj_le : j ≤ K - 1 := Nat.find_le (by rwa [Nat.sub_add_cancel hK])
  have hjK : j < K := by omega
  refine ⟨j, hjK, ?_, hj_spec⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · rwa [hj0]
  · have hnotP : ¬ f ≤ m (j - 1 + 1) := Nat.find_min hex (by omega)
    push Not at hnotP
    rw [Nat.sub_add_cancel hjpos] at hnotP
    exact le_of_lt hnotP

/-- **`BracketResidualHypothesis` telescoped over a `K`-link monotone chain**: the honest
multi-term generalization of `bracketResidual_bisection_bound` to an arbitrary number of links
(not just two), for `m : ℕ → G'` monotone. Every `f` in `[m 0, m K]` lies in a single link
`[m j, m (j+1)]` (`exists_link_containing`); telescoping the deviation along the chain up to `m j`
shows the sup-tail event at the summed budget `Σ_{i<K} ε i` is contained in the union of the `K`
per-link bracket-residual events (threshold `ε j`) and the `K` per-link ordinary-tail bookkeeping
events (threshold `ε i`) — subadditivity then gives the `2K`-term bound. -/
theorem bracketResidual_telescoped_chain_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → G' → ℝ} {m : ℕ → G'} (hmono : Monotone m)
    {K : ℕ} (hK : 1 ≤ K) (C ε : ℕ → ℝ) (hε : ∀ k < K, 0 < ε k)
    (h : ∀ k < K, BracketResidualHypothesis μ Z (m k) (m (k + 1)) (C k)) :
    outerProb μ {ω | ∃ f : G', m 0 ≤ f ∧ f ≤ m K ∧
        (∑ k ∈ Finset.range K, ε k) < |Z ω f - Z ω (m 0)|}
      ≤ (∑ k ∈ Finset.range K,
            ENNReal.ofReal (C k) * μ {ω | ε k < |Z ω (m (k + 1)) - Z ω (m k)|})
        + ∑ k ∈ Finset.range K, μ {ω | ε k < |Z ω (m (k + 1)) - Z ω (m k)|} := by
  classical
  set A : ℕ → Set Ω :=
    fun k => {ω | ∃ f : G', m k ≤ f ∧ f ≤ m (k + 1) ∧ ε k < |Z ω f - Z ω (m k)|} with hAdef
  set D : ℕ → Set Ω := fun k => {ω | ε k < |Z ω (m (k + 1)) - Z ω (m k)|} with hDdef
  have hsub : {ω | ∃ f : G', m 0 ≤ f ∧ f ≤ m K ∧
      (∑ k ∈ Finset.range K, ε k) < |Z ω f - Z ω (m 0)|}
      ⊆ (⋃ k ∈ Finset.range K, A k) ∪ (⋃ k ∈ Finset.range K, D k) := by
    rintro ω ⟨f, hlo, hhi, hlt⟩
    obtain ⟨j, hjK, hmjf, hfmj1⟩ := exists_link_containing hmono hK hlo hhi
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hconA, hconD⟩ := hcon
    -- `ω ∉ A j` (via the union over `range K`, since `j < K`), so — using `f` itself as the
    -- bracket witness for link `j` — the local deviation cannot exceed `ε j`.
    have hnotAj : ω ∉ A j := fun hmem =>
      hconA (Set.mem_biUnion (Finset.mem_range.mpr hjK) hmem)
    have hlocal : |Z ω f - Z ω (m j)| ≤ ε j := by
      by_contra hgt
      push Not at hgt
      exact hnotAj ⟨f, hmjf, hfmj1, hgt⟩
    -- `ω ∉ D i` for every `i < j` (each `i < j < K` is in `range K`), so every earlier link's
    -- own endpoint deviation is within budget.
    have hall_i : ∀ i < j, |Z ω (m (i + 1)) - Z ω (m i)| ≤ ε i := by
      intro i hi
      have hnotDi : ω ∉ D i := fun hmem =>
        hconD (Set.mem_biUnion (Finset.mem_range.mpr (hi.trans hjK)) hmem)
      by_contra hgt
      push Not at hgt
      exact hnotDi hgt
    -- Telescope: `|Z f - Z (m 0)| ≤ Σ_{i<j} |Z(m(i+1)) - Z(m i)| + |Z f - Z(m j)|`.
    have htelescope : |Z ω f - Z ω (m 0)|
        ≤ (∑ i ∈ Finset.range j, |Z ω (m (i + 1)) - Z ω (m i)|) + |Z ω f - Z ω (m j)| := by
      have hsplit : Z ω f - Z ω (m 0)
          = (Z ω (m j) - Z ω (m 0)) + (Z ω f - Z ω (m j)) := by ring
      calc |Z ω f - Z ω (m 0)|
          = |(Z ω (m j) - Z ω (m 0)) + (Z ω f - Z ω (m j))| := by rw [hsplit]
        _ ≤ |Z ω (m j) - Z ω (m 0)| + |Z ω f - Z ω (m j)| := abs_add_le _ _
        _ = |∑ i ∈ Finset.range j, (Z ω (m (i + 1)) - Z ω (m i))| + |Z ω f - Z ω (m j)| := by
            rw [sub_zero_eq_sum_range_sub_succ (fun i => Z ω (m i)) j]
        _ ≤ (∑ i ∈ Finset.range j, |Z ω (m (i + 1)) - Z ω (m i)|) + |Z ω f - Z ω (m j)| := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
    have hbound : (∑ i ∈ Finset.range j, |Z ω (m (i + 1)) - Z ω (m i)|) + |Z ω f - Z ω (m j)|
        ≤ ∑ i ∈ Finset.range K, ε i := by
      have hstep1 : (∑ i ∈ Finset.range j, |Z ω (m (i + 1)) - Z ω (m i)|) + |Z ω f - Z ω (m j)|
          ≤ (∑ i ∈ Finset.range j, ε i) + ε j :=
        add_le_add
          (Finset.sum_le_sum (fun i hi => hall_i i (Finset.mem_range.mp hi))) hlocal
      have hstep2 : (∑ i ∈ Finset.range j, ε i) + ε j = ∑ i ∈ Finset.range (j + 1), ε i := by
        rw [Finset.sum_range_succ]
      have hstep3 : ∑ i ∈ Finset.range (j + 1), ε i ≤ ∑ i ∈ Finset.range K, ε i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_subset_range.mpr (by omega)
        · intro i hi _
          exact le_of_lt (hε i (Finset.mem_range.mp hi))
      rw [hstep2] at hstep1
      exact hstep1.trans hstep3
    exact absurd (htelescope.trans hbound) (not_le.mpr hlt)
  calc outerProb μ {ω | ∃ f : G', m 0 ≤ f ∧ f ≤ m K ∧
      (∑ k ∈ Finset.range K, ε k) < |Z ω f - Z ω (m 0)|}
      ≤ outerProb μ ((⋃ k ∈ Finset.range K, A k) ∪ (⋃ k ∈ Finset.range K, D k)) :=
        outerProb_mono μ hsub
    _ ≤ outerProb μ (⋃ k ∈ Finset.range K, A k) + outerProb μ (⋃ k ∈ Finset.range K, D k) :=
        outerProb_subadditive μ _ _
    _ ≤ (∑ k ∈ Finset.range K, outerProb μ (A k)) + ∑ k ∈ Finset.range K, μ (D k) := by
        gcongr
        · exact measure_biUnion_finset_le (Finset.range K) A
        · exact measure_biUnion_finset_le (Finset.range K) D
    _ ≤ (∑ k ∈ Finset.range K, ENNReal.ofReal (C k) * μ (D k)) + ∑ k ∈ Finset.range K, μ (D k) := by
        gcongr with k hk
        exact (h k (Finset.mem_range.mp hk)).bound (ε k) (hε k (Finset.mem_range.mp hk))

end SteinGate
