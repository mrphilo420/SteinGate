/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# M2c residual: a concrete lattice-embedded discharge of the infinite-`B` tail certificate

**Main result.** *Construct a genuine countably-infinite, discrete site set `B` (a quadrant
lattice `ℕ × ℕ` embedded in `Plane`) and prove — with an explicit closed-form bound, via a
shell-counting argument — that the tail-summability certificate `expDecayMixing_dependent_set`
needs for infinite `B` is satisfiable, closing the last honest gap flagged in that theorem's
scope note.*

`FoellmerBridge.lean`'s `expDecayMixing_dependent_set` reaches arbitrary (possibly infinite)
`B : Set Plane`, but only *conditional on* the caller supplying a per-site distance function `dA`
and a finite bound `S` on `Σ'_{k:B} exp(-λ·dA k)` — this file supplies both, concretely, for a
genuinely infinite `B`.

## Why the certificate needs `B` to be discrete (not literally arbitrary `Set Plane`)

`Plane := EuclideanSpace ℝ (Fin 2)` is the *continuum*. For `B` an uncountable subset (e.g. an
open ball), `Σ'_{k:B} ENNReal.ofReal (exp (-λ·dA k))` is a `tsum` of *strictly positive* terms
over an uncountable index set — always `⊤` in `ℝ≥0∞`, regardless of how fast the summand decays,
since a tsum of positive terms is finite only over a countable support. So no `dA`/`S` pair can
ever discharge the certificate for genuinely uncountable `B`; this is not a gap in this
project's method, it is a hard fact about any mechanism built by summing per-site contributions.
The natural (and, for a Gibbs/Bolthausen-blocking application, the *actually relevant*) scope is
therefore a **discrete, countable** `B` — which is exactly what this file constructs.

## The construction

* `latticeEmbed : ℕ × ℕ → Plane` — a quadrant lattice embedded via coordinate injection
  (`EuclideanSpace.equiv`), proved injective (`latticeEmbed_injective`).
* `latticeCoordDist : Plane → ℝ` — the `L∞` coordinate distance from the origin, defined on *all*
  of `Plane` (not just the lattice) via direct coordinate projection, so it composes with
  `expDecayMixing_dependent_set`'s `dA : Plane → ℝ` signature; `latticeCoordDist_embed` shows it
  restricts to the expected `max (m, n)` on lattice points.
* `tsum_exp_neg_latticeCoordDist_le` — the shell-counting bound itself: since
  `max (m, n) ≥ (m + n) / 2`, the 2-D lattice sum factors into a *product* of two independent
  1-D geometric-type sums (`ENNReal.tsum_prod'`), each finite by `KunschDecay.lean`'s
  `expDecay_implies_summable` — no explicit shell-cardinality combinatorics needed at all.
* `tsum_latticeCoordDist_range_le` — reindexes the bound along `latticeEmbed`'s injectivity
  (`Equiv.ofInjective`) to the actual site-set form `Σ'_{k : Set.range latticeEmbed}, ...`
  `expDecayMixing_dependent_set` consumes.
* `expDecayMixing_dependent_lattice` — the final composition: for this concrete `B`, given a
  geometric-compatibility hypothesis (`hgeom`) relating the caller's abstract `h.d` to the
  lattice's own coordinate distance — an explicit, checkable per-model assumption, since `h.d`
  is otherwise a fully opaque semimetric the caller supplies — the dependent-case decay bound
  holds with **no summability/tail-bound hypothesis left to discharge**, only `h`, `hfoellmer`,
  and `hgeom` (the same three named-hypothesis inputs the rest of this development's M2c chain
  already carries).

## Honest scope boundary

This closes the *tail-summability* half of the infinite-`B` residual concretely. It does **not**
construct a concrete `DobrushinContraction Plane` or `FoellmerCovarianceHypothesis` term — those
remain named interface hypotheses exactly as everywhere else in this development (Föllmer's
Lemma 2.3 is still genuinely-Gibbs content Mathlib has no formalism for). `hgeom` is a new,
explicit, checkable geometric assumption a user instantiating a concrete `h` would need to
verify — it is not free, but it is finite and checkable, matching the project's established
"named hypothesis, kernel-proved chaining" pattern.
-/
import Mathlib
import SteinGate.Lattice.Integrability
import SteinGate.Lattice.KunschDecay
import SteinGate.Coupling.FoellmerBridge

namespace SteinGate

open MeasureTheory
open scoped ENNReal

/-- **A quadrant lattice `ℕ × ℕ` embedded in `Plane`**, via direct coordinate injection. -/
noncomputable def latticeEmbed (p : ℕ × ℕ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then (p.1 : ℝ) else (p.2 : ℝ))

/-- **`latticeEmbed` is injective** — distinct lattice pairs give distinct points of `Plane`,
since they differ in at least one coordinate. -/
theorem latticeEmbed_injective : Function.Injective latticeEmbed := by
  intro p q hpq
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := by
    have := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ) hpq) 0
    simpa [latticeEmbed] using this
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := by
    have := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ) hpq) 1
    simpa [latticeEmbed] using this
  ext
  · exact_mod_cast h0
  · exact_mod_cast h1

/-- **The `L∞` coordinate distance from the origin**, defined on all of `Plane` via direct
coordinate projection (so it composes with `expDecayMixing_dependent_set`'s `dA : Plane → ℝ`). -/
noncomputable def latticeCoordDist (k : Plane) : ℝ :=
  max |(EuclideanSpace.equiv (Fin 2) ℝ) k 0| |(EuclideanSpace.equiv (Fin 2) ℝ) k 1|

/-- **`latticeCoordDist` restricts to `max (m, n)` on lattice points.** -/
theorem latticeCoordDist_embed (p : ℕ × ℕ) :
    latticeCoordDist (latticeEmbed p) = max (p.1 : ℝ) (p.2 : ℝ) := by
  unfold latticeCoordDist latticeEmbed
  simp

/-- **The shell-counting bound, via the `max ≥ average` trick**: since
`max (m, n) ≥ (m + n) / 2`, the 2-D lattice tail sum is dominated by a *product* of two
independent 1-D geometric-type sums, each finite by `expDecay_implies_summable` — no explicit
shell-cardinality enumeration needed. -/
theorem tsum_exp_neg_latticeCoordDist_le (lam : ℝ) (hlam : 0 < lam) :
    (∑' p : ℕ × ℕ, ENNReal.ofReal (Real.exp (-(lam) * max (p.1 : ℝ) (p.2 : ℝ))))
      ≤ ENNReal.ofReal ((∑' n : ℕ, Real.exp (-(lam / 2) * (n : ℝ))) ^ 2) := by
  have hsummable : Summable (fun n : ℕ => Real.exp (-(lam / 2) * (n : ℝ))) :=
    expDecay_implies_summable (by linarith)
  calc ∑' p : ℕ × ℕ, ENNReal.ofReal (Real.exp (-(lam) * max (p.1 : ℝ) (p.2 : ℝ)))
      ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal
          (Real.exp (-(lam / 2) * (p.1 : ℝ)) * Real.exp (-(lam / 2) * (p.2 : ℝ))) := by
        apply ENNReal.tsum_le_tsum
        intro p
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmax : (p.1 : ℝ) + (p.2 : ℝ) ≤ 2 * max (p.1 : ℝ) (p.2 : ℝ) := by
          rcases le_total (p.1 : ℝ) (p.2 : ℝ) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        nlinarith [hlam]
    _ = ∑' p : ℕ × ℕ, ENNReal.ofReal (Real.exp (-(lam / 2) * (p.1 : ℝ)))
          * ENNReal.ofReal (Real.exp (-(lam / 2) * (p.2 : ℝ))) := by
        apply tsum_congr
        intro p
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(lam / 2) * (m : ℝ)))
          * ENNReal.ofReal (Real.exp (-(lam / 2) * (n : ℝ))) := by
        rw [ENNReal.tsum_prod']
    _ = (∑' m : ℕ, ENNReal.ofReal (Real.exp (-(lam / 2) * (m : ℝ))))
          * (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(lam / 2) * (n : ℝ)))) := by
        rw [← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro m
        rw [ENNReal.tsum_mul_left]
    _ = (ENNReal.ofReal (∑' n : ℕ, Real.exp (-(lam / 2) * (n : ℝ)))) ^ 2 := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le) hsummable]
        ring
    _ = ENNReal.ofReal ((∑' n : ℕ, Real.exp (-(lam / 2) * (n : ℝ))) ^ 2) := by
        rw [ENNReal.ofReal_pow (tsum_nonneg (fun n => (Real.exp_pos _).le))]

/-- **The concrete summability certificate**: for the countably-infinite quadrant-lattice
`B := Set.range latticeEmbed` and the per-site distance `dA := latticeCoordDist`, the tail
`Σ'_{k:B} exp(-λ·dA k)` is finite, with an explicit closed-form bound — exactly the shell-
counting discharge `expDecayMixing_dependent_set`'s `hStail` needs, for this genuinely discrete,
countably-infinite `B`. -/
theorem tsum_latticeCoordDist_range_le (lam : ℝ) (hlam : 0 < lam) :
    (∑' k : (Set.range latticeEmbed), ENNReal.ofReal (Real.exp (-(lam) * latticeCoordDist k)))
      ≤ ENNReal.ofReal ((∑' n : ℕ, Real.exp (-(lam / 2) * (n : ℝ))) ^ 2) := by
  rw [← Equiv.tsum_eq (Equiv.ofInjective latticeEmbed latticeEmbed_injective)]
  have heq : ∀ p : ℕ × ℕ,
      ENNReal.ofReal (Real.exp (-(lam) *
        latticeCoordDist ((Equiv.ofInjective latticeEmbed latticeEmbed_injective) p)))
      = ENNReal.ofReal (Real.exp (-(lam) * max (p.1 : ℝ) (p.2 : ℝ))) := by
    intro p
    congr 2
    have hcoe : ((Equiv.ofInjective latticeEmbed latticeEmbed_injective) p : Plane)
        = latticeEmbed p := rfl
    rw [hcoe, latticeCoordDist_embed]
  simp_rw [heq]
  exact tsum_exp_neg_latticeCoordDist_le lam hlam

/-- **The M2c residual, discharged for a concrete countably-infinite lattice `B`.** Combines the
shell-counting summability certificate (`tsum_latticeCoordDist_range_le`) with
`expDecayMixing_dependent_set`: for `B := Set.range latticeEmbed` and a geometric-compatibility
hypothesis `hgeom` relating the caller's `h.d` to the lattice's own coordinate distance, the
dependent-case exponential-decay bound holds with an **explicit closed-form decay constant** —
`h`, `hfoellmer`, and `hgeom` are the only named-hypothesis inputs left, no summability/tail-
bound hypothesis remains to supply. -/
theorem expDecayMixing_dependent_lattice
    (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A : Set Plane)
    (hgeom : ∀ k ∈ Set.range latticeEmbed, ∀ i ∈ A, latticeCoordDist k ≤ h.d i k)
    (μ : Measure ConfigSpace) [IsProbabilityMeasure μ]
    (hfoellmer : FoellmerCovarianceHypothesis μ
      (Dsum (fun a b => ENNReal.ofReal (h.γ a b)))) :
    @alphaMixCoef ConfigSpace MeasurableSpace.pi μ
      (fieldSigma (fun a ω => ω a) A) (fieldSigma (fun a ω => ω a) (Set.range latticeEmbed))
    ≤ (1 - h.beta)⁻¹ * (∑' n : ℕ, Real.exp (-(h.lam / 2) * (n : ℝ))) ^ 2 :=
  expDecayMixing_dependent_set h dtri dself A (Set.range latticeEmbed) latticeCoordDist hgeom
    ((∑' n : ℕ, Real.exp (-(h.lam / 2) * (n : ℝ))) ^ 2) (by positivity)
    (tsum_latticeCoordDist_range_le h.lam h.lam_pos) μ hfoellmer

end SteinGate
