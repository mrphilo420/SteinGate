/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Obligation #3: the two per-model inputs of the direct countable estimate

**Topic.** `Coupling/FoellmerDirectEstimate.lean` reduces Föllmer's countable Theorem 2.4 to two
per-model inputs, both on a single coefficient vector `w : ι → ℝ≥0∞`:

1. `hbase : IsEstimateE E1 E2 w` — a **weighted base estimate**, strictly stronger than Föllmer's
   flat `a ≡ 1` / the local `a ≡ 2`;
2. a **summable tilt**: `∑'_i w_i ≠ ⊤` together with the Künsch-tilted eigenvalue bound
   `heig : ∀ k, ∑'_j w_j · C j k ≤ β · w_k`.

Under those, `isEstimateE_dsumVec_of_tilted` proves `IsEstimateE E1 E2 (dsumVec C b)`, i.e.
`|E1 f − E2 f| ≤ ∑'_i (bD)_i · osc_i f` for **every** bounded `f`. That file leaves both inputs to
be *produced*. This file produces as much of them as the abstract data allows.

## What is proved here

* **The tilt.** `kunschTilt lam d k₀ k = ofReal (exp (−λ · d k k₀))` — Künsch's exponential tilt.
  `kunschTilt_eigenvalue` turns the *tilted row-sum* bound
  `∑'_j ofReal (C j k) · exp (λ d j k) ≤ β` into the eigenvalue bound `heig` consumed by
  `isEstimateE_dsumVec_of_tilted`, using only the triangle inequality and symmetry of `d`; no
  summability of `w` and no Lambert/Perron–Frobenius input is needed. The corollary
  `kunschTilt_eigenvalue_of_dobrushinContraction` reads the row-sum bound off a
  `DobrushinContraction` via `ennreal_weighted_dobrushin_of_real`, i.e. straight from Künsch
  1982 Remark 3.5(iii) / Dorlas–Savoie 2024 (3.12)–(3.13).
* **Summability.** `tsum_kunschTilt_eq_ofReal` / `tsum_kunschTilt_ne_top` reduce `∑'_i w_i ≠ ⊤`
  to summability of the real series `∑'_k exp (−λ d k k₀)`. On the concrete lattice
  `ι = ℕ × ℕ` with the `ℓ∞` distance `latticeMaxDist`, `tsum_kunschTilt_latticeMaxDist_le`
  discharges it by shell counting (the `max ≥ average` product factorization, the same argument
  as `RioMixingCovariance/LatticeShellCounting.tsum_exp_neg_latticeCoordDist_le`), giving the
  **finite shell-growth** statement that the `Σ k√α(k) < ∞`-style summability is standing in for.
* **Composition.** `isEstimateE_dsumVec_of_kunschTilt` / `..._of_dobrushinContraction` /
  `..._of_kunschTilt_lattice` / `..._of_dobrushinContraction_lattice` feed the tilt into
  `isEstimateE_dsumVec_of_tilted`, so that the *only* hypotheses left are `hbase` (and, where the
  discrepancy is not already known to be small, `hbw`). The last form discharges `heig` **and**
  `hsum` from a single `DobrushinContraction` on `ℕ × ℕ` whose semimetric is the lattice `ℓ∞`
  distance.
* **The exponential decay of the comparison profile.** `dsumVec_le_exp_decay` shows that under the
  same tilted row-sum bound plus exponential summability of `b`, the resolvent vector itself
  decays: `(bD)_j ≤ ofReal ((1−β)⁻¹ B) · exp (−λ d j k₀)`. `estimate_le_exp_weighted_osc` turns
  that into an exponentially weighted comparison estimate.

## What is *not* proved here, and why

* **The weighted base estimate `IsEstimateE E1 E2 (kunschTilt lam d k₀)`.** This is the genuinely
  new probabilistic input. It is not a consequence of `FoellmerKernelPair`, and the file pins down
  its strength three ways.
  - `isEstimateE_const_eq`: *every* `IsEstimateE E1 E2 a` forces `E1 c = E2 c` for every constant
    `c`; combined with `Coupling/FoellmerBaseObstruction.lean` (abstract data with `E1 1 = 2 ≠ 1 =
    E2 1`) this shows the base estimate must come from the model, not from the kernel axioms.
  - `not_forall_const_le_of_tsum_ne_top`: a **summable** vector is not bounded below by any
    positive constant, so `IsEstimateE` at a summable tilt can never be obtained by monotonicity
    (`isEstimateE_mono`, which only goes *up* in the coefficient vector) from a flat base estimate
    `IsEstimateE E1 E2 (fun _ => c)`. The tilt hypothesis is therefore genuinely stronger, not a
    re-parametrization of Föllmer's `a ≡ 1`.
  - `isEstimateE_iff_ofReal_sub_le` writes the residual in its sharpest checkable form: for odd
    (in particular linear) functionals, the base estimate is *equivalent* to the one-sided
    comparison `E1 f − E2 f ≤ ∑'_i w_i · osc_i f` for every bounded `f`. That is the exact
    inequality a model has to supply.
  - `isEstimateE_self` records that the hypothesis class is nonempty, so the conditional theorem
    is not vacuous.

  In the terminology of the task: the data `hrow` (Künsch's tilted condition) plus `hsum` furnish
  item 1 completely; item 2 is exactly the `hbase` slot, isolated below as the single remaining
  `Prop`.

## Roadmap

- ✔ `kunschTilt` — Künsch's exponential tilt `w k = exp (−λ · d k k₀)`.
- ✔ `kunschTilt_eigenvalue` — tilted row sums ⟹ the eigenvalue bound `heig`.
- ✔ `kunschTilt_eigenvalue_of_dobrushinContraction` — the same, read off a `DobrushinContraction`.
- ✔ `tsum_kunschTilt_eq_ofReal`, `tsum_kunschTilt_ne_top` — summability from the real series.
- ✔ `latticeMaxDist`, `tsum_kunschTilt_latticeMaxDist_le`, `..._ne_top` — the concrete `ℕ × ℕ`
  shell-counting discharge of `∑'_i w_i ≠ ⊤`.
- ✔ `hbw_of_real_bound` — the weighted discrepancy bound `hbw` from its real-valued per-site form.
- ✔ `isEstimateE_dsumVec_of_kunschTilt` and its Dobrushin/lattice forms — the full estimate with
  `hbase` as the only residual input; `..._of_dobrushinContraction_lattice` also discharges
  `heig` and `hsum` from one `DobrushinContraction`.
- ✔ `dsumVec_le_exp_decay`, `estimate_le_exp_weighted_osc` — exponential decay of `bD` and of the
  weighted comparison bound.
- ✔ `osc_neg`, `isEstimateE_iff_ofReal_sub_le` — the weighted base estimate as a one-sided
  comparison (the exact missing inequality).
- ✔ `isEstimateE_const_eq`, `not_forall_const_le_of_tsum_ne_top`, `isEstimateE_self` — what the
  weighted base estimate forces, why a flat base estimate cannot supply it, and that it is
  satisfiable.
- ✗ `IsEstimateE E1 E2 (kunschTilt lam d k₀)` itself — per-model input; not derivable from
  `FoellmerKernelPair` (see `docs/obligation3_dependent_case_2026-10-30.md`, § 2026-11-03).
-/

import SteinGate.Coupling.FoellmerDirectEstimate
import SteinGate.RioMixingCovariance.DobrushinDecay

namespace SteinGate

open scoped BigOperators ENNReal

variable {ι : Type*} [DecidableEq ι]
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

noncomputable section

/-! ## The Künsch tilt

Künsch's exponential tilt is the vector `w k = exp (−λ · d k k₀)`; the point `k₀` is a reference
site ("the origin of the block"). The tilted Dobrushin condition
`∑'_a γ a b · exp (λ d a b) ≤ β` is Künsch 1982 Remark 3.5(iii)'s form of the contraction
condition, and it is the input this section converts into the eigenvalue bound `heig` that
`isEstimateE_dsumVec_of_tilted` consumes. -/

/-- **Künsch's exponential tilt** at rate `lam` around the reference site `k₀`:
`w k = ofReal (exp (−lam · d k k₀))`. -/
noncomputable def kunschTilt (lam : ℝ) (d : ι → ι → ℝ) (k₀ : ι) : ι → ℝ≥0∞ :=
  fun k => ENNReal.ofReal (Real.exp (-(lam) * d k k₀))

omit [DecidableEq ι] in
/-- The tilt is finite at every site. -/
@[simp] theorem kunschTilt_ne_top (lam : ℝ) (d : ι → ι → ℝ) (k₀ k : ι) :
    kunschTilt lam d k₀ k ≠ ⊤ :=
  ENNReal.ofReal_ne_top

omit [DecidableEq ι] in
/-- The tilt is strictly positive at every site. -/
theorem kunschTilt_pos (lam : ℝ) (d : ι → ι → ℝ) (k₀ k : ι) :
    0 < kunschTilt lam d k₀ k :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

omit [DecidableEq ι] in
/-- **The triangle inequality, tilted.** The weight at `j` is at most the weight at `k` times the
tilted weight of the pair `(j, k)`: `w_j ≤ w_k · exp (λ · d j k)`. Route: the triangle inequality
`d k k₀ ≤ d j k + d j k₀` (with symmetry) says `−λ d j k₀ ≤ −λ d k k₀ + λ d j k`, and `exp` is
monotone. -/
theorem kunschTilt_apply_le (d : ι → ι → ℝ)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c) (hdcomm : ∀ a b, d a b = d b a)
    {lam : ℝ} (hlam : 0 ≤ lam) (k₀ j k : ι) :
    kunschTilt lam d k₀ j ≤ kunschTilt lam d k₀ k * ENNReal.ofReal (Real.exp (lam * d j k)) := by
  unfold kunschTilt
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := hdtri k j k₀
  rw [hdcomm k j] at h
  nlinarith

omit [DecidableEq ι] in
/-- **The tilt produces the eigenvalue bound `heig`.** From the tilted row-sum bound
`∑'_j ofReal (C j k) · exp (λ d j k) ≤ β` (Künsch's tilted Dobrushin condition), the Künsch tilt
satisfies `∑'_j w_j · C j k ≤ β · w_k` — exactly the `heig` hypothesis of
`isEstimateE_dsumVec_of_tilted`.

*Proof route.* Bound each term by `w_k · exp(λ d j k) · C j k` (`kunschTilt_apply_le`), pull the
constant `w_k` out of the `tsum` (`ENNReal.tsum_mul_left`), and apply the row-sum bound. -/
theorem kunschTilt_eigenvalue (C : ι → ι → ℝ) (d : ι → ι → ℝ) (k₀ : ι)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c) (hdcomm : ∀ a b, d a b = d b a)
    {lam β : ℝ} (hlam : 0 ≤ lam)
    (hrow : ∀ k, (∑' j, ENNReal.ofReal (C j k) * ENNReal.ofReal (Real.exp (lam * d j k)))
      ≤ ENNReal.ofReal β) :
    ∀ k, (∑' j, kunschTilt lam d k₀ j * ENNReal.ofReal (C j k))
      ≤ ENNReal.ofReal β * kunschTilt lam d k₀ k := by
  intro k
  have hterm : ∀ j, kunschTilt lam d k₀ j * ENNReal.ofReal (C j k)
      ≤ kunschTilt lam d k₀ k *
          (ENNReal.ofReal (C j k) * ENNReal.ofReal (Real.exp (lam * d j k))) := by
    intro j
    calc kunschTilt lam d k₀ j * ENNReal.ofReal (C j k)
        ≤ (kunschTilt lam d k₀ k * ENNReal.ofReal (Real.exp (lam * d j k)))
            * ENNReal.ofReal (C j k) :=
          mul_le_mul_left (kunschTilt_apply_le d hdtri hdcomm hlam k₀ j k) _
      _ = kunschTilt lam d k₀ k *
            (ENNReal.ofReal (C j k) * ENNReal.ofReal (Real.exp (lam * d j k))) := by
          rw [mul_right_comm, mul_assoc]
  calc (∑' j, kunschTilt lam d k₀ j * ENNReal.ofReal (C j k))
      ≤ ∑' j, kunschTilt lam d k₀ k *
          (ENNReal.ofReal (C j k) * ENNReal.ofReal (Real.exp (lam * d j k))) :=
        tsum_le_tsum hterm
    _ = kunschTilt lam d k₀ k *
          (∑' j, ENNReal.ofReal (C j k) * ENNReal.ofReal (Real.exp (lam * d j k))) :=
        ENNReal.tsum_mul_left
    _ ≤ kunschTilt lam d k₀ k * ENNReal.ofReal β := mul_le_mul_right (hrow k) _
    _ = ENNReal.ofReal β * kunschTilt lam d k₀ k := mul_comm _ _

omit [DecidableEq ι] in
/-- **The tilt eigenvalue bound, read off a `DobrushinContraction`.** Künsch's tilted condition
`weighted_dobrushin` is exactly the row-sum hypothesis of `kunschTilt_eigenvalue`, after casting
the real-valued bound to `ℝ≥0∞` (`ennreal_weighted_dobrushin_of_real`). -/
theorem kunschTilt_eigenvalue_of_dobrushinContraction
    (h : DobrushinContraction ι) (k₀ : ι)
    (hdtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) :
    ∀ k, (∑' j, kunschTilt h.lam h.d k₀ j * ENNReal.ofReal (h.γ j k))
      ≤ ENNReal.ofReal h.beta * kunschTilt h.lam h.d k₀ k :=
  kunschTilt_eigenvalue h.γ h.d k₀ hdtri h.d_comm h.lam_pos.le
    (fun k => ennreal_weighted_dobrushin_of_real h.γ h.γ_nonneg h.d h.lam
      h.summable_weighted h.weighted_dobrushin k)

/-! ## Summability of the tilt

`hsum : ∑'_i w_i ≠ ⊤` is the second half of the "summable tilt" input. In `ℝ≥0∞` the tilt is
always summable when the underlying real series is, and never otherwise; on a lattice the real
series is finite shell growth. -/

omit [DecidableEq ι] in
/-- **The `ℝ≥0∞` tilt sum is the `ofReal` of the real tilt series.** -/
theorem tsum_kunschTilt_eq_ofReal {lam : ℝ} {d : ι → ι → ℝ} {k₀ : ι}
    (hsum : Summable (fun k => Real.exp (-(lam) * d k k₀))) :
    (∑' k, kunschTilt lam d k₀ k)
      = ENNReal.ofReal (∑' k, Real.exp (-(lam) * d k k₀)) := by
  unfold kunschTilt
  exact (ENNReal.ofReal_tsum_of_nonneg (fun k => (Real.exp_pos _).le) hsum).symm

omit [DecidableEq ι] in
/-- **Summability of the tilt.** If the real tilted series converges, the `ℝ≥0∞` tilt has finite
total mass — the `hsum` hypothesis of `isEstimateE_dsumVec_of_tilted`. -/
theorem tsum_kunschTilt_ne_top {lam : ℝ} {d : ι → ι → ℝ} {k₀ : ι}
    (hsum : Summable (fun k => Real.exp (-(lam) * d k k₀))) :
    (∑' k, kunschTilt lam d k₀ k) ≠ ⊤ := by
  rw [tsum_kunschTilt_eq_ofReal hsum]
  exact ENNReal.ofReal_ne_top

/-! ### The concrete `ℕ × ℕ` lattice: finite shell growth

This is the discrete site set the project already uses for the infinite-`B` tail certificate
(`RioMixingCovariance/LatticeShellCounting.lean`). `latticeMaxDist` is the `ℓ∞` distance; the
tilt `exp (−λ · max (m, n))` is summable because `max (m, n) ≥ (m + n) / 2`, so the two-dimensional
sum factors into two geometric series. This is the concrete content behind the schematic
`∑ k√α(k) < ∞` summability: it is finite shell growth in two dimensions. -/

/-- **The `ℓ∞` distance on the `ℕ × ℕ` lattice.** -/
def latticeMaxDist (a b : ℕ × ℕ) : ℝ := max |(a.1 : ℝ) - b.1| |(a.2 : ℝ) - b.2|

theorem latticeMaxDist_nonneg (a b : ℕ × ℕ) : 0 ≤ latticeMaxDist a b :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem latticeMaxDist_comm (a b : ℕ × ℕ) : latticeMaxDist a b = latticeMaxDist b a := by
  unfold latticeMaxDist
  rw [abs_sub_comm ((a.1 : ℝ)) ((b.1 : ℝ)), abs_sub_comm ((a.2 : ℝ)) ((b.2 : ℝ))]

theorem latticeMaxDist_tri (a b c : ℕ × ℕ) :
    latticeMaxDist a c ≤ latticeMaxDist a b + latticeMaxDist b c := by
  have h1 : |(a.1 : ℝ) - c.1| ≤ latticeMaxDist a b + latticeMaxDist b c := by
    have hEq : ((a.1 : ℝ) - b.1) + ((b.1 : ℝ) - c.1) = (a.1 : ℝ) - c.1 := by ring
    rw [← hEq]
    exact (abs_add_le _ _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  have h2 : |(a.2 : ℝ) - c.2| ≤ latticeMaxDist a b + latticeMaxDist b c := by
    have hEq : ((a.2 : ℝ) - b.2) + ((b.2 : ℝ) - c.2) = (a.2 : ℝ) - c.2 := by ring
    rw [← hEq]
    exact (abs_add_le _ _).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  exact max_le h1 h2

/-- The distance from the origin is the `ℓ∞` norm of the coordinates. -/
theorem latticeMaxDist_origin (p : ℕ × ℕ) :
    latticeMaxDist p (0, 0) = max (p.1 : ℝ) (p.2 : ℝ) := by
  unfold latticeMaxDist
  norm_num

/-- **The tilt at the lattice origin is the `max`-profile.** -/
theorem kunschTilt_latticeMaxDist_origin (lam : ℝ) (p : ℕ × ℕ) :
    kunschTilt lam latticeMaxDist (0, 0) p
      = ENNReal.ofReal (Real.exp (-(lam) * max (p.1 : ℝ) (p.2 : ℝ))) := by
  rw [kunschTilt, latticeMaxDist_origin]

/-- **Finite shell growth: the lattice tilt is summable**, with the explicit `max ≥ average`
product bound. This is `LatticeShellCounting.tsum_exp_neg_latticeCoordDist_le` re-derived for the
site type `ℕ × ℕ` itself (no embedding into `Plane` needed). -/
theorem tsum_kunschTilt_latticeMaxDist_le (lam : ℝ) (hlam : 0 < lam) :
    (∑' p : ℕ × ℕ, kunschTilt lam latticeMaxDist (0, 0) p)
      ≤ ENNReal.ofReal ((∑' n : ℕ, Real.exp (-(lam / 2) * (n : ℝ))) ^ 2) := by
  have hsummable : Summable (fun n : ℕ => Real.exp (-(lam / 2) * (n : ℝ))) :=
    expDecay_implies_summable (by linarith)
  simp_rw [kunschTilt_latticeMaxDist_origin]
  calc ∑' p : ℕ × ℕ, ENNReal.ofReal (Real.exp (-(lam) * max (p.1 : ℝ) (p.2 : ℝ)))
      ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal
          (Real.exp (-(lam / 2) * (p.1 : ℝ)) * Real.exp (-(lam / 2) * (p.2 : ℝ))) := by
        apply tsum_le_tsum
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
        rw [tsum_prod']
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

/-- **The concrete summability certificate for the lattice tilt**: `∑'_p w_p ≠ ⊤`. -/
theorem tsum_kunschTilt_latticeMaxDist_ne_top (lam : ℝ) (hlam : 0 < lam) :
    (∑' p : ℕ × ℕ, kunschTilt lam latticeMaxDist (0, 0) p) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsum_kunschTilt_latticeMaxDist_le lam hlam)

/-! ## Composition: the tilt fed into the direct countable estimate

`isEstimateE_dsumVec_of_tilted` needs `hbase`, `heig`, `hbw`, `hsum`. The statements below produce
`heig` from the tilted row-sum bound (`hrow`), `hsum` from summability of the tilt, and `hbw` from a
real-valued per-site bound (`hbw_of_real_bound`). The residual is `hbase`, one `Prop`. -/

omit [DecidableEq ι] in
/-- **The weighted discrepancy bound, in the real form a model supplies.** If `b k ≤ (1−β) · w k`
in `ℝ` (for `w` the nonnegative tilt — the inequality is vacuous at sites where `w k < 0`), then
`ofReal (b k) ≤ (1 − ofReal β) · ofReal (w k)` — the `hbw` hypothesis of
`isEstimateE_dsumVec_of_tilted`. -/
theorem hbw_of_real_bound {b w : ι → ℝ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : ∀ k, b k ≤ (1 - β) * w k) :
    ∀ k, ENNReal.ofReal (b k) ≤ ((1 : ℝ≥0∞) - ENNReal.ofReal β) * ENNReal.ofReal (w k) := by
  intro k
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  calc ENNReal.ofReal (b k)
      ≤ ENNReal.ofReal ((1 - β) * w k) := ENNReal.ofReal_le_ofReal (hb k)
    _ = ENNReal.ofReal (1 - β) * ENNReal.ofReal (w k) := ENNReal.ofReal_mul h1mβ.le
    _ = ((1 : ℝ≥0∞) - ENNReal.ofReal β) * ENNReal.ofReal (w k) := by
        rw [show ENNReal.ofReal (1 - β) = (1 : ℝ≥0∞) - ENNReal.ofReal β from by
          rw [ENNReal.ofReal_sub 1 hβ0, ENNReal.ofReal_one]]

/-- **The direct countable estimate at the Künsch tilt.** With the tilted row-sum bound `hrow`, a
summable tilt `hsum`, the weighted discrepancy bound `hbw`, and the *weighted base estimate*
`hbase : IsEstimateE E1 E2 (kunschTilt lam d k₀)`, the resolvent vector is a full estimate:

`|E1 f − E2 f| ≤ ∑'_i (bD)_i · osc_i f` for every bounded `f`.

`hbase` is the single remaining per-model input; everything else is produced here. -/
theorem isEstimateE_dsumVec_of_kunschTilt
    (E1 E2 : (Config ι S → ℝ) → ℝ) (κ₁ κ₂ : ι → Config ι S → S → ℝ)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (d : ι → ι → ℝ) (k₀ : ι)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c) (hdcomm : ∀ a b, d a b = d b a)
    {lam β : ℝ} (hlam : 0 ≤ lam)
    (hrow : ∀ k, (∑' j, ENNReal.ofReal (C j k) * ENNReal.ofReal (Real.exp (lam * d j k)))
      ≤ ENNReal.ofReal β)
    (hbase : IsEstimateE E1 E2 (kunschTilt lam d k₀))
    (hbw : ∀ k, ENNReal.ofReal (b k)
      ≤ ((1 : ℝ≥0∞) - ENNReal.ofReal β) * kunschTilt lam d k₀ k)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hsum : (∑' i, kunschTilt lam d k₀ i) ≠ ⊤) :
    IsEstimateE E1 E2 (dsumVec C b) :=
  isEstimateE_dsumVec_of_tilted E1 E2 κ₁ κ₂ hpair C hC_bound b hb_bound
    (kunschTilt lam d k₀) hbase
    (kunschTilt_eigenvalue C d k₀ hdtri hdcomm hlam hrow) hbw hβ0 hβ1 hsum

/-- **The direct countable estimate from a `DobrushinContraction`.** The tilt is built from the
contraction's own semimetric, so `heig` is Künsch's tilted condition verbatim; the only remaining
inputs are the summability `hsum` of the tilt (finite shell growth on a lattice, see
`tsum_kunschTilt_latticeMaxDist_ne_top`) and the weighted base estimate `hbase`. -/
theorem isEstimateE_dsumVec_of_dobrushinContraction
    (E1 E2 : (Config ι S → ℝ) → ℝ) (κ₁ κ₂ : ι → Config ι S → S → ℝ)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (h : DobrushinContraction ι)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ h.γ i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (hdtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c)
    (k₀ : ι) (hβ0 : 0 ≤ h.beta)
    (hbase : IsEstimateE E1 E2 (kunschTilt h.lam h.d k₀))
    (hbw : ∀ k, ENNReal.ofReal (b k)
      ≤ ((1 : ℝ≥0∞) - ENNReal.ofReal h.beta) * kunschTilt h.lam h.d k₀ k)
    (hsum : (∑' i, kunschTilt h.lam h.d k₀ i) ≠ ⊤) :
    IsEstimateE E1 E2 (dsumVec h.γ b) :=
  isEstimateE_dsumVec_of_kunschTilt E1 E2 κ₁ κ₂ hpair h.γ hC_bound b hb_bound
    h.d k₀ hdtri h.d_comm h.lam_pos.le
    (fun k => ennreal_weighted_dobrushin_of_real h.γ h.γ_nonneg h.d h.lam
      h.summable_weighted h.weighted_dobrushin k)
    hbase hbw hβ0 h.beta_lt_one hsum

/-- **The direct countable estimate on the concrete `ℕ × ℕ` lattice, with the tilt summability
discharged.** Everything except the weighted base estimate `hbase` is produced: the tilt is
`exp (−λ · ℓ∞-distance)`, its summability is finite shell growth
(`tsum_kunschTilt_latticeMaxDist_le`), and the eigenvalue bound is the tilted row-sum hypothesis
`hrow`. -/
theorem isEstimateE_dsumVec_of_kunschTilt_lattice
    (E1 E2 : (Config (ℕ × ℕ) S → ℝ) → ℝ)
    (κ₁ κ₂ : (ℕ × ℕ) → Config (ℕ × ℕ) S → S → ℝ)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : (ℕ × ℕ) → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    {lam β : ℝ} (hlam : 0 < lam)
    (hrow : ∀ k, (∑' j, ENNReal.ofReal (C j k)
      * ENNReal.ofReal (Real.exp (lam * latticeMaxDist j k))) ≤ ENNReal.ofReal β)
    (hbase : IsEstimateE E1 E2 (kunschTilt lam latticeMaxDist (0, 0)))
    (hbw : ∀ k, ENNReal.ofReal (b k)
      ≤ ((1 : ℝ≥0∞) - ENNReal.ofReal β) * kunschTilt lam latticeMaxDist (0, 0) k)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsEstimateE E1 E2 (dsumVec C b) :=
  isEstimateE_dsumVec_of_kunschTilt E1 E2 κ₁ κ₂ hpair C hC_bound b hb_bound
    latticeMaxDist (0, 0) latticeMaxDist_tri latticeMaxDist_comm hlam.le hrow hbase hbw
    hβ0 hβ1 (tsum_kunschTilt_latticeMaxDist_ne_top lam hlam)

/-- **The direct countable estimate on `ℕ × ℕ` with *both* tilt inputs discharged from one
`DobrushinContraction`.** If the contraction's semimetric is the lattice `ℓ∞` distance, then
Künsch's tilted condition supplies `heig` (`kunschTilt_eigenvalue_of_dobrushinContraction`) and
finite shell growth supplies `hsum` (`tsum_kunschTilt_latticeMaxDist_ne_top`). What is left is the
weighted discrepancy bound `hbw` and the weighted base estimate `hbase` — no summability or
eigenvalue hypothesis at all. -/
theorem isEstimateE_dsumVec_of_dobrushinContraction_lattice
    (E1 E2 : (Config (ℕ × ℕ) S → ℝ) → ℝ)
    (κ₁ κ₂ : (ℕ × ℕ) → Config (ℕ × ℕ) S → S → ℝ)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (h : DobrushinContraction (ℕ × ℕ))
    (hd : ∀ a b, h.d a b = latticeMaxDist a b)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ h.γ i k)
    (b : (ℕ × ℕ) → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (hβ0 : 0 ≤ h.beta)
    (hbase : IsEstimateE E1 E2 (kunschTilt h.lam h.d (0, 0)))
    (hbw : ∀ k, ENNReal.ofReal (b k)
      ≤ ((1 : ℝ≥0∞) - ENNReal.ofReal h.beta) * kunschTilt h.lam h.d (0, 0) k) :
    IsEstimateE E1 E2 (dsumVec h.γ b) := by
  have hsum : (∑' i, kunschTilt h.lam h.d (0, 0) i) ≠ ⊤ := by
    have heq : kunschTilt h.lam h.d (0, 0) = kunschTilt h.lam latticeMaxDist (0, 0) := by
      funext i
      simp only [kunschTilt, hd i (0, 0)]
    rw [heq]
    exact tsum_kunschTilt_latticeMaxDist_ne_top h.lam h.lam_pos
  refine isEstimateE_dsumVec_of_kunschTilt E1 E2 κ₁ κ₂ hpair h.γ hC_bound b hb_bound
    h.d (0, 0) ?_ h.d_comm h.lam_pos.le ?_ hbase hbw hβ0 h.beta_lt_one hsum
  · intro a b c
    rw [hd a c, hd a b, hd b c]
    exact latticeMaxDist_tri a b c
  · exact fun k => ennreal_weighted_dobrushin_of_real h.γ h.γ_nonneg h.d h.lam
      h.summable_weighted h.weighted_dobrushin k

/-! ## Exponential decay of the comparison profile

The tilt does more than make the base estimate summable: it makes the *resolvent vector itself*
decay at the Künsch rate. `Dsum_pointwise_le` already gives `Dsum γ i j ≤ (1−β)⁻¹ exp(−λ d i j)`;
summing against an exponentially summable discrepancy `b` and using the triangle inequality
`d i j ≥ d j k₀ − d i k₀` gives the same profile for `bD`. -/

omit [DecidableEq ι] in
/-- **`bD` decays at the Künsch rate.** If the discrepancy is exponentially summable around
`k₀`, `∑'_i b_i · exp (λ d i k₀) ≤ B`, then
`(bD)_j ≤ (1−β)⁻¹ · B · exp (−λ d j k₀)` for every site `j`, uniformly.

*Proof route.* Termwise `Dsum_pointwise_le`; the weight comparison
`exp(−λ d i j) ≤ exp(−λ d j k₀) · exp(λ d i k₀)` from `d j k₀ ≤ d j i + d i k₀` and symmetry;
then factor the constant and apply the summability bound. -/
theorem dsumVec_le_exp_decay (C : ι → ι → ℝ) (b : ι → ℝ) (d : ι → ι → ℝ) (k₀ : ι)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c) (hdcomm : ∀ a b, d a b = d b a)
    (dself : ∀ a, d a a = 0)
    {lam β B : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hrow : ∀ k, (∑' j, ENNReal.ofReal (C j k) * ENNReal.ofReal (Real.exp (lam * d j k)))
      ≤ ENNReal.ofReal β)
    (hb : (∑' i, ENNReal.ofReal (b i) * ENNReal.ofReal (Real.exp (lam * d i k₀)))
      ≤ ENNReal.ofReal B) :
    ∀ j, dsumVec C b j
      ≤ ENNReal.ofReal ((1 - β)⁻¹ * B) * ENNReal.ofReal (Real.exp (-(lam) * d j k₀)) := by
  intro j
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  have hβ1E : ENNReal.ofReal β < 1 := ENNReal.ofReal_lt_one.mpr hβ1
  have hinv : (1 - ENNReal.ofReal β)⁻¹ = ENNReal.ofReal ((1 - β)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos h1mβ,
      show (1 : ℝ≥0∞) - ENNReal.ofReal β = ENNReal.ofReal (1 - β) from by
        rw [ENNReal.ofReal_sub 1 hβ0, ENNReal.ofReal_one]]
  have hD : ∀ i, Dsum (fun x y => ENNReal.ofReal (C x y)) i j
      ≤ (1 - ENNReal.ofReal β)⁻¹ * ENNReal.ofReal (Real.exp (-(lam) * d i j)) :=
    fun i => Dsum_pointwise_le _ d lam hlam hdtri dself hβ1E hrow i j
  have hw : ∀ i, ENNReal.ofReal (Real.exp (-(lam) * d i j))
      ≤ ENNReal.ofReal (Real.exp (-(lam) * d j k₀))
        * ENNReal.ofReal (Real.exp (lam * d i k₀)) := by
    intro i
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := hdtri j i k₀
    rw [hdcomm j i] at h
    nlinarith
  calc dsumVec C b j
      = ∑' i, ENNReal.ofReal (b i) * Dsum (fun x y => ENNReal.ofReal (C x y)) i j := rfl
    _ ≤ ∑' i, ENNReal.ofReal (b i) *
          ((1 - ENNReal.ofReal β)⁻¹ * ENNReal.ofReal (Real.exp (-(lam) * d i j))) :=
        tsum_le_tsum fun i => mul_le_mul_right (hD i) _
    _ = (1 - ENNReal.ofReal β)⁻¹ *
          ∑' i, ENNReal.ofReal (b i) * ENNReal.ofReal (Real.exp (-(lam) * d i j)) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (b i)) ((1 - ENNReal.ofReal β)⁻¹),
            mul_assoc]
    _ ≤ (1 - ENNReal.ofReal β)⁻¹ *
          ∑' i, ENNReal.ofReal (b i) *
            (ENNReal.ofReal (Real.exp (-(lam) * d j k₀))
              * ENNReal.ofReal (Real.exp (lam * d i k₀))) := by
        refine mul_le_mul_right ?_ _
        exact tsum_le_tsum fun i => mul_le_mul_right (hw i) _
    _ = (1 - ENNReal.ofReal β)⁻¹ *
          (ENNReal.ofReal (Real.exp (-(lam) * d j k₀)) *
            ∑' i, ENNReal.ofReal (b i) * ENNReal.ofReal (Real.exp (lam * d i k₀))) := by
        congr 1
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (b i))
            (ENNReal.ofReal (Real.exp (-(lam) * d j k₀))), mul_assoc]
    _ ≤ (1 - ENNReal.ofReal β)⁻¹ *
          (ENNReal.ofReal (Real.exp (-(lam) * d j k₀)) * ENNReal.ofReal B) := by
        refine mul_le_mul_right ?_ _
        exact mul_le_mul_right hb _
    _ = ENNReal.ofReal ((1 - β)⁻¹ * B) * ENNReal.ofReal (Real.exp (-(lam) * d j k₀)) := by
        rw [hinv,
          mul_left_comm (ENNReal.ofReal ((1 - β)⁻¹))
            (ENNReal.ofReal (Real.exp (-(lam) * d j k₀))) (ENNReal.ofReal B),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr h1mβ.le), mul_comm]

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **The exponentially weighted comparison estimate.** Under the hypotheses of
`dsumVec_le_exp_decay`, the comparison bound takes the explicit decaying form
`|E1 f − E2 f| ≤ (1−β)⁻¹ B · ∑'_i exp (−λ d i k₀) · osc_i f`. -/
theorem estimate_le_exp_weighted_osc
    (E1 E2 : (Config ι S → ℝ) → ℝ) (C : ι → ι → ℝ) (b : ι → ℝ) (d : ι → ι → ℝ) (k₀ : ι)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c) (hdcomm : ∀ a b, d a b = d b a)
    (dself : ∀ a, d a a = 0)
    {lam β B : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hrow : ∀ k, (∑' j, ENNReal.ofReal (C j k) * ENNReal.ofReal (Real.exp (lam * d j k)))
      ≤ ENNReal.ofReal β)
    (hb : (∑' i, ENNReal.ofReal (b i) * ENNReal.ofReal (Real.exp (lam * d i k₀)))
      ≤ ENNReal.ofReal B)
    (h : IsEstimateE E1 E2 (dsumVec C b))
    (f : Config ι S → ℝ) (M : ℝ) (hM : IsBoundedBy M f) :
    ENNReal.ofReal |E1 f - E2 f|
      ≤ ENNReal.ofReal ((1 - β)⁻¹ * B) *
          ∑' i, ENNReal.ofReal (Real.exp (-(lam) * d i k₀)) * osc i f := by
  refine (h f M hM).trans ?_
  have hpt := dsumVec_le_exp_decay C b d k₀ hdtri hdcomm dself hlam hβ0 hβ1 hrow hb
  calc (∑' i, dsumVec C b i * osc i f)
      ≤ ∑' i, (ENNReal.ofReal ((1 - β)⁻¹ * B)
          * ENNReal.ofReal (Real.exp (-(lam) * d i k₀))) * osc i f :=
        tsum_le_tsum fun i => mul_le_mul_left (hpt i) _
    _ = ENNReal.ofReal ((1 - β)⁻¹ * B) *
          ∑' i, ENNReal.ofReal (Real.exp (-(lam) * d i k₀)) * osc i f := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by rw [mul_assoc]

/-! ## The weighted base estimate: what it forces, and why it is genuinely new

The residual input of every theorem above is `hbase : IsEstimateE E1 E2 (kunschTilt lam d k₀)`.
The lemmas here pin down its strength.

* `isEstimateE_const_eq` — necessary condition: any weighted base estimate forces `E1 = E2` on
  constants. `FoellmerKernelPair` does not supply this (`FoellmerBaseObstruction`), so `hbase`
  cannot be a consequence of the DLR/tower axioms alone.
* `not_forall_const_le_of_tsum_ne_top` — a summable tilt is not bounded below by any positive
  constant, so `IsEstimateE` at the tilt can never be obtained from a flat base estimate by
  monotonicity. This is exactly why the tilt is *strictly stronger* than Föllmer's `a ≡ 1`.
* `isEstimateE_iff_ofReal_sub_le` — for odd (in particular linear) functionals, the base estimate
  is equivalent to the one-sided comparison `E1 f − E2 f ≤ ∑'_i w_i · osc_i f`, the exact
  inequality a model must supply.
* `isEstimateE_self` — the hypothesis is satisfiable (at `E1 = E2`), so the conditional theorems
  are not vacuous. -/

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **The oscillation of a constant vanishes.** `osc i (fun _ => c) = 0` at every site, because
the two evaluations in the sup are literally the same real number. -/
theorem osc_const (i : ι) (c : ℝ) : osc i (fun _ : Config ι S => c) = 0 := by
  unfold osc
  simp

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **The oscillation is invariant under negation.** `osc i (−f) = osc i f`: the only difference
between `−f` and `f` in the sup defining `osc` is a global sign, which `|·|` forgets. -/
theorem osc_neg (i : ι) (f : Config ι S → ℝ) : osc i (-f) = osc i f := by
  unfold osc
  exact iSup_congr fun q => by
    rw [Pi.neg_apply, Pi.neg_apply, show -f (Function.update q.2.2 i q.1)
        - -f (Function.update q.2.2 i q.2.1)
        = -(f (Function.update q.2.2 i q.1) - f (Function.update q.2.2 i q.2.1)) from by ring,
      abs_neg]

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **The exact missing inequality, one-sided form.** For functionals that are *odd* on functions
(`E1 (−f) = −E1 f`, `E2 (−f) = −E2 f` — true of every expectation functional, which is linear),
`IsEstimateE E1 E2 a` is equivalent to the *comparison*
`E1 f − E2 f ≤ ∑'_i a_i · osc_i f` for every bounded `f` (read in `ℝ≥0∞`, where `ofReal` of a
negative number is `0`). That is the form a coupling / order-theoretic argument supplies: it bounds
the positive part of the expectation gap in one direction, and the absolute-value form follows by
applying it to `−f` (`osc_neg`).

So a model discharges the weighted base estimate by exhibiting, for every bounded `f`,
`E1 f − E2 f ≤ ∑'_i w_i · osc_i f`. -/
theorem isEstimateE_iff_ofReal_sub_le (E1 E2 : (Config ι S → ℝ) → ℝ) (a : ι → ℝ≥0∞)
    (hodd1 : ∀ f : Config ι S → ℝ, E1 (-f) = -E1 f)
    (hodd2 : ∀ f : Config ι S → ℝ, E2 (-f) = -E2 f) :
    IsEstimateE E1 E2 a ↔
      ∀ (f : Config ι S → ℝ) (M : ℝ), IsBoundedBy M f →
        ENNReal.ofReal (E1 f - E2 f) ≤ ∑' i, a i * osc i f := by
  constructor
  · intro h f M hM
    refine (ENNReal.ofReal_le_ofReal (le_abs_self (E1 f - E2 f))).trans (h f M hM)
  · intro h f M hM
    have hpos := h f M hM
    have hneg : ENNReal.ofReal (E2 f - E1 f) ≤ ∑' i, a i * osc i f := by
      have hb : IsBoundedBy M (-f) := fun x => by simpa using hM x
      have hthis := h (-f) M hb
      rw [hodd1, hodd2] at hthis
      have hosc : (∑' i, a i * osc i (-f)) = ∑' i, a i * osc i f :=
        tsum_congr fun i => by rw [osc_neg]
      rw [hosc, show -E1 f - -E2 f = E2 f - E1 f from by ring] at hthis
      exact hthis
    have hsplit : ENNReal.ofReal |E1 f - E2 f|
        = ENNReal.ofReal (E1 f - E2 f) ⊔ ENNReal.ofReal (E2 f - E1 f) := by
      rcases le_total 0 (E1 f - E2 f) with hx | hx
      · have hz : ENNReal.ofReal (E2 f - E1 f) = 0 :=
          ENNReal.ofReal_eq_zero.mpr (by linarith)
        rw [abs_of_nonneg hx, hz]
        simp
      · have hz : ENNReal.ofReal (E1 f - E2 f) = 0 := ENNReal.ofReal_eq_zero.mpr hx
        have hneg' : E2 f - E1 f = -(E1 f - E2 f) := by ring
        rw [abs_of_nonpos hx, hz, hneg']
        simp
    rw [hsplit]
    exact sup_le hpos hneg

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **Every estimate forces agreement on constants.** Taking `f ≡ c` (whose per-site oscillation
vanishes identically) in `IsEstimateE` gives `ofReal |E1 c − E2 c| ≤ 0`. -/
theorem isEstimateE_const_eq (E1 E2 : (Config ι S → ℝ) → ℝ) {a : ι → ℝ≥0∞}
    (h : IsEstimateE E1 E2 a) (c : ℝ) : E1 (fun _ => c) = E2 (fun _ => c) := by
  have h0 := h (fun _ => c) |c| (fun _ => le_rfl)
  have hz : (∑' i, a i * osc i (fun _ : Config ι S => c)) = 0 := by
    simp [osc_const]
  rw [hz] at h0
  have hz0 : ENNReal.ofReal |E1 (fun _ => c) - E2 (fun _ => c)| = 0 :=
    le_antisymm h0 bot_le
  have hz1 : |E1 (fun _ => c) - E2 (fun _ => c)| = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hz0) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hz1)

omit [DecidableEq ι] in
/-- **A summable vector is not bounded below by a positive constant.** Hence a summable tilt
satisfies no flat lower bound `ofReal c ≤ w_i`, and `IsEstimateE E1 E2 w` cannot be derived by
monotonicity from any `IsEstimateE E1 E2 (fun _ => c)` with `c > 0`: the tilt hypothesis is
strictly stronger than Föllmer's flat base. -/
theorem not_forall_const_le_of_tsum_ne_top [Infinite ι] {w : ι → ℝ≥0∞}
    (hsum : (∑' i, w i) ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ i, ENNReal.ofReal c ≤ w i := by
  intro h
  have hcne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hle : (∑' _ : ι, ENNReal.ofReal c) ≤ ∑' i, w i := tsum_le_tsum h
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hcne] at hle
  exact hsum (top_le_iff.mp hle)

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **The weighted base estimate is satisfiable**: identical functionals admit every coefficient
vector. This is the consistency check for the conditional theorems above. -/
theorem isEstimateE_self (E : (Config ι S → ℝ) → ℝ) (a : ι → ℝ≥0∞) : IsEstimateE E E a := by
  intro f M _
  simp

end

end SteinGate
