/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Joint measurability of the dyadic-net approximants to `cvmLimitHat`, a measurable
# `limsup`-based version of `cvmLimitHat` itself, and measurability of its squared
# `L²(μ)` norm `Q`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (the
`prop:hilbert-clt` gap; `preprints/13_dependence_robust_cvm/lean_support_index.md`). This
file is steps 1–4 of the hybrid route (per review) toward packaging the a.s. continuous
modification `cvmLimitHat` (`CvMLimitHat.lean`) as a genuine `Lp ℝ 2 μ`-valued random
element: the raw evaluation map `(G, j) ↦ G j` on `(CvMIndex d → ℝ) × CvMIndex d` is
**not** jointly measurable (`CvMIndex d` is uncountable — it embeds `Fin d → [0,1]` — and
the `Pi`-type σ-algebra on `CvMIndex d → ℝ` only contains sets depending on countably many
coordinates), but `cvmLimitHat` only ever evaluates `G` along the countably-many
dyadic-net roundings `fixedRound (4^K) j`, and for *fixed* `K` the rounding
`fixedRound (4^K)` has finite range (`fixedNet d (4^K)`, `CvMFixedDyadicNet.lean`). Steps
1–2 show the general uncountable-evaluation obstruction disappears for these finite-range
approximants; step 3 upgrades this to a genuinely jointly-measurable replacement for
`cvmLimitHat` itself (which, being built via `Filter.limUnder`, is not known to be jointly
measurable — only a.e.-well-defined).

## What this closes

* `cvmLimitApprox K G j := G (fixedRound (4^K) j)` — the level-`K` dyadic approximant to
  `cvmLimitHat G j` (`tendsto_cvmLimitHat` in `CvMLimitHat.lean` is exactly the statement
  that these approximants converge to `cvmLimitHat G j` as `K → ∞`, a.e. `G`, for every
  `j`).
* `measurable_fixedRound`, `measurableSet_fixedRound_eq` — `fixedRound m : CvMIndex d →
  CvMIndex d` is measurable, and each fiber `{j | fixedRound m j = a}` is a measurable
  set. Neither needs a topology-compatible `MeasurableEq (CvMIndex d)` instance (which
  does not resolve automatically here — `CvMIndex d`'s `MeasurableSpace` instance
  (`Prod.instMeasurableSpace`) is not registered as coming from a `SecondCountableTopology`
  + `T2Space` pair, the route mathlib's generic `MeasurableEq` instance needs): the same
  finite-corner-factor technique `measurable_CvMCov` (`CvMCovOperatorMeasurable.lean`) used
  to route around an identical `OpensMeasurableSpace (CvMIndex d)` instance mismatch — the
  fiber splits into `{j | j.1 = a.1}` (measurable via `Corner d`'s discrete
  `MeasurableSingletonClass`, automatic) intersected with the countable family of
  ordinary real-coordinate fibers `{j | ⌊j.pt k · m⌋₊ / m = a.pt k}` (measurable via
  `MeasurableEq ℝ`, automatic from `ℝ`'s own `SecondCountableTopology`/`T2Space`) — no
  topology instance on `CvMIndex d` itself is ever needed.
* `cvmLimitApprox_eq_sum` — the finite-range expansion
  `cvmLimitApprox K G j = Σ_{a ∈ fixedNet d (4^K)} (if fixedRound (4^K) j = a then G a
  else 0)`, via `Finset.sum_eq_single` and `fixedRound_mem_fixedNet`.
* **`measurable_cvmLimitApprox_uncurry`** — joint measurability of
  `(G, j) ↦ cvmLimitApprox K G j` on `(CvMIndex d → ℝ) × CvMIndex d`, for every `K`. Each
  summand of the finite-range expansion factors as (a `G`-measurable coordinate
  projection `G a`, fixed `a`) times (a `j`-measurable indicator of the fiber
  `{j | fixedRound (4^K) j = a}`), and a *finite* sum of jointly-measurable functions is
  jointly measurable (`Finset.measurable_sum`) — no joint-measurability assumption on the
  raw evaluation map is used anywhere.
* **`cvmLimitHatMeas`** — the `limsup`-based measurable replacement for `cvmLimitHat`:
  `cvmLimitHatMeas G j := limsup (fun K => cvmLimitApprox K G j) atTop`.
  **`measurable_cvmLimitHatMeas_uncurry`** gives joint measurability of `(G, j) ↦
  cvmLimitHatMeas G j` directly from `measurable_cvmLimitApprox_uncurry` via mathlib's
  `Measurable.limsup` (limsup over `ℕ` of a countable family of jointly measurable
  functions is jointly measurable — no new argument needed once step 2 is in hand).
  **`cvmLimitHatMeas_eq_cvmLimitHat`** identifies it with `cvmLimitHat` on the existing
  a.e.-Cauchy event, simultaneously for all `j`: `tendsto_cvmLimitHat` gives, a.e. `G`,
  convergence of the approximants to `cvmLimitHat G j` for every `j`; for a convergent
  sequence `limsup = lim` (`Filter.Tendsto.limsup_eq`), so `cvmLimitHatMeas` and
  `cvmLimitHat` agree there. `cvmLimitHatMeas` is therefore an honest, jointly-measurable
  **modification** of `cvmLimitHat` — the same a.e.-equivalence-class object, now suitable
  for use as an actual random field indexed by `j`, e.g. for step 4's parameter
  integration.
* **`cvmLimitQ μ G := ∫ j, cvmLimitHatMeas G j ^ 2 ∂μ`** — `Q(G)`, the squared `L²(μ)`
  norm of the measurable modification, and **`measurable_cvmLimitQ`**: `Q` is measurable
  in `G`. Direct parameter-integration argument once step 3 is in hand: square
  `measurable_cvmLimitHatMeas_uncurry` (still jointly measurable), upgrade
  `Measurable → StronglyMeasurable` (target `ℝ`), then
  `MeasureTheory.StronglyMeasurable.integral_prod_right'` (`[SFinite μ]`, automatic from
  `IsProbabilityMeasure μ`) gives strong measurability of the parameter integral directly
  — no new argument beyond composing existing mathlib API, exactly because step 3 already
  supplied joint measurability of the integrand.

## What remains open (steps 5–6 of the hybrid route, per review)

* Packaging the finite approximants `cvmLimitApprox K` directly as `Lp ℝ 2 μ`-valued
  random variables (each lies in the finite-dimensional space of functions constant on
  `fixedRound (4^K)`'s rounding cells) and showing `L²` convergence from the existing
  uniform good-event estimates, to extract an a.e.-strongly-measurable `Lp ℝ 2 μ`-valued
  limit — the actual "package `G` as a measurable `L²`-valued random element" deliverable.

This file supplies the joint-measurability ingredient those steps need; it does not
attempt them.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHat
import SteinGate.CvM.CvMLimitSpectral

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {d : ℕ}

theorem measurable_pt (k : Fin d) : Measurable (fun j : CvMIndex d => j.pt k) := by
  unfold CvMIndex.pt
  exact measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)

/-- `fixedRound m : CvMIndex d → CvMIndex d` is measurable — coordinatewise floor +
division on the finitely many real coordinates, corner component the identity. -/
theorem measurable_fixedRound (m : ℕ) : Measurable (fixedRound (d := d) m) := by
  unfold fixedRound
  apply Measurable.prodMk measurable_fst
  apply measurable_pi_lambda
  intro k
  apply Measurable.subtype_mk
  exact (Measurable.of_discrete.comp (((measurable_pt k).mul_const (m : ℝ)).nat_floor)).div_const
    (m : ℝ)

/-- **The level-`K` dyadic approximant** to `cvmLimitHat G j`: round `j` to the level-`K`
grid, then evaluate `G` there. `tendsto_cvmLimitHat` (`CvMLimitHat.lean`) says these
converge to `cvmLimitHat G j` as `K → ∞`, a.e. `G`, for every `j`. -/
noncomputable def cvmLimitApprox (K : ℕ) (G : CvMIndex d → ℝ) (j : CvMIndex d) : ℝ :=
  G (fixedRound (4 ^ K) j)

/-- **Each fiber of `fixedRound m` is measurable**, without needing a topology-compatible
`MeasurableEq (CvMIndex d)` instance: split on the (discrete, finite) corner component and
the countably-many real coordinate components — see the file header. -/
theorem measurableSet_fixedRound_eq (m : ℕ) (a : CvMIndex d) :
    MeasurableSet {j : CvMIndex d | fixedRound m j = a} := by
  have heq : {j : CvMIndex d | fixedRound m j = a} =
      {j : CvMIndex d | j.1 = a.1} ∩
        ⋂ k : Fin d, {j : CvMIndex d | (⌊j.pt k * m⌋₊ : ℝ) / m = a.pt k} := by
    obtain ⟨ac, ap⟩ := a
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      refine ⟨by rw [← fixedRound_corner m j, h], fun k => ?_⟩
      rw [← fixedRound_pt m j k, h]
    · rintro ⟨h1, h2⟩
      have hfst : (fixedRound m j).1 = ac := by rw [fixedRound_corner]; exact h1
      have hsnd : (fixedRound m j).2 = ap := by
        funext k
        apply Subtype.ext
        rw [show ((fixedRound m j).2 k : ℝ) = (fixedRound m j).pt k from rfl, fixedRound_pt]
        exact h2 k
      exact Prod.ext hfst hsnd
  rw [heq]
  apply MeasurableSet.inter
  · exact MeasurableSet.preimage (MeasurableSet.singleton a.1) measurable_fst
  · apply MeasurableSet.iInter
    intro k
    exact measurableSet_eq_fun
      ((Measurable.of_discrete.comp (((measurable_pt k).mul_const (m : ℝ)).nat_floor)).div_const
        (m : ℝ)) measurable_const

/-- **The finite-range expansion**: `cvmLimitApprox K G j` is a finite sum (over the
level-`K` net `fixedNet d (4^K)`) of `G` evaluated at each net point, gated by the
indicator of landing there under `fixedRound (4^K) j`. -/
theorem cvmLimitApprox_eq_sum (K : ℕ) (G : CvMIndex d → ℝ) (j : CvMIndex d) :
    cvmLimitApprox K G j =
      ∑ a ∈ fixedNet d (4 ^ K), if fixedRound (4 ^ K) j = a then G a else 0 := by
  unfold cvmLimitApprox
  rw [Finset.sum_eq_single (fixedRound (4 ^ K) j)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (fixedRound_mem_fixedNet _ j) h

/-- **The core result**: `(G, j) ↦ cvmLimitApprox K G j` is jointly measurable on
`(CvMIndex d → ℝ) × CvMIndex d`, for every `K` — the finite-range expansion turns this
into a finite sum of products of a `G`-measurable coordinate projection and a
`j`-measurable fiber indicator, sidestepping the general uncountable-evaluation
obstruction entirely. -/
theorem measurable_cvmLimitApprox_uncurry (K : ℕ) :
    Measurable (fun p : (CvMIndex d → ℝ) × CvMIndex d => cvmLimitApprox K p.1 p.2) := by
  simp_rw [cvmLimitApprox_eq_sum]
  refine Finset.measurable_sum _ (fun a _ => ?_)
  apply Measurable.ite
  · exact measurableSet_fixedRound_eq (4 ^ K) a |>.preimage measurable_snd
  · exact (measurable_pi_apply a).comp measurable_fst
  · exact measurable_const

/-- **The measurable version of `cvmLimitHat`**: the `limsup` (rather than
`Filter.limUnder`) of the dyadic-net approximants. -/
noncomputable def cvmLimitHatMeas (G : CvMIndex d → ℝ) (j : CvMIndex d) : ℝ :=
  limsup (fun K => cvmLimitApprox K G j) atTop

/-- `cvmLimitHatMeas` is jointly measurable — `Measurable.limsup` applied to the countable
family `measurable_cvmLimitApprox_uncurry`. -/
theorem measurable_cvmLimitHatMeas_uncurry :
    Measurable (fun p : (CvMIndex d → ℝ) × CvMIndex d => cvmLimitHatMeas p.1 p.2) :=
  Measurable.limsup measurable_cvmLimitApprox_uncurry

/-- **`cvmLimitHatMeas` is a genuine modification of `cvmLimitHat`**: they agree
simultaneously for all `j`, on the same a.e.-Cauchy event `tendsto_cvmLimitHat` already
identifies — a convergent sequence's `limsup` equals its limit. -/
theorem cvmLimitHatMeas_eq_cvmLimitHat {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d), ∀ j : CvMIndex d, cvmLimitHatMeas G j = cvmLimitHat G j := by
  filter_upwards [tendsto_cvmLimitHat hd] with G hG j
  exact (hG j).limsup_eq

variable (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **`Q(G)`**: the squared `L²(μ)` norm of the measurable modification
`cvmLimitHatMeas`, as a function of `G`. -/
noncomputable def cvmLimitQ (G : CvMIndex d → ℝ) : ℝ :=
  ∫ j, (cvmLimitHatMeas G j) ^ 2 ∂μ

/-- **`Q` is measurable in `G`** — a direct parameter-integration argument once step 3's
joint measurability of the integrand is in hand. -/
theorem measurable_cvmLimitQ : Measurable (cvmLimitQ μ) := by
  unfold cvmLimitQ
  have hf : Measurable
      (fun p : (CvMIndex d → ℝ) × CvMIndex d => (cvmLimitHatMeas p.1 p.2) ^ 2) :=
    measurable_cvmLimitHatMeas_uncurry.pow_const 2
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

end SteinGate
