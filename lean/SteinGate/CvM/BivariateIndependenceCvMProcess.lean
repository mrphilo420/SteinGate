/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Connecting `bkrStat`'s building blocks to the reusable Donsker apparatus

`BivariateIndependenceCvM.lean` scopes the remaining work toward the asymptotic null
distribution as, honestly, "genuinely multi-session work": (1) a two-parameter empirical-
process weak-convergence theorem (a bivariate Donsker theorem, iid case), and (2) a
Karhunen–Loève eigenvalue-expansion step to the chi-square mixture. This file takes a step
toward (1) — not the weak-convergence theorem itself, but the **connective-tissue fact**
that makes it attackable with this codebase's *existing* machinery: `jointEdf`, `margEdfX`,
`margEdfY` (the finite-sample objects `bkrStat` is built from) are, under a genuine iid
sample, literally instances of `GineNicklEmpiricalProcess.lean`'s already-defined
`empiricalProcess` normalization `Z_n(f) = √n(P_nf − Pf)` — for `S = ℝ × ℝ` and the joint
threshold indicator in the `jointEdf` case, for `S = ℝ` and a marginal threshold indicator
in the `margEdfX`/`margEdfY` case.

**Why this matters.** `GineNicklEmpiricalProcess.lean`'s `abs_empiricalProcess_sub_le` (the
oscillation-transfer lemma) and the whole Giné–Nickl bracketing-entropy chain it feeds
(`Entropy.lean`, `Ossiander.lean`, `OssianderMultiLevelInstance.lean`, …) are *already
proved* for `empiricalProcess` in full generality — any measurable space `S`, any sample.
Once `jointEdf`/`margEdfX`/`margEdfY` are identified as literal instances of that same
object, the whole existing chain becomes directly applicable to the bivariate CvM process
*without re-deriving anything*: the remaining Donsker work is "instantiate the abstract
entropy/bracketing hypothesis for `S = ℝ×ℝ` and the class of joint-threshold indicators,"
not "build a parallel two-parameter empirical-process theory from scratch."

**The marginal-law bookkeeping.** Given an iid sample of *pairs* `(X_i,Y_i)` (`IsIIDSample
μ n (fun i ω => (X i ω, Y i ω)) ν`, the standard null-hypothesis-agnostic sampling model —
this file makes no independence-of-`X`-and-`Y` assumption, since `jointEdf`/`margEdfX`/
`margEdfY` are meaningful whether or not the null holds), `IsIIDSample.fst`/`.snd` derive
that the `X`- and `Y`-marginal samples are themselves iid with law `ν.map Prod.fst` /
`ν.map Prod.snd` — composing the pair sample with the (fixed, `i`-independent) coordinate
projection via `iIndepFun.comp` for independence and `Measure.map_map` for the law.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvM
import SteinGate.GineNickl.GineNicklIIDSample
import SteinGate.GineNickl.GineNicklEmpiricalProcess

namespace SteinGate

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

/-! ## Marginal-law bookkeeping: an iid pair sample restricts to iid marginal samples -/

/-- **The `X`-marginal of an iid pair sample is itself an iid sample**, with law
`ν.map Prod.fst`. Independence transfers via `iIndepFun.comp` (composing with the fixed
projection `Prod.fst` at every index); the common law transfers via `Measure.map_map`. -/
theorem IsIIDSample.fst {X Y : Fin n → Ω → ℝ} {ν : Measure (ℝ × ℝ)}
    (h : IsIIDSample μ n (fun i ω => (X i ω, Y i ω)) ν) :
    IsIIDSample μ n X (ν.map Prod.fst) where
  measurable i := measurable_fst.comp (h.measurable i)
  identDistrib i := by
    rw [← h.identDistrib i, Measure.map_map measurable_fst (h.measurable i)]; rfl
  indep := h.indep.comp (fun _ => (Prod.fst : ℝ × ℝ → ℝ)) (fun _ => measurable_fst)

/-- **The `Y`-marginal of an iid pair sample is itself an iid sample**, with law
`ν.map Prod.snd` — the `Prod.snd` analogue of `IsIIDSample.fst`. -/
theorem IsIIDSample.snd {X Y : Fin n → Ω → ℝ} {ν : Measure (ℝ × ℝ)}
    (h : IsIIDSample μ n (fun i ω => (X i ω, Y i ω)) ν) :
    IsIIDSample μ n Y (ν.map Prod.snd) where
  measurable i := measurable_snd.comp (h.measurable i)
  identDistrib i := by
    rw [← h.identDistrib i, Measure.map_map measurable_snd (h.measurable i)]; rfl
  indep := h.indep.comp (fun _ => (Prod.snd : ℝ × ℝ → ℝ)) (fun _ => measurable_snd)

/-! ## The joint threshold indicator, and its integrability -/

/-- **The joint threshold indicator** `𝟙{p.1 ≤ x, p.2 ≤ y}`, as a function `ℝ × ℝ → ℝ` — the
`f` whose empirical process is `jointEdf`'s normalized fluctuation. -/
noncomputable def jointIndicator (x y : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ x ∧ p.2 ≤ y then 1 else 0

theorem measurable_jointIndicator (x y : ℝ) : Measurable (jointIndicator x y) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const |>.inter
    (measurableSet_le measurable_snd measurable_const)) measurable_const measurable_const

theorem integrable_jointIndicator (x y : ℝ) (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    Integrable (jointIndicator x y) ν := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) (measurable_jointIndicator x y).aestronglyMeasurable
  filter_upwards with p
  unfold jointIndicator
  split <;> simp

/-! ## `jointEdf` is an instance of `empiricalProcess` -/

/-- **`jointEdf`'s normalized fluctuation is `empiricalProcess` at the joint threshold
indicator.** For an iid pair sample `(X_i,Y_i)` with common law `ν`, and any thresholds
`x, y`,*
$$\sqrt n\bigl(\widehat H_n(x,y) - H(x,y)\bigr) = Z_n(\mathbf 1\{\cdot\le x,\cdot\le y\}),$$
*where `H(x,y) := ∫ 𝟙\{p.1≤x,p.2≤y\} dν` is the population joint CDF at `(x,y)` and `Z_n` is
`GineNicklEmpiricalProcess.lean`'s `empiricalProcess`.* Pure unfolding: both sides reduce to
`√n·((n:ℝ)⁻¹·∑ᵢ 𝟙\{X_iω≤x,Y_iω≤y\} - ∫f dν)` once `jointEdf`'s product-of-indicators is
rewritten as the single joint indicator (`ite_mul_ite`-style) and `Finset.univ.card` is
identified with `n`. -/
theorem empiricalProcess_jointIndicator_eq
    {X Y : Fin n → Ω → ℝ} {ν : Measure (ℝ × ℝ)}
    (_h : IsIIDSample μ n (fun i ω => (X i ω, Y i ω)) ν) (x y : ℝ) (ω : Ω) :
    empiricalProcess n (fun i ω => (X i ω, Y i ω)) ν (jointIndicator x y) ω
      = Real.sqrt n * (jointEdf X Y Finset.univ x y ω - ∫ p, jointIndicator x y p ∂ν) := by
  have hsum : ∑ i : Fin n, jointIndicator x y (X i ω, Y i ω)
      = ∑ a ∈ (Finset.univ : Finset (Fin n)),
          (if X a ω ≤ x then (1 : ℝ) else 0) * (if Y a ω ≤ y then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold jointIndicator
    by_cases hP : X i ω ≤ x <;> by_cases hQ : Y i ω ≤ y <;> simp [hP, hQ]
  unfold empiricalProcess jointEdf
  rw [Finset.card_univ, Fintype.card_fin, one_div, hsum]

/-! ## `margEdfX`/`margEdfY` are instances of `empiricalProcess` -/

/-- **The marginal threshold indicator** `𝟙{u ≤ x}`, as a function `ℝ → ℝ`. -/
noncomputable def margIndicator (x : ℝ) (u : ℝ) : ℝ := if u ≤ x then 1 else 0

theorem measurable_margIndicator (x : ℝ) : Measurable (margIndicator x) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const

theorem integrable_margIndicator (x : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (margIndicator x) ν := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) (measurable_margIndicator x).aestronglyMeasurable
  filter_upwards with u
  unfold margIndicator
  split <;> simp

/-- **`margEdfX`'s normalized fluctuation is `empiricalProcess` at the marginal threshold
indicator**, for the `X`-marginal of an iid pair sample (`IsIIDSample.fst`). The `Fin n`
analogue of `empiricalProcess_jointIndicator_eq` for a single coordinate. -/
theorem empiricalProcess_margIndicatorX_eq
    {X Y : Fin n → Ω → ℝ} {ν : Measure (ℝ × ℝ)}
    (_h : IsIIDSample μ n (fun i ω => (X i ω, Y i ω)) ν) (x : ℝ) (ω : Ω) :
    empiricalProcess n X (ν.map Prod.fst) (margIndicator x) ω
      = Real.sqrt n * (margEdfX X Finset.univ x ω - ∫ u, margIndicator x u ∂(ν.map Prod.fst)) := by
  unfold empiricalProcess margEdfX margIndicator
  rw [Finset.card_univ, Fintype.card_fin, one_div]

/-- **`margEdfY`'s normalized fluctuation is `empiricalProcess` at the marginal threshold
indicator**, for the `Y`-marginal (`IsIIDSample.snd`) — the `Y` analogue of
`empiricalProcess_margIndicatorX_eq`. -/
theorem empiricalProcess_margIndicatorY_eq
    {X Y : Fin n → Ω → ℝ} {ν : Measure (ℝ × ℝ)}
    (_h : IsIIDSample μ n (fun i ω => (X i ω, Y i ω)) ν) (y : ℝ) (ω : Ω) :
    empiricalProcess n Y (ν.map Prod.snd) (margIndicator y) ω
      = Real.sqrt n * (margEdfY Y Finset.univ y ω - ∫ u, margIndicator y u ∂(ν.map Prod.snd)) := by
  unfold empiricalProcess margEdfY margIndicator
  rw [Finset.card_univ, Fintype.card_fin, one_div]

end SteinGate
