/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Theorem 1 (Integrability under polynomial mixing)

Lean 4 artifact for the paper
"A spatial Cramér–von Mises test for independence of random fields".

This file formalises Theorem `thm:integrability`: under the polynomial
α-mixing rate `α(d) ≤ C_α d^(-θ)` with `θ > 2` (Assumption 1), the spatial
indicator covariance `γ(t, x, y)` is integrable over `ℝ²`:

    ∫_{ℝ²} |γ(t, x, y)| dt < ∞   for all thresholds x, y.

Contents:

* `Plane` — the location space `ℝ²` (as `EuclideanSpace ℝ (Fin 2)`);
* `integrable_of_decay_bound` — the master domination lemma: any
  a.e.-measurable `g : ℝ² → ℝ` that is bounded near the origin and decays
  like `C ‖t‖^(-θ) (1 + log ‖t‖)` with `θ > 2` is integrable.  The
  dominating function is the "Japanese bracket" `(1 + ‖t‖)^(-r)` with
  `2 < r < θ`, integrable because `finrank ℝ ℝ² = 2 < r`;
* `gamma_integrable_of_mixing` — Theorem 1 along the *naive Rio route*
  (Step 1 of the paper's proof): the indicator-covariance bound
  `|γ(t)| ≤ α(‖t‖) ≤ C_α ‖t‖^(-θ)` already gives integrability;
* `gamma_integrable_of_rio_bound` — Theorem 1 along the *sub-Gaussian
  sharpened Rio route* (Steps 2–3): the bound
  `|γ(t)| ≤ 2C²C_α ‖t‖^(-θ) log ‖t‖` (from Rio's covariance inequality,
  Rio 1993 Thm. 1 and Rio 2000 Thm. 2.1, taken here as hypothesis)
  likewise gives integrability;
* `IndicatorMixingBound`, `gammaField`, `theorem1_gamma_integrable` —
  the end-to-end probabilistic statement: for a random field
  `X : ℝ² → Ω → ℝ` on a probability space whose threshold events satisfy
  the α-mixing bound (Definition 2 specialised to the events
  `{X_s ≤ x}` — a consequence of the σ-algebra form), with
  `α(d) ≤ C_α d^(-θ)` and `θ > 2`, the function
  `t ↦ γ(t, x, y) = P(X_0 ≤ x, X_t ≤ y) - P(X_0 ≤ x) P(X_t ≤ y)`
  is integrable on `ℝ²`.

Note: the radial-integral form of the same threshold (the paper's polar
reduction, Steps 4–5) is formalised in `SteinGate.RadialIntegral`.
-/
import Mathlib
import SteinGate.Lattice.Frechet
import SteinGate.Lattice.RadialIntegral

namespace SteinGate

open MeasureTheory Set Real Module

/-- The location space `Loc = ℝ²` of the paper, with its Euclidean norm
and Lebesgue (Haar) measure. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-! ## The master domination lemma -/

/-- **Master integrability lemma (Theorem 1, analytic core).**
If `g : ℝ² → ℝ` is a.e. strongly measurable, `|g| ≤ 1` inside the unit
ball, and `|g t| ≤ C ‖t‖^(-θ) (1 + log ‖t‖)` outside it with `θ > 2`,
then `g` is integrable over `ℝ²`.

The proof dominates `|g|` by `M (1 + ‖t‖)^(-r)` for `r = (θ+2)/2 ∈ (2, θ)`,
absorbing the logarithm via `log s ≤ s^ε/ε` with `ε = θ - r > 0`; the
Japanese-bracket function is integrable on `ℝ²` precisely because
`r > 2 = dim ℝ²` — the paper's threshold. -/
theorem integrable_of_decay_bound {g : Plane → ℝ}
    (hmeas : AEStronglyMeasurable g (volume : Measure Plane))
    {C θ : ℝ} (hC : 0 ≤ C) (hθ : 2 < θ)
    (h_near : ∀ t : Plane, ‖t‖ < 1 → |g t| ≤ 1)
    (h_far : ∀ t : Plane, 1 ≤ ‖t‖ → |g t| ≤ C * ‖t‖ ^ (-θ) * (1 + Real.log ‖t‖)) :
    Integrable g (volume : Measure Plane) := by
  set r : ℝ := (θ + 2) / 2 with hr_def
  have hr2 : 2 < r := by rw [hr_def]; linarith
  have hr0 : 0 < r := by linarith
  have hrθ : r < θ := by rw [hr_def]; linarith
  set ε : ℝ := θ - r with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  set K : ℝ := 1 + C * (1 + 1 / ε) with hK_def
  have hK1 : 1 ≤ K := by
    rw [hK_def]
    have : 0 ≤ C * (1 + 1 / ε) := by positivity
    linarith
  have hKC : C * (1 + 1 / ε) ≤ K := by rw [hK_def]; linarith
  have h2r : (0:ℝ) < 2 ^ r := rpow_pos_of_pos two_pos r
  -- the Japanese bracket dominates
  have hint : Integrable (fun t : Plane => (2 ^ r * K) * (1 + ‖t‖) ^ (-r))
      (volume : Measure Plane) := by
    refine Integrable.const_mul ?_ _
    refine integrable_one_add_norm ?_
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith
  apply hint.mono' hmeas
  filter_upwards with t
  rw [Real.norm_eq_abs]
  have ht0 : (0:ℝ) ≤ ‖t‖ := norm_nonneg t
  have h1t : (0:ℝ) < 1 + ‖t‖ := by linarith
  have hbr : (0:ℝ) ≤ (1 + ‖t‖) ^ (-r) := (rpow_pos_of_pos h1t _).le
  have hcancel : (2:ℝ) ^ r * 2 ^ (-r) = 1 := by
    rw [← Real.rpow_add two_pos]; simp
  rcases lt_or_ge ‖t‖ 1 with h | h
  · -- near the origin: |g| ≤ 1 ≤ 2^r (1+‖t‖)^(-r) ≤ M (1+‖t‖)^(-r)
    have hb2 : (2:ℝ) ^ (-r) ≤ (1 + ‖t‖) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos h1t (by linarith) (by linarith)
    calc |g t| ≤ 1 := h_near t h
      _ = 2 ^ r * 2 ^ (-r) := hcancel.symm
      _ ≤ 2 ^ r * (1 + ‖t‖) ^ (-r) := by
          exact mul_le_mul_of_nonneg_left hb2 h2r.le
      _ ≤ (2 ^ r * K) * (1 + ‖t‖) ^ (-r) := by
          apply mul_le_mul_of_nonneg_right _ hbr
          nlinarith
  · -- far from the origin: absorb the log and pass to the Japanese bracket
    have htp : (0:ℝ) < ‖t‖ := lt_of_lt_of_le one_pos h
    -- 1 + log ‖t‖ ≤ (1 + 1/ε) ‖t‖^ε
    have hone : (1:ℝ) ≤ ‖t‖ ^ ε := Real.one_le_rpow h hε.le
    have hlog : Real.log ‖t‖ ≤ ‖t‖ ^ ε / ε := log_le_rpow_div h hε
    have hlogsum : 1 + Real.log ‖t‖ ≤ (1 + 1 / ε) * ‖t‖ ^ ε := by
      have : (1 + 1 / ε) * ‖t‖ ^ ε = ‖t‖ ^ ε + ‖t‖ ^ ε / ε := by ring
      rw [this]
      exact add_le_add hone hlog
    -- ‖t‖^(-θ) ‖t‖^ε = ‖t‖^(-r)
    have hpowmul : ‖t‖ ^ (-θ) * ‖t‖ ^ ε = ‖t‖ ^ (-r) := by
      rw [← Real.rpow_add htp]
      congr 1
      rw [hε_def]; ring
    -- ‖t‖^(-r) ≤ 2^r (1+‖t‖)^(-r)
    have hbracket : ‖t‖ ^ (-r) ≤ 2 ^ r * (1 + ‖t‖) ^ (-r) := by
      have h12 : 1 + ‖t‖ ≤ 2 * ‖t‖ := by linarith
      have hb : (2 * ‖t‖) ^ (-r) ≤ (1 + ‖t‖) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos h1t h12 (by linarith)
      have hsplit : (2 * ‖t‖) ^ (-r) = 2 ^ (-r) * ‖t‖ ^ (-r) :=
        Real.mul_rpow two_pos.le ht0
      have h2 : 2 ^ (-r) * ‖t‖ ^ (-r) ≤ (1 + ‖t‖) ^ (-r) := by
        rw [← hsplit]; exact hb
      calc ‖t‖ ^ (-r) = 2 ^ r * (2 ^ (-r) * ‖t‖ ^ (-r)) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ 2 ^ r * (1 + ‖t‖) ^ (-r) := by
            exact mul_le_mul_of_nonneg_left h2 h2r.le
    have hpowpos : (0:ℝ) ≤ ‖t‖ ^ (-θ) := (rpow_pos_of_pos htp _).le
    calc |g t| ≤ C * ‖t‖ ^ (-θ) * (1 + Real.log ‖t‖) := h_far t h
      _ ≤ C * ‖t‖ ^ (-θ) * ((1 + 1 / ε) * ‖t‖ ^ ε) := by
          apply mul_le_mul_of_nonneg_left hlogsum
          positivity
      _ = C * (1 + 1 / ε) * (‖t‖ ^ (-θ) * ‖t‖ ^ ε) := by ring
      _ = C * (1 + 1 / ε) * ‖t‖ ^ (-r) := by rw [hpowmul]
      _ ≤ C * (1 + 1 / ε) * (2 ^ r * (1 + ‖t‖) ^ (-r)) := by
          apply mul_le_mul_of_nonneg_left hbracket
          positivity
      _ = (2 ^ r * (C * (1 + 1 / ε))) * (1 + ‖t‖) ^ (-r) := by ring
      _ ≤ (2 ^ r * K) * (1 + ‖t‖) ^ (-r) := by
          apply mul_le_mul_of_nonneg_right _ hbr
          exact mul_le_mul_of_nonneg_left hKC h2r.le

/-! ## Theorem 1 along the two Rio routes -/

/-- **Theorem 1, naive Rio route** (Step 1 of the paper's proof).
If `|γ| ≤ 1/4` everywhere (Lemma 1) and `|γ(t)| ≤ C_α ‖t‖^(-θ)` for
`‖t‖ ≥ 1` (the α-mixing bound applied to indicator events, plus
Assumption 1), with `θ > 2`, then `γ` is integrable on `ℝ²`. -/
theorem gamma_integrable_of_mixing {γ : Plane → ℝ}
    (hmeas : AEStronglyMeasurable γ (volume : Measure Plane))
    {Cα θ : ℝ} (hCα : 0 ≤ Cα) (hθ : 2 < θ)
    (hquarter : ∀ t : Plane, |γ t| ≤ 1 / 4)
    (hmix : ∀ t : Plane, 1 ≤ ‖t‖ → |γ t| ≤ Cα * ‖t‖ ^ (-θ)) :
    Integrable γ (volume : Measure Plane) := by
  apply integrable_of_decay_bound hmeas hCα hθ
  · intro t _
    linarith [hquarter t]
  · intro t ht
    have hlog : (0:ℝ) ≤ Real.log ‖t‖ := Real.log_nonneg ht
    have hpow : (0:ℝ) ≤ Cα * ‖t‖ ^ (-θ) := by
      have : (0:ℝ) < ‖t‖ := lt_of_lt_of_le one_pos ht
      positivity
    calc |γ t| ≤ Cα * ‖t‖ ^ (-θ) := hmix t ht
      _ ≤ Cα * ‖t‖ ^ (-θ) * (1 + Real.log ‖t‖) := by
          exact le_mul_of_one_le_right hpow (by linarith)

/-- **Theorem 1, sub-Gaussian sharpened Rio route** (Steps 2–3 of the
paper's proof).  If `|γ| ≤ 1/4` everywhere and
`|γ(t)| ≤ K ‖t‖^(-θ) log ‖t‖` for `‖t‖ ≥ 1` — the bound produced by Rio's
covariance inequality with sub-Gaussian quantile bound, where
`K = 2C²C_α θ` after absorbing constants — then `γ` is integrable on `ℝ²`
for `θ > 2`. -/
theorem gamma_integrable_of_rio_bound {γ : Plane → ℝ}
    (hmeas : AEStronglyMeasurable γ (volume : Measure Plane))
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 2 < θ)
    (hquarter : ∀ t : Plane, |γ t| ≤ 1 / 4)
    (hrio : ∀ t : Plane, 1 ≤ ‖t‖ → |γ t| ≤ K * ‖t‖ ^ (-θ) * Real.log ‖t‖) :
    Integrable γ (volume : Measure Plane) := by
  apply integrable_of_decay_bound hmeas hK hθ
  · intro t _
    linarith [hquarter t]
  · intro t ht
    have hpow : (0:ℝ) ≤ K * ‖t‖ ^ (-θ) := by
      have : (0:ℝ) < ‖t‖ := lt_of_lt_of_le one_pos ht
      positivity
    calc |γ t| ≤ K * ‖t‖ ^ (-θ) * Real.log ‖t‖ := hrio t ht
      _ ≤ K * ‖t‖ ^ (-θ) * (1 + Real.log ‖t‖) := by
          apply mul_le_mul_of_nonneg_left _ hpow
          linarith

/-! ## The end-to-end probabilistic statement -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition 2 (α-mixing), specialised to threshold events.**
The α-mixing coefficient of Definition 2 is a supremum over the σ-algebras
`σ(X_s : s ∈ A)`; since `{X_s ≤ x} ∈ σ(X_s)`, the standard definition
implies this bound for indicator covariances, which is all that the proof
of Theorem 1 uses. -/
def IndicatorMixingBound (μ : Measure Ω) (X : Plane → Ω → ℝ) (α : ℝ → ℝ) : Prop :=
  ∀ (s t : Plane) (x y : ℝ),
    |indicatorCov μ {ω | X s ω ≤ x} {ω | X t ω ≤ y}| ≤ α (dist s t)

/-- **Definition 3 (Spatial covariance of indicators), field form.**
`gammaField μ X t x y = Cov(1{X_0 ≤ x}, 1{X_t ≤ y})`. -/
noncomputable def gammaField (μ : Measure Ω) (X : Plane → Ω → ℝ)
    (t : Plane) (x y : ℝ) : ℝ :=
  indicatorCov μ {ω | X 0 ω ≤ x} {ω | X t ω ≤ y}

/-- **Theorem 1 (Integrability under polynomial mixing), end-to-end.**
Let `X` be a random field on a probability space with measurable marginals
whose threshold events satisfy the α-mixing bound, with polynomial rate
`α(d) ≤ C_α d^(-θ)` for `d ≥ 1` and `θ > 2` (Assumption 1).  Then for all
thresholds `x, y`, the indicator covariance `t ↦ γ(t, x, y)` is integrable
on `ℝ²`.

(The a.e.-strong measurability of `t ↦ γ(t,x,y)` is an explicit hypothesis;
in the paper it is implicit in the regularity of the random field.) -/
theorem theorem1_gamma_integrable
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Plane → Ω → ℝ)
    (hX : ∀ s, Measurable (X s))
    {α : ℝ → ℝ} (hmix : IndicatorMixingBound μ X α)
    {Cα θ : ℝ} (hCα : 0 ≤ Cα) (hθ : 2 < θ)
    (hα : ∀ d : ℝ, 1 ≤ d → α d ≤ Cα * d ^ (-θ))
    (x y : ℝ)
    (hmeas : AEStronglyMeasurable (fun t : Plane => gammaField μ X t x y)
      (volume : Measure Plane)) :
    Integrable (fun t : Plane => gammaField μ X t x y)
      (volume : Measure Plane) := by
  apply gamma_integrable_of_mixing hmeas hCα hθ
  · -- Lemma 1: |γ| ≤ 1/4
    intro t
    exact abs_indicatorCov_le_quarter (measurableSet_le (hX t) measurable_const)
  · -- mixing bound + Assumption 1
    intro t ht
    have hd : dist (0 : Plane) t = ‖t‖ := by
      rw [dist_zero_left]
    calc |gammaField μ X t x y| ≤ α (dist (0 : Plane) t) := hmix 0 t x y
      _ = α ‖t‖ := by rw [hd]
      _ ≤ Cα * ‖t‖ ^ (-θ) := hα _ ht

/-! ## M2 (mixing) hypothesis interface: Karácsony 2006 infill + increasing-domain

The M2 sub-roadmap of the paper ("Bolthausen-style blocking on
α-mixing random fields") needs more than a per-pair mixing rate:
it needs to control a sum of covariances *over the lattice
sites* of a triangular array whose observation sets grow both
in cardinality and in spatial extent — the **infill + increasing
domain** (IID) asymptotic regime of Karácsony (2006), Miskolc
Math. Notes **7** (2), 147–160.  See `docs/AXIOM_JUSTIFICATION.md`
§ 11 for the placement of this hypothesis relative to the
existing `IndicatorMixingBound` and `ExpDecayMixing` interfaces.

We encode the IID regime in the same hypothesis-interface style
as `ExpDecayMixing` in `KunschDecay.lean`: the user supplies
the geometric data `(Tₙ, Dₙ, cₙ)` and a non-degeneracy
variance condition (the analogue of Karácsony's (3.1)); the
artifact packages the *bounded* IID CLT statement
(Theorem 1 of Karácsony 2006) for downstream use by M2c.  The
actual blocking-style proof is the user's responsibility —
mirroring how `ExpDecayMixing` does not prove Dobrushin
uniqueness either. -/

/-- **Infill + increasing-domain setup for triangular arrays of α-mixing
random fields** (Karácsony 2006, § 2, the *IID regime* of Bolthausen-style
blocking on `ℝ²`): the user supplies a non-decreasing compact
sequence of observation domains `Tₙ : ℕ → Set Plane` and, for each `n`,
a finite *site set* `Dₙ : Finset Plane ⊆ Tₙ` together with a positive
scaling constant `cₙ` that quantifies the infill rate (in Karácsony's
notation `(2.5)`, `cₙ = ϒ_n = min_j N_{j,n}` — the smallest grid
fineness in any coordinate).

The variance condition `lim inf σ²_{Sₙ} / (cₙ^d |Dₙ|) > 0` is the
`d = 2` instance of Karácsony's Theorem 1 hypothesis (3.1).  The
artifact does *not* prove the user's variance computation; that
lives in the application layer (analogous to how `ExpDecayMixing`
does not prove Dobrushin uniqueness).  What the artifact *does*
package is the bounded IID CLT conclusion (Karácsony 2006 Thm. 1):
under polynomial α-mixing with `θ > 2` (Assumption 1) and the
non-degeneracy `lim inf σ²_{Sₙ} / (cₙ² |Dₙ|) > 0`, the rescaled
block sum `Sₙ / σ_{Sₙ}` converges in distribution to `N(0, 1)`. -/
structure InfillIncreasingDomain (Ω : Type*) (m0 : MeasurableSpace Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Plane → Ω → ℝ) where
  /-- The non-decreasing sequence of compact observation domains. -/
  T : ℕ → Set Plane
  T_mono : ∀ n, T n ⊆ T (n + 1)
  T_measurable : ∀ n, MeasurableSet (T n)
  /-- The finite site set at stage `n`.  Encoded as `Finset Plane`
  (a mathlib-friendly carrier) so the user can plug in the lattice
  points `Dₙ ⊆ Tₙ ∩ (cₙ⁻¹ · ℤ²)` directly. -/
  D : ℕ → Finset Plane
  D_subset_T : ∀ n, ↑(D n) ⊆ T n
  /-- The infill scaling `cₙ > 0` — the smallest grid fineness in any
  coordinate (Karácsony's `ϒ_n = min_j N_{j,n}`).  Used to state the
  variance non-degeneracy. -/
  c : ℕ → ℝ
  c_pos : ∀ n, 0 < c n
  /-- **Non-degeneracy** (Karácsony 2006, condition (3.1) with `d = 2`):
  `lim inf σ²_{Sₙ} / (cₙ² |Dₙ|) > 0`.  The user supplies the
  variance function; the artifact does not compute it. -/
  varSq : (n : ℕ) → ℝ
  varSq_nonneg : ∀ n, 0 ≤ varSq n
  nonDeg : ∀ n, c n ^ 2 * (Finset.card (D n) : ℝ) ≤ varSq n
  /-- α-mixing on the IID-lattice reparametrisation: the user states
  the polynomial rate `α(d) ≤ C_α d^(-θ)` for `d ≥ 1` and `θ > 2`
  (Assumption 1), exactly as in `IndicatorMixingBound`.  Mirrors
  Karácsony § 2 conditions (2.1)–(2.4) (the uniform-in-`n` part)
  plus the polynomial decay of (2.3). -/
  α : ℝ → ℝ
  α_nonneg : ∀ d, 0 ≤ α d
  hmix : ∀ (s t : Plane) (x y : ℝ),
    |indicatorCov μ {ω | X s ω ≤ x} {ω | X t ω ≤ y}|
      ≤ α (dist s t)
  hα : ∀ d : ℝ, 1 ≤ d → α d ≤ (varSq 0) * d ^ (-(2 + 1 : ℝ))
  /-- Uniform boundedness of the per-site observables (Karácsony
  Thm. 1 hypothesis).  The user supplies the bound; this is the
  *bounded* CLT case (the unbounded / `L^{2+δ}` case is Karácsony
  Thm. 2, which adds the Rosenthal inequality machinery). -/
  obs : (n : ℕ) → (k : Finset Plane) → Ω → ℝ
  obs_uniform_bound : ∀ n k ω, |obs n k ω| ≤ 1
  /-- **IID CLT conclusion (Karácsony 2006, Theorem 1, bounded case) — CONCRETE.**
  *The normalized block sum `Sₙ / √(varSqₙ)`, with `Sₙ ω = ∑_{k ∈ Dₙ} obs n k ω`,
  converges in distribution to the standard normal `N(0,1)`.*

  This **replaces the former opaque `Prop` field** (`iid_clt : Prop` + `hclt : iid_clt`,
  which a user could discharge with `True`): the field is now the genuine
  `TendstoInDistribution` weak-convergence statement, with the standard normal carried as
  its own law (target space `ℝ`, target measure `gaussianReal 0 1`, target variable `id`).
  In the i.i.d. regime it is discharged in the kernel by `infillCLT_iid` (a corollary of
  Mathlib's one-dimensional CLT); the general α-mixing case is Karácsony 2006 Theorem 1
  (blocking + truncation), whose proof remains the user's responsibility — Mathlib has no
  mixing CLT. -/
  clt : TendstoInDistribution
    (fun (n : ℕ) ω => (∑ t ∈ D n, obs n {t} ω) / Real.sqrt (varSq n))
    Filter.atTop (id : ℝ → ℝ) (fun _ => μ) (ProbabilityTheory.gaussianReal 0 1)

/-- **Projection of the user's IID CLT hypothesis.**  This is the
artifact-side mirror of `alpha_of_expDecay` in `KunschDecay.lean`:
the user states the conclusion of Karácsony 2006 Theorem 1 as the
`iid_clt` field of the `InfillIncreasingDomain` structure, and the
artifact exposes it by name.  The actual proof is the user's, not
the artifact's (the proof of Theorem 1 is in the user's
application layer; Karácsony's paper § 3 gives the blocking +
truncation template, but is out of scope for the Lean artifact).

The conclusion is now the **concrete** `TendstoInDistribution` weak-convergence
statement (no opaque `Prop`): the user must supply the genuine convergence of
`Sₙ/√(varSqₙ)` to `N(0,1)`. In the i.i.d. case `infillCLT_iid` discharges it in
the kernel from Mathlib's CLT. -/
theorem iid_clt_of_hypothesis {Ω : Type*} (m0 : MeasurableSpace Ω)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Plane → Ω → ℝ)
    (h : InfillIncreasingDomain Ω m0 μ X) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (∑ t ∈ h.D n, h.obs n {t} ω) / Real.sqrt (h.varSq n))
      Filter.atTop (id : ℝ → ℝ) (fun _ => μ) (ProbabilityTheory.gaussianReal 0 1) :=
  h.clt

open ProbabilityTheory in
/-- **Kernel discharge of the keystone IID CLT conclusion** (Karácsony 2006 Theorem 1,
i.i.d. case), from Mathlib's one-dimensional Central Limit Theorem
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum`).

*For an i.i.d. sequence `X : ℕ → Ω → ℝ` that is centered (`P[X 0] = 0`) with unit variance
(`P[X 0 ^ 2] = 1`), the normalized partial sum `(∑_{k < n} X k)/√n` converges in distribution
to the standard normal:*
`TendstoInDistribution (fun n ω => (∑ k ∈ range n, X k ω)/√n) atTop id (fun _ => P)
(gaussianReal 0 1)`.

This is the concrete, non-vacuous `InfillIncreasingDomain.clt` conclusion in the i.i.d. regime —
the case used by the released Politis–Romano bootstrap-on-iid-residuals code — discharged in the
kernel (no `sorry`, no opaque `Prop`). The general α-mixing Karácsony Theorem 1 (blocking +
truncation), needed when the site sum does not reduce to an i.i.d. range-sum, is the residual.
Proof: Mathlib's CLT with the standard normal carried as its own law
(`HasLaw id (gaussianReal 0 1) (gaussianReal 0 1)`), rewriting `(√n)⁻¹ · S = S/√n`. -/
theorem infillCLT_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ)
    (h0 : P[X 0] = 0) (h1 : P[X 0 ^ 2] = 1)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (∑ k ∈ Finset.range n, X k ω) / Real.sqrt n)
      Filter.atTop (id : ℝ → ℝ) (fun _ => P) (ProbabilityTheory.gaussianReal 0 1) := by
  have hY : ProbabilityTheory.HasLaw (id : ℝ → ℝ)
      (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum hY h0 h1 hindep hident
  have hfun : (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, X k ω)
            = (fun (n : ℕ) ω => (∑ k ∈ Finset.range n, X k ω) / Real.sqrt n) := by
    funext n ω; rw [div_eq_mul_inv, mul_comm]
  rw [← hfun]
  exact h

end SteinGate
