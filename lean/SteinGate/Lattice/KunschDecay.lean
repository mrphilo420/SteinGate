/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M2c Sub-lemma: Künsch 1982 Exponential Decay of Correlations

**Main result.** *Encode Künsch 1982 Theorem 3.2 (exponential decay of correlations
under Dobrushin uniqueness) as a hypothesis interface $\texttt{ExpDecayMixing}$, and
provide the two M2c-ready corollaries: the mixing-coefficient bound
$\alpha(\sigma(X_A), \sigma(X_B)) \le C_\mu e^{-c \cdot d_{\mathrm{block}}(A, B)}$ and
the convergence fact $\sum_k e^{-c k} < \infty$ for $c > 0$.* This is the M2c
hypothesis: the Bolthausen blocking estimate requires that the per-pair field-form
covariance bound $\alpha(\sigma(X_A), \sigma(X_B))$ decays geometrically in the block
separation.

The proof of Dobrushin uniqueness is **not** formalized — it lives in the user's
application, not in the artifact. The hypothesis interface here mirrors
`IndicatorMixingBound` in `lean/SteinGate/Integrability.lean`.

**Keystones.**
- `ExpDecayMixing` — the structure carrying the constants $C_\mu, c$ plus a
  nonnegativity / positivity contract.
- `alpha_of_expDecay` — the mixing-coefficient bound from the structure.
- `expDecay_implies_summable` — the convergence-theoretic bridge from per-pair decay
  to distance-indexed sums.

**Reference.** H. R. Künsch (1982), "Decay of correlations under Dobrushin's
uniqueness condition and its applications," *Comm. Math. Phys.* **84**, 207–222 —
Theorem 3.2, the foundational source for exponential decay of α-mixing on Gibbs
fields.
-/
import Mathlib
import SteinGate.Lattice.CovarianceBound
import SteinGate.Lattice.FieldCovariance

namespace SteinGate

open MeasureTheory Set

/-! ## Hypothesis interface: exponential decay of α(σ(X_A), σ(X_B)) -/

/-- **Exponential decay of correlations** (Künsch 1982, Theorem 3.2,
applied via the `alphaMixCoef` bridge of M2b). *There exist constants
`C_μ ≥ 0` and `c > 0` such that for any two finite site sets `A, B`:*

    α(σ(X_A), σ(X_B)) ≤ C_μ · exp(-c · dist(A, B)).

This is the M2c-ready form of Künsch 1982's theorem: it packages the
constants so the blocking estimate can substitute the bound by name
and split off the geometric tail. *The user states the hypothesis;
the artifact does not prove Dobrushin uniqueness (which is the
caller's responsibility, per `AXIOM_JUSTIFICATION.md` § 11).* -/
structure ExpDecayMixing (Ω : Type*) (m0 : MeasurableSpace Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Plane → Ω → ℝ) where
  /-- **Field: the decay constant `C_μ`** (Künsch 1982 Thm 3.2, the bound on the
  covariance prefactor depending only on the Gibbs state). -/
  decay_const : ℝ
  /-- **Field: the decay rate `c`** (Künsch 1982 Thm 3.2, with `c = 1 − Σ γ_{ab} > 0`
  under Dobrushin uniqueness). -/
  decay_rate : ℝ
  /-- **Field: `C_μ` nonnegativity.** `0 ≤ C_μ`. -/
  decay_nonneg : 0 ≤ decay_const
  /-- **Field: `c` positivity.** `0 < c`. -/
  decay_pos : 0 < decay_rate
  /-- **Field: block-separation distance.** *A nonneg function
  `dBlock : Set Plane → Set Plane → ℝ` supplied by the user (mathlib has no canonical
  `Dist (Set Plane)`).* The natural choice is `fun A B => (A ×ˢ B).infDist`, but Künsch
  1982 only needs the property `dBlock A B ≥ dist a b` for `a ∈ A, b ∈ B`, so we leave
  it as an opaque function. -/
  dBlock : Set Plane → Set Plane → ℝ
  /-- **Field: `dBlock` nonnegativity.** `0 ≤ dBlock A B` for all site sets `A, B`. -/
  dBlock_nonneg : ∀ A B, 0 ≤ dBlock A B
  /-- **Field: the per-pair exponential-decay bound.** *For every `A, B ⊆ Plane`,
  `α(σ(X_A), σ(X_B)) ≤ C_μ · exp(−c · dBlock A B)` — the substantive Künsch 1982 Thm
  3.2 conclusion, exposed as a structure field the user discharges via the M2b
  α-bridge.* -/
  le_expDecay : ∀ (A B : Set Plane),
    @alphaMixCoef Ω m0 μ
      (fieldSigma X A)
      (fieldSigma X B)
      ≤ decay_const * Real.exp (-(decay_rate) * dBlock A B)

/--
**Mixing coefficient bound from exponential decay (M2c corollary of Künsch 1982,
Theorem 3.2).** *Under the `ExpDecayMixing` hypothesis with constants `(C_μ, c)`, for
any two site sets `A, B`:*
```
    α(σ(X_A), σ(X_B)) ≤ C_μ · exp(-c · dBlock(A, B))
```
*for the user-supplied block-separation function `dBlock`.* This is a direct
restatement of the `le_expDecay` field of the structure: the exponential bound on
indicator covariances (from Künsch 1982) gives a supremum that respects the same
bound by monotonicity.
-/
theorem alpha_of_expDecay (m0 : MeasurableSpace Ω) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Plane → Ω → ℝ)
    (h : ExpDecayMixing Ω m0 μ X) (A B : Set Plane) :
    @alphaMixCoef Ω m0 μ
      (fieldSigma X A)
      (fieldSigma X B)
    ≤ h.decay_const * Real.exp (-(h.decay_rate) * h.dBlock A B) :=
  h.le_expDecay A B

/-! ## Convergence: the exponential tail is summable -/

/--
**The exponential tail is summable (the one-line bridge from Künsch 1982 to M2c).**
*For any `c > 0`, `Σ_{k : ℕ} exp(-c · k) < ∞`.* This is the single convergence fact
that turns the blocking computation's distance-indexed sum into a finite quantity,
after `alpha_of_expDecay` is applied. Sketch: this is a geometric series
`Σ e^{-ck} = 1/(1 − e^{-c}) < ∞` since `e^{-c} < 1` for `c > 0`; in the proof,
`Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)` gives summability of
`exp(n · −c)` which matches the goal by `mul_comm`.
-/
theorem expDecay_implies_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-(c) * (k : ℝ))) := by
  -- `Real.summable_exp_nat_mul_iff` : Summable (fun n : ℕ => exp (n * c)) ↔ c < 0.
  -- Apply with `c := -c` (which is < 0 since `c > 0`); gives
  -- `Summable (fun n : ℕ => exp (n * -c))`.  Use `mul_comm` to match the goal.
  have h : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-c))) :=
    Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
  simpa [mul_comm] using h

/--
**Polynomial-weighted exponential tail is summable (the M2c-ready form for the 2-D lattice).**
*For any `c > 0` and any power `p : ℕ`, `Σ_{k : ℕ} k^p · exp(-c · k) < ∞`.*

This is the genuine summability the Bolthausen blocking estimate needs on `ℤ²`:
the number of blocks at lattice separation `k` grows like `Θ(k)` (the `L¹`/`L∞`
distance shell on `Plane`), so the *total* mixing contribution from all blocks at
separation `≥ R`, after `alpha_of_expDecay`, is controlled by a sum of the form
`Σ_k (shell count) · C_μ e^{-ck}`, finite by the `p = 1` instance here. The
unweighted `expDecay_implies_summable` is the `p = 0` special case. Sketch:
`exp(-c·k) = (exp(-c))^k` with `‖exp(-c)‖ = exp(-c) < 1` for `c > 0`, so the claim
is `summable_pow_mul_geometric_of_norm_lt_one` applied to `r = exp(-c)`. -/
theorem expDecay_poly_summable (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => (k : ℝ) ^ p * Real.exp (-(c) * (k : ℝ))) := by
  have hr : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  refine (summable_pow_mul_geometric_of_norm_lt_one p hr).congr (fun n => ?_)
  rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-c)]

/--
**Exponential mixing decay discharges the N3 covariance-envelope summability** (M2c → N3 bridge).
*If the per-lag mixing/covariance bound decays exponentially, `α(d) ≤ C · exp(-c·d)` with
`C ≥ 0`, `c > 0`, then for any positive Davydov exponent `p > 0` the covariance envelope
`Γ(d) = (C · exp(-c·d))^p` is summable:* `Σ_d (C · exp(-c·d))^p < ∞`.

This is the link from M2c (`ExpDecayMixing`, Künsch 1982) to the residual hypothesis of N3
(`StationaryAlphaMixing.summable_Γ` in `BorelCantelli.lean`): Davydov's inequality gives a
covariance envelope `Γ(d) = 8 M² α(d)^{δ/(2+δ)}`, so with `p = δ/(2+δ) ∈ (0,1)` the
exponential α-decay of Künsch 1982 yields exactly the `Summable Γ` that N3's
`summable_mixRemainderVar` consumes. Hence under Dobrushin uniqueness the two interfaces
compose: `ExpDecayMixing` ⟹ `Summable Γ` ⟹ `Σ_B Var(R_B) < ∞`. Sketch: a real power of an
exponential is an exponential, `(C·e^{-cd})^p = C^p · e^{-(c p) d}`, summable by
`expDecay_implies_summable` at rate `c·p > 0`. -/
theorem expDecay_covEnvelope_summable {C c p : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hp : 0 < p) :
    Summable (fun d : ℕ => (C * Real.exp (-(c) * (d : ℝ))) ^ p) := by
  have hcp : 0 < c * p := mul_pos hc hp
  refine ((expDecay_implies_summable hcp).mul_left (C ^ p)).congr (fun d => ?_)
  have harg : Real.log (Real.exp (-(c) * (d : ℝ))) * p = -(c * p) * (d : ℝ) := by
    rw [Real.log_exp]; ring
  rw [Real.mul_rpow hC (Real.exp_nonneg _), Real.rpow_def_of_pos (Real.exp_pos _), harg]

end SteinGate
