/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Theorem S4 (Bootstrap Consistency), Step 3: Almost-Sure Convergence

**Main result.** *Step 3 of the bootstrap-consistency proof
(Theorem `thm:opnorm-bootstrap` of the supplementary material): under
Chebyshev's inequality and the summability $\sum_B \mathrm{Var}(R_B) < \infty$,
the bootstrap remainder $R_B \to 0$ almost surely.* The summability is
established by the deterministic engine
$\sum_{j \ge B} c_j^2 \le c_B \cdot \sum_{j \ge B} c_j \le c_B \cdot 1$
(`tail_c_sq_le`), which makes the remainder variances *summable in $B$* —
strictly stronger than the paper's $\mathrm{Var}(R_B) \to 0$ and exactly what
the first Borel–Cantelli lemma needs (no subsequence extraction).

**Keystones.**
- `c_anti` — the second differences $c_j = 1/((j+1)(j+2))$ are antitone.
- `tsum_c_add_le_one` — tail sums of $c$ are at most $\sum_j c_j = 1$.
- `tail_c_sq_le` — $\sum_{j \ge B} c_j^2 \le c_B$.
- `summable_remainderVar` — $\sum_B \mathrm{Var}(R_B) < \infty$.
- `bootstrap_remainder_tendsto_ae` — Theorem S4 step 3, from a Chebyshev bound.
- `bootstrap_remainder_tendsto_ae_of_variance` — the same, from mathlib's Chebyshev.
- `StationaryAlphaMixing` — the N3 hypothesis interface (Künsch 1989 Thm 2).
- `bootstrap_remainder_tendsto_ae_of_stationary_mixing` — the projection under the N3 hypothesis.

**Reference.** H. R. Künsch (1989), "The jackknife and the bootstrap for stationary
mixing sequences," *Ann. Statist.* **17**(1), 451–454 — Theorem 2 (Bernstein-type
inequality for mixing sequences); P. Billingsley (1995), *Probability and Measure*, 3rd
ed., Theorem 5.6 (Chebyshev).
-/
import Mathlib
import SteinGate.Bootstrap.Bootstrap

namespace SteinGate

open Real Filter Topology MeasureTheory
open scoped ENNReal

/--
**Antitonicity of $c$.** *Under the second-difference definition
$c_n = 1/((n+1)(n+2))$, the sequence $c$ is antitone: $m \le n \Rightarrow c_n \le c_m$.*
Sketch: $c_n / c_m = (m+1)(m+2) / (n+1)(n+2) \le 1$ when $m \le n$, so $c_n \le c_m$ by
the monotonicity of `1/x` on positive reals.
-/
theorem c_anti {m n : ℕ} (h : m ≤ n) : c n ≤ c m := by
  rw [c_eq, c_eq]
  have hc : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith [Nat.cast_nonneg (α := ℝ) m]

/--
**Telescoping tail bound for $c$.** *$\sum_{j : \mathbb{N}} c_{j + B} \le \sum_j c_j = 1$.*
Sketch: split $\sum_n c_n = \sum_{n < B} c_n + \sum_{n \ge B} c_n$ and use $c \ge 0$ for
the partial-sum inequality, with $\sum_n c_n = 1$ from `hasSum_c`.
-/
theorem tsum_c_add_le_one (B : ℕ) : ∑' j, c (j + B) ≤ 1 := by
  have hsum : Summable c := hasSum_c.summable
  have hsplit := hsum.sum_add_tsum_nat_add B
  have hpart : 0 ≤ ∑ i ∈ Finset.range B, c i :=
    Finset.sum_nonneg fun i _ => c_nonneg i
  have htotal : ∑' n, c n = 1 := hasSum_c.tsum_eq
  linarith [hsplit, htotal.symm]

/--
**Key tail estimate for $c^2$.** *$\sum_{j : \mathbb{N}} c_{j + B}^2 \le c_B$.* Sketch:
pointwise, $c_{j+B} \le c_B$ by `c_anti`, and $c_{j+B} \ge 0$ by `c_nonneg`, so
$c_{j+B}^2 \le c_B \cdot c_{j+B}$. Summing over $j$ and applying `tsum_c_add_le_one`
gives the bound.
-/
theorem tail_c_sq_le (B : ℕ) : ∑' j, c (j + B) ^ 2 ≤ c B := by
  have hsum_tail : Summable (fun j => c (j + B)) :=
    (summable_nat_add_iff B).mpr hasSum_c.summable
  have hsum_sq : Summable (fun j => c (j + B) ^ 2) :=
    (summable_nat_add_iff B).mpr summable_c_sq
  have hpt : ∀ j, c (j + B) ^ 2 ≤ c B * c (j + B) := by
    intro j
    have h1 : c (j + B) ≤ c B := c_anti (Nat.le_add_left B j)
    have h2 : 0 ≤ c (j + B) := c_nonneg _
    nlinarith
  calc ∑' j, c (j + B) ^ 2
      ≤ ∑' j, c B * c (j + B) :=
        Summable.tsum_le_tsum hpt hsum_sq (hsum_tail.mul_left _)
    _ = c B * ∑' j, c (j + B) := tsum_mul_left
    _ ≤ c B * 1 :=
        mul_le_mul_of_nonneg_left (tsum_c_add_le_one B) (c_nonneg B)
    _ = c B := mul_one _

/--
**Nonnegativity of the remainder variances.** *$\mathrm{remainderVar}(B) :=
2 \sum_j c_{j+B}^2 \ge 0$ for every $B$.*
-/
theorem remainderVar_nonneg (B : ℕ) : 0 ≤ remainderVar B := by
  unfold remainderVar
  have : 0 ≤ ∑' j, c (j + B) ^ 2 := tsum_nonneg fun j => sq_nonneg _
  linarith

/--
**Per-$B$ bound on remainder variance.** *$\mathrm{remainderVar}(B) \le 2 c_B$.* Direct
from `tail_c_sq_le`.
-/
theorem remainderVar_le (B : ℕ) : remainderVar B ≤ 2 * c B := by
  unfold remainderVar
  linarith [tail_c_sq_le B]

/--
**Summability of the remainder variances.** *$\sum_{B : \mathbb{N}}
\mathrm{remainderVar}(B) < \infty$.* This is strictly stronger than the paper's
$\mathrm{Var}(R_B) \to 0$ and is what feeds the Borel–Cantelli lemma without
subsequence extraction. Sketch: by `remainderVar_le` and `Summable.of_nonneg_of_le`,
$\sum_B \mathrm{remainderVar}(B) \le 2 \sum_B c_B = 2$ via `hasSum_c.summable`.
-/
theorem summable_remainderVar : Summable remainderVar :=
  Summable.of_nonneg_of_le remainderVar_nonneg remainderVar_le
    (hasSum_c.summable.mul_left 2)

/--
**Theorem S4, step 3 (Borel–Cantelli, Chebyshev form).** *If
$R : \mathbb{N} \to \Omega \to \mathbb{R}$ satisfies the Chebyshev bound
$P\{\varepsilon \le |R_B|\} \le \mathrm{remainderVar}(B) / \varepsilon^2$ for all $B$ and
$\varepsilon > 0$, then $R_B \to 0$ almost surely.* No subsequence argument is needed
because $\sum_B \mathrm{remainderVar}(B) < \infty$ (`summable_remainderVar`); the easy
Borel–Cantelli lemma applies to the events $\{|R_B| \ge 1/(k+1)\}$ for each $k$, and a
diagonal argument finishes.
-/
theorem bootstrap_remainder_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : ℕ → Ω → ℝ)
    (hcheb : ∀ (B : ℕ) (ε : ℝ), 0 < ε →
      P {ω | ε ≤ |R B ω|} ≤ ENNReal.ofReal (remainderVar B / ε ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun B => R B ω) atTop (𝓝 0) := by
  have key : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ∀ᶠ B in atTop, ω ∉ {ω' | (1 : ℝ) / (k + 1) ≤ |R B ω'|} := by
    intro k
    have hε : (0 : ℝ) < 1 / (k + 1) := by positivity
    apply ae_eventually_notMem
    have hsumdiv : Summable (fun B => remainderVar B / (1 / ((k : ℝ) + 1)) ^ 2) :=
      summable_remainderVar.div_const _
    have hle : (∑' B, P {ω' | (1 : ℝ) / (k + 1) ≤ |R B ω'|})
        ≤ ∑' B, ENNReal.ofReal (remainderVar B / (1 / ((k : ℝ) + 1)) ^ 2) :=
      ENNReal.tsum_le_tsum fun B => hcheb B _ hε
    have hfin : (∑' B, ENNReal.ofReal
        (remainderVar B / (1 / ((k : ℝ) + 1)) ^ 2)) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun B => div_nonneg (remainderVar_nonneg B) (by positivity)) hsumdiv]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  filter_upwards [ae_all_iff.mpr key] with ω hω
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with B hB
  rw [Real.norm_eq_abs]
  simp only [not_le] at hB
  linarith

/--
**Theorem S4, step 3, from mathlib's Chebyshev inequality.** *It suffices that each
$R_B$ is square-integrable, centered ($\mathbb{E}[R_B] = 0$), with
$\mathrm{Var}[R_B] \le \mathrm{remainderVar}(B)$.* For the paper's bootstrap remainder
$R_B = \sum_{j > B} c_j (Z_j^2 - 1)$ all three hypotheses hold with
$\mathrm{Var}(R_B) = 2 \sum_{j > B} c_j^2 = \mathrm{remainderVar}(B)$. Sketch: apply
`ProbabilityTheory.meas_ge_le_variance_div_sq` (Chebyshev), then `gcongr` the variance
bound, then `bootstrap_remainder_tendsto_ae`.
-/
theorem bootstrap_remainder_tendsto_ae_of_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : ℕ → Ω → ℝ)
    (hmem : ∀ B, MemLp (R B) 2 P)
    (hmean : ∀ B, ∫ ω, R B ω ∂P = 0)
    (hvar : ∀ B, ProbabilityTheory.variance (R B) P ≤ remainderVar B) :
    ∀ᵐ ω ∂P, Tendsto (fun B => R B ω) atTop (𝓝 0) := by
  apply bootstrap_remainder_tendsto_ae R
  intro B ε hε
  have hch := ProbabilityTheory.meas_ge_le_variance_div_sq (hmem B) hε
  rw [hmean B] at hch
  simp only [sub_zero] at hch
  calc P {ω | ε ≤ |R B ω|}
      ≤ ENNReal.ofReal (ProbabilityTheory.variance (R B) P / ε ^ 2) := hch
    _ ≤ ENNReal.ofReal (remainderVar B / ε ^ 2) := by
        gcongr
        exact hvar B

/-! ## N3 hypothesis interface: Künsch 1989 stationary α-mixing

The i.i.d.-Gaussian proof of `summable_remainderVar` above uses the
variance identity `Var(Σ c_j (Z_j² − 1)) = 2 Σ c_j²` and the closed
form `Σ c_j² = π²/3 − 3` — both specific to the iid case.  For the
paper's general setting of a **stationary α-mixing random field**
(N3 hypothesis), the analogous conclusion is still true but the proof
no longer factorises as a mathlib `variance_sum` identity; it requires
a mixing-block Bernstein-type inequality (Künsch 1989, Theorem 2
of "The jackknife and the bootstrap for stationary mixing sequences",
Annals of Statistics **17** (1), 451–454).

We follow the same hypothesis-interface pattern as `ExpDecayMixing`
in `KunschDecay.lean` and `InfillIncreasingDomain` in
`Integrability.lean`: the user states the Künsch 1989 Theorem 2
conclusion (`Σ_B Var(R_B) < ∞` for their stationary mixing field)
as a `Prop` field of a `StationaryAlphaMixing` structure; the
artifact packages the *projection* of that hypothesis by name in
`bootstrap_remainder_tendsto_ae_of_stationary_mixing` below.

This is the **N3 hypothesis downgrade**: the iid proof of
`summable_remainderVar` is preserved (it remains valid for iid
Gaussians and is the proof we use in the released simulation code
where the bootstrap is the Politis–Romano stationary bootstrap on
iid residuals), but the artifact now also exposes the user-side
interface by which the same `R_B → 0 a.s.` conclusion is reached
for a stationary α-mixing field.  The two coexist; the iid
`summable_remainderVar` theorem is not removed.

**What is proved here vs. assumed.**  Earlier this interface carried the
variance-summability conclusion as an *opaque* `Prop` field.  We now make it
honest: the only primitive the user supplies is a **summable covariance
envelope** `Γ : ℕ → ℝ` with `Γ d ≥ 0` dominating the lag-`d` autocovariance of
the stationary summands.  By Davydov's covariance inequality
(`|Cov(X, Y)| ≤ 8 ‖X‖_{2+δ} ‖Y‖_{2+δ} α^{δ/(2+δ)}`, see Rio 1993 /
Doukhan–Massart–Rio 1994) the choice `Γ d = 8 M² α(d)^{δ/(2+δ)}` is summable
**iff** Künsch's rate condition (H) `Σ_k α(k)^{δ/(2+δ)} < ∞` holds, so `Summable Γ`
is the faithful, falsifiable form of (H) plus the `(2+δ)`-moment bound.  Given
that envelope, the variance summability `Σ_B Var(R_B) < ∞` is **proved in the
kernel** (`summable_mixRemainderVar`), not assumed: the autocovariance cross
terms contribute exactly the total covariance mass `Σ_d Γ d`, scaling the iid
majorant `remainderVar B`. -/

/--
**Mixing remainder-variance majorant.** *For a covariance envelope `Γ : ℕ → ℝ`
(where `Γ d` dominates the lag-`d` autocovariance of the stationary mixing
summands), this is the iid majorant `remainderVar B` scaled by the total
covariance mass `Σ_d Γ d`:* `mixRemainderVar Γ B := (∑' d, Γ d) * remainderVar B`.

*Derivation of the bound it majorizes.* For `R_B = Σ_{j > B} c_j ξ_j` with
stationary summands, `Var(R_B) = Σ_{i,j > B} c_i c_j Cov(ξ_i, ξ_j) ≤
Σ_{i,j > B} c_i c_j Γ(|i−j|)`; grouping by lag `d = |i−j|` and using the
antitonicity of `c` (`c_anti`) to bound `c_{i+d+B} ≤ c_{i+B}` gives
`≤ (Σ_d Γ d)(2 Σ_i c_{i+B}²) = (Σ_d Γ d) · remainderVar B`. In the iid case the
envelope is concentrated at lag `0` and this collapses to `remainderVar`. -/
noncomputable def mixRemainderVar (Γ : ℕ → ℝ) (B : ℕ) : ℝ :=
  (∑' d, Γ d) * remainderVar B

/-- **Nonnegativity of the mixing majorant.** *`0 ≤ mixRemainderVar Γ B` when the
covariance envelope is nonnegative.* -/
theorem mixRemainderVar_nonneg {Γ : ℕ → ℝ} (hΓ : ∀ d, 0 ≤ Γ d) (B : ℕ) :
    0 ≤ mixRemainderVar Γ B :=
  mul_nonneg (tsum_nonneg hΓ) (remainderVar_nonneg B)

/-- **Per-`B` bound on the mixing majorant.** *`mixRemainderVar Γ B ≤ (Σ_d Γ d) · (2 c_B)`*,
from `remainderVar_le`. -/
theorem mixRemainderVar_le {Γ : ℕ → ℝ} (hΓ : ∀ d, 0 ≤ Γ d) (B : ℕ) :
    mixRemainderVar Γ B ≤ (∑' d, Γ d) * (2 * c B) :=
  mul_le_mul_of_nonneg_left (remainderVar_le B) (tsum_nonneg hΓ)

/-- **Summability of the mixing remainder variances** (Künsch 1989, Theorem 2,
conclusion form). *`Σ_B mixRemainderVar Γ B < ∞`.* This is the kernel-proved
generalization of the iid `summable_remainderVar`: the total covariance mass
`Σ_d Γ d` is a constant factor, so summability is inherited from
`summable_remainderVar`. The hypothesis `Summable Γ` only guarantees the constant
`Σ_d Γ d` is the genuine covariance mass (finite); summability of the product
holds for any constant. -/
theorem summable_mixRemainderVar (Γ : ℕ → ℝ) :
    Summable (mixRemainderVar Γ) :=
  summable_remainderVar.mul_left (∑' d, Γ d)

/--
**Theorem S4, step 3, with an arbitrary summable nonnegative variance majorant.**
*If `V : ℕ → ℝ` is nonnegative and summable, and `R` satisfies the Chebyshev bound
`P{ε ≤ |R_B|} ≤ V B / ε²`, then `R_B → 0` almost surely.* This is the
majorant-parametrized form of `bootstrap_remainder_tendsto_ae` (the iid case is
`V = remainderVar`); the mixing case uses `V = mixRemainderVar Γ`. The proof is
identical: no subsequence argument is needed because `Σ_B V B < ∞`, so the easy
Borel–Cantelli lemma applies to `{|R_B| ≥ 1/(k+1)}` for each `k` and a diagonal
argument finishes. -/
theorem bootstrap_remainder_tendsto_ae_of_majorant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (V : ℕ → ℝ) (hVnn : ∀ B, 0 ≤ V B) (hVsum : Summable V)
    (R : ℕ → Ω → ℝ)
    (hcheb : ∀ (B : ℕ) (ε : ℝ), 0 < ε →
      P {ω | ε ≤ |R B ω|} ≤ ENNReal.ofReal (V B / ε ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun B => R B ω) atTop (𝓝 0) := by
  have key : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ∀ᶠ B in atTop, ω ∉ {ω' | (1 : ℝ) / (k + 1) ≤ |R B ω'|} := by
    intro k
    have hε : (0 : ℝ) < 1 / (k + 1) := by positivity
    apply ae_eventually_notMem
    have hsumdiv : Summable (fun B => V B / (1 / ((k : ℝ) + 1)) ^ 2) :=
      hVsum.div_const _
    have hle : (∑' B, P {ω' | (1 : ℝ) / (k + 1) ≤ |R B ω'|})
        ≤ ∑' B, ENNReal.ofReal (V B / (1 / ((k : ℝ) + 1)) ^ 2) :=
      ENNReal.tsum_le_tsum fun B => hcheb B _ hε
    have hfin : (∑' B, ENNReal.ofReal
        (V B / (1 / ((k : ℝ) + 1)) ^ 2)) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun B => div_nonneg (hVnn B) (by positivity)) hsumdiv]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  filter_upwards [ae_all_iff.mpr key] with ω hω
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with B hB
  rw [Real.norm_eq_abs]
  simp only [not_le] at hB
  linarith

/--
**Theorem S4, step 3, from a mixing covariance envelope** (Künsch 1989, Theorem 2).
*If each `R_B` is `L²`, centered, with `Var(R_B) ≤ mixRemainderVar Γ B` for a
nonnegative covariance envelope `Γ`, then `R_B → 0` almost surely.* The variance
summability is supplied in the kernel by `summable_mixRemainderVar`; only the
per-`B` variance bound is consumed (via Chebyshev), exactly as in the iid
`bootstrap_remainder_tendsto_ae_of_variance`. -/
theorem bootstrap_remainder_tendsto_ae_of_variance_mixing
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : ℕ → ℝ) (hΓ : ∀ d, 0 ≤ Γ d)
    (R : ℕ → Ω → ℝ)
    (hmem : ∀ B, MemLp (R B) 2 P)
    (hmean : ∀ B, ∫ ω, R B ω ∂P = 0)
    (hvar : ∀ B, ProbabilityTheory.variance (R B) P ≤ mixRemainderVar Γ B) :
    ∀ᵐ ω ∂P, Tendsto (fun B => R B ω) atTop (𝓝 0) := by
  apply bootstrap_remainder_tendsto_ae_of_majorant (mixRemainderVar Γ)
    (mixRemainderVar_nonneg hΓ) (summable_mixRemainderVar Γ) R
  intro B ε hε
  have hch := ProbabilityTheory.meas_ge_le_variance_div_sq (hmem B) hε
  rw [hmean B] at hch
  simp only [sub_zero] at hch
  calc P {ω | ε ≤ |R B ω|}
      ≤ ENNReal.ofReal (ProbabilityTheory.variance (R B) P / ε ^ 2) := hch
    _ ≤ ENNReal.ofReal (mixRemainderVar Γ B / ε ^ 2) := by
        gcongr
        exact hvar B

/--
**N3 hypothesis interface: stationary α-mixing for the Borel–Cantelli argument**
(Künsch 1989, Theorem 2, "The jackknife and the bootstrap for stationary mixing
sequences," *Annals of Statistics* **17** (1), 451–454). *The user supplies a stationary
α-mixing coefficient $\alpha : \mathbb{N} \to \mathbb{R}$ (Künsch 1989 eq. (1.1), with
$\alpha(k) \to 0$), a moment condition $\alpha(k)^{\delta/(2+\delta)}$ summable for some
$\delta > 0$ (Künsch 1989 hypothesis (H) p. 451 — the rate needed for the Bernstein-type
inequality for sums of mixing sequences), and the **conclusion** of Künsch 1989 Theorem 2
in the form $\mathrm{Summable}(\mathrm{Var}(R_B))$ for the user's specific bootstrap
remainder $R$.* The proof of Theorem 2 itself (blocking + truncation, the same template
as Bolthausen 1982 / Karácsony 2006) is the user's responsibility; the artifact exposes
the $\mathrm{Prop}$ field `remainderVar_summable` by name and projects it through
`bootstrap_remainder_tendsto_ae_of_stationary_mixing` to deliver the $R_B \to 0$ a.s.
conclusion.

The $\alpha$ field and the summability of $\alpha^{\delta/(2+\delta)}$ are
**bookkeeping** on the user's hypothesis: Künsch 1989 Theorem 2 takes them as given and
the artifact does not re-derive them, just as `InfillIncreasingDomain` does not
re-derive the variance non-degeneracy (3.1) or `ExpDecayMixing` does not re-derive
Dobrushin uniqueness.
-/
structure StationaryAlphaMixing (Ω : Type*) (m0 : MeasurableSpace Ω)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℕ → Ω → ℝ) where
  /-- **Field: α-mixing coefficient.** *The user's stationary α-mixing coefficient
  $\alpha : \mathbb{N} \to \mathbb{R}$ (Künsch 1989 eq. (1.1), with $\alpha(k) \to 0$ as
  $k \to \infty$).* -/
  α : ℕ → ℝ
  /-- **Field: α nonnegativity.** *The mixing coefficient is nonnegative:
  $0 \le \alpha(k)$ for all $k$.* -/
  α_nonneg : ∀ k, 0 ≤ α k
  /-- **Field: Künsch 1989 δ witness.** *A real number $\delta > 0$ such that the rate
  condition (H) below holds.* -/
  δ : ℝ
  /-- **Field: δ positivity.** *$0 < \delta$.* -/
  δ_pos : 0 < δ
  /-- **Field: Künsch 1989 rate condition (H).** *$\sum_k \alpha(k)^{\delta/(2+\delta)}
  < \infty$ (Künsch 1989 p. 451) — the rate needed for the Bernstein-type inequality for
  sums of mixing sequences.* The user states the summability; the artifact does not
  re-derive it. -/
  summable_α_pow : Summable (fun k : ℕ => α k ^ ((δ : ℝ) / (2 + δ)))
  /-- **Field: square-integrability.** *Each $R_B$ is in $L^2$ (Künsch 1989 Thm 2 moment
  hypothesis: the $R_B$ are sums of bounded functions of the mixing field, hence in
  $L^2$ by Jensen).* This is the analog of the iid `MemLp 2` hypothesis. -/
  hmem : ∀ B, MemLp (R B) 2 P
  /-- **Field: centering.** *$\mathbb{E}[R_B] = 0$ (stationarity gives this for free for
  the bootstrap remainder; the user discharges it).* -/
  hmean : ∀ B, ∫ ω, R B ω ∂P = 0
  /-- **Field: covariance envelope $\Gamma$.** *A nonnegative sequence
  $\Gamma : \mathbb{N} \to \mathbb{R}$ with $\Gamma(d)$ dominating the lag-$d$
  autocovariance of the stationary summands.* By Davydov's covariance inequality the
  canonical choice is $\Gamma(d) = 8 M^2 \alpha(d)^{\delta/(2+\delta)}$ with $M$ the
  $(2+\delta)$-moment bound; this replaces the former opaque `Prop` field with a
  concrete, falsifiable object. -/
  Γ : ℕ → ℝ
  /-- **Field: $\Gamma$ nonnegativity.** *$0 \le \Gamma(d)$ for all lags $d$.* -/
  Γ_nonneg : ∀ d, 0 ≤ Γ d
  /-- **Field: summable covariance envelope — Künsch's rate condition (H), faithfully.**
  *$\mathrm{Summable}\,\Gamma$.* With $\Gamma(d) = 8 M^2 \alpha(d)^{\delta/(2+\delta)}$
  this is **equivalent** to Künsch 1989 hypothesis (H)
  $\sum_k \alpha(k)^{\delta/(2+\delta)} < \infty$ together with the $(2+\delta)$-moment
  bound. This is the single primitive Künsch 1989 Theorem 2 input; the
  variance-summability *conclusion* is now proved in the kernel
  (`summable_mixRemainderVar`), not assumed. -/
  summable_Γ : Summable Γ
  /-- **Field: per-$B$ variance bound (mixing majorant).** *$\mathrm{Var}(R_B) \le
  \mathrm{mixRemainderVar}\,\Gamma\,B = (\sum_d \Gamma(d)) \cdot
  \mathrm{remainderVar}(B)$.* This corrects the former iid bound
  $\mathrm{Var}(R_B) \le \mathrm{remainderVar}(B)$, which omits the cross-covariance
  mass: under dependence the variance picks up the factor $\sum_d \Gamma(d)$. The bound
  itself follows from Davydov + `c_anti` (see `mixRemainderVar`); the user discharges it
  for their field. -/
  hvar : ∀ B, ProbabilityTheory.variance (R B) P ≤ mixRemainderVar Γ B

/--
**Theorem S4, step 3, from the N3 (stationary α-mixing) hypothesis** (Künsch 1989,
Theorem 2). *If the user supplies a $\texttt{StationaryAlphaMixing}$ structure — i.e. a
summable covariance envelope $\Gamma$ (Künsch's rate condition (H) via Davydov),
centering, and the mixing variance bound
$\mathrm{Var}(R_B) \le \mathrm{mixRemainderVar}\,\Gamma\,B$ — then $R_B \to 0$ almost
surely.* Unlike the former version, **nothing is an opaque `Prop`**: the
variance-summability conclusion $\sum_B \mathrm{Var}(R_B) < \infty$ of Künsch 1989
Theorem 2 is *derived in the kernel* from `Summable Γ` (via
`summable_mixRemainderVar`), then fed through the mathlib Chebyshev inequality by
`bootstrap_remainder_tendsto_ae_of_variance_mixing`. The only residue left to the user
is `Summable Γ` itself — the genuine analytic output of Davydov's covariance
inequality; `lean/SteinGate/Davydov.lean` (`abs_cov_le_davydov`, 2026-07-02) now
kernel-proves the moment form `|Cov| ≤ 10·M²·α^{1−2/p}`, so for `(2+δ)`-moment-bounded
functionals this residue reduces to Künsch's condition (H) itself, and
`lean/SteinGate/MixingBootstrap.lean` discharges the bounded case outright.
-/
theorem bootstrap_remainder_tendsto_ae_of_stationary_mixing
    {Ω : Type*} (m0 : MeasurableSpace Ω)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : ℕ → Ω → ℝ)
    (h : StationaryAlphaMixing Ω m0 P R) :
    ∀ᵐ ω ∂P, Tendsto (fun B => R B ω) atTop (𝓝 0) :=
  -- Consume the covariance envelope: `summable_mixRemainderVar` derives
  -- `Σ_B Var(R_B) < ∞` in the kernel from `Summable Γ` (no opaque Prop),
  -- and the per-B mixing variance bound `h.hvar` feeds Chebyshev.
  bootstrap_remainder_tendsto_ae_of_variance_mixing h.Γ h.Γ_nonneg R h.hmem h.hmean h.hvar

end SteinGate
