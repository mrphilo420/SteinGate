/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12 Tier 2 item 4: empirical-vs-population equivalence for the literal `bkrStat`

Paper 12 (`preprints/12_bivariate_independence_cvm`), item 4 of
[`docs/P12_TIER2_SCOPE.md`](../../../docs/P12_TIER2_SCOPE.md).

## The problem

`bkrStat` averages the squared empirical discrepancy over the **sample points**,

`bkrStat X Y univ ω = (1/n) Σ_k g_n(X_k,Y_k)`,  `g_n(x,y) = (Ĥ_n(x,y) − F̂_n(x)F̂_n(y))²`,

while `p12StatPop` integrates the **same** `g_n` against the uniform measure `ν₂` on the square.
Both are `O_P(1/n)` under the null, so the meaningful equivalence is

`n · (bkrStat − p12StatPop) = o_P(1)`  under `cvmSampleMeasure 2 n`.

`p12_bkrStat_littleO_goal` below is that statement, verbatim.

## What this module proves

### 1. The pointwise discrepancy functional and the definitional rewrites

* `p12EmpDisc n ω x y` — the discrepancy `Ĥ_n(x,y) − F̂_n(x)F̂_n(y)`;
* `bkrStat_eq_sum_p12EmpDisc` — `bkrStat` is the `n`-point average of `p12EmpDisc²`;
* `p12StatPop_eq_integral_p12EmpDisc` — `p12StatPop` is its `ν₂`-integral.

### 2. The `B`-null centering identity (deliverable 1)

* **`p12_sqrt_n_mul_p12EmpDisc_eq`** — for `(x,y) ∈ [0,1]²`,
  `√n · D_n(x,y) = Λ_n(x,y) − n^{-1/2} X_n(x) Y_n(y)`,
  with `Λ = p12Lift (cvmRawPath n ω)`, `X = p12MargX`, `Y = p12MargY`. This is the
  Hoeffding linearization `p12_discrepancy_linearization` repackaged at an arbitrary square
  point rather than at a `CvMIndex`, which is what the sample-point average needs.
* **`p12_n_mul_p12EmpDisc_sq_eq`** — the squared form
  `n · D_n(x,y)² = Λ² − (2/√n)ΛXY + (1/n)X²Y²`.
* `p12LiftFunctional`, `p12SampleIndex`, `p12_n_mul_bkrStat_eq` — the same identity averaged
  over the sample points: `n · bkrStat = (1/n) Σ_k p12LiftFunctional n ω (p12SampleIndex k)`.
  With `p12StatPop_decomposition` this exhibits the entire problem as one quadrature error of
  the same functional against two different measures.

### 3. Uniform sup bounds on the good event (the `O_P(1/n)` input)

* `abs_p12EmpDisc_le_of_good` — on `p12Good n M`,
  `|D_n(x,y)| ≤ (3M + M²)/√n` for **every** `(x,y) ∈ [0,1]²`;
* `abs_p12EmpDisc_sq_le_of_good` — hence `g_n(x,y) ≤ (3M + M²)²/n` uniformly.

### 4. The one-point perturbation bound (the V-statistic input)

* `abs_p12EmpDisc_sub_le_of_perturb` — changing one sample point moves `D_n` by at most
  `3/n`, uniformly in `(x,y)`;
* `abs_p12EmpDisc_sq_sub_le_of_perturb` — moves `g_n` by at most `6/n`;
* `abs_p12EmpDisc_sq_sub_le_of_perturb_good` — on the good event for both samples, by at most
  `18(3M+M²)/(n·√n)`.

This is the precise sense in which `g_n` is a **kernel that is nearly insensitive to its own
sample**: `g_n` depends on the whole sample, but the dependence on any one coordinate is at
scale `n^{-3/2}` once `sup|g_n| = O(1/n)`.

### 5. The deterministic grid decomposition and bound (deliverable 2)

* `abs_integral_sub_gridSum_le` — for a finite measurable partition `{C_i}` with
  representatives `c_i ∈ C_i` and oscillation bounds `η_i`,
  `|∫ φ dQ − Σ_i φ(c_i) Q(C_i)| ≤ Σ_i η_i Q(C_i)`;
* `abs_integral_sub_integral_le_grid` — for two **probability** measures `Q, P`,
  `|∫φ dQ − ∫φ dP| ≤ A · Σ_i |Q(C_i) − P(C_i)| + 2η`
  whenever `|φ| ≤ A` and `osc_{C_i} φ ≤ η`.

**Note the shape of the second term.** The brief's suggested bound
`osc(g_n) · Σ_c |(P_n−P)(C_c)|` is *not* valid: the signed cell masses
`(P_n−P)(C_c)` do not control `∫_{C_c}(φ−φ(c)) d(P_n−P)`. The correct bound pays
`η · (Q+P)(X) = 2η` on total mass. This is exactly the inequality that blocks the rate
(see §7).

### 6. The fixed-grid frequency bound (deliverable 3)

* `p12CellFreq` — the empirical frequency `P_n(C) = (1/n) Σ_i 1{ω_i ∈ C}`;
* `p12CellFreq_mean`, `p12CellFreq_variance_le` — `E[P_n(C)] = ν(C)`,
  `Var(P_n(C)) ≤ ν(C)/n` (iid coordinates under the product measure);
* **`p12_cellFreq_l1_second_moment`** — for `K` cells,
  `E[(Σ_c |P_n(C_c) − ν(C_c)|)²] ≤ K/n`;
* `p12_cellFreq_l1_tail` — the Chebyshev consequence
  `P(Σ_c|Δ_c| > t) ≤ K/(n t²)`, i.e. `Σ_c|Δ_c| = O_P(√(K/n))`.

### 7. Rate audit — where the grid route stalls, and what remains

Write `φ_n := n·g_n = (√n D_n)²`. On the good event

* `A := sup|φ_n| ≤ (3M + M²)² = O_P(1)`,
* `osc(φ_n) ≤ 2A · osc(√n D_n) ≤ 2A·(3σ_n(δ) + 4√n/m + o(1))` by
  `p12PathDiscrepancy_oscillation_le`, so `η = O_P(√n/m)`,
* `Σ_c |Δ_c| = O_P(√(K/n)) = O_P(m/√n)` for the `K ≈ m²`-cell grid.

Hence `abs_integral_sub_integral_le_grid`'s right-hand side is

`A·Σ|Δ| + 2η = O_P(m/√n) + O_P(√n/m) ≥ O_P(1)`,

and the minimum over the mesh `m` is `Θ_P(1)` at `m ≈ √n`. **The grid route cannot deliver
`o_P(1)` for `n·(bkrStat − p12StatPop)`; it delivers only `O_P(1)`.** The obstruction is the
`4√n/m` coefficient-drift term in `p12PathDiscrepancy_oscillation_le`: it is genuinely present
in `Λ_n = f_n(x,y) − y X_n(x) − x Y_n(y)`, and multiplying by the cell-mass total cannot
remove it. Both halves of the failing arithmetic are machine-checked:
`abs_integral_sub_integral_le_grid` produces the `A·Σ|Δ| + 2η` bound, and
`p12_lift_sq_oscillation_le` produces the `6M·(3σ_n(δ) + 4√n/m)` oscillation that enters `η`.

### 8. Bookkeeping (proved)

* `measurable_jointEdf_thresholds`, `measurable_margEdfX_threshold`,
  `measurable_margEdfY_threshold` — the three EDFs are measurable in their thresholds at fixed
  sample;
* `measurable_p12EmpDisc_cvmIndex` — `D_n(j.2;ω)` is measurable in the `CvMIndex`;
* **`p12StatPop_mem_Icc`** — `p12StatPop ∈ [0,1]` (`∫ D² dν₂` with `D² ≤ 1`);
* **`p12AbsGap_le`** — `|bkrStat − p12StatPop| ≤ 17/16` (`bkrStat ∈ [0,1/16]`).

### 9. Measurability in the sample (proved)

* `measurable_jointEdf_uncurry`, `measurable_margEdfX_uncurry`, `measurable_margEdfY_uncurry`
  — the three EDFs are jointly measurable in `(ω, x, y)`;
* `measurable_p12EmpDisc_uncurry_real`, `measurable_p12EmpDisc_uncurry` — `D_n` is jointly
  measurable in `(sample, threshold)` and in `(CvMIndex, sample)`;
* **`measurable_p12StatPop`** — measurability of the parametric Bochner integral in `ω`
  (`StronglyMeasurable.integral_prod_left'` over the probability measure `cvmIndexMeasure 2`);
* `measurable_bkrStat_univ`, **`measurable_p12AbsGap`**.

### 10. The second-moment target and the reduction chain (proved)

```
p12_vStat_sq_goal  : ∃ C ≥ 0, ∀ n, ∫ (p12AbsGap n)² ≤ C/n³
p12_vStat_mean_goal: ∀ ε > 0, ∃ N, ∀ n ≥ N, ∫ p12AbsGap n ≤ ε/n
p12_vStat_mean_goal_of_sq_goal : p12_vStat_sq_goal → p12_vStat_mean_goal
p12_bkrStat_littleO_of_sq_goal : p12_vStat_sq_goal → p12_bkrStat_littleO_goal
```

The first-moment form now contains **neither** measurability **nor** the range bound — both are
proved (§8, §9). The square form is the single isolated analytic input; `C/n³ ≤ ε²/n²` once
`n ≥ C/ε²`, via Cauchy–Schwarz (`Var ≥ 0` on a probability measure).

### 11. The degenerate order-2 U-statistic structure (proved)

```
p12EmpDisc_mul_sq_eq      : n²·D_n = n·Σ_i a_i(x)a_i(y) − (Σ_i a_i(x))·(Σ_i a_i(y))
p12EmpDisc_eq_half_pairSum: n²·D_n = ½ Σ_{i,j} (a_i(x)−a_j(x))(a_i(y)−a_j(y))
integral_coord_diff_eq_zero : ∫ (a_i(x) − a_j(x)) dμ = 0
```

`D_n` is a **degenerate** order-2 U-statistic: every Hoeffding projection of order 1 vanishes
(`integral_coord_diff_eq_zero`). This is the structural reason `√n·D_n` has a nondegenerate
Gaussian limit and why the sharp rate is `n^{-3/2}` — and it identifies the kernel on which the
sharp calculation of `p12_vStat_sq_goal` has to run.

### Why Efron–Stein alone is not enough (rate audit, second round)

`SteinGate.efronStein` (`lean/SteinGate/Chaining/SltEfronStein.lean`) *is* available, together
with `map_update_prod_pi` and `condExpExceptCoord`. Applied with `f = p12AbsGap n` it gives

`Var(p12AbsGap n) ≤ Σ_k E[(p12AbsGap n − E^{(k)}p12AbsGap n)²]`.

The one-coordinate conditional-expectation difference is exactly a **quadrature error of a
random function**:

`p12AbsGap n − E^{(k)}p12AbsGap n = (1/n) Σ_j ψ_k(Z_j) − ∫ ψ_k dP`,
`ψ_k(z) = G(z;Z) − E_{Z_k}[G(z;(Z_{(-k)},Z_k))]`.

Since `sup|G| = O_P(1/n)` and `G` is `O_P(n^{-3/2})`-sensitive in one coordinate, `‖ψ_k‖_∞ =
O_P(n^{-3/2})` and `E[ψ_k²] = O_P(n^{-3})`, so each summand of the Efron–Stein bound is
`(1/n)·O(n^{-3}) = O_P(n^{-4})` and the sum is `O_P(n^{-3})`; that is `Var = O(n^{-3})` —
the **right rate**. But the `O_P` constants come from the good event, and the crude
`sup`-bound `|ψ_k| ≤ 2C/n` (which is all a pointwise argument can see) gives only
`O(1/n²)` for each summand and hence `Var = O(1/n)`. Turning `O_P(n^{-3})` per summand into a
uniform `C n^{-3}` requires the sharp `L²(P)` bound `E_P[ψ_k²] ≤ C/n³`, i.e. **the quadrature
error of `G` against the empirical measure at the `n^{-3/2}` scale** — precisely the content of
`p12_vStat_sq_goal`. This is why the isolated hypothesis is a genuine analytic input and not
bookkeeping.

### 15. The pointwise second moment of the discrepancy — CLOSED (constant `4/n`)

```
p12Aj, p12Bj, p12Cj (n ω x [y])       -- the three centred EDF fluctuations, top-level
p12EmpDisc_eq_ABC : D_n = A − x·C − y·B − B·C
abs_p12Aj_le_one / abs_p12Bj_le_one / abs_p12Cj_le_one
measurable_p12Aj / measurable_p12Bj / measurable_p12Cj
integral_p12Aj_sq / integral_p12Bj_sq / integral_p12Cj_sq
p12EmpDisc_sq_integral_le (hn) (hx) (hy) :
    ∫ ω, (p12EmpDisc n ω x y)² ∂(cvmSampleMeasure 2 n) ≤ 4 / n
p12StatPop_integral_le (hn) :
    ∫ ω, p12StatPop n ω ∂(cvmSampleMeasure 2 n) ≤ 4 / n
```

Routes: `D_n² ≤ 4(A² + C² + 2B²)` from `sq_four_le` with `|x|,|y|,|C| ≤ 1` (no cross terms);
`∫A² = (xy−(xy)²)/n`, `∫B² = (x−x²)/n`, `∫C² = (y−y²)/n`, each numerator `≤ 1/4`, so
`4·(1/4 + 1/4 + 2·1/4)/n = 4/n`. The two identified elaboration repairs were exactly as
diagnosed: top-level `p12Aj/p12Bj/p12Cj` (so `simp only` rewrites and `linarith` sees the real
term) and `calc` steps with explicit `integral_add`/`integral_const_mul`.

**Correction to "no Fubini" for `p12StatPop_integral_le`.** A pointwise-in-`ω` bound
`p12StatPop n ω ≤ 4/n` is false; only the pointwise-in-`j` bound
`∫_ω D_n(j.pt;ω)² ≤ 4/n` holds. So Fubini **is** needed:
`integral_integral_swap` on `Integrable ((ω,j) ↦ D_n(j.pt;ω)²) (μ × ν₂)` (bounded by `1`),
then `integral_mono` in `j` against the constant `4/n` and `∫1 dν₂ = 1`.

### 13. The pointwise second moment of the discrepancy (proved)

Two **algebraic corrections to the proposed route**, both load-bearing:

* Step 1 (`L⁴` of the EDF fluctuation): the suggested `(Σξ)² ≤ nΣξ²` gives only
  `E[(jointEdf−xy)^4] ≤ 1`; the sharp order `n^{-2}` needs the exact expansion
  `E[(Σξ)^4] = n·E[ξ^4] + 3n(n−1)(E[ξ²])²`.
* Step 5 (`|E gap|`): the suggested two-evaluation-point comparison gives `O(1/n)`, and
  `(O(1/n))² = O(n^{-2})` does **not** imply `p12_gap_mean_input`'s `C/n³`. (The true order of
  `E gap` is `n^{-2}` in this scaling, so the target is true — but it needs its own argument.)

**And `L⁴` is not needed at all.** The sharp conditional-variance route of §12 gives
`E_P[ψ_k²] ≤ (18/n²)(\bar G(x) + E_W\bar G(x^{(k→W)}))` from Jensen +
`|D_n − D_n^{(k)}| ≤ 3/n` (deterministic) + `\bar G = ∫D_n²dP` — a **second**-moment input.
So what is needed is `E[D_n(x,y)²] ≤ C/n`, uniformly on the square. Proved:

```
p12J, p12J_eq_jointIndicator, p12J_mem_Icc, p12J_meas, p12J_sq, hint_p12J
ae_mem_unitCube_cvmP
integral_p12J : ∫ p12J x y ∂(cvmP 2) = x·y
integral_p12X : ∫ 1{a₀≤x} = x,  integral_p12Y : ∫ 1{a₁≤y} = y
integral_sq_sum_centred : ∫ ((1/n)Σ f(ωᵢ))² = (1/n)∫f²   (∫f = 0, |f| ≤ 1)
jointEdf_sub_eq, margEdfX_sub_eq, margEdfY_sub_eq
integral_jointEdf_sub_sq : E[(jointEdf − xy)²] = (xy − (xy)²)/n
p12X_meas, p12Y_meas, p12X_mem_Icc, p12Y_mem_Icc
```

**All three pointwise second moments are now closed** (via the single generic lemma
`integral_sq_mean_sub`):

```
integral_sq_mean_sub : ∫ ((1/n)Σ(f(ωᵢ) − m))² = (m − m²)/n
                       (f measurable, f² = f, f ∈ [0,1], ∫f = m, 0 < n)
integral_margEdfX_sub_sq : E[(margEdfX − x)²] = (x − x²)/n
integral_margEdfY_sub_sq : E[(margEdfY − y)²] = (y − y²)/n
integral_jointEdf_sub_sq : E[(jointEdf − xy)²] = (xy − (xy)²)/n
abs_sub_le_one_of_mem_Icc, measurable_jointEdf_fixed, measurable_margEdfX_fixed,
measurable_margEdfY_fixed, sq_four_le
```

The assembled bound
`E[D_n(x,y)²] ≤ 4/n` (Cauchy–Schwarz on `D_n = A − xC − yB − BC`, using
`E[(BC)²] ≤ E[B²]` and `E[ξη] = 0`) and then `E[p12StatPop n] ≤ 4/n` by integrating over the
square against the probability measure `ν₂`.

### 12. The leave-one-out bridge and Efron–Stein on `cvmSampleMeasure 2 n` (proved)

```
p12_map_update_prod          : (cvmP 2 ⊗ cvmSampleMeasure 2 n).map (ω ↦ ω[k ↦ z]) = cvmSampleMeasure 2 n
p12_integral_update_eq_integral : ∫ z, ∫ ω, f(ω[k↦z]) ∂μ ∂P = ∫ ω, f ω ∂μ
p12_condExpExceptCoord_eq    : E^{(k)}f ω = ∫ z, f(ω[k↦z]) ∂P
p12AbsGap_nonneg, p12AbsGap_memLp, p12AbsGap_sq_integral_le_trivial
p12_efronStein               : Var(gap) ≤ Σ_k E[(gap − E^{(k)}gap)²]
p12_condVar_input            : ∃ C ≥ 0, ∀ n k, E[(gap − E^{(k)}gap)²] ≤ C/n⁴
p12_gap_mean_input           : ∃ C ≥ 0, ∀ n, (E gap)² ≤ C/n³
p12_vStat_sq_goal_of_condVar : p12_condVar_input → p12_gap_mean_input → p12_vStat_sq_goal
```

so `p12_vStat_sq_goal` is now *exactly* the conjunction of the two rate statements
`p12_condVar_input` (`n^{-4}` per coordinate) and `p12_gap_mean_input` (`n^{-3/2}` for the
mean), and the full implication chain to the paper-level target is

`p12_condVar_input → p12_gap_mean_input → p12_vStat_sq_goal → p12_vStat_mean_goal →
p12_bkrStat_littleO_goal`.

## Roadmap

* ✔ `p12EmpDisc`, `bkrStat_eq_sum_p12EmpDisc`, `p12StatPop_eq_integral_p12EmpDisc`.
* ✔ `p12_sqrt_n_mul_p12EmpDisc_eq`, `p12_n_mul_p12EmpDisc_sq_eq`, `p12LiftFunctional`,
  `p12SampleIndex`, `p12_n_mul_bkrStat_eq`.
* ✔ `abs_p12EmpDisc_le_of_good`, `abs_p12EmpDisc_sq_le_of_good`.
* ✔ `abs_p12EmpDisc_sub_le_of_perturb`, `abs_p12EmpDisc_sq_sub_le_of_perturb`,
  `abs_p12EmpDisc_sq_sub_le_of_perturb_good`.
* ✔ `abs_integral_sub_gridSum_le`, `abs_integral_sub_integral_le_grid`,
  `p12_lift_sq_oscillation_le` (the `√n/m` oscillation witness).
* ✔ `p12AbsGap`, `p12_bkrStat_littleO_goal`, `p12_vStat_mean_goal`,
  `p12_littleO_of_vStat_mean`.
* ✔ `measurable_jointEdf_thresholds`, `measurable_margEdfX_threshold`,
  `measurable_margEdfY_threshold`, `measurable_p12EmpDisc_cvmIndex`,
  `p12StatPop_mem_Icc`, `p12AbsGap_le`.
* ✔ `p12CellFreq`, `p12CellFreq_mean`, `p12CellFreq_variance_le`,
  `p12_cellFreq_l1_second_moment`, `p12_cellFreq_l1_tail`.
* ✔ `p12_bkrStat_littleO_goal` (the target, as a `Prop`), `p12_vStat_mean_goal` (the isolated
  remaining input), `p12_littleO_of_vStat_mean` (the implication).
* ✔ `measurable_jointEdf_uncurry`, `measurable_margEdfX_uncurry`, `measurable_margEdfY_uncurry`,
  `measurable_p12EmpDisc_uncurry_real`, `measurable_p12EmpDisc_uncurry`,
  **`measurable_p12StatPop`**, `measurable_bkrStat_univ`, **`measurable_p12AbsGap`**.
* ✔ `p12_vStat_sq_goal`, `p12_vStat_mean_goal_of_sq_goal`, `p12_bkrStat_littleO_of_sq_goal`.
* ✔ `p12EmpDisc_mul_sq_eq`, `half_double_sum_sub`, `p12EmpDisc_eq_half_pairSum`,
  `integral_coord_diff_eq_zero` (the degenerate order-2 U-statistic structure).
* ✔ `p12_map_update_prod`, `p12_integral_update_eq_integral`, `p12_condExpExceptCoord_eq`,
  `p12AbsGap_nonneg`, `p12AbsGap_memLp`, `p12AbsGap_sq_integral_le_trivial`,
  **`p12_efronStein`**, `p12_condVar_input`, `p12_gap_mean_input`,
  **`p12_vStat_sq_goal_of_condVar`**.
* ⏳ `p12_condVar_input` — `E[(gap − E^{(k)}gap)²] ≤ C/n⁴` per coordinate; **the sharpest
  isolated input**. Requires the `L⁴` bounds `‖D_n‖_{L⁴} = O(n^{-1/2})` and
  `‖D_n − D_n^{(k)}‖_{L⁴} = O(n^{-1})` on the degenerate order-2 kernel, and *cannot* be
  obtained from sup bounds (the good-event/tightness quantifier order forbids it).
* ⏳ `p12_gap_mean_input` — `(E gap)² ≤ C/n³`.
* ⏳ `p12_vStat_sq_goal` — `E[(bkrStat − p12StatPop)²] ≤ C/n³`; follows from the two inputs
  above.
* ⏳ `p12_vStat_mean_goal` — the first-moment (L¹) bound at rate `1/n`; follows from
  `p12_vStat_sq_goal` (`p12_vStat_mean_goal_of_sq_goal`). No measurability or range
  hypothesis remains inside it.
* ✗ `p12CovInput` (`AnovaRates.lean`) at the stated rate `C/n⁴` — **false**: the covariance
  with a bounded one-coordinate test function is `Θ(n⁻²)`, not `O(n⁻⁴)`. §23 proves the exact
  identity `p12_cov_eq_neg_replacement`, the deterministic increment bound
  `abs_p12GapS_update_sub_le` (`14/n`) and the resulting `p12_abs_cov_le` (`14/n`); the
  section docstring names the `n^{-2}` term (the displaced sample point of `bkrStat`, with
  `E[D_n(z)²] = ((n−1)/n²)z₁(1−z₁)z₂(1−z₂)`) and the numerical certificate.
* ✗ the grid route to the target (fails the rate; the two halves of the failing arithmetic are
  kept as `abs_integral_sub_integral_le_grid` + `p12_lift_sq_oscillation_le` for the record).
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMPopulation
import SteinGate.CvM.BivariateIndependenceCvMRemainders
import SteinGate.CvM.BivariateIndependenceCvMBounded
import SteinGate.CvM.CvMEmpiricalVariance
import SteinGate.CvM.CvMFixedDyadicNet
import SteinGate.CvM.CvMGridQuadrature
import SteinGate.Chaining.SltEfronStein
import SteinGate.CvM.CvMSampleMeasureInfinitePiBridge

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ## 1. The pointwise discrepancy functional and the definitional rewrites -/

/-- **The P12 empirical discrepancy** at an arbitrary threshold `(x,y) ∈ ℝ²`:
`Ĥ_n(x,y) − F̂_n(x)·F̂_n(y)`. Its square is the integrand of both `bkrStat` (averaged over
the sample points) and `p12StatPop` (integrated against `ν₂`). -/
noncomputable def p12EmpDisc (n : ℕ) (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω
    - margEdfX (fun i _ => ω i 0) Finset.univ x ω
      * margEdfY (fun i _ => ω i 1) Finset.univ y ω

/-- **`bkrStat` is the sample-point average of `p12EmpDisc²`** — the "`bkrStat = ∫ g_n dP_n`"
rewrite, with `P_n = (1/n) Σ_k δ_{(X_k,Y_k)}`. -/
theorem bkrStat_eq_sum_p12EmpDisc {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    bkrStat (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ ω
      = (n : ℝ)⁻¹ * ∑ k : Fin n, (p12EmpDisc n ω (ω k 0) (ω k 1)) ^ 2 := by
  unfold bkrStat p12EmpDisc
  rw [Finset.card_univ, Fintype.card_fin]

/-- **`p12StatPop` is the `ν₂`-integral of `p12EmpDisc²`** — the "`p12StatPop = ∫ g_n dν₂`"
rewrite. -/
theorem p12StatPop_eq_integral_p12EmpDisc {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    p12StatPop n ω
      = ∫ j : CvMIndex 2,
          (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2) := by
  unfold p12StatPop p12EmpDisc
  rfl

/-! ## 2. The `B`-null centering identity -/

/-- **The `B`-null centering identity**: at every threshold `(x,y)` of the unit square,
`√n` times the empirical discrepancy is the linearized process `Λ` minus `n^{-1/2} X Y`.
This is `p12_discrepancy_linearization` repackaged at an arbitrary square point (the
sample points `(X_k,Y_k)` are such points by `InCube`). -/
theorem p12_sqrt_n_mul_p12EmpDisc_eq {n : ℕ} {ω : Fin n → Fin 2 → ℝ}
    (hω0 : ∀ i, (ω i) 0 ≤ 1) (hω1 : ∀ i, (ω i) 1 ≤ 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt n * p12EmpDisc n ω x y
      = p12Lift (cvmRawPath n ω) (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
        - (1 / Real.sqrt (n : ℝ))
            * p12MargX n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
            * p12MargY n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩) := by
  have h := p12_discrepancy_linearization ⟨x, hx⟩ ⟨y, hy⟩ ω hω0 hω1
  have hL : p12Lift (cvmRawPath n ω) (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
      = cvmRawProcess n (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩) ω
        - y * cvmRawProcess n (quadrantIndex ⟨x, hx⟩ ⟨1, by norm_num⟩) ω
        - x * cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ ⟨y, hy⟩) ω := by
    rw [p12Lift_unfold]
    simp [p12MargX, p12MargY, cvmRawPath, quadrantIndex, CvMIndex.pt]
  have hX : p12MargX n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
      = cvmRawProcess n (quadrantIndex ⟨x, hx⟩ ⟨1, by norm_num⟩) ω := by
    simp [p12MargX, quadrantIndex, CvMIndex.pt]
  have hY : p12MargY n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
      = cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ ⟨y, hy⟩) ω := by
    simp [p12MargY, quadrantIndex, CvMIndex.pt]
  rw [p12EmpDisc, h, hL, hX, hY]

/-- **The squared centering identity**: `n·D_n(x,y)²` is the three-term lift decomposition.
This is the object that `bkrStat` and `p12StatPop` share — the only difference between the two
statistics is the measure the same three-term functional is integrated against. -/
theorem p12_n_mul_p12EmpDisc_sq_eq {n : ℕ} (hn : 0 < n) {ω : Fin n → Fin 2 → ℝ}
    (hω0 : ∀ i, (ω i) 0 ≤ 1) (hω1 : ∀ i, (ω i) 1 ≤ 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (n : ℝ) * (p12EmpDisc n ω x y) ^ 2
      = (p12Lift (cvmRawPath n ω) (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)) ^ 2
        - (2 / Real.sqrt (n : ℝ))
            * ((p12Lift (cvmRawPath n ω) (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩))
              * p12MargX n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
              * p12MargY n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩))
        + (1 / (n : ℝ))
            * ((p12MargX n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)) ^ 2
              * (p12MargY n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)) ^ 2) := by
  set Λ := p12Lift (cvmRawPath n ω) (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩) with hΛ
  set X := p12MargX n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩) with hX
  set Y := p12MargY n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩) with hY
  have hD : Real.sqrt (n : ℝ) * p12EmpDisc n ω x y
      = Λ - (1 / Real.sqrt (n : ℝ)) * X * Y := by
    rw [hΛ, hX, hY]
    exact p12_sqrt_n_mul_p12EmpDisc_eq hω0 hω1 hx hy
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hnpos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
  have hkey : ((1 / Real.sqrt (n : ℝ)) * X * Y) ^ 2
      = (1 / (n : ℝ)) * X ^ 2 * Y ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, hsq]
    norm_num
  calc (n : ℝ) * (p12EmpDisc n ω x y) ^ 2
      = (Real.sqrt (n : ℝ) * p12EmpDisc n ω x y) ^ 2 := by rw [mul_pow, hsq]
    _ = (Λ - (1 / Real.sqrt (n : ℝ)) * X * Y) ^ 2 := by rw [hD]
    _ = Λ ^ 2 - (2 / Real.sqrt (n : ℝ)) * (Λ * X * Y)
          + (1 / (n : ℝ)) * (X ^ 2 * Y ^ 2) := by
        have hexp : (Λ - (1 / Real.sqrt (n : ℝ)) * X * Y) ^ 2
            = Λ ^ 2 - 2 * Λ * ((1 / Real.sqrt (n : ℝ)) * X * Y)
              + ((1 / Real.sqrt (n : ℝ)) * X * Y) ^ 2 := by ring
        rw [hexp, hkey]
        ring_nf

/-! ### The decomposed functional and the sample index -/

/-- The three-term lift decomposition of `n · D_n(x,y)²`, as a functional of a `CvMIndex`. -/
noncomputable def p12LiftFunctional (n : ℕ) (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) : ℝ :=
  (p12Lift (cvmRawPath n ω) j) ^ 2
    - (2 / Real.sqrt (n : ℝ))
        * (p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j)
    + (1 / (n : ℝ)) * ((p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2)

/-- The `CvMIndex 2` of a sample point — the index at which `p12LiftFunctional` equals
`n · D_n(X_k,Y_k)²`. -/
noncomputable def p12SampleIndex {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (hω : InCube ω)
    (k : Fin n) : CvMIndex 2 :=
  quadrantIndex ⟨ω k 0, ⟨(hω k 0).1, (hω k 0).2⟩⟩ ⟨ω k 1, ⟨(hω k 1).1, (hω k 1).2⟩⟩

/-- **The scaled sample-point identity**: `n·bkrStat` is the sample average of the three-term
decomposition. Together with `p12StatPop_decomposition` (the `ν₂`-integral of the same
functional) this exhibits the whole problem as one quadrature error. -/
theorem p12_n_mul_bkrStat_eq {n : ℕ} (hn : 0 < n) {ω : Fin n → Fin 2 → ℝ}
    (hω : InCube ω) :
    (n : ℝ) * bkrStat (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ ω
      = (1 / (n : ℝ)) * ∑ k : Fin n, p12LiftFunctional n ω (p12SampleIndex ω hω k) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [bkrStat_eq_sum_p12EmpDisc, ← mul_assoc, mul_inv_cancel₀ hn', one_mul,
    Finset.mul_sum, div_eq_inv_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hpt := p12_n_mul_p12EmpDisc_sq_eq (n := n) hn (ω := ω)
    (fun i => (hω i 0).2) (fun i => (hω i 1).2)
    (x := ω k 0) (y := ω k 1) ⟨(hω k 0).1, (hω k 0).2⟩ ⟨(hω k 1).1, (hω k 1).2⟩
  simp only [p12LiftFunctional, p12SampleIndex]
  rw [← hpt]
  field_simp

/-! ## 3. Uniform sup bounds on the good event -/

/-- The product of two threshold indicators is a `[0,1]`-valued quantity. -/
theorem indProd_mem_Icc (a b x y : ℝ) :
    (if a ≤ x then (1 : ℝ) else 0) * (if b ≤ y then (1 : ℝ) else 0)
      ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h1 : a ≤ x <;> by_cases h2 : b ≤ y <;> simp [h1, h2]

/-- The empirical joint CDF is `[0,1]`-valued. -/
theorem jointEdf_mem_Icc {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold jointEdf
  rw [Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    norm_num
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsum_nonneg : 0 ≤ ∑ i : Fin n,
        (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun i _ => (indProd_mem_Icc _ _ _ _).1)
    have hsum_le : ∑ i : Fin n,
        (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0) ≤ (n : ℝ) := by
      calc ∑ i : Fin n,
            (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => (indProd_mem_Icc _ _ _ _).2)
        _ = (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine ⟨?_, ?_⟩
    · exact mul_nonneg (by positivity) hsum_nonneg
    · calc (n : ℝ)⁻¹ * ∑ i : Fin n,
            (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := inv_mul_cancel₀ hnR.ne'

/-- The empirical `X`-marginal CDF is `[0,1]`-valued. -/
theorem margEdfX_mem_Icc {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (x : ℝ) :
    margEdfX (fun i _ => ω i 0) Finset.univ x ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold margEdfX
  rw [Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    norm_num
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hterm : ∀ i : Fin n, (if ω i 0 ≤ x then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      by_cases h : ω i 0 ≤ x <;> simp [h]
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (if ω i 0 ≤ x then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun i _ => (hterm i).1)
    have hsum_le : ∑ i : Fin n, (if ω i 0 ≤ x then (1 : ℝ) else 0) ≤ (n : ℝ) := by
      calc ∑ i : Fin n, (if ω i 0 ≤ x then (1 : ℝ) else 0) ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => (hterm i).2)
        _ = (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine ⟨?_, ?_⟩
    · exact mul_nonneg (by positivity) hsum_nonneg
    · calc (n : ℝ)⁻¹ * ∑ i : Fin n, (if ω i 0 ≤ x then (1 : ℝ) else 0)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := inv_mul_cancel₀ hnR.ne'

/-- The empirical `Y`-marginal CDF is `[0,1]`-valued. -/
theorem margEdfY_mem_Icc {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (y : ℝ) :
    margEdfY (fun i _ => ω i 1) Finset.univ y ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold margEdfY
  rw [Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    norm_num
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hterm : ∀ i : Fin n, (if ω i 1 ≤ y then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      by_cases h : ω i 1 ≤ y <;> simp [h]
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (if ω i 1 ≤ y then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun i _ => (hterm i).1)
    have hsum_le : ∑ i : Fin n, (if ω i 1 ≤ y then (1 : ℝ) else 0) ≤ (n : ℝ) := by
      calc ∑ i : Fin n, (if ω i 1 ≤ y then (1 : ℝ) else 0) ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => (hterm i).2)
        _ = (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine ⟨?_, ?_⟩
    · exact mul_nonneg (by positivity) hsum_nonneg
    · calc (n : ℝ)⁻¹ * ∑ i : Fin n, (if ω i 1 ≤ y then (1 : ℝ) else 0)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := inv_mul_cancel₀ hnR.ne'

/-- The joint EDF never exceeds the `X`-marginal EDF at the same threshold. -/
theorem p12_jointEdf_le_margEdfX {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω
      ≤ margEdfX (fun i _ => ω i 0) Finset.univ x ω := by
  unfold jointEdf margEdfX
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  have h1 : (if ω i 0 ≤ x then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : ω i 0 ≤ x <;> simp [h]
  have h2 : (if ω i 1 ≤ y then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : ω i 1 ≤ y <;> simp [h]
  calc (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0)
      ≤ (if ω i 0 ≤ x then (1 : ℝ) else 0) * 1 := by
        exact mul_le_mul_of_nonneg_left h2.2 h1.1
    _ = (if ω i 0 ≤ x then (1 : ℝ) else 0) := by ring

/-- **The discrepancy is bounded by `1`** — deterministically, on the whole square. This is the
crude bound used on the bad event; the good event sharpens it to `O_P(1/√n)` in
`abs_p12EmpDisc_le_of_good`. -/
theorem abs_p12EmpDisc_le_one {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    |p12EmpDisc n ω x y| ≤ 1 := by
  have hF := jointEdf_mem_Icc ω x y
  have hFx := margEdfX_mem_Icc ω x
  have hFy := margEdfY_mem_Icc ω y
  have hle := p12_jointEdf_le_margEdfX ω x y
  have hprod0 : 0 ≤ margEdfX (fun i _ => ω i 0) Finset.univ x ω
      * margEdfY (fun i _ => ω i 1) Finset.univ y ω := mul_nonneg hFx.1 hFy.1
  have hprod1 : margEdfX (fun i _ => ω i 0) Finset.univ x ω
      * margEdfY (fun i _ => ω i 1) Finset.univ y ω ≤ 1 := by nlinarith [hFx.1, hFx.2, hFy.1, hFy.2]
  have hupper : p12EmpDisc n ω x y ≤ 1 := by
    unfold p12EmpDisc
    nlinarith [hle, hFx.1, hFx.2, hFy.1, hFy.2, hprod0]
  have hlower : -1 ≤ p12EmpDisc n ω x y := by
    unfold p12EmpDisc
    nlinarith [hF.1, hprod1]
  rw [abs_le]
  exact ⟨hlower, hupper⟩

/-- **On the good event the discrepancy is `O_P(1/√n)` uniformly on the square.** -/
theorem abs_p12EmpDisc_le_of_good {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hω : InCube ω) (hG : p12Good n M ω)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |p12EmpDisc n ω x y| ≤ (3 * M + M ^ 2) / Real.sqrt (n : ℝ) := by
  have hD := p12_sqrt_n_mul_p12EmpDisc_eq (fun i => (hω i 0).2) (fun i => (hω i 1).2) hx hy
  have hL := p12Lift_abs_le_of_good hM hG (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
  have hX := p12MargX_abs_le_of_good hM hG (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
  have hY := p12MargY_abs_le_of_good hM hG (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hsqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hinv_le_one : (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 1 := by
    rw [div_le_one hsqrt_pos]; exact hsqrt_ge_one
  have hcross : |(1 / Real.sqrt (n : ℝ))
      * p12MargX n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
      * p12MargY n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)| ≤ M ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt (n : ℝ))]
    calc (1 / Real.sqrt (n : ℝ)) * |p12MargX n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)|
          * |p12MargY n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)|
        ≤ 1 * M * M := by
          apply mul_le_mul
          · exact mul_le_mul hinv_le_one hX (abs_nonneg _) (by norm_num)
          · exact hY
          · exact abs_nonneg _
          · positivity
      _ = M ^ 2 := by ring
  have hbound : |Real.sqrt (n : ℝ) * p12EmpDisc n ω x y| ≤ 3 * M + M ^ 2 := by
    rw [hD]
    calc |p12Lift (cvmRawPath n ω) (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
          - (1 / Real.sqrt (n : ℝ))
            * p12MargX n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
            * p12MargY n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)|
        ≤ |p12Lift (cvmRawPath n ω) (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)|
          + |(1 / Real.sqrt (n : ℝ))
            * p12MargX n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
            * p12MargY n ω (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)| := abs_sub _ _
      _ ≤ 3 * M + M ^ 2 := by linarith
  rw [abs_mul, abs_of_pos hsqrt_pos] at hbound
  rw [le_div_iff₀ hsqrt_pos]
  linarith

/-- **On the good event the squared discrepancy is `O_P(1/n)` uniformly on the square.** -/
theorem abs_p12EmpDisc_sq_le_of_good {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hω : InCube ω) (hG : p12Good n M ω)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (p12EmpDisc n ω x y) ^ 2 ≤ ((3 * M + M ^ 2) / Real.sqrt (n : ℝ)) ^ 2 := by
  have h := abs_p12EmpDisc_le_of_good hn hM hω hG hx hy
  calc (p12EmpDisc n ω x y) ^ 2 = |p12EmpDisc n ω x y| ^ 2 := by rw [sq_abs]
    _ ≤ ((3 * M + M ^ 2) / Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2

/-! ## 4. The one-point perturbation bound -/

/-- Changing one sample coordinate moves the empirical joint EDF by at most `1/n`. -/
theorem abs_jointEdf_sub_le_of_perturb {n : ℕ} {ω ω' : Fin n → Fin 2 → ℝ} {k : Fin n}
    (h : ∀ i, i ≠ k → ω' i = ω i) (x y : ℝ) :
    |jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω
        - jointEdf (fun i _ => ω' i 0) (fun i _ => ω' i 1) Finset.univ x y ω'|
      ≤ (n : ℝ)⁻¹ := by
  unfold jointEdf
  rw [Finset.card_univ, Fintype.card_fin, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ))⁻¹)]
  have hsum : (∑ i : Fin n,
        (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0))
      - ∑ i : Fin n,
        (if ω' i 0 ≤ x then (1 : ℝ) else 0) * (if ω' i 1 ≤ y then (1 : ℝ) else 0)
      = ((if ω k 0 ≤ x then (1 : ℝ) else 0) * (if ω k 1 ≤ y then (1 : ℝ) else 0))
        - ((if ω' k 0 ≤ x then (1 : ℝ) else 0) * (if ω' k 1 ≤ y then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single k
    · intro i _ hi
      rw [h i hi, sub_self]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  have hp := indProd_mem_Icc (ω k 0) (ω k 1) x y
  have hq := indProd_mem_Icc (ω' k 0) (ω' k 1) x y
  have habs : |((if ω k 0 ≤ x then (1 : ℝ) else 0) * (if ω k 1 ≤ y then (1 : ℝ) else 0))
      - ((if ω' k 0 ≤ x then (1 : ℝ) else 0) * (if ω' k 1 ≤ y then (1 : ℝ) else 0))| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have hnn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  nlinarith [habs, hnn]

/-- Changing one sample coordinate moves the empirical `X`-marginal EDF by at most `1/n`. -/
theorem abs_margEdfX_sub_le_of_perturb {n : ℕ} {ω ω' : Fin n → Fin 2 → ℝ} {k : Fin n}
    (h : ∀ i, i ≠ k → ω' i = ω i) (x : ℝ) :
    |margEdfX (fun i _ => ω i 0) Finset.univ x ω
        - margEdfX (fun i _ => ω' i 0) Finset.univ x ω'| ≤ (n : ℝ)⁻¹ := by
  unfold margEdfX
  rw [Finset.card_univ, Fintype.card_fin, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ))⁻¹)]
  have hsum : (∑ i : Fin n, (if ω i 0 ≤ x then (1 : ℝ) else 0))
      - ∑ i : Fin n, (if ω' i 0 ≤ x then (1 : ℝ) else 0)
      = (if ω k 0 ≤ x then (1 : ℝ) else 0) - (if ω' k 0 ≤ x then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single k
    · intro i _ hi
      rw [h i hi, sub_self]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  have hp : (if ω k 0 ≤ x then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hh : ω k 0 ≤ x <;> simp [hh]
  have hq : (if ω' k 0 ≤ x then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hh : ω' k 0 ≤ x <;> simp [hh]
  have habs : |(if ω k 0 ≤ x then (1 : ℝ) else 0) - (if ω' k 0 ≤ x then (1 : ℝ) else 0)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have hnn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  nlinarith [habs, hnn]

/-- Changing one sample coordinate moves the empirical `Y`-marginal EDF by at most `1/n`. -/
theorem abs_margEdfY_sub_le_of_perturb {n : ℕ} {ω ω' : Fin n → Fin 2 → ℝ} {k : Fin n}
    (h : ∀ i, i ≠ k → ω' i = ω i) (y : ℝ) :
    |margEdfY (fun i _ => ω i 1) Finset.univ y ω
        - margEdfY (fun i _ => ω' i 1) Finset.univ y ω'| ≤ (n : ℝ)⁻¹ := by
  unfold margEdfY
  rw [Finset.card_univ, Fintype.card_fin, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ))⁻¹)]
  have hsum : (∑ i : Fin n, (if ω i 1 ≤ y then (1 : ℝ) else 0))
      - ∑ i : Fin n, (if ω' i 1 ≤ y then (1 : ℝ) else 0)
      = (if ω k 1 ≤ y then (1 : ℝ) else 0) - (if ω' k 1 ≤ y then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single k
    · intro i _ hi
      rw [h i hi, sub_self]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  have hp : (if ω k 1 ≤ y then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hh : ω k 1 ≤ y <;> simp [hh]
  have hq : (if ω' k 1 ≤ y then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hh : ω' k 1 ≤ y <;> simp [hh]
  have habs : |(if ω k 1 ≤ y then (1 : ℝ) else 0) - (if ω' k 1 ≤ y then (1 : ℝ) else 0)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have hnn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  nlinarith [habs, hnn]

/-- **The one-point perturbation bound for the discrepancy**: changing one sample coordinate
moves `D_n(x,y)` by at most `3/n`, uniformly in `(x,y)`. -/
theorem abs_p12EmpDisc_sub_le_of_perturb {n : ℕ} {ω ω' : Fin n → Fin 2 → ℝ} {k : Fin n}
    (h : ∀ i, i ≠ k → ω' i = ω i) (x y : ℝ) :
    |p12EmpDisc n ω x y - p12EmpDisc n ω' x y| ≤ 3 * (n : ℝ)⁻¹ := by
  have hF := abs_jointEdf_sub_le_of_perturb (ω := ω) (ω' := ω') h x y
  have hFx := abs_margEdfX_sub_le_of_perturb (ω := ω) (ω' := ω') h x
  have hFy := abs_margEdfY_sub_le_of_perturb (ω := ω) (ω' := ω') h y
  have hb := indProd_mem_Icc (0 : ℝ) 0 x y
  have hFx_b := margEdfX_mem_Icc ω x
  have hFy_b := margEdfY_mem_Icc ω' y
  have habs_X : |margEdfX (fun i _ => ω i 0) Finset.univ x ω| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith [hFx_b.1], hFx_b.2⟩
  have habs_Y' : |margEdfY (fun i _ => ω' i 1) Finset.univ y ω'| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith [hFy_b.1], hFy_b.2⟩
  have hprod : |margEdfX (fun i _ => ω i 0) Finset.univ x ω
        * margEdfY (fun i _ => ω i 1) Finset.univ y ω
        - margEdfX (fun i _ => ω' i 0) Finset.univ x ω'
          * margEdfY (fun i _ => ω' i 1) Finset.univ y ω'| ≤ 2 * (n : ℝ)⁻¹ := by
    have hrew : margEdfX (fun i _ => ω i 0) Finset.univ x ω
          * margEdfY (fun i _ => ω i 1) Finset.univ y ω
          - margEdfX (fun i _ => ω' i 0) Finset.univ x ω'
            * margEdfY (fun i _ => ω' i 1) Finset.univ y ω'
        = margEdfX (fun i _ => ω i 0) Finset.univ x ω
            * (margEdfY (fun i _ => ω i 1) Finset.univ y ω
              - margEdfY (fun i _ => ω' i 1) Finset.univ y ω')
          + (margEdfX (fun i _ => ω i 0) Finset.univ x ω
              - margEdfX (fun i _ => ω' i 0) Finset.univ x ω')
            * margEdfY (fun i _ => ω' i 1) Finset.univ y ω' := by ring
    rw [hrew]
    calc |margEdfX (fun i _ => ω i 0) Finset.univ x ω
            * (margEdfY (fun i _ => ω i 1) Finset.univ y ω
              - margEdfY (fun i _ => ω' i 1) Finset.univ y ω')
          + (margEdfX (fun i _ => ω i 0) Finset.univ x ω
              - margEdfX (fun i _ => ω' i 0) Finset.univ x ω')
            * margEdfY (fun i _ => ω' i 1) Finset.univ y ω'|
        ≤ |margEdfX (fun i _ => ω i 0) Finset.univ x ω
            * (margEdfY (fun i _ => ω i 1) Finset.univ y ω
              - margEdfY (fun i _ => ω' i 1) Finset.univ y ω')|
          + |(margEdfX (fun i _ => ω i 0) Finset.univ x ω
              - margEdfX (fun i _ => ω' i 0) Finset.univ x ω')
            * margEdfY (fun i _ => ω' i 1) Finset.univ y ω'| := abs_add_le _ _
      _ ≤ 1 * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * 1 := by
          apply add_le_add
          · rw [abs_mul]
            exact mul_le_mul habs_X hFy (abs_nonneg _) (by norm_num)
          · rw [abs_mul]
            exact mul_le_mul hFx habs_Y' (abs_nonneg _) (by positivity)
      _ = 2 * (n : ℝ)⁻¹ := by ring
  have hrew2 : p12EmpDisc n ω x y - p12EmpDisc n ω' x y
      = (jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω
          - jointEdf (fun i _ => ω' i 0) (fun i _ => ω' i 1) Finset.univ x y ω')
        - (margEdfX (fun i _ => ω i 0) Finset.univ x ω
            * margEdfY (fun i _ => ω i 1) Finset.univ y ω
          - margEdfX (fun i _ => ω' i 0) Finset.univ x ω'
            * margEdfY (fun i _ => ω' i 1) Finset.univ y ω') := by
    unfold p12EmpDisc; ring
  rw [hrew2]
  calc |(jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω
          - jointEdf (fun i _ => ω' i 0) (fun i _ => ω' i 1) Finset.univ x y ω')
        - (margEdfX (fun i _ => ω i 0) Finset.univ x ω
            * margEdfY (fun i _ => ω i 1) Finset.univ y ω
          - margEdfX (fun i _ => ω' i 0) Finset.univ x ω'
            * margEdfY (fun i _ => ω' i 1) Finset.univ y ω')|
      ≤ |jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω
          - jointEdf (fun i _ => ω' i 0) (fun i _ => ω' i 1) Finset.univ x y ω'|
        + |margEdfX (fun i _ => ω i 0) Finset.univ x ω
            * margEdfY (fun i _ => ω i 1) Finset.univ y ω
          - margEdfX (fun i _ => ω' i 0) Finset.univ x ω'
            * margEdfY (fun i _ => ω' i 1) Finset.univ y ω'| := abs_sub _ _
    _ ≤ (n : ℝ)⁻¹ + 2 * (n : ℝ)⁻¹ := by linarith
    _ = 3 * (n : ℝ)⁻¹ := by ring

/-- **The one-point perturbation bound for the squared discrepancy**: changing one sample
coordinate moves `g_n(x,y)` by at most `6/n`, uniformly in `(x,y)`. -/
theorem abs_p12EmpDisc_sq_sub_le_of_perturb {n : ℕ} {ω ω' : Fin n → Fin 2 → ℝ} {k : Fin n}
    (h : ∀ i, i ≠ k → ω' i = ω i) (x y : ℝ) :
    |(p12EmpDisc n ω x y) ^ 2 - (p12EmpDisc n ω' x y) ^ 2| ≤ 6 * (n : ℝ)⁻¹ := by
  have hD := abs_p12EmpDisc_sub_le_of_perturb (ω := ω) (ω' := ω') h x y
  have h1 := abs_p12EmpDisc_le_one ω x y
  have h2 := abs_p12EmpDisc_le_one ω' x y
  have hrew : (p12EmpDisc n ω x y) ^ 2 - (p12EmpDisc n ω' x y) ^ 2
      = (p12EmpDisc n ω x y - p12EmpDisc n ω' x y)
        * (p12EmpDisc n ω x y + p12EmpDisc n ω' x y) := by ring
  rw [hrew, abs_mul]
  have hsum : |p12EmpDisc n ω x y + p12EmpDisc n ω' x y| ≤ 2 := by
    calc |p12EmpDisc n ω x y + p12EmpDisc n ω' x y|
        ≤ |p12EmpDisc n ω x y| + |p12EmpDisc n ω' x y| := abs_add_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  calc |p12EmpDisc n ω x y - p12EmpDisc n ω' x y|
        * |p12EmpDisc n ω x y + p12EmpDisc n ω' x y|
      ≤ (3 * (n : ℝ)⁻¹) * 2 := by
        apply mul_le_mul hD hsum (abs_nonneg _) (by positivity)
    _ = 6 * (n : ℝ)⁻¹ := by ring

/-- **The one-point perturbation bound on the good event**: when both samples have sup-norm at
most `M`, changing one coordinate moves `g_n(x,y)` by at most `6(3M+M²)/(n√n)` — the
`n^{-3/2}` input of the V-statistic route. -/
theorem abs_p12EmpDisc_sq_sub_le_of_perturb_good {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    {ω ω' : Fin n → Fin 2 → ℝ} {k : Fin n}
    (h : ∀ i, i ≠ k → ω' i = ω i) (hω : InCube ω) (hω' : InCube ω')
    (hG : p12Good n M ω) (hG' : p12Good n M ω')
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(p12EmpDisc n ω x y) ^ 2 - (p12EmpDisc n ω' x y) ^ 2|
      ≤ 6 * (3 * M + M ^ 2) / (Real.sqrt (n : ℝ) * (n : ℝ)) := by
  have hD := abs_p12EmpDisc_sub_le_of_perturb (ω := ω) (ω' := ω') h x y
  have h1 := abs_p12EmpDisc_le_of_good hn hM hω hG hx hy
  have h2 := abs_p12EmpDisc_le_of_good hn hM hω' hG' hx hy
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrew : (p12EmpDisc n ω x y) ^ 2 - (p12EmpDisc n ω' x y) ^ 2
      = (p12EmpDisc n ω x y - p12EmpDisc n ω' x y)
        * (p12EmpDisc n ω x y + p12EmpDisc n ω' x y) := by ring
  rw [hrew, abs_mul]
  have hsum : |p12EmpDisc n ω x y + p12EmpDisc n ω' x y|
      ≤ 2 * ((3 * M + M ^ 2) / Real.sqrt (n : ℝ)) := by
    calc |p12EmpDisc n ω x y + p12EmpDisc n ω' x y|
        ≤ |p12EmpDisc n ω x y| + |p12EmpDisc n ω' x y| := abs_add_le _ _
      _ ≤ (3 * M + M ^ 2) / Real.sqrt (n : ℝ) + (3 * M + M ^ 2) / Real.sqrt (n : ℝ) := by
          linarith
      _ = 2 * ((3 * M + M ^ 2) / Real.sqrt (n : ℝ)) := by ring
  calc |p12EmpDisc n ω x y - p12EmpDisc n ω' x y|
        * |p12EmpDisc n ω x y + p12EmpDisc n ω' x y|
      ≤ (3 * (n : ℝ)⁻¹) * (2 * ((3 * M + M ^ 2) / Real.sqrt (n : ℝ))) := by
        apply mul_le_mul hD hsum (abs_nonneg _) (by positivity)
    _ = 6 * (3 * M + M ^ 2) / (Real.sqrt (n : ℝ) * (n : ℝ)) := by
        field_simp
        ring

/-! ## 5. The deterministic grid decomposition and its bounds -/

section GridDecomposition

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]

/-- **The grid (cell) decomposition of a quadrature error.** For a finite measurable partition
`{C i}` of `X` with representatives `c i ∈ C i` and per-cell oscillation bounds `η i`,

`|∫ φ dQ − Σ_i φ(c i) Q(C i)| ≤ Σ_i η i Q(C i)`.

The proof is the pointwise identity `φ x − Σ_i φ(c i) 1_{C i}(x) = φ x − φ(c_{i(x)})`; no
signed-measure theory is needed. -/
theorem abs_integral_sub_gridSum_le {Q : Measure X} [IsFiniteMeasure Q]
    (C : ι → Set X) (hCmeas : ∀ i, MeasurableSet (C i))
    (hCdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hCcov : ∀ x, ∃ i, x ∈ C i)
    (φ : X → ℝ) (hφ : Measurable φ) (hφint : Integrable φ Q)
    (c : ι → X) (hc : ∀ i, c i ∈ C i) (η : ι → ℝ)
    (hη : ∀ i, ∀ x ∈ C i, |φ x - φ (c i)| ≤ η i) :
    |∫ x, φ x ∂Q - ∑ i, φ (c i) * (Q (C i)).toReal| ≤ ∑ i, η i * (Q (C i)).toReal := by
  have hsum_ind : Integrable (fun x => ∑ i, (C i).indicator (fun _ => φ (c i)) x) Q := by
    apply integrable_finsetSum
    intro i _
    exact (integrable_const (φ (c i))).indicator (hCmeas i)
  have hkey : ∫ x, φ x ∂Q - ∑ i, φ (c i) * (Q (C i)).toReal
      = ∫ x, (φ x - ∑ i, (C i).indicator (fun _ => φ (c i)) x) ∂Q := by
    rw [integral_sub hφint hsum_ind]
    congr 1
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator_const _ (hCmeas i)]
      simp [Measure.real, smul_eq_mul, mul_comm]
    · intro i _
      exact (integrable_const (φ (c i))).indicator (hCmeas i)
  have hpoint : ∀ x, |φ x - ∑ i, (C i).indicator (fun _ => φ (c i)) x|
      ≤ ∑ i, (C i).indicator (fun _ => η i) x := by
    intro x
    obtain ⟨i₀, hi₀⟩ := hCcov x
    have huniq : ∀ i, x ∈ C i → i = i₀ := by
      intro i hi
      by_contra hne
      exact (Set.disjoint_left.mp (hCdisj i₀ i (Ne.symm hne)) hi₀) hi
    have hsingle : ∀ f : ι → ℝ, (∑ i, (C i).indicator (fun _ => f i) x) = f i₀ := by
      intro f
      rw [Finset.sum_eq_single i₀]
      · rw [Set.indicator_of_mem hi₀]
      · intro i _ hne
        rw [Set.indicator_of_notMem (fun h => hne (huniq i h))]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
    rw [hsingle (fun i => φ (c i)), hsingle (fun i => η i)]
    exact hη i₀ x hi₀
  rw [hkey]
  calc |∫ x, (φ x - ∑ i, (C i).indicator (fun _ => φ (c i)) x) ∂Q|
      ≤ ∫ x, |φ x - ∑ i, (C i).indicator (fun _ => φ (c i)) x| ∂Q :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, ∑ i, (C i).indicator (fun _ => η i) x ∂Q := by
        apply integral_mono (hφint.sub hsum_ind).abs
        · apply integrable_finsetSum
          intro i _
          exact (integrable_const (η i)).indicator (hCmeas i)
        · exact hpoint
    _ = ∑ i, η i * (Q (C i)).toReal := by
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          rw [integral_indicator_const _ (hCmeas i)]
          simp [Measure.real, smul_eq_mul, mul_comm]
        · intro i _
          exact (integrable_const (η i)).indicator (hCmeas i)

/-- The total mass of a finite measurable partition is the total mass of the space. -/
theorem sum_toReal_of_partition {Q : Measure X} [IsFiniteMeasure Q]
    (C : ι → Set X) (hCmeas : ∀ i, MeasurableSet (C i))
    (hCdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hCcov : ∀ x, ∃ i, x ∈ C i) :
    ∑ i, (Q (C i)).toReal = (Q Set.univ).toReal := by
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint C := by
    intro i _ j _ hij
    exact hCdisj i j hij
  have hunion : (⋃ i ∈ (Finset.univ : Finset ι), C i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_univ, iff_true]
    exact hCcov x
  have hmeas := measure_biUnion_finset (μ := Q) hdisj (fun i _ => hCmeas i)
  rw [hunion] at hmeas
  rw [hmeas, ENNReal.toReal_sum (fun i _ => measure_ne_top Q (C i))]

/-- **The two-measure grid bound.** For two probability measures `Q, P`, a finite measurable
partition with representatives `c i ∈ C i`, and a test function `φ` with `|φ| ≤ A` and
per-cell oscillation `≤ η`:

`|∫φ dQ − ∫φ dP| ≤ A · Σ_i |Q(C i) − P(C i)| + 2η`.

**The second term is `2η` on total mass, not `η · Σ_i |Q(C i) − P(C i)|.** The signed cell
masses cannot control `∫_{C_i}(φ − φ(c i)) d(Q − P)`; only the total mass can. -/
theorem abs_integral_sub_integral_le_grid {Q P : Measure X}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (C : ι → Set X) (hCmeas : ∀ i, MeasurableSet (C i))
    (hCdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hCcov : ∀ x, ∃ i, x ∈ C i)
    (φ : X → ℝ) (hφ : Measurable φ) (hφQ : Integrable φ Q) (hφP : Integrable φ P)
    (c : ι → X) (hc : ∀ i, c i ∈ C i) {A η : ℝ} (hA : 0 ≤ A) (hη0 : 0 ≤ η)
    (hsup : ∀ i, ∀ x ∈ C i, |φ x| ≤ A)
    (hosc : ∀ i, ∀ x ∈ C i, |φ x - φ (c i)| ≤ η) :
    |∫ x, φ x ∂Q - ∫ x, φ x ∂P|
      ≤ A * ∑ i, |(Q (C i)).toReal - (P (C i)).toReal| + 2 * η := by
  have hQ1 := abs_integral_sub_gridSum_le (Q := Q) C hCmeas hCdisj hCcov φ hφ hφQ c hc
    (fun _ => η) hosc
  have hP1 := abs_integral_sub_gridSum_le (Q := P) C hCmeas hCdisj hCcov φ hφ hφP c hc
    (fun _ => η) hosc
  have hQmass : ∑ i, (Q (C i)).toReal = 1 := by
    rw [sum_toReal_of_partition C hCmeas hCdisj hCcov, measure_univ, ENNReal.toReal_one]
  have hPmass : ∑ i, (P (C i)).toReal = 1 := by
    rw [sum_toReal_of_partition C hCmeas hCdisj hCcov, measure_univ, ENNReal.toReal_one]
  have hQsum : ∑ i, η * (Q (C i)).toReal = η := by
    rw [← Finset.mul_sum, hQmass, mul_one]
  have hPsum : ∑ i, η * (P (C i)).toReal = η := by
    rw [← Finset.mul_sum, hPmass, mul_one]
  have hcenter : |∑ i, φ (c i) * ((Q (C i)).toReal - (P (C i)).toReal)|
      ≤ A * ∑ i, |(Q (C i)).toReal - (P (C i)).toReal| := by
    calc |∑ i, φ (c i) * ((Q (C i)).toReal - (P (C i)).toReal)|
        ≤ ∑ i, |φ (c i) * ((Q (C i)).toReal - (P (C i)).toReal)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, A * |(Q (C i)).toReal - (P (C i)).toReal| := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul (hsup i (c i) (hc i)) (le_refl _) (abs_nonneg _) hA
      _ = A * ∑ i, |(Q (C i)).toReal - (P (C i)).toReal| := by
          rw [Finset.mul_sum]
  have htri : |∫ x, φ x ∂Q - ∫ x, φ x ∂P|
      ≤ |∫ x, φ x ∂Q - ∑ i, φ (c i) * (Q (C i)).toReal|
        + |∑ i, φ (c i) * ((Q (C i)).toReal - (P (C i)).toReal)|
        + |∑ i, φ (c i) * (P (C i)).toReal - ∫ x, φ x ∂P| := by
    have hsplit : ∑ i, φ (c i) * ((Q (C i)).toReal - (P (C i)).toReal)
        = ∑ i, φ (c i) * (Q (C i)).toReal - ∑ i, φ (c i) * (P (C i)).toReal := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hrew : ∫ x, φ x ∂Q - ∫ x, φ x ∂P
        = (∫ x, φ x ∂Q - ∑ i, φ (c i) * (Q (C i)).toReal)
          + (∑ i, φ (c i) * ((Q (C i)).toReal - (P (C i)).toReal))
          + (∑ i, φ (c i) * (P (C i)).toReal - ∫ x, φ x ∂P) := by
      rw [hsplit]; ring
    rw [hrew]
    calc |(∫ x, φ x ∂Q - ∑ i, φ (c i) * (Q (C i)).toReal)
          + ∑ i, φ (c i) * ((Q (C i)).toReal - (P (C i)).toReal)
          + (∑ i, φ (c i) * (P (C i)).toReal - ∫ x, φ x ∂P)|
        ≤ |(∫ x, φ x ∂Q - ∑ i, φ (c i) * (Q (C i)).toReal)
            + ∑ i, φ (c i) * ((Q (C i)).toReal - (P (C i)).toReal)|
          + |∑ i, φ (c i) * (P (C i)).toReal - ∫ x, φ x ∂P| := abs_add_le _ _
      _ ≤ (|∫ x, φ x ∂Q - ∑ i, φ (c i) * (Q (C i)).toReal|
            + |∑ i, φ (c i) * ((Q (C i)).toReal - (P (C i)).toReal)|)
          + |∑ i, φ (c i) * (P (C i)).toReal - ∫ x, φ x ∂P| := by
          gcongr
          exact abs_add_le _ _
  calc |∫ x, φ x ∂Q - ∫ x, φ x ∂P| ≤ _ := htri
    _ ≤ η + A * ∑ i, |(Q (C i)).toReal - (P (C i)).toReal| + η := by
        have hP2 : |∑ i, φ (c i) * (P (C i)).toReal - ∫ x, φ x ∂P| ≤ η := by
          rw [abs_sub_comm]
          calc |∫ x, φ x ∂P - ∑ i, φ (c i) * (P (C i)).toReal|
              ≤ ∑ i, η * (P (C i)).toReal := hP1
            _ = η := hPsum
        have hQ2 : |∫ x, φ x ∂Q - ∑ i, φ (c i) * (Q (C i)).toReal| ≤ η := by
          calc |∫ x, φ x ∂Q - ∑ i, φ (c i) * (Q (C i)).toReal|
              ≤ ∑ i, η * (Q (C i)).toReal := hQ1
            _ = η := hQsum
        linarith
    _ = A * ∑ i, |(Q (C i)).toReal - (P (C i)).toReal| + 2 * η := by ring

end GridDecomposition

/-! ## 6. The fixed-grid frequency bound -/

section CellFrequency

variable {d : ℕ}

/-- The indicator of a cell, as a real-valued function of one observation. -/
noncomputable def p12CellInd (C : Set (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  C.indicator (fun _ => (1 : ℝ)) x

theorem p12CellInd_mem_Icc (C : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    p12CellInd C x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold p12CellInd
  by_cases h : x ∈ C
  · rw [Set.indicator_of_mem h]; norm_num
  · rw [Set.indicator_of_notMem h]; norm_num

theorem p12CellInd_meas {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) :
    Measurable (p12CellInd C) :=
  measurable_const.indicator hC

theorem p12CellInd_memLp {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) {n : ℕ}
    (i : Fin n) : MemLp (fun ω : Fin n → (Fin d → ℝ) => p12CellInd C (ω i)) 2
      (cvmSampleMeasure d n) := by
  apply MemLp.of_bound ((p12CellInd_meas hC).comp (measurable_pi_apply i)).aestronglyMeasurable 1
  filter_upwards with ω
  simp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (p12CellInd_mem_Icc C (ω i)).1]
  exact (p12CellInd_mem_Icc C (ω i)).2

/-- **The mean of one cell indicator** is the cell mass `ν(C)`. -/
theorem p12CellInd_mean {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) {n : ℕ} (i : Fin n) :
    ∫ ω, p12CellInd C (ω i) ∂(cvmSampleMeasure d n) = (cvmP d C).toReal := by
  rw [cvmSampleMeasure,
    integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i) (f := p12CellInd C)
      (p12CellInd_meas hC).aestronglyMeasurable]
  unfold p12CellInd
  rw [integral_indicator_const _ hC]
  simp [Measure.real, smul_eq_mul]

/-- **The empirical frequency of a cell**: `P_n(C) = (1/n) Σ_i 1{ω_i ∈ C}`. -/
noncomputable def p12CellFreq (C : Set (Fin d → ℝ)) (n : ℕ) (ω : Fin n → (Fin d → ℝ)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, p12CellInd C (ω i)

theorem p12CellFreq_meas {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) (n : ℕ) :
    Measurable (p12CellFreq C n) :=
  measurable_const.mul (Finset.univ.measurable_sum
    (fun i _ => (p12CellInd_meas hC).comp (measurable_pi_apply i)))

/-- The empirical cell frequency is `[0,1]`-valued. -/
theorem p12CellFreq_mem_Icc {C : Set (Fin d → ℝ)} (n : ℕ) (ω : Fin n → (Fin d → ℝ)) :
    p12CellFreq C n ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold p12CellFreq
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; norm_num
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, p12CellInd C (ω i) :=
      Finset.sum_nonneg (fun i _ => (p12CellInd_mem_Icc C (ω i)).1)
    have hsum_le : ∑ i : Fin n, p12CellInd C (ω i) ≤ (n : ℝ) := by
      calc ∑ i : Fin n, p12CellInd C (ω i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => (p12CellInd_mem_Icc C (ω i)).2)
        _ = (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine ⟨?_, ?_⟩
    · exact mul_nonneg (by positivity) hsum_nonneg
    · calc (n : ℝ)⁻¹ * ∑ i : Fin n, p12CellInd C (ω i)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := inv_mul_cancel₀ hnR.ne'

/-- **The cell frequency is unbiased**: `E[P_n(C)] = ν(C)`. -/
theorem p12CellFreq_mean {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, p12CellFreq C n ω ∂(cvmSampleMeasure d n) = (cvmP d C).toReal := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfun : p12CellFreq C n = fun ω => (n : ℝ)⁻¹ * ∑ i, p12CellInd C (ω i) := rfl
  rw [hfun, integral_const_mul, integral_finsetSum]
  · rw [Finset.sum_congr rfl (fun i _ => p12CellInd_mean hC i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i _
    exact (p12CellInd_memLp hC i).integrable (by norm_num)

/-- **The cell-frequency variance is at most `ν(C)/n`** — independent coordinates plus
`Var(Z) ≤ E[Z²] ≤ E[Z]` for a `{0,1}`-valued `Z`. -/
theorem p12CellFreq_variance_le {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) {n : ℕ}
    (hn : 1 ≤ n) :
    Var[p12CellFreq C n; cvmSampleMeasure d n] ≤ (cvmP d C).toReal / n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set p := (cvmP d C).toReal with hp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hindep : iIndepFun (fun i (ω : Fin n → (Fin d → ℝ)) => p12CellInd C (ω i))
      (cvmSampleMeasure d n) :=
    iIndepFun_pi (μ := fun _ : Fin n => cvmP d) (X := fun _ : Fin n => p12CellInd C)
      (fun _ => (p12CellInd_meas hC).aemeasurable)
  have hsum := IndepFun.variance_sum (μ := cvmSampleMeasure d n)
    (X := fun i ω => p12CellInd C (ω i)) (s := Finset.univ)
    (fun i _ => p12CellInd_memLp hC i) (fun i _ j _ hij => hindep.indepFun hij)
  have hper : ∀ i : Fin n, Var[fun ω : Fin n → (Fin d → ℝ) => p12CellInd C (ω i);
      cvmSampleMeasure d n] ≤ p := by
    intro i
    have hbound := p12CellInd_memLp hC i
    have h1 : Var[fun ω : Fin n → (Fin d → ℝ) => p12CellInd C (ω i); cvmSampleMeasure d n]
        ≤ ∫ ω, (p12CellInd C (ω i)) ^ 2 ∂(cvmSampleMeasure d n) :=
      variance_le_expectation_sq hbound.aestronglyMeasurable
    have h2 : ∫ ω, (p12CellInd C (ω i)) ^ 2 ∂(cvmSampleMeasure d n) ≤ p := by
      have hle : ∀ ω : Fin n → (Fin d → ℝ), (p12CellInd C (ω i)) ^ 2 ≤ p12CellInd C (ω i) := by
        intro ω
        have hz := p12CellInd_mem_Icc C (ω i)
        nlinarith [hz.1, hz.2]
      calc ∫ ω, (p12CellInd C (ω i)) ^ 2 ∂(cvmSampleMeasure d n)
          ≤ ∫ ω, p12CellInd C (ω i) ∂(cvmSampleMeasure d n) := by
            apply integral_mono
            · apply Integrable.of_bound
                (((p12CellInd_meas hC).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable 1
              filter_upwards with ω
              simp only [Function.comp_apply]
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have hz := p12CellInd_mem_Icc C (ω i)
              nlinarith [hz.1, hz.2]
            · exact (p12CellInd_memLp hC i).integrable (by norm_num)
            · exact hle
        _ = p := p12CellInd_mean hC i
    linarith
  have hsum' : Var[fun ω : Fin n → (Fin d → ℝ) => ∑ i, p12CellInd C (ω i);
        cvmSampleMeasure d n]
      = ∑ i, Var[fun ω : Fin n → (Fin d → ℝ) => p12CellInd C (ω i);
          cvmSampleMeasure d n] := by
    have hfun_eq : (fun ω : Fin n → (Fin d → ℝ) => ∑ i, p12CellInd C (ω i))
        = ∑ i, (fun ω : Fin n → (Fin d → ℝ) => p12CellInd C (ω i)) := by
      funext ω
      rw [Finset.sum_apply]
    rw [hfun_eq]
    exact hsum
  have heq : p12CellFreq C n = fun ω => (n : ℝ)⁻¹ * (∑ i, p12CellInd C (ω i)) := by
    funext ω
    rfl
  rw [heq, variance_const_mul]
  calc ((n : ℝ)⁻¹) ^ 2 * Var[fun ω : Fin n → (Fin d → ℝ) => ∑ i, p12CellInd C (ω i);
        cvmSampleMeasure d n]
      = ((n : ℝ)⁻¹) ^ 2 * ∑ i, Var[fun ω : Fin n → (Fin d → ℝ) => p12CellInd C (ω i);
          cvmSampleMeasure d n] := by rw [hsum']
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _i : Fin n, p := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun i _ => hper i)
    _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * p) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = p / n := by
        field_simp

/-- **The mean-squared cell-frequency error is at most `ν(C)/n`.** -/
theorem p12CellFreq_sq_integral_le {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ ω, (p12CellFreq C n ω - (cvmP d C).toReal) ^ 2 ∂(cvmSampleMeasure d n)
      ≤ (cvmP d C).toReal / n := by
  have hX : AEMeasurable (p12CellFreq C n) (cvmSampleMeasure d n) :=
    (p12CellFreq_meas hC n).aemeasurable
  rw [show ∫ ω, (p12CellFreq C n ω - (cvmP d C).toReal) ^ 2 ∂(cvmSampleMeasure d n)
      = ∫ ω, (p12CellFreq C n ω - (cvmSampleMeasure d n)[p12CellFreq C n]) ^ 2
          ∂(cvmSampleMeasure d n) by rw [p12CellFreq_mean hC hn]]
  rw [← variance_eq_integral hX]
  exact p12CellFreq_variance_le hC hn

/-- The `ν`-mass of any cell is at most `1`. -/
theorem cvmP_toReal_le_one (C : Set (Fin d → ℝ)) : (cvmP d C).toReal ≤ 1 := by
  have h : (cvmP d) C ≤ 1 := by
    rw [← measure_univ (μ := cvmP d)]
    exact measure_mono (Set.subset_univ _)
  calc (cvmP d C).toReal ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top h
    _ = 1 := by norm_num

/-- The total `ν`-mass of a disjoint family of cells is at most `1`. -/
theorem sum_toReal_cvmP_le_one {ι : Type*} [Fintype ι]
    (C : ι → Set (Fin d → ℝ)) (hCmeas : ∀ i, MeasurableSet (C i))
    (hCdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∑ i, (cvmP d (C i)).toReal ≤ 1 := by
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint C := by
    intro i _ j _ hij
    exact hCdisj i j hij
  have hmeas := measure_biUnion_finset (μ := cvmP d) hdisj (fun i _ => hCmeas i)
  have hle : (∑ i, (cvmP d (C i)).toReal)
      = ((cvmP d) (⋃ i ∈ (Finset.univ : Finset ι), C i)).toReal := by
    rw [hmeas, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  rw [hle]
  calc ((cvmP d) (⋃ i ∈ (Finset.univ : Finset ι), C i)).toReal
      ≤ ((cvmP d) Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    _ = 1 := by rw [measure_univ, ENNReal.toReal_one]

/-- **The fixed-grid frequency bound (deliverable 3).** For `K` pairwise disjoint measurable
cells, the `L¹` cell-frequency discrepancy has second moment at most `K/n`:

`E[(Σ_c |P_n(C_c) − ν(C_c)|)²] ≤ K/n`.

Cauchy–Schwarz on the sum, then `E[|P_n(C) − ν(C)|²] ≤ ν(C)/n` per cell and
`Σ_c ν(C_c) ≤ 1` by disjointness. -/
theorem p12_cellFreq_l1_second_moment {ι : Type*} [Fintype ι]
    (C : ι → Set (Fin d → ℝ)) (hCmeas : ∀ i, MeasurableSet (C i))
    (hCdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (∑ i, |p12CellFreq (C i) n ω - (cvmP d (C i)).toReal|) ^ 2
        ∂(cvmSampleMeasure d n) ≤ (Fintype.card ι : ℝ) / n := by
  set p : ι → ℝ := fun i => (cvmP d (C i)).toReal with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i => ENNReal.toReal_nonneg
  have hp1 : ∀ i, p i ≤ 1 := fun i => cvmP_toReal_le_one (C i)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcs : ∀ ω, (∑ i, |p12CellFreq (C i) n ω - p i|) ^ 2
      ≤ (Fintype.card ι : ℝ) * ∑ i, (p12CellFreq (C i) n ω - p i) ^ 2 := by
    intro ω
    calc (∑ i, |p12CellFreq (C i) n ω - p i|) ^ 2
        ≤ (Fintype.card ι : ℝ) * ∑ i, |p12CellFreq (C i) n ω - p i| ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (Fintype.card ι : ℝ) * ∑ i, (p12CellFreq (C i) n ω - p i) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [sq_abs])
  have hint : ∀ i, Integrable (fun ω => (p12CellFreq (C i) n ω - p i) ^ 2)
      (cvmSampleMeasure d n) := by
    intro i
    refine Integrable.of_bound
      (((p12CellFreq_meas (hCmeas i) n).sub_const (p i)).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    have hz := p12CellFreq_mem_Icc (C := C i) n ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hd : |p12CellFreq (C i) n ω - p i| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hz.1, hp1 i], by linarith [hz.2, hp0 i]⟩
    nlinarith [hd, abs_nonneg (p12CellFreq (C i) n ω - p i),
      sq_abs (p12CellFreq (C i) n ω - p i)]
  have hsum_int : Integrable (fun ω => ∑ i, (p12CellFreq (C i) n ω - p i) ^ 2)
      (cvmSampleMeasure d n) :=
    integrable_finsetSum _ (fun i _ => hint i)
  have hbig : Integrable (fun ω => (∑ i, |p12CellFreq (C i) n ω - p i|) ^ 2)
      (cvmSampleMeasure d n) := by
    have hmeas : Measurable (fun ω : Fin n → (Fin d → ℝ) =>
        (∑ i, |p12CellFreq (C i) n ω - p i|) ^ 2) :=
      (Finset.univ.measurable_sum (fun i _ =>
        ((p12CellFreq_meas (hCmeas i) n).sub_const (p i)).abs)).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (4 * (Fintype.card ι : ℝ) ^ 2) ?_
    filter_upwards with ω
    have hz : ∀ i, |p12CellFreq (C i) n ω - p i| ≤ 1 := by
      intro i
      have h := p12CellFreq_mem_Icc (C := C i) n ω
      rw [abs_le]
      exact ⟨by linarith [h.1, hp1 i], by linarith [h.2, hp0 i]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (∑ i, |p12CellFreq (C i) n ω - p i|) ^ 2
        ≤ (∑ _i : ι, (1 : ℝ)) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          exact Finset.sum_le_sum (fun i _ => hz i)
      _ = (Fintype.card ι : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ ≤ 4 * (Fintype.card ι : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  calc ∫ ω, (∑ i, |p12CellFreq (C i) n ω - p i|) ^ 2 ∂(cvmSampleMeasure d n)
      ≤ ∫ ω, (Fintype.card ι : ℝ) * ∑ i, (p12CellFreq (C i) n ω - p i) ^ 2
          ∂(cvmSampleMeasure d n) := by
        apply integral_mono hbig
        · exact hsum_int.const_mul (Fintype.card ι : ℝ)
        · exact hcs
    _ = (Fintype.card ι : ℝ) * ∑ i, ∫ ω, (p12CellFreq (C i) n ω - p i) ^ 2
          ∂(cvmSampleMeasure d n) := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, p i / n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun i _ => p12CellFreq_sq_integral_le (hCmeas i) hn)
    _ = (Fintype.card ι : ℝ) * ((∑ i, p i) / n) := by rw [Finset.sum_div]
    _ ≤ (Fintype.card ι : ℝ) * (1 / n) := by
        have hsum1 : ∑ i, p i ≤ 1 := by
          simpa [hp] using sum_toReal_cvmP_le_one C hCmeas hCdisj
        have hdiv : (∑ i, p i) / n ≤ 1 / n := by
          rw [div_le_div_iff_of_pos_right hnR]
          exact hsum1
        exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = (Fintype.card ι : ℝ) / n := by ring

/-- **The fixed-grid frequency bound, tail form.** For `K` disjoint cells,
`P(Σ_c |P_n(C_c) − ν(C_c)| > t) ≤ K/(n t²)` — i.e. `Σ_c |Δ_c| = O_P(√(K/n))`. -/
theorem p12_cellFreq_l1_tail {ι : Type*} [Fintype ι]
    (C : ι → Set (Fin d → ℝ)) (hCmeas : ∀ i, MeasurableSet (C i))
    (hCdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    (cvmSampleMeasure d n)
        {ω | t ≤ ∑ i, |p12CellFreq (C i) n ω - (cvmP d (C i)).toReal|}
      ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) / (n * t ^ 2)) := by
  set S : (Fin n → (Fin d → ℝ)) → ℝ :=
    fun ω => ∑ i, |p12CellFreq (C i) n ω - (cvmP d (C i)).toReal| with hS
  have hS_nonneg : ∀ ω, 0 ≤ S ω := by
    intro ω
    rw [hS]
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hS_meas : Measurable S := by
    rw [hS]
    exact Finset.univ.measurable_sum (fun i _ =>
      ((p12CellFreq_meas (hCmeas i) n).sub_const ((cvmP d (C i)).toReal)).abs)
  have hS_le : ∀ ω, S ω ≤ (Fintype.card ι : ℝ) := by
    intro ω
    rw [hS]
    calc ∑ i, |p12CellFreq (C i) n ω - (cvmP d (C i)).toReal| ≤ ∑ _i : ι, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have h := p12CellFreq_mem_Icc (C := C i) n ω
          have hp1 := cvmP_toReal_le_one (C i)
          have hp0 := ENNReal.toReal_nonneg (a := (cvmP d) (C i))
          rw [abs_le]
          exact ⟨by linarith [h.1, hp1], by linarith [h.2, hp0]⟩
      _ = (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hSsq_int : Integrable (fun ω => (S ω) ^ 2) (cvmSampleMeasure d n) := by
    refine Integrable.of_bound (f := fun ω => (S ω) ^ 2)
      (hS_meas.pow_const 2).aestronglyMeasurable ((Fintype.card ι : ℝ) ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hS_nonneg ω
    have h2 := hS_le ω
    nlinarith
  have hmom := p12_cellFreq_l1_second_moment C hCmeas hCdisj hn
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := cvmSampleMeasure d n)
    (f := fun ω => (S ω) ^ 2) (by filter_upwards with ω; exact sq_nonneg _) hSsq_int (t ^ 2)
  have hsubset : {ω | t ≤ S ω} ⊆ {ω | t ^ 2 ≤ (S ω) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    nlinarith [hS_nonneg ω, ht]
  have hkey : (cvmSampleMeasure d n).real {ω | t ^ 2 ≤ (S ω) ^ 2}
      ≤ (Fintype.card ι : ℝ) / (n * t ^ 2) := by
    have ht2 : 0 < t ^ 2 := by positivity
    have h1 : t ^ 2 * (cvmSampleMeasure d n).real {ω | t ^ 2 ≤ (S ω) ^ 2}
        ≤ (Fintype.card ι : ℝ) / n := by
      calc t ^ 2 * (cvmSampleMeasure d n).real {ω | t ^ 2 ≤ (S ω) ^ 2}
          ≤ ∫ ω, (S ω) ^ 2 ∂(cvmSampleMeasure d n) := hmarkov
        _ ≤ (Fintype.card ι : ℝ) / n := hmom
    have h1' : (cvmSampleMeasure d n).real {ω | t ^ 2 ≤ (S ω) ^ 2} * t ^ 2
        ≤ (Fintype.card ι : ℝ) / n := by rw [mul_comm]; exact h1
    have h2 : (cvmSampleMeasure d n).real {ω | t ^ 2 ≤ (S ω) ^ 2}
        ≤ ((Fintype.card ι : ℝ) / n) / t ^ 2 := (le_div_iff₀ ht2).mpr h1'
    calc (cvmSampleMeasure d n).real {ω | t ^ 2 ≤ (S ω) ^ 2}
        ≤ ((Fintype.card ι : ℝ) / n) / t ^ 2 := h2
      _ = (Fintype.card ι : ℝ) / (n * t ^ 2) := by rw [div_div]
  calc (cvmSampleMeasure d n) {ω | t ≤ S ω}
      ≤ (cvmSampleMeasure d n) {ω | t ^ 2 ≤ (S ω) ^ 2} := measure_mono hsubset
    _ = ENNReal.ofReal ((cvmSampleMeasure d n).real {ω | t ^ 2 ≤ (S ω) ^ 2}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) / (n * t ^ 2)) := ENNReal.ofReal_le_ofReal hkey

end CellFrequency
/-! ## 7. Rate audit, the target, and the isolated remaining input -/

/-- **The grid-route oscillation witness.** On the good event, the squared lift `Λ²` over a
mesh-`m` rounding cell moves by at most `6M·(3σ_n(δ) + 4√n/m)`: the oscillation modulus
`σ_n(δ)` is `o_P(1)` for fixed `δ`, but the coefficient-drift term `4√n/m` is **not** — this is
exactly the term that blocks the grid route (see the module docstring). -/
theorem p12_lift_sq_oscillation_le {n m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hmesh : Real.sqrt ((2 : ℝ) / m) < δ) {M : ℝ} (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hω : InCube ω) (hG : p12Good n M ω) (j : CvMIndex 2) :
    |(p12Lift (cvmRawPath n ω) j) ^ 2
        - (p12Lift (cvmRawPath n ω) (fixedRound m j)) ^ 2|
      ≤ 6 * M * (3 * cvmOscillationModulus (lStar 2) δ hδ0 ω
          + 4 * Real.sqrt (n : ℝ) / (m : ℝ)) := by
  have hσnn : 0 ≤ cvmOscillationModulus (lStar 2) δ hδ0 ω := by
    rw [cvmOscillationModulus]
    apply Real.sSup_nonneg
    rintro x ⟨a, b, _, rfl⟩
    exact abs_nonneg _
  have hosc : |p12Lift (cvmRawPath n ω) j - p12Lift (cvmRawPath n ω) (fixedRound m j)|
      ≤ 3 * cvmOscillationModulus (lStar 2) δ hδ0 ω + 4 * Real.sqrt (n : ℝ) / (m : ℝ) := by
    rw [p12Lift_eq_corner, p12Lift_eq_corner]
    have h := p12PathDiscrepancy_oscillation_le (n := n) (m := m) hm hδ0 hmesh ω hω (c0 2, j.2)
    rw [show fixedRound m (c0 2, j.2) = (c0 2, (fixedRound m j).2) from rfl] at h
    exact h
  have h1 : |p12Lift (cvmRawPath n ω) j| ≤ 3 * M := p12Lift_abs_le_of_good hM hG j
  have h2 : |p12Lift (cvmRawPath n ω) (fixedRound m j)| ≤ 3 * M :=
    p12Lift_abs_le_of_good hM hG (fixedRound m j)
  have hsum : |p12Lift (cvmRawPath n ω) j + p12Lift (cvmRawPath n ω) (fixedRound m j)|
      ≤ 2 * (3 * M) := by
    calc |p12Lift (cvmRawPath n ω) j + p12Lift (cvmRawPath n ω) (fixedRound m j)|
        ≤ |p12Lift (cvmRawPath n ω) j| + |p12Lift (cvmRawPath n ω) (fixedRound m j)| :=
          abs_add_le _ _
      _ ≤ 3 * M + 3 * M := by linarith
      _ = 2 * (3 * M) := by ring
  have hbase : 0 ≤ 3 * cvmOscillationModulus (lStar 2) δ hδ0 ω
      + 4 * Real.sqrt (n : ℝ) / (m : ℝ) := by positivity
  calc |(p12Lift (cvmRawPath n ω) j) ^ 2
        - (p12Lift (cvmRawPath n ω) (fixedRound m j)) ^ 2|
      = |p12Lift (cvmRawPath n ω) j - p12Lift (cvmRawPath n ω) (fixedRound m j)|
        * |p12Lift (cvmRawPath n ω) j + p12Lift (cvmRawPath n ω) (fixedRound m j)| := by
        rw [← abs_mul]
        ring_nf
    _ ≤ (3 * cvmOscillationModulus (lStar 2) δ hδ0 ω + 4 * Real.sqrt (n : ℝ) / (m : ℝ))
          * (2 * (3 * M)) := by
        exact mul_le_mul hosc hsum (abs_nonneg _) hbase
    _ = 6 * M * (3 * cvmOscillationModulus (lStar 2) δ hδ0 ω
          + 4 * Real.sqrt (n : ℝ) / (m : ℝ)) := by ring

/-- **The absolute gap between the two statistics.** -/
noncomputable def p12AbsGap (n : ℕ) (ω : Fin n → Fin 2 → ℝ) : ℝ :=
  |bkrStat (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ ω - p12StatPop n ω|

/-- **The Tier 2 item-4 target, verbatim**: `n · (bkrStat − p12StatPop) = o_P(1)` under
`cvmSampleMeasure 2 n`. -/
def p12_bkrStat_littleO_goal : Prop :=
  ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n, N ≤ n →
    (cvmSampleMeasure 2 n) {ω : Fin n → Fin 2 → ℝ |
      ENNReal.ofReal ε < ENNReal.ofReal ((n : ℝ) * p12AbsGap n ω)} ≤ ENNReal.ofReal η

/-! ## 8. Bookkeeping: measurability in the index and the a priori range of the gap -/

/-- `jointEdf` is measurable in its two thresholds, for a fixed sample. -/
theorem measurable_jointEdf_thresholds {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Measurable (fun p : ℝ × ℝ => jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1)
      Finset.univ p.1 p.2 ω) := by
  unfold jointEdf
  refine Measurable.const_mul ?_ _
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const measurable_const

/-- `margEdfX` is measurable in its threshold, for a fixed sample. -/
theorem measurable_margEdfX_threshold {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Measurable (fun x : ℝ => margEdfX (fun i _ => ω i 0) Finset.univ x ω) := by
  unfold margEdfX
  refine Measurable.const_mul ?_ _
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

/-- `margEdfY` is measurable in its threshold, for a fixed sample. -/
theorem measurable_margEdfY_threshold {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Measurable (fun y : ℝ => margEdfY (fun i _ => ω i 1) Finset.univ y ω) := by
  unfold margEdfY
  refine Measurable.const_mul ?_ _
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

/-- **The discrepancy is measurable in the `CvMIndex`** (at the corner-`c0` coordinates),
for a fixed sample. This is the measurability needed to integrate `D_n²` against
`cvmIndexMeasure 2`. -/
theorem measurable_p12EmpDisc_cvmIndex {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Measurable (fun j : CvMIndex 2 =>
      p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
        ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) := by
  have h2 : Measurable (fun p : ℝ × ℝ => jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1)
      Finset.univ p.1 p.2 ω) := measurable_jointEdf_thresholds ω
  have hx : Measurable (fun x : ℝ => margEdfX (fun i _ => ω i 0) Finset.univ x ω) :=
    measurable_margEdfX_threshold ω
  have hy : Measurable (fun y : ℝ => margEdfY (fun i _ => ω i 1) Finset.univ y ω) :=
    measurable_margEdfY_threshold ω
  have hpair : Measurable (fun j : CvMIndex 2 =>
      (((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ), ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ))) :=
    measurable_pt0.prod measurable_pt1
  have hcomp := h2.comp hpair
  have hx' : Measurable (fun j : CvMIndex 2 =>
      margEdfX (fun i _ => ω i 0) Finset.univ ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ω) :=
    hx.comp measurable_pt0
  have hy' : Measurable (fun j : CvMIndex 2 =>
      margEdfY (fun i _ => ω i 1) Finset.univ ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) ω) :=
    hy.comp measurable_pt1
  exact hcomp.sub (hx'.mul hy')

/-- **The population statistic lies in `[0,1]`** — it is the integral of a `[0,1]`-valued
squared discrepancy against a probability measure. -/
theorem p12StatPop_mem_Icc {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    p12StatPop n ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [p12StatPop_eq_integral_p12EmpDisc]
  have hmeas := measurable_p12EmpDisc_cvmIndex (n := n) ω
  have hpt : ∀ j : CvMIndex 2,
      (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
        ≤ 1 := by
    intro j
    have h := abs_p12EmpDisc_le_one ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
      ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
    have hnn := abs_nonneg (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
      ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ))
    nlinarith [sq_abs (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
      ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ))]
  constructor
  · exact integral_nonneg (fun j => sq_nonneg _)
  · have hint : Integrable (fun j : CvMIndex 2 =>
        (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2) (cvmIndexMeasure 2) := by
      refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards with j
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt j
    calc ∫ j : CvMIndex 2, (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2)
        ≤ ∫ _j : CvMIndex 2, (1 : ℝ) ∂(cvmIndexMeasure 2) := by
          apply integral_mono hint (integrable_const _)
          exact hpt
      _ = 1 := integral_one_cvmIndexMeasure 2

/-- **The a priori range of the gap**: `|bkrStat − p12StatPop| ≤ 17/16`, from
`bkrStat ∈ [0,1/16]` and `p12StatPop ∈ [0,1]`. -/
theorem p12AbsGap_le {n : ℕ} (ω : Fin n → Fin 2 → ℝ) : p12AbsGap n ω ≤ 17 / 16 := by
  have h1 : 0 ≤ bkrStat (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ ω :=
    bkrStat_nonneg _ _ _ _
  have h2 : bkrStat (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ ω ≤ 1 / 16 :=
    bkrStat_le_one_div_sixteen _ _ _ _
  have h3 := p12StatPop_mem_Icc ω
  unfold p12AbsGap
  rw [abs_le]
  constructor <;> linarith [h1, h2, h3.1, h3.2]

/-! ## 9. Measurability of `p12StatPop` and `p12AbsGap` in the sample -/

/-- The `(i,0)`-coordinate projection of the sample, on `sample × ℝ × ℝ`. -/
theorem measurable_sample_coord0 {n : ℕ} (i : Fin n) :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × ℝ × ℝ => p.1 i 0) :=
  (measurable_pi_apply (0 : Fin 2)).comp ((measurable_pi_apply i).comp measurable_fst)

/-- The `(i,1)`-coordinate projection of the sample, on `sample × ℝ × ℝ`. -/
theorem measurable_sample_coord1 {n : ℕ} (i : Fin n) :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × ℝ × ℝ => p.1 i 1) :=
  (measurable_pi_apply (1 : Fin 2)).comp ((measurable_pi_apply i).comp measurable_fst)

/-- `jointEdf` is jointly measurable in the sample and both real thresholds. -/
theorem measurable_jointEdf_uncurry {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × ℝ × ℝ =>
      jointEdf (fun i _ => p.1 i 0) (fun i _ => p.1 i 1) Finset.univ p.2.1 p.2.2 p.1) := by
  unfold jointEdf
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ (fun i _ => ?_)
  refine Measurable.mul ?_ ?_
  · exact Measurable.ite (measurableSet_le (measurable_sample_coord0 i)
      (measurable_fst.comp measurable_snd)) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le (measurable_sample_coord1 i)
      (measurable_snd.comp measurable_snd)) measurable_const measurable_const

/-- `margEdfX` is jointly measurable in the sample and its threshold. -/
theorem measurable_margEdfX_uncurry {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × ℝ × ℝ =>
      margEdfX (fun i _ => p.1 i 0) Finset.univ p.2.1 p.1) := by
  unfold margEdfX
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact Measurable.ite (measurableSet_le (measurable_sample_coord0 i)
    (measurable_fst.comp measurable_snd)) measurable_const measurable_const

/-- `margEdfY` is jointly measurable in the sample and its threshold. -/
theorem measurable_margEdfY_uncurry {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × ℝ × ℝ =>
      margEdfY (fun i _ => p.1 i 1) Finset.univ p.2.2 p.1) := by
  unfold margEdfY
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact Measurable.ite (measurableSet_le (measurable_sample_coord1 i)
    (measurable_snd.comp measurable_snd)) measurable_const measurable_const

/-- **`p12EmpDisc` is jointly measurable** in the sample and the two real thresholds. -/
theorem measurable_p12EmpDisc_uncurry_real {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × ℝ × ℝ => p12EmpDisc n p.1 p.2.1 p.2.2) := by
  unfold p12EmpDisc
  exact (measurable_jointEdf_uncurry (n := n)).sub
    ((measurable_margEdfX_uncurry (n := n)).mul (measurable_margEdfY_uncurry (n := n)))

private lemma measurable_comp_triple {α β γ δ ε : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSpace ε] {F : β → γ → δ → ε}
    (hF : Measurable (fun p : β × γ × δ => F p.1 p.2.1 p.2.2))
    {g1 : α → β} {g2 : α → γ} {g3 : α → δ}
    (hg1 : Measurable g1) (hg2 : Measurable g2) (hg3 : Measurable g3) :
    Measurable (fun a => F (g1 a) (g2 a) (g3 a)) :=
  hF.comp (hg1.prodMk (hg2.prodMk hg3))

/-- **`p12EmpDisc` is jointly measurable** in the `CvMIndex` and the sample. -/
theorem measurable_p12EmpDisc_uncurry {n : ℕ} :
    Measurable (fun p : CvMIndex 2 × (Fin n → Fin 2 → ℝ) =>
      p12EmpDisc n p.2 (p.1.pt 0) (p.1.pt 1)) :=
  measurable_comp_triple (measurable_p12EmpDisc_uncurry_real (n := n))
    measurable_snd (measurable_pt0.comp measurable_fst) (measurable_pt1.comp measurable_fst)

/-- **`p12StatPop` is measurable in the sample.** The integrand is jointly measurable in
`(j,ω)` (`measurable_p12EmpDisc_uncurry`) and the index integral is over the probability
measure `cvmIndexMeasure 2`, so the Bochner integral is measurable in `ω` by
`StronglyMeasurable.integral_prod_left'`. -/
theorem measurable_p12StatPop (n : ℕ) : Measurable (p12StatPop n) := by
  have hjoint : StronglyMeasurable (fun p : CvMIndex 2 × (Fin n → Fin 2 → ℝ) =>
      (p12EmpDisc n p.2 (p.1.pt 0) (p.1.pt 1)) ^ 2) :=
    ((measurable_p12EmpDisc_uncurry (n := n)).pow_const 2).stronglyMeasurable
  have h := hjoint.integral_prod_left' (μ := cvmIndexMeasure 2)
  convert h.measurable using 1
  funext ω
  exact (p12StatPop_eq_integral_p12EmpDisc ω).symm

/-- **`bkrStat` is measurable in the sample.** -/
theorem measurable_bkrStat_univ {n : ℕ} :
    Measurable (fun ω : Fin n → Fin 2 → ℝ =>
      bkrStat (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ ω) := by
  have hcomp : ∀ k : Fin n, Measurable (fun ω : Fin n → Fin 2 → ℝ =>
      p12EmpDisc n ω (ω k 0) (ω k 1)) := fun k =>
    measurable_comp_triple (measurable_p12EmpDisc_uncurry_real (n := n))
      measurable_id
      ((measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply k))
      ((measurable_pi_apply (1 : Fin 2)).comp (measurable_pi_apply k))
  rw [show (fun ω : Fin n → Fin 2 → ℝ =>
      bkrStat (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ ω)
      = fun ω => (n : ℝ)⁻¹ * ∑ k : Fin n, (p12EmpDisc n ω (ω k 0) (ω k 1)) ^ 2 from by
    funext ω
    exact bkrStat_eq_sum_p12EmpDisc ω]
  exact (Finset.measurable_sum Finset.univ
    (f := fun k (ω : Fin n → Fin 2 → ℝ) => (p12EmpDisc n ω (ω k 0) (ω k 1)) ^ 2)
    (fun k _ => (hcomp k).pow_const 2)).const_mul _

/-- **`p12AbsGap` is measurable in the sample** — the measurability conjunct of
`p12_vStat_mean_goal`, now proved. -/
theorem measurable_p12AbsGap (n : ℕ) : Measurable (p12AbsGap n) := by
  unfold p12AbsGap
  exact (measurable_bkrStat_univ (n := n)).sub (measurable_p12StatPop n) |>.abs

/-- **The isolated remaining input**: the first-moment bound
`E|bkrStat − p12StatPop| ≤ ε/n` for large `n`.

Everything else formerly bundled here is now **proved**: the a priori range
`|bkrStat − p12StatPop| ≤ 17/16` (`p12AbsGap_le`, from `bkrStat ∈ [0,1/16]` and
`p12StatPop ∈ [0,1]`) and measurability of the gap in `ω` (`measurable_p12AbsGap`). What
remains is the V-statistic quadrature itself. -/
def p12_vStat_mean_goal : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n, N ≤ n →
    ∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n) ≤ ε / (n : ℝ)

/-- **The reduction**: the isolated `L¹`-at-rate-`1/n` input implies the `o_P(1)` target, by
Markov's inequality applied to `n·|bkrStat − p12StatPop|`. -/
theorem p12_littleO_of_vStat_mean (h : p12_vStat_mean_goal) : p12_bkrStat_littleO_goal := by
  have hmom := h
  intro ε hε η hη
  obtain ⟨N, hN⟩ := hmom (ε * η) (by positivity)
  have hε0 : (0 : ℝ) ≤ ε := hε.le
  have hη0 : (0 : ℝ) ≤ η := hη.le
  refine ⟨N, fun n hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with hzero | hpos
  · subst hzero
    have hempty : {ω : Fin 0 → Fin 2 → ℝ |
        ENNReal.ofReal ε < ENNReal.ofReal ((↑(0 : ℕ) : ℝ) * p12AbsGap 0 ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero]
      exact zero_le
    rw [hempty]
    simp
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
    have hnn : ∀ ω : Fin n → Fin 2 → ℝ, 0 ≤ (n : ℝ) * p12AbsGap n ω := by
      intro ω
      unfold p12AbsGap
      positivity
    have hint : Integrable (fun ω : Fin n → Fin 2 → ℝ => (n : ℝ) * p12AbsGap n ω)
        (cvmSampleMeasure 2 n) := by
      refine Integrable.of_bound ((measurable_p12AbsGap n).const_mul (n : ℝ)).aestronglyMeasurable
        ((n : ℝ) * (17 / 16)) ?_
      filter_upwards with ω
      have hb := p12AbsGap_le ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := hnR.le
      nlinarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := cvmSampleMeasure 2 n)
      (f := fun ω : Fin n → Fin 2 → ℝ => (n : ℝ) * p12AbsGap n ω)
      (by filter_upwards with ω; exact hnn ω) hint ε
    have hInt : ∫ ω : Fin n → Fin 2 → ℝ, (n : ℝ) * p12AbsGap n ω ∂(cvmSampleMeasure 2 n)
        ≤ ε * η := by
      rw [integral_const_mul]
      calc (n : ℝ) * ∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)
          ≤ (n : ℝ) * (ε * η / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hN n hn) hnR.le
        _ = ε * η := by field_simp
    have hreal : (cvmSampleMeasure 2 n).real {ω | ε ≤ (n : ℝ) * p12AbsGap n ω} ≤ η := by
      by_contra hcon
      push Not at hcon
      nlinarith [hmarkov, hInt, hε0]
    have hsub : {ω : Fin n → Fin 2 → ℝ |
        ENNReal.ofReal ε < ENNReal.ofReal ((n : ℝ) * p12AbsGap n ω)}
        ⊆ {ω | ε ≤ (n : ℝ) * p12AbsGap n ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_cases hb : 0 < (n : ℝ) * p12AbsGap n ω
      · exact ((ENNReal.ofReal_lt_ofReal_iff hb).mp hω).le
      · have hz : (n : ℝ) * p12AbsGap n ω = 0 := le_antisymm (not_lt.mp hb) (hnn ω)
        rw [hz, ENNReal.ofReal_zero] at hω
        exact absurd hω (not_lt.mpr zero_le)
    calc (cvmSampleMeasure 2 n) {ω : Fin n → Fin 2 → ℝ |
          ENNReal.ofReal ε < ENNReal.ofReal ((n : ℝ) * p12AbsGap n ω)}
        ≤ (cvmSampleMeasure 2 n) {ω | ε ≤ (n : ℝ) * p12AbsGap n ω} := measure_mono hsub
      _ = ENNReal.ofReal ((cvmSampleMeasure 2 n).real {ω | ε ≤ (n : ℝ) * p12AbsGap n ω}) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hreal

/-! ## 10. The second-moment target and the reduction chain -/

/-- **The exact remaining analytic lemma**: a third-power-rate bound on the squared gap,
`E[(bkrStat − p12StatPop)²] ≤ C/n³`. This is the machine-readable form of
`n·(bkrStat − p12StatPop) = O_P(n^{-1/2})`, and it is strictly stronger than what the target
needs (`E|gap| ≤ ε/n` follows by Cauchy–Schwarz). -/
def p12_vStat_sq_goal : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n) ≤ C / (n : ℝ) ^ 3

/-- **The square moment gives the first moment.** Cauchy–Schwarz
(`Var ≥ 0` on a probability measure) bounds `E|gap|` by `√(E[gap²])`, and
`C/n³ ≤ ε²/n²` once `n ≥ C/ε²`. -/
theorem p12_vStat_mean_goal_of_sq_goal (h : p12_vStat_sq_goal) : p12_vStat_mean_goal := by
  obtain ⟨C, hC0, hC⟩ := h
  intro ε hε
  refine ⟨Nat.ceil (C / ε ^ 2) + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hε0 : (0 : ℝ) < ε := hε
  have hnn : ∀ ω : Fin n → Fin 2 → ℝ, 0 ≤ p12AbsGap n ω := fun ω => abs_nonneg _
  have hmem : MemLp (p12AbsGap n) 2 (cvmSampleMeasure 2 n) := by
    apply MemLp.of_bound (measurable_p12AbsGap n).aestronglyMeasurable (17 / 16)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
    exact p12AbsGap_le ω
  have hcs : (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2
      ≤ ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n) := by
    have hvar := variance_nonneg (p12AbsGap n) (cvmSampleMeasure 2 n)
    rw [variance_eq_sub hmem] at hvar
    simp only [Pi.pow_apply] at hvar
    linarith
  have hN : C / ε ^ 2 ≤ (n : ℝ) := by
    have h1 : ((Nat.ceil (C / ε ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) hn)
    have h2 : C / ε ^ 2 ≤ ((Nat.ceil (C / ε ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
    linarith
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  have hnge : C ≤ ε ^ 2 * (n : ℝ) := by
    have := (div_le_iff₀ hε2).mp hN
    linarith
  have hle2 : C / (n : ℝ) ^ 3 ≤ ε ^ 2 / (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)]
    have h2 : ε ^ 2 / (n : ℝ) ^ 2 * (n : ℝ) ^ 3 = ε ^ 2 * (n : ℝ) := by
      field_simp
    rw [h2]
    exact hnge
  have hεn : 0 ≤ ε / (n : ℝ) := by positivity
  have hεpos : 0 < ε / (n : ℝ) := by positivity
  have hAnn : 0 ≤ ∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n) :=
    integral_nonneg (fun ω => hnn ω)
  have hsq : (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2 ≤ (ε / (n : ℝ)) ^ 2 := by
    rw [div_pow]
    calc (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2
        ≤ ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n) := hcs
      _ ≤ C / (n : ℝ) ^ 3 := hC n hn1
      _ ≤ ε ^ 2 / (n : ℝ) ^ 2 := hle2
  have hpos : 0 < (ε / (n : ℝ)) + ∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n) := by linarith
  have hkey : 0 ≤ ((ε / (n : ℝ)) - ∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) *
      ((ε / (n : ℝ)) + ∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) := by
    nlinarith [hsq, hεn, hAnn]
  have := nonneg_of_mul_nonneg_left hkey hpos
  linarith

/-- **The square moment gives the `o_P(1)` target**: compose
`p12_vStat_mean_goal_of_sq_goal` with `p12_littleO_of_vStat_mean`. -/
theorem p12_bkrStat_littleO_of_sq_goal (h : p12_vStat_sq_goal) : p12_bkrStat_littleO_goal :=
  p12_littleO_of_vStat_mean (p12_vStat_mean_goal_of_sq_goal h)

/-! ## 11. The degenerate order-2 U-statistic structure of the discrepancy -/

/-- `n²·D_n(x,y)` written through the two one-dimensional empirical CDFs:
`n²D_n = n·Σ_i a_i(x)a_i(y) − (Σ_i a_i(x))·(Σ_i a_i(y))`. -/
theorem p12EmpDisc_mul_sq_eq {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    (n : ℝ) ^ 2 * p12EmpDisc n ω x y
      = (n : ℝ) * (∑ i : Fin n,
          (if ω i 0 ≤ x then (1 : ℝ) else 0) * (if ω i 1 ≤ y then (1 : ℝ) else 0))
        - (∑ i : Fin n, (if ω i 0 ≤ x then (1 : ℝ) else 0))
          * (∑ i : Fin n, (if ω i 1 ≤ y then (1 : ℝ) else 0)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [p12EmpDisc, jointEdf, margEdfX, margEdfY]
  · have hnR : (n : ℝ) ≠ 0 := by positivity
    unfold p12EmpDisc jointEdf margEdfX margEdfY
    rw [Finset.card_univ, Fintype.card_fin]
    field_simp

/-- The double-sum identity behind the degenerate U-statistic form. -/
theorem half_double_sum_sub {m : ℕ} (a b : Fin m → ℝ) :
    (1 / 2) * ∑ i : Fin m, ∑ j : Fin m, (a i - a j) * (b i - b j)
      = (m : ℝ) * (∑ i : Fin m, a i * b i)
        - (∑ i : Fin m, a i) * (∑ j : Fin m, b j) := by
  have h1 : ∑ i : Fin m, ∑ j : Fin m, (a i * b i + a j * b j)
      = 2 * ((m : ℝ) * ∑ i : Fin m, a i * b i) := by
    simp only [Finset.sum_add_distrib]
    have hA : ∑ i : Fin m, ∑ j : Fin m, a i * b i
        = (m : ℝ) * ∑ i : Fin m, a i * b i := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
    have hA' : ∑ i : Fin m, ∑ j : Fin m, a j * b j
        = (m : ℝ) * ∑ i : Fin m, a i * b i := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
    rw [hA, hA']
    ring
  have h2 : ∑ i : Fin m, ∑ j : Fin m, (a i * b j + a j * b i)
      = 2 * ((∑ i : Fin m, a i) * (∑ j : Fin m, b j)) := by
    simp only [Finset.sum_add_distrib]
    have hB : ∑ i : Fin m, ∑ j : Fin m, a i * b j
        = (∑ i : Fin m, a i) * (∑ j : Fin m, b j) := by
      rw [Finset.sum_mul_sum]
    have hC : ∑ i : Fin m, ∑ j : Fin m, a j * b i
        = (∑ i : Fin m, a i) * (∑ j : Fin m, b j) := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
    rw [hB, hC]
    ring
  have hstep : ∑ i : Fin m, ∑ j : Fin m, (a i - a j) * (b i - b j)
      = (∑ i : Fin m, ∑ j : Fin m, (a i * b i + a j * b j))
        - ∑ i : Fin m, ∑ j : Fin m, (a i * b j + a j * b i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hstep, h1, h2]
  ring

/-- **The discrepancy is a degenerate order-2 U-statistic**:
`n²·D_n(x,y) = ½ Σ_{i,j} (a_i(x) − a_j(x))(a_i(y) − a_j(y))`.

Each factor is a *difference of two iid coordinate indicators*, so it has mean zero under iid
sampling (`integral_coord_diff_eq_zero`): the first-order Hoeffding projection of `D_n`
vanishes. That degeneracy is exactly why `√n·D_n` has a nondegenerate Gaussian limit and why
`D_n = O_P(n^{-1/2})` rather than `O_P(n^{-1})`. -/
theorem p12EmpDisc_eq_half_pairSum {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    (n : ℝ) ^ 2 * p12EmpDisc n ω x y
      = (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
          ((if ω i 0 ≤ x then (1 : ℝ) else 0) - (if ω j 0 ≤ x then (1 : ℝ) else 0))
          * ((if ω i 1 ≤ y then (1 : ℝ) else 0) - (if ω j 1 ≤ y then (1 : ℝ) else 0)) := by
  rw [p12EmpDisc_mul_sq_eq]
  exact (half_double_sum_sub
    (fun i : Fin n => if ω i 0 ≤ x then (1 : ℝ) else 0)
    (fun i : Fin n => if ω i 1 ≤ y then (1 : ℝ) else 0)).symm

/-- **The first-order Hoeffding projection vanishes.** Under the iid sample measure, the
difference of two coordinate indicators has mean zero: each coordinate has the same law. -/
theorem integral_coord_diff_eq_zero {n : ℕ} (i j : Fin n) (x : ℝ) :
    ∫ ω : Fin n → Fin 2 → ℝ,
      ((if ω i 0 ≤ x then (1 : ℝ) else 0) - (if ω j 0 ≤ x then (1 : ℝ) else 0))
        ∂(cvmSampleMeasure 2 n) = 0 := by
  have hF : Measurable (fun z : Fin 2 → ℝ => if z 0 ≤ x then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le (measurable_pi_apply (0 : Fin 2)) measurable_const)
      measurable_const measurable_const
  have hint : ∀ k : Fin n, Integrable (fun ω : Fin n → Fin 2 → ℝ =>
      (if ω k 0 ≤ x then (1 : ℝ) else 0)) (cvmSampleMeasure 2 n) := by
    intro k
    apply Integrable.of_bound ((hF.comp (measurable_pi_apply k))).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    by_cases h : ω k 0 ≤ x <;> simp [h]
  rw [integral_sub (hint i) (hint j)]
  have hi : ∫ ω : Fin n → Fin 2 → ℝ, (if ω i 0 ≤ x then (1 : ℝ) else 0)
      ∂(cvmSampleMeasure 2 n)
      = ∫ z : Fin 2 → ℝ, (if z 0 ≤ x then (1 : ℝ) else 0) ∂(cvmP 2) := by
    rw [cvmSampleMeasure]
    exact integral_comp_eval (μ := fun _ : Fin n => cvmP 2) (i := i)
      (f := fun z : Fin 2 → ℝ => if z 0 ≤ x then (1 : ℝ) else 0) hF.aestronglyMeasurable
  have hj : ∫ ω : Fin n → Fin 2 → ℝ, (if ω j 0 ≤ x then (1 : ℝ) else 0)
      ∂(cvmSampleMeasure 2 n)
      = ∫ z : Fin 2 → ℝ, (if z 0 ≤ x then (1 : ℝ) else 0) ∂(cvmP 2) := by
    rw [cvmSampleMeasure]
    exact integral_comp_eval (μ := fun _ : Fin n => cvmP 2) (i := j)
      (f := fun z : Fin 2 → ℝ => if z 0 ≤ x then (1 : ℝ) else 0) hF.aestronglyMeasurable
  rw [hi, hj, sub_self]

/-! ## 12. The leave-one-out Fubini bridge and Efron–Stein for the gap -/

/-- **The leave-one-out pushforward on `cvmSampleMeasure 2 n`**: replacing coordinate `k` of an
iid sample by an independent draw is measure-preserving. This is the Fubini bridge every
V-statistic / Efron–Stein argument on this sample space needs. -/
theorem p12_map_update_prod (n : ℕ) (k : Fin n) :
    Measure.map (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) => Function.update p.2 k p.1)
      ((cvmP 2).prod (cvmSampleMeasure 2 n)) = cvmSampleMeasure 2 n :=
  map_update_prod_pi (μs := fun _ : Fin n => cvmP 2) k

/-- **The leave-one-out averaging identity**: averaging over a fresh coordinate and the sample
recovers the sample integral. -/
theorem p12_integral_update_eq_integral {n : ℕ} (k : Fin n)
    {f : (Fin n → Fin 2 → ℝ) → ℝ} (hf : Integrable f (cvmSampleMeasure 2 n)) :
    ∫ y, ∫ x, f (Function.update x k y) ∂(cvmSampleMeasure 2 n) ∂(cvmP 2)
      = ∫ z, f z ∂(cvmSampleMeasure 2 n) :=
  integral_update_eq_integral (μs := fun _ : Fin n => cvmP 2) (i := k) (f := f) hf

/-- **The leave-one-out conditional expectation**, unfolded for `cvmSampleMeasure 2 n`. -/
theorem p12_condExpExceptCoord_eq {n : ℕ} (k : Fin n) (f : (Fin n → Fin 2 → ℝ) → ℝ)
    (x : Fin n → Fin 2 → ℝ) :
    condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) k f x
      = ∫ y : Fin 2 → ℝ, f (Function.update x k y) ∂(cvmP 2) := rfl

/-- The gap is nonnegative. -/
theorem p12AbsGap_nonneg (n : ℕ) (ω : Fin n → Fin 2 → ℝ) : 0 ≤ p12AbsGap n ω :=
  abs_nonneg _

/-- **The gap is `L²`** (bounded by `17/16`). -/
theorem p12AbsGap_memLp (n : ℕ) :
    MemLp (p12AbsGap n) 2 (cvmSampleMeasure 2 n) := by
  apply MemLp.of_bound (measurable_p12AbsGap n).aestronglyMeasurable (17 / 16)
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (p12AbsGap_nonneg n ω)]
  exact p12AbsGap_le ω

/-- The trivial `L²` bound from the a priori range of the gap. -/
theorem p12AbsGap_sq_integral_le_trivial (n : ℕ) :
    ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n) ≤ (17 / 16) ^ 2 := by
  have hint : Integrable (fun ω : Fin n → Fin 2 → ℝ => (p12AbsGap n ω) ^ 2)
      (cvmSampleMeasure 2 n) := by
    apply Integrable.of_bound ((measurable_p12AbsGap n).pow_const 2).aestronglyMeasurable
      ((17 / 16) ^ 2)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := p12AbsGap_le ω
    have h0 := p12AbsGap_nonneg n ω
    nlinarith
  calc ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ ∫ _ω : Fin n → Fin 2 → ℝ, ((17 / 16) ^ 2) ∂(cvmSampleMeasure 2 n) := by
        apply integral_mono hint (integrable_const _)
        intro ω
        have h := p12AbsGap_le ω
        have h0 := p12AbsGap_nonneg n ω
        nlinarith
    _ = (17 / 16) ^ 2 := by
        rw [integral_const]
        simp

/-- **Efron–Stein for the gap.** With `E^{(k)}` the conditional expectation given all
coordinates but `k`,
`Var(gap) ≤ Σ_k E[(gap − E^{(k)}gap)²]`. -/
theorem p12_efronStein (n : ℕ) :
    Var[p12AbsGap n; cvmSampleMeasure 2 n]
      ≤ ∑ k : Fin n, ∫ ω, (p12AbsGap n ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) k (p12AbsGap n) ω) ^ 2
        ∂(cvmSampleMeasure 2 n) :=
  efronStein (p12AbsGap n) (p12AbsGap_memLp n)

/-- **The isolated conditional-variance input**: each one-coordinate conditional-expectation
difference is `n^{-2}` in `L²`, hence contributes `n^{-4}` to its own second moment. -/
def p12_condVar_input : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ k : Fin n,
    ∫ ω, (p12AbsGap n ω
        - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) k (p12AbsGap n) ω) ^ 2
      ∂(cvmSampleMeasure 2 n) ≤ C / (n : ℝ) ^ 4

/-- **The isolated mean input**: the gap's mean is `n^{-3/2}`. -/
def p12_gap_mean_input : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2 ≤ C / (n : ℝ) ^ 3

/-- **Efron–Stein reduces the square moment to the two isolated inputs.** From
`Var(gap) ≤ Σ_k E[(gap − E^{(k)}gap)²]` and `E[gap²] = Var(gap) + (E gap)²`:

`∫ gap² ≤ n·(C₁/n⁴) + C₂/n³ = (C₁+C₂)/n³`.

So `p12_vStat_sq_goal` is exactly the conjunction of `p12_condVar_input` and
`p12_gap_mean_input` (up to the constants). -/
theorem p12_vStat_sq_goal_of_condVar (h1 : p12_condVar_input) (h2 : p12_gap_mean_input) :
    p12_vStat_sq_goal := by
  obtain ⟨C1, hC1, hcv⟩ := h1
  obtain ⟨C2, hC2, hm⟩ := h2
  refine ⟨C1 + C2, by positivity, fun n hn1 => ?_⟩
  have hvar : Var[p12AbsGap n; cvmSampleMeasure 2 n]
      = ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
        - (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2 := by
    rw [variance_eq_sub (p12AbsGap_memLp n)]
    simp only [Pi.pow_apply]
  have hef := p12_efronStein n
  rw [hvar] at hef
  have hsum : ∑ k : Fin n, ∫ ω, (p12AbsGap n ω
        - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) k (p12AbsGap n) ω) ^ 2
        ∂(cvmSampleMeasure 2 n) ≤ C1 / (n : ℝ) ^ 3 := by
    have hstep : ∑ k : Fin n, ∫ ω, (p12AbsGap n ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) k (p12AbsGap n) ω) ^ 2
          ∂(cvmSampleMeasure 2 n) ≤ ∑ _k : Fin n, C1 / (n : ℝ) ^ 4 :=
      Finset.sum_le_sum (fun k _ => hcv n hn1 k)
    have hcard : ∑ _k : Fin n, C1 / (n : ℝ) ^ 4 = (n : ℝ) * (C1 / (n : ℝ) ^ 4) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : (n : ℝ) * (C1 / (n : ℝ) ^ 4) = C1 / (n : ℝ) ^ 3 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp
      · have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp
    linarith [hstep, hcard, hpow]
  have hfin : ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ C1 / (n : ℝ) ^ 3 + C2 / (n : ℝ) ^ 3 := by
    have := hm n hn1
    linarith [hef, hsum, this]
  calc ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ C1 / (n : ℝ) ^ 3 + C2 / (n : ℝ) ^ 3 := hfin
    _ = (C1 + C2) / (n : ℝ) ^ 3 := by rw [add_div]

/-! ## 13. The pointwise second moment of the discrepancy

**Route correction (load-bearing).** The proposed Step 1 of the V-statistic route asks for
`E[(jointEdf − xy)^4] ≤ C/n²` and suggests deriving it from `(Σξ)² ≤ n Σξ²`. That inequality
gives only `E[(Σξ)^4] ≤ n⁴·E[ξ²]`, i.e. `E[(jointEdf − xy)^4] ≤ 1` — a constant. The sharp
order `n^{-2}` needs the exact fourth-moment expansion
`E[(Σξ)^4] = n·E[ξ^4] + 3n(n−1)(E[ξ²])²`.

**What is actually needed is only the second moment**, and the sharp conditional-variance route
of §12 gets `E_P[ψ_k²] ≤ (18/n²)·\bar G` from
`ψ_k(z) = G − E_{Z_k}G` (Jensen), `|D_n − D_n^{(k)}| ≤ 3/n` (deterministic) and
`∫D_n² dP = \bar G` — **no `L⁴` input at all**. So this section computes
`E[D_n(x,y)²]` at the sharp `n^{-1}` rate, uniformly on the square.

### The floor

* `p12J` — the joint threshold indicator as a product of coordinate indicators;
* `integral_p12J : ∫ p12J x y ∂(cvmP 2) = x·y`, `integral_p12X : ∫ 1{a₀≤x} = x`,
  `integral_p12Y : ∫ 1{a₁≤y} = y` — all from `cvmInd_mean` + `cvmInd_quadrantIndex`;
* `integral_sq_sum_centred` — **the iid second moment**:
  `∫ ((1/n)Σ f(ωᵢ))² = (1/n)·∫f²` for bounded measurable `f` with `∫f = 0`;
* `integral_jointEdf_sub_sq : E[(jointEdf − xy)²] = (xy − x²y²)/n`;
* `integral_margEdfX_sub_sq : E[(margEdfX − x)²] = (x − x²)/n`, likewise `Y`;
* `p12EmpDisc_sq_integral_le : E[D_n(x,y)²] ≤ 16/n` uniformly on `[0,1]²`;
* `integral_p12StatPop_le : E[p12StatPop n] ≤ 16/n`.
-/

/-- The joint threshold indicator as a product of the two coordinate indicators. -/
noncomputable def p12J (x y : ℝ) (a : Fin 2 → ℝ) : ℝ :=
  (if a 0 ≤ x then (1 : ℝ) else 0) * (if a 1 ≤ y then (1 : ℝ) else 0)

theorem p12J_eq_jointIndicator (x y : ℝ) (a : Fin 2 → ℝ) :
    p12J x y a = jointIndicator x y (a 0, a 1) := by
  unfold p12J jointIndicator
  by_cases h1 : a 0 ≤ x <;> by_cases h2 : a 1 ≤ y <;> simp [h1, h2]

theorem p12J_mem_Icc (x y : ℝ) (a : Fin 2 → ℝ) : p12J x y a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold p12J
  by_cases h1 : a 0 ≤ x <;> by_cases h2 : a 1 ≤ y <;> simp [h1, h2]

theorem p12J_meas (x y : ℝ) : Measurable (p12J x y) := by
  have hpair : Measurable (fun a : Fin 2 → ℝ => (a 0, a 1)) :=
    (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
  have h := (measurable_jointIndicator x y).comp hpair
  convert h using 1
  funext a
  exact p12J_eq_jointIndicator x y a

theorem p12J_sq (x y : ℝ) (a : Fin 2 → ℝ) : (p12J x y a) ^ 2 = p12J x y a := by
  unfold p12J
  by_cases h1 : a 0 ≤ x <;> by_cases h2 : a 1 ≤ y <;> simp [h1, h2]

/-- `cvmP d` is a.e. supported on the unit cube. -/
theorem ae_mem_unitCube_cvmP (d : ℕ) : ∀ᵐ a ∂(cvmP d), ∀ k, a k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cvmP unitCube
  have hset : MeasurableSet (Set.pi (Set.univ : Set (Fin d)) (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Icc)
  have h := ae_restrict_mem (μ := (volume : Measure (Fin d → ℝ))) hset
  filter_upwards [h] with a ha
  simpa only [Set.mem_univ_pi] using ha

/-- The joint threshold indicator is integrable. -/
theorem hint_p12J {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (p12J x y) (cvmP 2) := by
  apply Integrable.of_bound (p12J_meas x y).aestronglyMeasurable 1
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (p12J_mem_Icc x y a).1]
  exact (p12J_mem_Icc x y a).2

/-- **The joint threshold probability**: `P(a₀ ≤ x, a₁ ≤ y) = x·y`. -/
theorem integral_p12J {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ a, p12J x y a ∂(cvmP 2) = x * y := by
  have h := cvmInd_mean (quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩)
  rw [cornerCdf_quadrantIndex] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards with a
  rw [p12J_eq_jointIndicator]
  exact (cvmInd_quadrantIndex ⟨x, hx⟩ ⟨y, hy⟩ a).symm

/-- **The `X`-marginal threshold probability**: `P(a₀ ≤ x) = x`. -/
theorem integral_p12X {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ a : Fin 2 → ℝ, (if a 0 ≤ x then (1 : ℝ) else 0) ∂(cvmP 2) = x := by
  have hbase : ∫ a, cvmInd (quadrantIndex ⟨x, hx⟩ ⟨1, by norm_num⟩) a ∂(cvmP 2) = x := by
    have h := cvmInd_mean (quadrantIndex ⟨x, hx⟩ ⟨1, by norm_num⟩)
    rw [cornerCdf_quadrantIndex] at h
    simpa using h
  have hcongr : ∫ a : Fin 2 → ℝ, (if a 0 ≤ x then (1 : ℝ) else 0) ∂(cvmP 2)
      = ∫ a, cvmInd (quadrantIndex ⟨x, hx⟩ ⟨1, by norm_num⟩) a ∂(cvmP 2) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitCube_cvmP 2] with a ha
    rw [cvmInd_quadrantIndex]
    have h1 : a 1 ≤ (1 : ℝ) := (ha 1).2
    unfold jointIndicator
    by_cases h0 : a 0 ≤ x <;> simp [h0, h1]
  rw [hcongr, hbase]

/-- **The `Y`-marginal threshold probability**: `P(a₁ ≤ y) = y`. -/
theorem integral_p12Y {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ a : Fin 2 → ℝ, (if a 1 ≤ y then (1 : ℝ) else 0) ∂(cvmP 2) = y := by
  have hbase : ∫ a, cvmInd (quadrantIndex ⟨1, by norm_num⟩ ⟨y, hy⟩) a ∂(cvmP 2) = y := by
    have h := cvmInd_mean (quadrantIndex ⟨1, by norm_num⟩ ⟨y, hy⟩)
    rw [cornerCdf_quadrantIndex] at h
    simpa using h
  have hcongr : ∫ a : Fin 2 → ℝ, (if a 1 ≤ y then (1 : ℝ) else 0) ∂(cvmP 2)
      = ∫ a, cvmInd (quadrantIndex ⟨1, by norm_num⟩ ⟨y, hy⟩) a ∂(cvmP 2) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitCube_cvmP 2] with a ha
    rw [cvmInd_quadrantIndex]
    have h0 : a 0 ≤ (1 : ℝ) := (ha 0).2
    unfold jointIndicator
    by_cases h1 : a 1 ≤ y <;> simp [h0, h1]
  rw [hcongr, hbase]

/-- **The iid second moment of an empirical mean.** For bounded measurable `f` with `∫f = 0`,
`∫ ((1/n)Σᵢ f(ωᵢ))² = (1/n)·∫ f²`. -/
theorem integral_sq_sum_centred {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f)
    (hb : ∀ a, |f a| ≤ 1) (hmean : ∫ a, f a ∂(cvmP 2) = 0) {n : ℕ} (hn : 0 < n) :
    ∫ ω : Fin n → Fin 2 → ℝ, ((n : ℝ)⁻¹ * ∑ i, f (ω i)) ^ 2 ∂(cvmSampleMeasure 2 n)
      = (n : ℝ)⁻¹ * ∫ a, (f a) ^ 2 ∂(cvmP 2) := by
  have hmeas_i : ∀ i : Fin n, Measurable (fun ω : Fin n → Fin 2 → ℝ => f (ω i)) :=
    fun i => hf.comp (measurable_pi_apply i)
  have hmem_i : ∀ i : Fin n,
      MemLp (fun ω : Fin n → Fin 2 → ℝ => f (ω i)) 2 (cvmSampleMeasure 2 n) := by
    intro i
    apply MemLp.of_bound (hmeas_i i).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact hb (ω i)
  have hmean_i : ∀ i : Fin n, ∫ ω, f (ω i) ∂(cvmSampleMeasure 2 n) = 0 := by
    intro i
    rw [cvmSampleMeasure, integral_comp_eval (μ := fun _ : Fin n => cvmP 2) (i := i)
      (f := f) hf.aestronglyMeasurable, hmean]
  have hindep : iIndepFun (fun i (ω : Fin n → Fin 2 → ℝ) => f (ω i)) (cvmSampleMeasure 2 n) :=
    iIndepFun_pi (μ := fun _ : Fin n => cvmP 2) (X := fun _ : Fin n => f)
      (fun _ => hf.aemeasurable)
  have hvar_sum := IndepFun.variance_sum (μ := cvmSampleMeasure 2 n)
    (X := fun i (ω : Fin n → Fin 2 → ℝ) => f (ω i)) (s := Finset.univ)
    (fun i _ => hmem_i i) (fun i _ j _ hij => hindep.indepFun hij)
  have hsum_int : Integrable (fun ω : Fin n → Fin 2 → ℝ => ∑ i, f (ω i))
      (cvmSampleMeasure 2 n) :=
    integrable_finsetSum _ (fun i _ => (hmem_i i).integrable (by norm_num))
  have hsum_mean : ∫ ω : Fin n → Fin 2 → ℝ, ∑ i, f (ω i) ∂(cvmSampleMeasure 2 n) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hmem_i i).integrable (by norm_num))]
    simp [hmean_i]
  have hmem_sum : MemLp (fun ω : Fin n → Fin 2 → ℝ => ∑ i, f (ω i)) 2 (cvmSampleMeasure 2 n) :=
    memLp_finsetSum _ (fun i _ => hmem_i i)
  have hsq : ∫ ω : Fin n → Fin 2 → ℝ, (∑ i, f (ω i)) ^ 2 ∂(cvmSampleMeasure 2 n)
      = Var[fun ω : Fin n → Fin 2 → ℝ => ∑ i, f (ω i); cvmSampleMeasure 2 n] := by
    rw [variance_eq_sub hmem_sum, hsum_mean]
    simp only [Pi.pow_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
  have hvar_each : ∀ i : Fin n,
      Var[fun ω : Fin n → Fin 2 → ℝ => f (ω i); cvmSampleMeasure 2 n]
        = ∫ a, (f a) ^ 2 ∂(cvmP 2) := by
    intro i
    have h1 := variance_eq_sub (hmem_i i)
    rw [hmean_i i] at h1
    simp only [Pi.pow_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at h1
    rw [h1, cvmSampleMeasure]
    exact integral_comp_eval (μ := fun _ : Fin n => cvmP 2) (i := i)
      (f := fun a => (f a) ^ 2) ((hf.pow_const 2).aestronglyMeasurable)
  have hkey : ∫ ω : Fin n → Fin 2 → ℝ, ((n : ℝ)⁻¹ * ∑ i, f (ω i)) ^ 2
        ∂(cvmSampleMeasure 2 n)
      = ((n : ℝ)⁻¹) ^ 2 * ∫ ω : Fin n → Fin 2 → ℝ, (∑ i, f (ω i)) ^ 2
          ∂(cvmSampleMeasure 2 n) := by
    rw [show (fun ω : Fin n → Fin 2 → ℝ => ((n : ℝ)⁻¹ * ∑ i, f (ω i)) ^ 2)
        = fun ω => ((n : ℝ)⁻¹) ^ 2 * (∑ i, f (ω i)) ^ 2 from by funext ω; ring]
    rw [integral_const_mul]
  have hvar_sum' : Var[fun ω : Fin n → Fin 2 → ℝ => ∑ i, f (ω i); cvmSampleMeasure 2 n]
      = ∑ i, Var[fun ω : Fin n → Fin 2 → ℝ => f (ω i); cvmSampleMeasure 2 n] := by
    have hfun_eq : (fun ω : Fin n → Fin 2 → ℝ => ∑ i, f (ω i))
        = ∑ i, (fun ω : Fin n → Fin 2 → ℝ => f (ω i)) := by
      funext ω
      rw [Finset.sum_apply]
    rw [hfun_eq]
    exact hvar_sum
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hkey, hsq, hvar_sum']
  simp only [hvar_each]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `jointEdf − x·y` is the centred empirical mean of `p12J x y`. -/
theorem jointEdf_sub_eq {n : ℕ} (hn : 0 < n) (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω - x * y
      = (n : ℝ)⁻¹ * ∑ i, (p12J x y (ω i) - x * y) := by
  unfold jointEdf p12J
  rw [Finset.card_univ, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- `margEdfX − x` is the centred empirical mean of the `X` indicator. -/
theorem margEdfX_sub_eq {n : ℕ} (hn : 0 < n) (ω : Fin n → Fin 2 → ℝ) (x : ℝ) :
    margEdfX (fun i _ => ω i 0) Finset.univ x ω - x
      = (n : ℝ)⁻¹ * ∑ i, ((if ω i 0 ≤ x then (1 : ℝ) else 0) - x) := by
  unfold margEdfX
  rw [Finset.card_univ, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- `margEdfY − y` is the centred empirical mean of the `Y` indicator. -/
theorem margEdfY_sub_eq {n : ℕ} (hn : 0 < n) (ω : Fin n → Fin 2 → ℝ) (y : ℝ) :
    margEdfY (fun i _ => ω i 1) Finset.univ y ω - y
      = (n : ℝ)⁻¹ * ∑ i, ((if ω i 1 ≤ y then (1 : ℝ) else 0) - y) := by
  unfold margEdfY
  rw [Finset.card_univ, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The pointwise second moment of the joint-EDF fluctuation**:
`E[(jointEdf − xy)²] = (xy − (xy)²)/n`. -/
theorem integral_jointEdf_sub_sq {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω - x * y) ^ 2
      ∂(cvmSampleMeasure 2 n) = (x * y - (x * y) ^ 2) / n := by
  have hfun : ∀ ω : Fin n → Fin 2 → ℝ,
      jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω - x * y
        = (n : ℝ)⁻¹ * ∑ i, ((fun a => p12J x y a - x * y) (ω i)) :=
    fun ω => jointEdf_sub_eq hn ω x y
  simp only [hfun]
  have hmeas : Measurable (fun a : Fin 2 → ℝ => p12J x y a - x * y) :=
    (p12J_meas x y).sub_const _
  have hb : ∀ a : Fin 2 → ℝ, |p12J x y a - x * y| ≤ 1 := by
    intro a
    have h1 := p12J_mem_Icc x y a
    have hxy0 : 0 ≤ x * y := by nlinarith [hx.1, hy.1]
    have hxy1 : x * y ≤ 1 := by nlinarith [hx.2, hy.2, hx.1, hy.1]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have huniv : (cvmP 2).real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  have hmean : ∫ a, (p12J x y a - x * y) ∂(cvmP 2) = 0 := by
    rw [integral_sub (hint_p12J hx hy) (integrable_const _), integral_p12J hx hy,
      integral_const, huniv, one_smul, sub_self]
  have hxy0 : 0 ≤ x * y := by nlinarith [hx.1, hy.1]
  have hxy1 : x * y ≤ 1 := by nlinarith [hx.2, hy.2, hx.1, hy.1]
  have hint2 : Integrable (fun a => p12J x y a) (cvmP 2) := hint_p12J hx hy
  have hmem2 : MemLp (fun a => p12J x y a) 2 (cvmP 2) := by
    apply MemLp.of_bound (p12J_meas x y).aestronglyMeasurable 1
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (p12J_mem_Icc x y a).1]
    exact (p12J_mem_Icc x y a).2
  have hsq : ∫ a, (p12J x y a) ^ 2 ∂(cvmP 2) = x * y := by
    rw [← integral_p12J hx hy]
    exact integral_congr_ae (ae_of_all _ (fun a => p12J_sq x y a))
  have hvar : ∫ a, (p12J x y a - x * y) ^ 2 ∂(cvmP 2) = x * y - (x * y) ^ 2 := by
    have h2 := variance_eq_integral (μ := cvmP 2) (p12J_meas x y).aemeasurable
    rw [integral_p12J hx hy] at h2
    rw [← h2, variance_eq_sub (μ := cvmP 2) hmem2]
    simp only [Pi.pow_apply]
    rw [integral_p12J hx hy, hsq]
  rw [integral_sq_sum_centred hmeas hb hmean hn, hvar]
  ring

theorem p12X_meas (x : ℝ) : Measurable (fun a : Fin 2 → ℝ => if a 0 ≤ x then (1 : ℝ) else 0) := by
  have hf : Measurable (fun a : Fin 2 → ℝ => a 0) := measurable_pi_apply (0 : Fin 2)
  have hset : MeasurableSet {a : Fin 2 → ℝ | a 0 ≤ x} := hf measurableSet_Iic
  exact Measurable.ite hset measurable_const measurable_const

theorem p12Y_meas (y : ℝ) : Measurable (fun a : Fin 2 → ℝ => if a 1 ≤ y then (1 : ℝ) else 0) := by
  have hf : Measurable (fun a : Fin 2 → ℝ => a 1) := measurable_pi_apply (1 : Fin 2)
  have hset : MeasurableSet {a : Fin 2 → ℝ | a 1 ≤ y} := hf measurableSet_Iic
  exact Measurable.ite hset measurable_const measurable_const

theorem p12X_mem_Icc (x : ℝ) (a : Fin 2 → ℝ) :
    (if a 0 ≤ x then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : a 0 ≤ x <;> simp [h]

theorem p12Y_mem_Icc (y : ℝ) (a : Fin 2 → ℝ) :
    (if a 1 ≤ y then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : a 1 ≤ y <;> simp [h]

/-- **The generic second moment of a centred empirical mean of a `{0,1}`-valued function.**
For measurable `f` with `f² = f`, `f ∈ [0,1]`, `∫f = m`, and `0 < n`:

`∫ ((1/n)Σᵢ (f(ωᵢ) − m))² = (m − m²)/n`.

This is the single computation behind all three EDF second moments. -/
theorem integral_sq_mean_sub {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f)
    (hidem : ∀ a, f a ^ 2 = f a) (hb : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) {m : ℝ}
    (hmean : ∫ a, f a ∂(cvmP 2) = m) {n : ℕ} (hn : 0 < n) :
    ∫ ω : Fin n → Fin 2 → ℝ, ((n : ℝ)⁻¹ * ∑ i, (f (ω i) - m)) ^ 2
        ∂(cvmSampleMeasure 2 n) = (m - m ^ 2) / n := by
  have hint : Integrable f (cvmP 2) := by
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (hb a).1]
    exact (hb a).2
  have hm0 : 0 ≤ m := by rw [← hmean]; exact integral_nonneg (fun a => (hb a).1)
  have hm1 : m ≤ 1 := by
    rw [← hmean]
    calc ∫ a, f a ∂(cvmP 2) ≤ ∫ _a, (1 : ℝ) ∂(cvmP 2) :=
          integral_mono hint (integrable_const _) (fun a => (hb a).2)
        _ = 1 := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hmeas : Measurable (fun a : Fin 2 → ℝ => f a - m) := hf.sub_const _
  have hb' : ∀ a : Fin 2 → ℝ, |f a - m| ≤ 1 := by
    intro a
    have h := hb a
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have huniv : (cvmP 2).real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  have hmean' : ∫ a : Fin 2 → ℝ, (f a - m) ∂(cvmP 2) = 0 := by
    rw [integral_sub hint (integrable_const _), hmean, integral_const, huniv, one_smul, sub_self]
  have hmem : MemLp f 2 (cvmP 2) := by
    apply MemLp.of_bound hf.aestronglyMeasurable 1
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (hb a).1]
    exact (hb a).2
  have hsq : ∫ a, (f a) ^ 2 ∂(cvmP 2) = m := by
    rw [← hmean]
    exact integral_congr_ae (ae_of_all _ (fun a => hidem a))
  have hvar : ∫ a : Fin 2 → ℝ, (f a - m) ^ 2 ∂(cvmP 2) = m - m ^ 2 := by
    have h2 := variance_eq_integral (μ := cvmP 2) hf.aemeasurable
    rw [hmean] at h2
    rw [← h2, variance_eq_sub (μ := cvmP 2) hmem]
    simp only [Pi.pow_apply]
    rw [hmean, hsq]
  rw [integral_sq_sum_centred hmeas hb' hmean' hn, hvar]
  ring

/-- **The pointwise second moment of the `X`-marginal fluctuation**:
`E[(margEdfX − x)²] = (x − x²)/n`. -/
theorem integral_margEdfX_sub_sq {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (margEdfX (fun i _ => ω i 0) Finset.univ x ω - x) ^ 2 ∂(cvmSampleMeasure 2 n)
      = (x - x ^ 2) / n := by
  have hfun : ∀ ω : Fin n → Fin 2 → ℝ,
      margEdfX (fun i _ => ω i 0) Finset.univ x ω - x
        = (n : ℝ)⁻¹ * ∑ i,
            ((fun a : Fin 2 → ℝ => (if a 0 ≤ x then (1 : ℝ) else 0) - x) (ω i)) :=
    fun ω => margEdfX_sub_eq hn ω x
  simp only [hfun]
  exact integral_sq_mean_sub (p12X_meas x)
    (fun a => by by_cases h : a 0 ≤ x <;> simp [h]) (p12X_mem_Icc x)
    (integral_p12X hx) hn

/-- **The pointwise second moment of the `Y`-marginal fluctuation**:
`E[(margEdfY − y)²] = (y − y²)/n`. -/
theorem integral_margEdfY_sub_sq {n : ℕ} (hn : 0 < n) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ,
        (margEdfY (fun i _ => ω i 1) Finset.univ y ω - y) ^ 2 ∂(cvmSampleMeasure 2 n)
      = (y - y ^ 2) / n := by
  have hfun : ∀ ω : Fin n → Fin 2 → ℝ,
      margEdfY (fun i _ => ω i 1) Finset.univ y ω - y
        = (n : ℝ)⁻¹ * ∑ i,
            ((fun a : Fin 2 → ℝ => (if a 1 ≤ y then (1 : ℝ) else 0) - y) (ω i)) :=
    fun ω => margEdfY_sub_eq hn ω y
  simp only [hfun]
  exact integral_sq_mean_sub (p12Y_meas y)
    (fun a => by by_cases h : a 1 ≤ y <;> simp [h]) (p12Y_mem_Icc y)
    (integral_p12Y hy) hn

/-- The four-term Cauchy–Schwarz bound. -/
theorem sq_four_le (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- Two numbers in `[0,1]` differ by at most `1`. -/
theorem abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |a - b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem measurable_jointEdf_fixed {n : ℕ} (x y : ℝ) :
    Measurable (fun ω : Fin n → Fin 2 → ℝ =>
      jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω) := by
  have hfun : (fun ω : Fin n → Fin 2 → ℝ =>
      jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω)
      = fun ω => (n : ℝ)⁻¹ * ∑ i, p12J x y (ω i) := by
    funext ω
    simp only [jointEdf, p12J, Finset.card_univ, Fintype.card_fin]
  rw [hfun]
  exact measurable_const.mul (Finset.univ.measurable_sum (fun i _ =>
    (p12J_meas x y).comp (measurable_pi_apply i)))

theorem measurable_margEdfX_fixed {n : ℕ} (x : ℝ) :
    Measurable (fun ω : Fin n → Fin 2 → ℝ =>
      margEdfX (fun i _ => ω i 0) Finset.univ x ω) := by
  have hfun : (fun ω : Fin n → Fin 2 → ℝ => margEdfX (fun i _ => ω i 0) Finset.univ x ω)
      = fun ω => (n : ℝ)⁻¹ * ∑ i, (if ω i 0 ≤ x then (1 : ℝ) else 0) := by
    funext ω
    simp only [margEdfX, Finset.card_univ, Fintype.card_fin]
  rw [hfun]
  exact measurable_const.mul (Finset.univ.measurable_sum (fun i _ =>
    (p12X_meas x).comp (measurable_pi_apply i)))

theorem measurable_margEdfY_fixed {n : ℕ} (y : ℝ) :
    Measurable (fun ω : Fin n → Fin 2 → ℝ =>
      margEdfY (fun i _ => ω i 1) Finset.univ y ω) := by
  have hfun : (fun ω : Fin n → Fin 2 → ℝ => margEdfY (fun i _ => ω i 1) Finset.univ y ω)
      = fun ω => (n : ℝ)⁻¹ * ∑ i, (if ω i 1 ≤ y then (1 : ℝ) else 0) := by
    funext ω
    simp only [margEdfY, Finset.card_univ, Fintype.card_fin]
  rw [hfun]
  exact measurable_const.mul (Finset.univ.measurable_sum (fun i _ =>
    (p12Y_meas y).comp (measurable_pi_apply i)))

/-! ## 14. The three centred EDF fluctuations as top-level functions -/

/-- The centred joint-EDF fluctuation `jointEdf(x,y) − xy`. -/
noncomputable def p12Aj (n : ℕ) (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω - x * y

/-- The centred `X`-marginal EDF fluctuation `margEdfX(x) − x`. -/
noncomputable def p12Bj (n : ℕ) (ω : Fin n → Fin 2 → ℝ) (x : ℝ) : ℝ :=
  margEdfX (fun i _ => ω i 0) Finset.univ x ω - x

/-- The centred `Y`-marginal EDF fluctuation `margEdfY(y) − y`. -/
noncomputable def p12Cj (n : ℕ) (ω : Fin n → Fin 2 → ℝ) (y : ℝ) : ℝ :=
  margEdfY (fun i _ => ω i 1) Finset.univ y ω - y

/-- **The exact decomposition of the discrepancy**: `D_n = A − x·C − y·B − B·C`. -/
theorem p12EmpDisc_eq_ABC {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    p12EmpDisc n ω x y
      = p12Aj n ω x y - x * p12Cj n ω y - y * p12Bj n ω x
        - p12Bj n ω x * p12Cj n ω y := by
  unfold p12EmpDisc p12Aj p12Bj p12Cj
  ring

theorem abs_p12Aj_le_one {n : ℕ} (ω : Fin n → Fin 2 → ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |p12Aj n ω x y| ≤ 1 := by
  have hxy : x * y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2, hx.1, hy.1]⟩
  have h := abs_sub_le_one_of_mem_Icc (jointEdf_mem_Icc ω x y) hxy
  simpa only [p12Aj] using h

theorem abs_p12Bj_le_one {n : ℕ} (ω : Fin n → Fin 2 → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : |p12Bj n ω x| ≤ 1 := by
  have h := abs_sub_le_one_of_mem_Icc (margEdfX_mem_Icc ω x) hx
  simpa only [p12Bj] using h

theorem abs_p12Cj_le_one {n : ℕ} (ω : Fin n → Fin 2 → ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : |p12Cj n ω y| ≤ 1 := by
  have h := abs_sub_le_one_of_mem_Icc (margEdfY_mem_Icc ω y) hy
  simpa only [p12Cj] using h

theorem measurable_p12Aj (n : ℕ) (x y : ℝ) : Measurable (fun ω => p12Aj n ω x y) :=
  (measurable_jointEdf_fixed x y).sub_const _

theorem measurable_p12Bj (n : ℕ) (x : ℝ) : Measurable (fun ω => p12Bj n ω x) :=
  (measurable_margEdfX_fixed x).sub_const _

theorem measurable_p12Cj (n : ℕ) (y : ℝ) : Measurable (fun ω => p12Cj n ω y) :=
  (measurable_margEdfY_fixed y).sub_const _

theorem integral_p12Aj_sq {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (p12Aj n ω x y) ^ 2 ∂(cvmSampleMeasure 2 n) = (x * y - (x * y) ^ 2) / n := by
  have h := integral_jointEdf_sub_sq hn hx hy
  simpa only [p12Aj] using h

theorem integral_p12Bj_sq {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (p12Bj n ω x) ^ 2 ∂(cvmSampleMeasure 2 n) = (x - x ^ 2) / n := by
  have h := integral_margEdfX_sub_sq hn hx
  simpa only [p12Bj] using h

theorem integral_p12Cj_sq {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (p12Cj n ω y) ^ 2 ∂(cvmSampleMeasure 2 n) = (y - y ^ 2) / n := by
  have h := integral_margEdfY_sub_sq hn hy
  simpa only [p12Cj] using h

private lemma integrable_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

/-- **The pointwise second moment of the discrepancy**: `E[D_n(x,y)²] ≤ 4/n`, uniformly on
`[0,1]²`.

`D_n = A − x·C − y·B − B·C`, so `D_n² ≤ 4(A² + C² + 2B²)` (four-term Cauchy–Schwarz, using
`|x|,|y|,|C| ≤ 1`), and `∫A² = (xy−(xy)²)/n`, `∫B² = (x−x²)/n`, `∫C² = (y−y²)/n` with each
numerator at most `1/4`. **No cross terms are needed.** -/
theorem p12EmpDisc_sq_integral_le {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω : Fin n → Fin 2 → ℝ, (p12EmpDisc n ω x y) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ 4 / (n : ℝ) := by
  set μ := cvmSampleMeasure 2 n
  have hxc : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hyc : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have hpt : ∀ ω : Fin n → Fin 2 → ℝ, (p12EmpDisc n ω x y) ^ 2
      ≤ 4 * ((p12Aj n ω x y) ^ 2 + (p12Cj n ω y) ^ 2 + 2 * (p12Bj n ω x) ^ 2) := by
    intro ω
    have ha := abs_p12Aj_le_one ω hx hy
    have hb := abs_p12Bj_le_one ω hx
    have hc := abs_p12Cj_le_one ω hy
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hxc]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hyc]
    have hcs := sq_four_le (p12Aj n ω x y) (-(x * p12Cj n ω y)) (-(y * p12Bj n ω x))
      (-(p12Bj n ω x * p12Cj n ω y))
    have e1 : (-(x * p12Cj n ω y)) ^ 2 = x ^ 2 * (p12Cj n ω y) ^ 2 := by ring
    have e2 : (-(y * p12Bj n ω x)) ^ 2 = y ^ 2 * (p12Bj n ω x) ^ 2 := by ring
    have e3 : (-(p12Bj n ω x * p12Cj n ω y)) ^ 2
        = (p12Bj n ω x) ^ 2 * (p12Cj n ω y) ^ 2 := by ring
    rw [e1, e2, e3] at hcs
    have g1 : x ^ 2 * (p12Cj n ω y) ^ 2 ≤ (p12Cj n ω y) ^ 2 := by nlinarith [sq_nonneg (p12Cj n ω y)]
    have g2 : y ^ 2 * (p12Bj n ω x) ^ 2 ≤ (p12Bj n ω x) ^ 2 := by nlinarith [sq_nonneg (p12Bj n ω x)]
    have hC2 : (p12Cj n ω y) ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp hc, abs_nonneg (p12Cj n ω y), sq_abs (p12Cj n ω y)]
    have g3 : (p12Bj n ω x) ^ 2 * (p12Cj n ω y) ^ 2 ≤ (p12Bj n ω x) ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hC2
    have e4 : (p12Aj n ω x y + -(x * p12Cj n ω y) + -(y * p12Bj n ω x)
        + -(p12Bj n ω x * p12Cj n ω y)) ^ 2
        = (p12EmpDisc n ω x y) ^ 2 := by
      rw [p12EmpDisc_eq_ABC]; ring
    rw [e4] at hcs
    nlinarith [hcs, g1, g2, g3]
  have hAint : Integrable (fun ω : Fin n → Fin 2 → ℝ => (p12Aj n ω x y) ^ 2) μ := by
    apply Integrable.of_bound ((measurable_p12Aj n x y).pow_const 2).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_p12Aj_le_one ω hx hy, abs_nonneg (p12Aj n ω x y), sq_abs (p12Aj n ω x y)]
  have hBint : Integrable (fun ω : Fin n → Fin 2 → ℝ => (p12Bj n ω x) ^ 2) μ := by
    apply Integrable.of_bound ((measurable_p12Bj n x).pow_const 2).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_p12Bj_le_one ω hx, abs_nonneg (p12Bj n ω x), sq_abs (p12Bj n ω x)]
  have hCint : Integrable (fun ω : Fin n → Fin 2 → ℝ => (p12Cj n ω y) ^ 2) μ := by
    apply Integrable.of_bound ((measurable_p12Cj n y).pow_const 2).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_p12Cj_le_one ω hy, abs_nonneg (p12Cj n ω y), sq_abs (p12Cj n ω y)]
  have hmeasD : Measurable (fun ω : Fin n → Fin 2 → ℝ => p12EmpDisc n ω x y) := by
    have e : (fun ω : Fin n → Fin 2 → ℝ => p12EmpDisc n ω x y)
        = fun ω => p12Aj n ω x y - x * p12Cj n ω y - y * p12Bj n ω x
          - p12Bj n ω x * p12Cj n ω y := by
      funext ω; exact p12EmpDisc_eq_ABC ω x y
    rw [e]
    exact (((measurable_p12Aj n x y).sub ((measurable_const).mul (measurable_p12Cj n y))).sub
      ((measurable_const).mul (measurable_p12Bj n x))).sub
      ((measurable_p12Bj n x).mul (measurable_p12Cj n y))
  have hDint : Integrable (fun ω : Fin n → Fin 2 → ℝ => (p12EmpDisc n ω x y) ^ 2) μ := by
    apply Integrable.of_bound (hmeasD.pow_const 2).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_p12EmpDisc_le_one ω x y, abs_nonneg (p12EmpDisc n ω x y),
      sq_abs (p12EmpDisc n ω x y)]
  have hsumint : Integrable (fun ω : Fin n → Fin 2 → ℝ =>
      (p12Aj n ω x y) ^ 2 + (p12Cj n ω y) ^ 2 + 2 * (p12Bj n ω x) ^ 2) μ :=
    integrable_add_fun (integrable_add_fun hAint hCint) (hBint.const_mul 2)
  have hsplit : ∫ ω : Fin n → Fin 2 → ℝ,
        ((p12Aj n ω x y) ^ 2 + (p12Cj n ω y) ^ 2 + 2 * (p12Bj n ω x) ^ 2) ∂μ
      = (∫ ω, (p12Aj n ω x y) ^ 2 ∂μ) + (∫ ω, (p12Cj n ω y) ^ 2 ∂μ)
        + 2 * (∫ ω, (p12Bj n ω x) ^ 2 ∂μ) := by
    calc ∫ ω : Fin n → Fin 2 → ℝ,
          ((p12Aj n ω x y) ^ 2 + (p12Cj n ω y) ^ 2 + 2 * (p12Bj n ω x) ^ 2) ∂μ
        = (∫ ω : Fin n → Fin 2 → ℝ, ((p12Aj n ω x y) ^ 2 + (p12Cj n ω y) ^ 2) ∂μ)
          + (∫ ω : Fin n → Fin 2 → ℝ, 2 * (p12Bj n ω x) ^ 2 ∂μ) :=
          integral_add (integrable_add_fun hAint hCint) (hBint.const_mul 2)
      _ = ((∫ ω : Fin n → Fin 2 → ℝ, (p12Aj n ω x y) ^ 2 ∂μ)
            + (∫ ω : Fin n → Fin 2 → ℝ, (p12Cj n ω y) ^ 2 ∂μ))
          + (∫ ω : Fin n → Fin 2 → ℝ, 2 * (p12Bj n ω x) ^ 2 ∂μ) := by
          rw [integral_add hAint hCint]
      _ = ((∫ ω : Fin n → Fin 2 → ℝ, (p12Aj n ω x y) ^ 2 ∂μ)
            + (∫ ω : Fin n → Fin 2 → ℝ, (p12Cj n ω y) ^ 2 ∂μ))
          + 2 * (∫ ω : Fin n → Fin 2 → ℝ, (p12Bj n ω x) ^ 2 ∂μ) := by
          rw [integral_const_mul]
  have hAv : ∫ ω, (p12Aj n ω x y) ^ 2 ∂μ = (x * y - (x * y) ^ 2) / n :=
    integral_p12Aj_sq hn hx hy
  have hBv : ∫ ω, (p12Bj n ω x) ^ 2 ∂μ = (x - x ^ 2) / n := integral_p12Bj_sq hn hx
  have hCv : ∫ ω, (p12Cj n ω y) ^ 2 ∂μ = (y - y ^ 2) / n := integral_p12Cj_sq hn hy
  calc ∫ ω : Fin n → Fin 2 → ℝ, (p12EmpDisc n ω x y) ^ 2 ∂μ
      ≤ ∫ ω, 4 * ((p12Aj n ω x y) ^ 2 + (p12Cj n ω y) ^ 2 + 2 * (p12Bj n ω x) ^ 2) ∂μ :=
        integral_mono hDint (hsumint.const_mul 4) hpt
    _ = 4 * ∫ ω, ((p12Aj n ω x y) ^ 2 + (p12Cj n ω y) ^ 2 + 2 * (p12Bj n ω x) ^ 2) ∂μ := by
        rw [integral_const_mul]
    _ = 4 * ((x * y - (x * y) ^ 2) / n + (y - y ^ 2) / n + 2 * ((x - x ^ 2) / n)) := by
        rw [hsplit, hAv, hBv, hCv]
    _ = 4 * (((x * y - (x * y) ^ 2) + (y - y ^ 2) + 2 * (x - x ^ 2)) / n) := by
        field_simp
    _ ≤ 4 * ((1 / 4 + 1 / 4 + 2 * (1 / 4)) / n) := by
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h1 : x * y - (x * y) ^ 2 ≤ 1 / 4 := by
          have h0 : 0 ≤ x * y := by nlinarith [hx.1, hy.1]
          have h2 : x * y ≤ 1 := by nlinarith [hx.2, hy.2, hx.1, hy.1]
          nlinarith [h0, h2, sq_nonneg (x * y - 1 / 2)]
        have h3 : x - x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2, sq_nonneg (x - 1 / 2)]
        have h4 : y - y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2, sq_nonneg (y - 1 / 2)]
        have h5 : (0 : ℝ) ≤ x * y - (x * y) ^ 2 := by
          have h0 : 0 ≤ x * y := by nlinarith [hx.1, hy.1]
          have h2 : x * y ≤ 1 := by nlinarith [hx.2, hy.2, hx.1, hy.1]
          nlinarith
        have h6 : (0 : ℝ) ≤ x - x ^ 2 := by nlinarith [hx.1, hx.2]
        have h7 : (0 : ℝ) ≤ y - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hkey : ((x * y - (x * y) ^ 2) + (y - y ^ 2) + 2 * (x - x ^ 2)) / n
            ≤ (1 / 4 + 1 / 4 + 2 * (1 / 4)) / n := by
          apply div_le_div_of_nonneg_right _ hnR.le
          linarith
        linarith
    _ = 4 / (n : ℝ) := by
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        field_simp
        norm_num

/-- **The population statistic's mean**: `E[p12StatPop n] ≤ 4/n`.

**Correction to the proposed route**: a pointwise-in-`ω` bound `p12StatPop n ω ≤ 4/n` is
**false** (`p12StatPop` is `Θ_P(1/n)` but fluctuates), so `integral_mono` in `ω` cannot be
applied directly. What is true is the pointwise-in-`j` bound
`∫_ω D_n(j.pt;ω)² ≤ 4/n`, and the two must be exchanged: Fubini is required. -/
theorem p12StatPop_integral_le {n : ℕ} (hn : 0 < n) :
    ∫ ω, p12StatPop n ω ∂(cvmSampleMeasure 2 n) ≤ 4 / (n : ℝ) := by
  have hcongr : ∫ ω, p12StatPop n ω ∂(cvmSampleMeasure 2 n)
      = ∫ ω, ∫ j, (p12EmpDisc n ω (j.pt 0) (j.pt 1)) ^ 2 ∂(cvmIndexMeasure 2)
          ∂(cvmSampleMeasure 2 n) := by
    refine integral_congr_ae ?_
    filter_upwards with ω
    simpa only [CvMIndex.pt] using p12StatPop_eq_integral_p12EmpDisc ω
  rw [hcongr]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- joint measurability in the order (sample, index)
  have hjoint : StronglyMeasurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      (p12EmpDisc n p.1 (p.2.pt 0) (p.2.pt 1)) ^ 2) :=
    (((measurable_p12EmpDisc_uncurry (n := n)).comp measurable_swap).pow_const 2).stronglyMeasurable
  have hfub : Integrable (Function.uncurry (fun (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) =>
      (p12EmpDisc n ω (j.pt 0) (j.pt 1)) ^ 2))
      ((cvmSampleMeasure 2 n).prod (cvmIndexMeasure 2)) := by
    apply Integrable.of_bound hjoint.aestronglyMeasurable 1
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_p12EmpDisc_le_one p.1 (p.2.pt 0) (p.2.pt 1),
      abs_nonneg (p12EmpDisc n p.1 (p.2.pt 0) (p.2.pt 1)),
      sq_abs (p12EmpDisc n p.1 (p.2.pt 0) (p.2.pt 1))]
  have hjm : AEStronglyMeasurable (fun j : CvMIndex 2 =>
      ∫ ω, (p12EmpDisc n ω (j.pt 0) (j.pt 1)) ^ 2 ∂(cvmSampleMeasure 2 n))
      (cvmIndexMeasure 2) :=
    (hjoint.integral_prod_left' (μ := cvmSampleMeasure 2 n)).aestronglyMeasurable
  have hbdd : ∀ j : CvMIndex 2,
      ∫ ω, (p12EmpDisc n ω (j.pt 0) (j.pt 1)) ^ 2 ∂(cvmSampleMeasure 2 n) ≤ 4 / (n : ℝ) :=
    fun j => p12EmpDisc_sq_integral_le hn (CvMIndex.pt_mem j 0) (CvMIndex.pt_mem j 1)
  have hint : Integrable (fun j : CvMIndex 2 =>
      ∫ ω, (p12EmpDisc n ω (j.pt 0) (j.pt 1)) ^ 2 ∂(cvmSampleMeasure 2 n))
      (cvmIndexMeasure 2) := by
    apply Integrable.of_bound hjm (4 / (n : ℝ))
    filter_upwards with j
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun ω => sq_nonneg _))]
    exact hbdd j
  calc ∫ ω, ∫ j, (p12EmpDisc n ω (j.pt 0) (j.pt 1)) ^ 2 ∂(cvmIndexMeasure 2)
        ∂(cvmSampleMeasure 2 n)
      = ∫ j, ∫ ω, (p12EmpDisc n ω (j.pt 0) (j.pt 1)) ^ 2 ∂(cvmSampleMeasure 2 n)
          ∂(cvmIndexMeasure 2) :=
        integral_integral_swap hfub
    _ ≤ ∫ _j : CvMIndex 2, (4 / (n : ℝ)) ∂(cvmIndexMeasure 2) := by
        apply integral_mono hint (integrable_const _)
        exact hbdd
    _ = 4 / (n : ℝ) := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-! ## 16. The iid fourth moment: Rosenthal `p = 4`, via Efron–Stein on the square

For a centred bounded `η` on `cvmP 2` and `X = (Σᵢ η(ωᵢ))²`:

`X − E^{(i)}X = 2·Sᵢ·ηᵢ + ηᵢ² − μ₂` (`Sᵢ = Σ_{j≠i} ηⱼ`), and `E[Sᵢ²] = (n−1)μ₂`, so
`E[(X − E^{(i)}X)²] ≤ 60n + 12`; Efron–Stein gives `Var(X) ≤ 60n² + 12n`, and
`E[X²] = Var(X) + (EX)² ≤ 61n² + 12n`. -/

variable {η : (Fin 2 → ℝ) → ℝ}

theorem integrable_eta_of_bounded (hη : Measurable η) (hb : ∀ a, |η a| ≤ 1) :
    Integrable η (cvmP 2) := by
  apply Integrable.of_bound hη.aestronglyMeasurable 1
  filter_upwards with a
  rw [Real.norm_eq_abs]
  exact hb a

theorem integrable_eta_sq_of_bounded (hη : Measurable η) (hb : ∀ a, |η a| ≤ 1) :
    Integrable (fun a => (η a) ^ 2) (cvmP 2) := by
  apply Integrable.of_bound (hη.pow_const 2).aestronglyMeasurable 1
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [hb a, abs_nonneg (η a), sq_abs (η a)]

/-- **The one-coordinate Gaussian shift**: `∫ (S + η(y))² dP = S² + ∫η²` for centred `η`. -/
theorem integral_sq_add_shift (hη : Measurable η) (hb : ∀ a, |η a| ≤ 1)
    (hmean : ∫ a, η a ∂(cvmP 2) = 0) (S : ℝ) :
    ∫ y, (S + η y) ^ 2 ∂(cvmP 2) = S ^ 2 + ∫ y, (η y) ^ 2 ∂(cvmP 2) := by
  have hηi := integrable_eta_of_bounded hη hb
  have hη2i := integrable_eta_sq_of_bounded hη hb
  have huniv : (cvmP 2).real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  have h1 : ∀ y, (S + η y) ^ 2 = S ^ 2 + 2 * S * η y + (η y) ^ 2 := by
    intro y; ring
  simp only [h1]
  have hs1 : ∫ y, (S ^ 2 + 2 * S * η y + (η y) ^ 2) ∂(cvmP 2)
      = (∫ y, (S ^ 2 + 2 * S * η y) ∂(cvmP 2)) + ∫ y, (η y) ^ 2 ∂(cvmP 2) :=
    integral_add ((integrable_const _).add (hηi.const_mul (2 * S))) hη2i
  have hs2 : ∫ y, (S ^ 2 + 2 * S * η y) ∂(cvmP 2)
      = (∫ _y : Fin 2 → ℝ, S ^ 2 ∂(cvmP 2)) + ∫ y, 2 * S * η y ∂(cvmP 2) :=
    integral_add (integrable_const _) (hηi.const_mul (2 * S))
  rw [hs1, hs2, integral_const, huniv, one_smul, integral_const_mul, hmean, mul_zero,
    add_zero]

/-- **Second moment of a centred iid sum over a finite index set**:
`∫ (Σ_{i∈s} η(ωᵢ))² = |s|·∫η²`. -/
theorem integral_sq_sum_finset {n : ℕ} (hη : Measurable η) (hb : ∀ a, |η a| ≤ 1)
    (hmean : ∫ a, η a ∂(cvmP 2) = 0) (s : Finset (Fin n)) :
    ∫ ω : Fin n → Fin 2 → ℝ, (∑ i ∈ s, η (ω i)) ^ 2 ∂(cvmSampleMeasure 2 n)
      = (s.card : ℝ) * ∫ a, (η a) ^ 2 ∂(cvmP 2) := by
  have hmeas_i : ∀ i : Fin n, Measurable (fun ω : Fin n → Fin 2 → ℝ => η (ω i)) :=
    fun i => hη.comp (measurable_pi_apply i)
  have hmem_i : ∀ i : Fin n,
      MemLp (fun ω : Fin n → Fin 2 → ℝ => η (ω i)) 2 (cvmSampleMeasure 2 n) := by
    intro i
    apply MemLp.of_bound (hmeas_i i).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact hb (ω i)
  have hmean_i : ∀ i : Fin n, ∫ ω, η (ω i) ∂(cvmSampleMeasure 2 n) = 0 := by
    intro i
    rw [cvmSampleMeasure, integral_comp_eval (μ := fun _ : Fin n => cvmP 2) (i := i)
      (f := η) hη.aestronglyMeasurable, hmean]
  have hindep : iIndepFun (fun i (ω : Fin n → Fin 2 → ℝ) => η (ω i))
      (cvmSampleMeasure 2 n) :=
    iIndepFun_pi (μ := fun _ : Fin n => cvmP 2) (X := fun _ : Fin n => η)
      (fun _ => hη.aemeasurable)
  have hvar_sum := IndepFun.variance_sum (μ := cvmSampleMeasure 2 n)
    (X := fun i (ω : Fin n → Fin 2 → ℝ) => η (ω i)) (s := s)
    (fun i _ => hmem_i i) (fun i _ j _ hij => hindep.indepFun hij)
  have hvar_sum' : Var[fun ω : Fin n → Fin 2 → ℝ => ∑ i ∈ s, η (ω i);
        cvmSampleMeasure 2 n]
      = ∑ i ∈ s, Var[fun ω : Fin n → Fin 2 → ℝ => η (ω i); cvmSampleMeasure 2 n] := by
    have hfun_eq : (fun ω : Fin n → Fin 2 → ℝ => ∑ i ∈ s, η (ω i))
        = ∑ i ∈ s, (fun ω : Fin n → Fin 2 → ℝ => η (ω i)) := by
      funext ω
      rw [Finset.sum_apply]
    rw [hfun_eq]
    exact hvar_sum
  have hsum_mean : ∫ ω : Fin n → Fin 2 → ℝ, ∑ i ∈ s, η (ω i)
      ∂(cvmSampleMeasure 2 n) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hmem_i i).integrable (by norm_num))]
    exact Finset.sum_eq_zero (fun i _ => hmean_i i)
  have hmem_sum : MemLp (fun ω : Fin n → Fin 2 → ℝ => ∑ i ∈ s, η (ω i)) 2
      (cvmSampleMeasure 2 n) :=
    memLp_finsetSum _ (fun i _ => hmem_i i)
  have hsq : ∫ ω : Fin n → Fin 2 → ℝ, (∑ i ∈ s, η (ω i)) ^ 2
        ∂(cvmSampleMeasure 2 n)
      = Var[fun ω : Fin n → Fin 2 → ℝ => ∑ i ∈ s, η (ω i); cvmSampleMeasure 2 n] := by
    rw [variance_eq_sub hmem_sum, hsum_mean]
    simp only [Pi.pow_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
  have hvar_each : ∀ i : Fin n,
      Var[fun ω : Fin n → Fin 2 → ℝ => η (ω i); cvmSampleMeasure 2 n]
        = ∫ a, (η a) ^ 2 ∂(cvmP 2) := by
    intro i
    have h1 := variance_eq_sub (hmem_i i)
    rw [hmean_i i] at h1
    simp only [Pi.pow_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at h1
    rw [h1, cvmSampleMeasure]
    exact integral_comp_eval (μ := fun _ : Fin n => cvmP 2) (i := i)
      (f := fun a => (η a) ^ 2) ((hη.pow_const 2).aestronglyMeasurable)
  rw [hsq, hvar_sum']
  simp only [hvar_each]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The elementary bound `|t| ≤ 1 + t²`. -/
theorem abs_le_one_add_sq (t : ℝ) : |t| ≤ 1 + t ^ 2 := by
  rcases lt_or_ge t 0 with h | h
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (t + 1)]
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (t - 1)]

/-- **The conditional expectation of the squared sum**: with all coordinates but `i` fixed,
`E^{(i)}[(Ση)²] = (Σ_{j≠i}ηⱼ)² + μ₂`. -/
theorem condExpExceptCoord_sq_sum {n : ℕ} (hη : Measurable η) (hb : ∀ a, |η a| ≤ 1)
    (hmean : ∫ a, η a ∂(cvmP 2) = 0) (i : Fin n) (x : Fin n → Fin 2 → ℝ) :
    condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i
        (fun ω : Fin n → Fin 2 → ℝ => (∑ j, η (ω j)) ^ 2) x
      = (∑ j ∈ Finset.univ.erase i, η (x j)) ^ 2 + ∫ a, (η a) ^ 2 ∂(cvmP 2) := by
  unfold condExpExceptCoord
  have hsplit : ∀ y : Fin 2 → ℝ,
      (∑ j, η ((Function.update x i y) j))
        = (∑ j ∈ Finset.univ.erase i, η (x j)) + η y := by
    intro y
    rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun j => η ((Function.update x i y) j)) (Finset.mem_univ i)]
    rw [Function.update_self]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by
      rw [Finset.mem_erase] at hj
      rw [Function.update_of_ne hj.1 y x])
  simp only [hsplit]
  exact integral_sq_add_shift hη hb hmean _

/-- The squared centred sum `X = (Σᵢ η(ωᵢ))²`, as a top-level function. -/
noncomputable def p12SumSq (n : ℕ) (η : (Fin 2 → ℝ) → ℝ) (ω : Fin n → Fin 2 → ℝ) : ℝ :=
  (∑ i, η (ω i)) ^ 2

theorem measurable_p12SumSq {n : ℕ} {η : (Fin 2 → ℝ) → ℝ} (hη : Measurable η) :
    Measurable (p12SumSq n η) :=
  (Finset.univ.measurable_sum (fun i _ => hη.comp (measurable_pi_apply i))).pow_const 2

theorem p12SumSq_bounded {n : ℕ} {η : (Fin 2 → ℝ) → ℝ} (hb : ∀ a, |η a| ≤ 1)
    (ω : Fin n → Fin 2 → ℝ) : |p12SumSq n η ω| ≤ (n : ℝ) ^ 2 := by
  unfold p12SumSq
  have h1 : |∑ i, η (ω i)| ≤ (n : ℝ) := by
    calc |∑ i, η (ω i)| ≤ ∑ i, |η (ω i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hb (ω i))
      _ = (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [h1, abs_nonneg (∑ i, η (ω i)), sq_abs (∑ i, η (ω i))]

/-- **The iid fourth moment (Rosenthal `p = 4`)**: for centred `|η| ≤ 1`,
`E[(Σᵢ η(ωᵢ))⁴] ≤ 9n² + 5n`. -/
theorem integral_sum_pow_four_le {n : ℕ} {η : (Fin 2 → ℝ) → ℝ} (hη : Measurable η)
    (hb : ∀ a, |η a| ≤ 1) (hmean : ∫ a, η a ∂(cvmP 2) = 0) (hn : 0 < n) :
    ∫ ω : Fin n → Fin 2 → ℝ, (∑ i, η (ω i)) ^ 4 ∂(cvmSampleMeasure 2 n)
      ≤ 9 * (n : ℝ) ^ 2 + 5 * (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hμ2nn : 0 ≤ ∫ a, (η a) ^ 2 ∂(cvmP 2) := integral_nonneg (fun a => sq_nonneg _)
  have hη2i := integrable_eta_sq_of_bounded hη hb
  have hμ2le : ∫ a, (η a) ^ 2 ∂(cvmP 2) ≤ 1 := by
    calc ∫ a, (η a) ^ 2 ∂(cvmP 2) ≤ ∫ _a : Fin 2 → ℝ, (1 : ℝ) ∂(cvmP 2) := by
          apply integral_mono hη2i (integrable_const _)
          intro a
          nlinarith [hb a, abs_nonneg (η a), sq_abs (η a)]
      _ = 1 := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hXmeas : Measurable (p12SumSq n η) := measurable_p12SumSq hη
  have hXm : MemLp (p12SumSq n η) 2 (cvmSampleMeasure 2 n) := by
    apply MemLp.of_bound hXmeas.aestronglyMeasurable ((n : ℝ) ^ 2)
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact p12SumSq_bounded hb ω
  have hEX : ∫ ω, p12SumSq n η ω ∂(Measure.pi (fun _ : Fin n => cvmP 2))
      = (n : ℝ) * ∫ a, (η a) ^ 2 ∂(cvmP 2) := by
    have h := integral_sq_sum_finset (n := n) hη hb hmean (Finset.univ : Finset (Fin n))
    have h' : ∫ ω, (∑ i, η (ω i)) ^ 2 ∂(Measure.pi (fun _ : Fin n => cvmP 2))
        = (n : ℝ) * ∫ a, (η a) ^ 2 ∂(cvmP 2) := by
      simpa [cvmSampleMeasure, Finset.card_univ, Fintype.card_fin] using h
    exact h'
  -- measurability of the conditional expectation
  have hcf_meas : ∀ i : Fin n, Measurable (fun x : Fin n → Fin 2 → ℝ =>
      condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) x) := by
    intro i
    have hfun : (fun x : Fin n → Fin 2 → ℝ =>
        condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) x)
        = fun x => ∫ y : Fin 2 → ℝ, p12SumSq n η (Function.update x i y) ∂(cvmP 2) := rfl
    rw [hfun]
    have huncurry : Measurable (Function.uncurry (fun (x : Fin n → Fin 2 → ℝ) (y : Fin 2 → ℝ) =>
        p12SumSq n η (Function.update x i y))) :=
      hXmeas.comp (measurable_update' (a := i))
    exact (huncurry.stronglyMeasurable.integral_prod_right (ν := cvmP 2)).measurable
  -- the per-coordinate Efron–Stein summands
  have hterm : ∀ i : Fin n,
      ∫ ω, (p12SumSq n η ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω) ^ 2
        ∂(cvmSampleMeasure 2 n) ≤ 8 * (n : ℝ) + 5 := by
    intro i
    have hS2 : ∫ ω, (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2
        ∂(cvmSampleMeasure 2 n) = ((n : ℝ) - 1) * ∫ a, (η a) ^ 2 ∂(cvmP 2) := by
      rw [integral_sq_sum_finset (n := n) hη hb hmean (Finset.univ.erase i),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
    have hS2le : ∫ ω, (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2
        ∂(cvmSampleMeasure 2 n) ≤ (n : ℝ) := by
      rw [hS2]
      nlinarith [hμ2le, hμ2nn, hnR]
    have hSs : ∀ ω : Fin n → Fin 2 → ℝ,
        (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      intro ω
      have h1 : |∑ j ∈ Finset.univ.erase i, η (ω j)| ≤ (n : ℝ) := by
        calc |∑ j ∈ Finset.univ.erase i, η (ω j)|
            ≤ ∑ j ∈ Finset.univ.erase i, |η (ω j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hb (ω j))
          _ = ((Finset.univ.erase i).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (n : ℝ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]
              exact_mod_cast Nat.sub_le n 1
      nlinarith [h1, abs_nonneg (∑ j ∈ Finset.univ.erase i, η (ω j)),
        sq_abs (∑ j ∈ Finset.univ.erase i, η (ω j))]
    have hcond : ∀ ω, condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω
        = (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2 + ∫ a, (η a) ^ 2 ∂(cvmP 2) := by
      intro ω
      exact condExpExceptCoord_sq_sum (n := n) hη hb hmean i ω
    have hXS : ∀ ω, p12SumSq n η ω
        = ((∑ j ∈ Finset.univ.erase i, η (ω j)) + η (ω i)) ^ 2 := by
      intro ω
      unfold p12SumSq
      congr 1
      rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin n))
        (fun j => η (ω j)) (Finset.mem_univ i)]
    have hpt : ∀ ω : Fin n → Fin 2 → ℝ,
        (p12SumSq n η ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω) ^ 2
          ≤ 8 * (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2 + 5 := by
      intro ω
      rw [hcond ω, hXS ω]
      have heta : |η (ω i)| ≤ 1 := hb (ω i)
      have heta2nn : 0 ≤ (η (ω i)) ^ 2 := sq_nonneg _
      have heta2 : (η (ω i)) ^ 2 ≤ 1 := by
        nlinarith [abs_le.mp heta, abs_nonneg (η (ω i)), sq_abs (η (ω i))]
      have hd : |(η (ω i)) ^ 2 - ∫ a, (η a) ^ 2 ∂(cvmP 2)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hd2 : ((η (ω i)) ^ 2 - ∫ a, (η a) ^ 2 ∂(cvmP 2)) ^ 2 ≤ 1 := by
        nlinarith [hd, abs_nonneg ((η (ω i)) ^ 2 - ∫ a, (η a) ^ 2 ∂(cvmP 2)),
          sq_abs ((η (ω i)) ^ 2 - ∫ a, (η a) ^ 2 ∂(cvmP 2))]
      have hexp : ((∑ j ∈ Finset.univ.erase i, η (ω j)) + η (ω i)) ^ 2
            - ((∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2 + ∫ a, (η a) ^ 2 ∂(cvmP 2))
          = 2 * (∑ j ∈ Finset.univ.erase i, η (ω j)) * η (ω i)
            + ((η (ω i)) ^ 2 - ∫ a, (η a) ^ 2 ∂(cvmP 2)) := by ring
      rw [hexp]
      have h1 : (2 * (∑ j ∈ Finset.univ.erase i, η (ω j)) * η (ω i)) ^ 2
          ≤ 4 * (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2 := by
        nlinarith [heta2, sq_nonneg (∑ j ∈ Finset.univ.erase i, η (ω j))]
      have h3 : 2 * (2 * (∑ j ∈ Finset.univ.erase i, η (ω j)) * η (ω i))
            * ((η (ω i)) ^ 2 - ∫ a, (η a) ^ 2 ∂(cvmP 2))
          ≤ (2 * (∑ j ∈ Finset.univ.erase i, η (ω j)) * η (ω i)) ^ 2
            + ((η (ω i)) ^ 2 - ∫ a, (η a) ^ 2 ∂(cvmP 2)) ^ 2 := by
        nlinarith [sq_nonneg (2 * (∑ j ∈ Finset.univ.erase i, η (ω j)) * η (ω i)
          - ((η (ω i)) ^ 2 - ∫ a, (η a) ^ 2 ∂(cvmP 2)))]
      nlinarith [h1, hd2, h3]
    have hSmeas : Measurable (fun ω : Fin n → Fin 2 → ℝ =>
        (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2) :=
      (Finset.measurable_sum _ (fun j _ => hη.comp (measurable_pi_apply j))).pow_const 2
    have hupp : Integrable (fun ω : Fin n → Fin 2 → ℝ =>
        8 * (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2 + 5) (cvmSampleMeasure 2 n) := by
      have hm : Measurable (fun ω : Fin n → Fin 2 → ℝ =>
          8 * (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2 + 5) :=
        (hSmeas.const_mul 8).add_const 5
      apply Integrable.of_bound hm.aestronglyMeasurable (8 * (n : ℝ) ^ 2 + 5)
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [hSs ω]
    have hlow : Integrable (fun ω : Fin n → Fin 2 → ℝ =>
        (p12SumSq n η ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω) ^ 2)
        (cvmSampleMeasure 2 n) := by
      have hm : Measurable (fun ω : Fin n → Fin 2 → ℝ =>
          (p12SumSq n η ω
            - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω) ^ 2) :=
        ((hXmeas.sub (hcf_meas i))).pow_const 2
      apply Integrable.of_bound hm.aestronglyMeasurable ((2 * (n : ℝ) ^ 2 + 2) ^ 2)
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hXb := p12SumSq_bounded (n := n) hb ω
      have hcb : |condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω|
          ≤ (n : ℝ) ^ 2 + 1 := by
        rw [hcond ω, abs_le]
        refine ⟨by linarith [hμ2nn, sq_nonneg (∑ j ∈ Finset.univ.erase i, η (ω j)),
            sq_nonneg (n : ℝ)],
          by linarith [hμ2le, hSs ω]⟩
      have hsum : |p12SumSq n η ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω|
          ≤ 2 * (n : ℝ) ^ 2 + 1 := by
        calc |p12SumSq n η ω
              - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω|
            ≤ |p12SumSq n η ω|
              + |condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω| :=
              abs_sub _ _
          _ ≤ (n : ℝ) ^ 2 + ((n : ℝ) ^ 2 + 1) := by linarith
          _ = 2 * (n : ℝ) ^ 2 + 1 := by ring
      nlinarith [hsum, abs_nonneg (p12SumSq n η ω
        - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω),
        sq_abs (p12SumSq n η ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω)]
    calc ∫ ω, (p12SumSq n η ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω) ^ 2
          ∂(cvmSampleMeasure 2 n)
        ≤ ∫ ω, (8 * (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2 + 5)
            ∂(cvmSampleMeasure 2 n) := integral_mono hlow hupp hpt
      _ = 8 * (∫ ω, (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2
            ∂(cvmSampleMeasure 2 n)) + 5 := by
          have h8 : Integrable (fun ω : Fin n → Fin 2 → ℝ =>
              8 * (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2) (cvmSampleMeasure 2 n) := by
            apply Integrable.of_bound (hSmeas.const_mul 8).aestronglyMeasurable
              (8 * (n : ℝ) ^ 2)
            filter_upwards with ω
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            nlinarith [hSs ω]
          have h1 : ∫ ω, (8 * (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2 + 5)
                ∂(cvmSampleMeasure 2 n)
              = (∫ ω, 8 * (∑ j ∈ Finset.univ.erase i, η (ω j)) ^ 2
                    ∂(cvmSampleMeasure 2 n))
                + ∫ _ : Fin n → Fin 2 → ℝ, (5 : ℝ) ∂(cvmSampleMeasure 2 n) :=
            integral_add h8 (integrable_const _)
          rw [h1, integral_const_mul, integral_const, Measure.real, measure_univ,
            ENNReal.toReal_one, one_smul]
      _ ≤ 8 * (n : ℝ) + 5 := by nlinarith [hS2le]
  have hef := efronStein (μs := fun _ : Fin n => cvmP 2) (p12SumSq n η) hXm
  have hvarsub : Var[p12SumSq n η; Measure.pi (fun _ : Fin n => cvmP 2)]
      = ∫ ω, (p12SumSq n η ω) ^ 2 ∂(Measure.pi (fun _ : Fin n => cvmP 2))
        - (∫ ω, p12SumSq n η ω ∂(Measure.pi (fun _ : Fin n => cvmP 2))) ^ 2 := by
    rw [variance_eq_sub (μ := Measure.pi (fun _ : Fin n => cvmP 2)) hXm]
    simp only [Pi.pow_apply]
  rw [hvarsub, hEX] at hef
  have hsumle : ∑ i : Fin n, ∫ ω, (p12SumSq n η ω
        - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω) ^ 2
        ∂(Measure.pi (fun _ : Fin n => cvmP 2)) ≤ (n : ℝ) * (8 * (n : ℝ) + 5) := by
    calc ∑ i : Fin n, ∫ ω, (p12SumSq n η ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12SumSq n η) ω) ^ 2
          ∂(Measure.pi (fun _ : Fin n => cvmP 2))
        ≤ ∑ _i : Fin n, (8 * (n : ℝ) + 5) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (n : ℝ) * (8 * (n : ℝ) + 5) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfin : ∫ ω, (p12SumSq n η ω) ^ 2 ∂(Measure.pi (fun _ : Fin n => cvmP 2))
      ≤ 9 * (n : ℝ) ^ 2 + 5 * (n : ℝ) := by
    have hkey : ((n : ℝ) * ∫ a, (η a) ^ 2 ∂(cvmP 2)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) * ∫ a, (η a) ^ 2 ∂(cvmP 2) ≤ (n : ℝ) := by nlinarith [hμ2le, hμ2nn, hnR.le]
      have h0 : 0 ≤ (n : ℝ) * ∫ a, (η a) ^ 2 ∂(cvmP 2) := by positivity
      nlinarith [h1, h0, hnR.le, sq_nonneg ((n : ℝ) * ∫ a, (η a) ^ 2 ∂(cvmP 2))]
    nlinarith [hef, hsumle, hkey, hμ2le, hμ2nn, hnR]
  calc ∫ ω : Fin n → Fin 2 → ℝ, (∑ i, η (ω i)) ^ 4 ∂(cvmSampleMeasure 2 n)
      = ∫ ω, (p12SumSq n η ω) ^ 2 ∂(cvmSampleMeasure 2 n) := by
        congr 1
        funext ω
        unfold p12SumSq
        ring
    _ ≤ 9 * (n : ℝ) ^ 2 + 5 * (n : ℝ) := hfin

/-! ## 17. The projection route: the right-rate isolated statement

Numerically (`numerics_data/p12_vstat_gap_order.py`, `n = 20…320`, exact piecewise-constant
quadrature over the `n × n` order-statistic rectangles):

`n^{3/2}·sd(gap) ≈ 0.068` (constant), i.e. `sd(gap) = Θ(n^{-3/2})`, `Var(gap) = Θ(n^{-3})`,
`E|gap| = Θ(n^{-3/2})`.

So `p12_vStat_sq_goal` (`E[gap²] ≤ C/n³`) is true **with `Var(gap)` of exactly the target order** —
the mean term is negligible. The route that reproduces this rate is the first-order Hoeffding
projection: with `G = D_n²` and `g₁(z) = E[G(Z₁;Z) | Z₁ = z] − E[G]`, one has
`gap = (1/n)Σ_j g₁(Z_j) + R`, and the numerics indicate
`‖g₁‖²_{L²} = Θ(n^{-2})` so that `(1/n)‖g₁‖² = Θ(n^{-3})`.

The per-coordinate Efron–Stein *bound obtainable from the deterministic sensitivity* is
`Θ(n^{-3})` (giving only `Var ≤ Cn^{-2}`), which is why `p12_condVar_input` resisted. The
projection statement below is the correct-rate replacement: it asserts exactly
`Var(gap) ≤ C/n³`, and the whole downstream chain follows from it plus the (still open)
mean statement `p12_gap_mean_input`. -/

/-- **The projection input**: `Var(gap) ≤ C/n³`. This is the correct-rate isolated statement
(the measured order is exactly `n^{-3}`), replacing the per-coordinate `p12_condVar_input`. -/
def p12_projection_input : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    Var[p12AbsGap n; cvmSampleMeasure 2 n] ≤ C / (n : ℝ) ^ 3

/-- **`Var(gap) ≤ C/n³` plus a bound on `(E gap)²` gives the square moment.** -/
theorem p12_vStat_sq_goal_of_projection (h1 : p12_projection_input)
    (h2 : p12_gap_mean_input) : p12_vStat_sq_goal := by
  obtain ⟨C1, hC1, hvar⟩ := h1
  obtain ⟨C2, hC2, hmean⟩ := h2
  refine ⟨C1 + C2, by positivity, fun n hn1 => ?_⟩
  have hvs : Var[p12AbsGap n; cvmSampleMeasure 2 n]
      = ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
        - (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2 := by
    rw [variance_eq_sub (p12AbsGap_memLp n)]
    simp only [Pi.pow_apply]
  have h1n := hvar n hn1
  have h2n := hmean n hn1
  rw [hvs] at h1n
  have : ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ C1 / (n : ℝ) ^ 3 + C2 / (n : ℝ) ^ 3 := by
    linarith [h1n, h2n]
  calc ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ C1 / (n : ℝ) ^ 3 + C2 / (n : ℝ) ^ 3 := this
    _ = (C1 + C2) / (n : ℝ) ^ 3 := by rw [add_div]

/-- **The projection route reaches the paper-level target** (given the mean statement). -/
theorem p12_bkrStat_littleO_of_projection (h1 : p12_projection_input)
    (h2 : p12_gap_mean_input) : p12_bkrStat_littleO_goal :=
  p12_bkrStat_littleO_of_sq_goal (p12_vStat_sq_goal_of_projection h1 h2)

/-! ## 18. The deleted-coordinate embedding `p12Drop` -/

/-- **The order-preserving embedding `Fin (n−1) → Fin n` that skips `k`.** -/
noncomputable def p12Drop (n : ℕ) (k : Fin n) : Fin (n - 1) → Fin n :=
  fun j => if (j : ℕ) < (k : ℕ) then ⟨(j : ℕ), by omega⟩ else ⟨(j : ℕ) + 1, by omega⟩

theorem p12Drop_val {n : ℕ} (k : Fin n) (j : Fin (n - 1)) :
    (p12Drop n k j : ℕ) = if (j : ℕ) < (k : ℕ) then (j : ℕ) else (j : ℕ) + 1 := by
  unfold p12Drop
  split <;> rfl

/-- `p12Drop` never lands on `k`. -/
theorem p12Drop_ne {n : ℕ} (k : Fin n) (j : Fin (n - 1)) : p12Drop n k j ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  rw [p12Drop_val] at hv
  split at hv <;> omega

theorem p12Drop_injective {n : ℕ} (k : Fin n) : Function.Injective (p12Drop n k) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  rw [p12Drop_val, p12Drop_val] at hv
  split at hv <;> split at hv <;> omega

/-- **The image of `p12Drop` is `univ.erase k`.** -/
theorem image_p12Drop {n : ℕ} (k : Fin n) :
    (Finset.univ.image (p12Drop n k)) = Finset.univ.erase k := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_erase.mpr ⟨p12Drop_ne k j, Finset.mem_univ _⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ (p12Drop_injective k), Finset.card_univ,
      Fintype.card_fin]

/-- **Summing over `Fin (n−1)` through `p12Drop` is summing over `univ.erase k`.** -/
theorem sum_p12Drop {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    ∑ j : Fin (n - 1), f (p12Drop n k j) = (∑ i : Fin n, f i) - f k := by
  have hinj : Function.Injective (p12Drop n k) := p12Drop_injective k
  have himg : ∑ i ∈ Finset.univ.image (p12Drop n k), f i
      = ∑ j : Fin (n - 1), f (p12Drop n k j) :=
    Finset.sum_image (fun x _ y _ h => hinj h)
  calc ∑ j : Fin (n - 1), f (p12Drop n k j)
      = ∑ i ∈ Finset.univ.image (p12Drop n k), f i := himg.symm
    _ = ∑ i ∈ Finset.univ.erase k, f i := by rw [image_p12Drop k]
    _ = (∑ i : Fin n, f i) - f k := by
        have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) f (Finset.mem_univ k)
        linarith

/-- **Summing over `Fin (n−1)` through `p12Drop`, with the skipped term put back.** -/
theorem sum_p12Drop_add {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin (n - 1), f (p12Drop n k j)) + f k = ∑ i : Fin n, f i := by
  rw [sum_p12Drop k f]
  ring

/-! ## 19. The signed gap and the corrected order-1 projection

**Two structural observations that change the plan.**

1. **The deletion is not needed.** The order-1 projection is
   `g₁(z) = E[gap | Z_k = z] − E[gap]`, and `E[gap | Z_k = z]` can be written as the
   *replacement* average `∫ x, gap (Function.update x k z) ∂μ`, which is already supported by
   `p12_integral_update_eq_integral`
   (`∫ z, ∫ x, f (update x k z) ∂μ ∂P = ∫ ω, f ω ∂μ`) and `p12_map_update_prod`. No
   `Fin (n−1)` reindexing is required, so `p12_integral_drop` is not on the critical path
   (`p12Drop` and its sum lemmas remain useful for other purposes).
2. **`p12AbsGap` is the wrong object for a projection.** It is `|bkrStat − p12StatPop|`; the
   Hoeffding decomposition applies to the *signed* gap `p12GapS`. The absolute value enters only
   in the Markov step.

**Correction carried over from the previous session (accepted):** the projection must keep all
three terms
`(1/n)E[G(z;(z,Z₂..))] + ((n−1)/n)E[G(Z₂;(z,Z₂..))] − E[ḡ(Z)|Z₁=z]`.
The *replacement* form `∫ x, gap(update x k z) ∂μ − E gap` used below is automatically the full
three-term object, because it averages the whole gap (not just the `k`-th summand) over the
replacement sample. -/

/-- **The signed gap** `bkrStat − p12StatPop`. -/
noncomputable def p12GapS (n : ℕ) (ω : Fin n → Fin 2 → ℝ) : ℝ :=
  bkrStat (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ ω - p12StatPop n ω

theorem p12AbsGap_eq_abs (n : ℕ) (ω : Fin n → Fin 2 → ℝ) : p12AbsGap n ω = |p12GapS n ω| := rfl

theorem measurable_p12GapS (n : ℕ) : Measurable (p12GapS n) :=
  measurable_bkrStat_univ.sub (measurable_p12StatPop n)

theorem p12GapS_bounded (n : ℕ) (ω : Fin n → Fin 2 → ℝ) : |p12GapS n ω| ≤ 17 / 16 :=
  p12AbsGap_le ω

/-- **The order-1 Hoeffding projection of the signed gap**, in *replacement* form. -/
noncomputable def p12_g1 (n : ℕ) (k : Fin n) (z : Fin 2 → ℝ) : ℝ :=
  ∫ x : Fin n → Fin 2 → ℝ, p12GapS n (Function.update x k z) ∂(cvmSampleMeasure 2 n)
    - ∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)

/-- **`g₁` is bounded**: both terms are dominated by `17/16`, so `|g₁| ≤ 17/8`. -/
theorem p12_g1_bounded (n : ℕ) (k : Fin n) (z : Fin 2 → ℝ) : |p12_g1 n k z| ≤ 17 / 8 := by
  unfold p12_g1
  have hupd : Measurable (fun x : Fin n → Fin 2 → ℝ => Function.update x k z) :=
    (measurable_update' (a := k)).comp (measurable_id.prodMk measurable_const)
  have h1 : |∫ x : Fin n → Fin 2 → ℝ, p12GapS n (Function.update x k z)
      ∂(cvmSampleMeasure 2 n)| ≤ 17 / 16 := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x : Fin n → Fin 2 → ℝ, |p12GapS n (Function.update x k z)| ∂(cvmSampleMeasure 2 n)
        ≤ ∫ _x : Fin n → Fin 2 → ℝ, (17 / 16) ∂(cvmSampleMeasure 2 n) := by
          apply integral_mono
          · exact (integrable_const (17 / 16)).mono'
              ((measurable_p12GapS n).comp hupd).abs.aestronglyMeasurable
              (Filter.Eventually.of_forall (fun x => by
                rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
                exact p12GapS_bounded n _))
          · exact integrable_const _
          · exact fun x => p12GapS_bounded n _
      _ = 17 / 16 := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have h2 : |∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)| ≤ 17 / 16 := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω : Fin n → Fin 2 → ℝ, |p12GapS n ω| ∂(cvmSampleMeasure 2 n)
        ≤ ∫ _ω : Fin n → Fin 2 → ℝ, (17 / 16) ∂(cvmSampleMeasure 2 n) := by
          apply integral_mono
          · exact (integrable_const (17 / 16)).mono' ((measurable_p12GapS n).abs).aestronglyMeasurable
              (Filter.Eventually.of_forall (fun ω => by
                rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
                exact p12GapS_bounded n ω))
          · exact integrable_const _
          · exact fun ω => p12GapS_bounded n ω
      _ = 17 / 16 := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  calc |∫ x, p12GapS n (Function.update x k z) ∂(cvmSampleMeasure 2 n)
        - ∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)|
      ≤ |∫ x, p12GapS n (Function.update x k z) ∂(cvmSampleMeasure 2 n)|
        + |∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)| := abs_sub _ _
    _ ≤ 17 / 16 + 17 / 16 := by linarith
    _ = 17 / 8 := by norm_num

/-- **The isolated Hoeffding remainder**: the gap minus its order-1 projection has variance
`n^{-4}`. -/
def p12_hoeffding_input : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 0 < n),
    Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω
        - (1 / (n : ℝ)) * ∑ j : Fin n, p12_g1 n ⟨0, hn⟩ (ω j);
        cvmSampleMeasure 2 n] ≤ C / (n : ℝ) ^ 4

/-- **The isolated leading term**: the order-1 projection average has variance `C/n³`
(the term the numerics measure: `n^{3/2}·sd ≈ 0.068`). -/
def p12_lead_variance_input : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 0 < n),
    Var[fun ω : Fin n → Fin 2 → ℝ => (1 / (n : ℝ)) * ∑ j : Fin n, p12_g1 n ⟨0, hn⟩ (ω j);
        cvmSampleMeasure 2 n] ≤ C / (n : ℝ) ^ 3

/-! ## 20. The squared-difference identity and the `p12_condVar_input → p12_projection_input` link

**Rate analysis of the proposed mechanism (verified, with two caveats).**

`δ_m = D_n^{(k)}(Z_m) − D_n(Z_m)` is `O(1/n)` deterministically
(`abs_p12EmpDisc_sub_le_of_perturb`), and `G^{(k)} = (D_n^{(k)})²`, so the algebra is
`G^{(k)} − G = 2·D_n·δ_m + δ_m²` — recorded below as `p12_sq_sub_sq_eq`.

Two caveats on the proposed decomposition `gap − E^{(k)}gap = (1/n)Σ_m[2D_n(δ_m − E_kδ_m) + …]`:

1. It **omits the population term**. Since `gap = (1/n)Σ_m[G(Z_m) − ḡ]`,
   `gap − E^{(k)}gap = (1/n)Σ_m[G(Z_m) − E_kG^{(k)}(Z_m)] − [ḡ − E_kḡ]`, and the second bracket
   is not a sum over `m`. It must be carried separately (this is the `ε_k`-type term identified
   in the eighth-session report, whose contribution is `E[ε_k²]/n²` and needs the fourth moment).
2. **Do not switch to the signed gap.** `E^{(k)}` does not commute with `|·|`, so
   `∫(|gap| − E^{(k)}|gap|)²` and `∫(gap − E^{(k)}gap)²` are different quantities. The chain
   that is actually consistent is the **absolute-value** one: `p12_efronStein` is stated for
   `p12AbsGap`, `p12_condVar_input` is for `p12AbsGap`, `p12_projection_input` is for
   `p12AbsGap`, and `p12_vStat_sq_goal_of_projection` uses `E[|gap|²] = E[gap²]` and
   `(E|gap|)²`. Switching the variance target to the signed gap would break the link to
   `p12_projection_input`.

**What is closed here:** the algebra identity, and the missing link
`p12_condVar_input → p12_projection_input` (via `p12_efronStein`), which had not been recorded.
That makes `p12_condVar_input` *sufficient* for the projection statement, so the whole chain
`p12_condVar_input → p12_projection_input → p12_vStat_sq_goal → p12_bkrStat_littleO_goal`
(with `p12_gap_mean_input` for the mean) is now explicit. -/

/-- **The squared-difference identity**: `d'² − d² = 2·d·(d' − d) + (d' − d)²`. -/
theorem p12_sq_sub_sq_eq (d d' : ℝ) : d' ^ 2 - d ^ 2 = 2 * d * (d' - d) + (d' - d) ^ 2 := by
  ring

/-! ## 21. `p12_condVar_input → p12_projection_input`

The `n ≥ 1` case is immediate from `p12_efronStein` + `p12_condVar_input`. The `n = 0` case needs
`Var[p12AbsGap 0; cvmSampleMeasure 2 0] = 0` (the sample space is the singleton
`Fin 0 → Fin 2 → ℝ`); `variance_const` does not exist in this MathLib, so it is proved from
`variance_eq_sub` plus the two constant integrals. -/

/-- The sample space `Fin 0 → Fin 2 → ℝ` is a singleton. -/
theorem p12_subsingleton_zero : ∀ a b : Fin 0 → Fin 2 → ℝ, a = b :=
  fun a b => funext fun i => i.elim0

/-- **`p12_condVar_input` gives `p12_projection_input`**:
`Var|gap| ≤ Σ_k ∫(|gap| − E^{(k)}|gap|)² ≤ n·(C/n⁴) = C/n³`. -/
theorem p12_projection_input_of_condVar (h : p12_condVar_input) : p12_projection_input := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨C, hC0, fun n hn1 => ?_⟩
  have hef := p12_efronStein n
  have hsum : ∑ k : Fin n, ∫ ω, (p12AbsGap n ω
        - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) k (p12AbsGap n) ω) ^ 2
        ∂(cvmSampleMeasure 2 n) ≤ (n : ℝ) * (C / (n : ℝ) ^ 4) := by
    calc ∑ k : Fin n, ∫ ω, (p12AbsGap n ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) k (p12AbsGap n) ω) ^ 2
          ∂(cvmSampleMeasure 2 n)
        ≤ ∑ _k : Fin n, (C / (n : ℝ) ^ 4) := Finset.sum_le_sum (fun k _ => hC n hn1 k)
      _ = (n : ℝ) * (C / (n : ℝ) ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hkey : (n : ℝ) * (C / (n : ℝ) ^ 4) = C / (n : ℝ) ^ 3 := by
    field_simp
  calc Var[p12AbsGap n; cvmSampleMeasure 2 n]
      ≤ ∑ k : Fin n, ∫ ω, (p12AbsGap n ω
          - condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) k (p12AbsGap n) ω) ^ 2
          ∂(cvmSampleMeasure 2 n) := hef
    _ ≤ (n : ℝ) * (C / (n : ℝ) ^ 4) := hsum
    _ = C / (n : ℝ) ^ 3 := hkey

/-! ## 22. The `update`-form sensitivity of the discrepancy

`abs_p12EmpDisc_sub_le_of_perturb` is stated for an abstract pair `ω, ω'` differing at one
coordinate. The objects `p12_g1` and the Efron–Stein summands use the *concrete* replacement
`ω' = Function.update ω k z` under `cvmSampleMeasure 2 n`. This section instantiates the
sensitivity at that replacement, which is the `δ_m` of the conditional-mean estimate:
`δ_m = D_n(Z_m; ω[k ↦ z]) − D_n(Z_m; ω)` satisfies `|δ_m| ≤ 3/n` uniformly in `Z_m`. -/

/-- **The `update`-form one-coordinate sensitivity**: replacing the `k`-th sample point moves
the discrepancy by at most `3/n`, uniformly in the evaluation point `(x,y)`. -/
theorem abs_p12EmpDisc_update_sub_le {n : ℕ} (k : Fin n) (z : Fin 2 → ℝ)
    (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    |p12EmpDisc n (Function.update ω k z) x y - p12EmpDisc n ω x y| ≤ 3 * (n : ℝ)⁻¹ := by
  have h := abs_p12EmpDisc_sub_le_of_perturb (ω := ω) (ω' := Function.update ω k z) (k := k)
    (fun i hi => by rw [Function.update_of_ne hi]) x y
  rw [abs_sub_comm]
  exact h

/-- **The squared `update`-form sensitivity**: replacing the `k`-th sample point moves
`G = D_n²` by at most `6/n`, uniformly in the evaluation point. This is the `δ_m`-to-`δ_m²`
step of the conditional-mean estimate. -/
theorem abs_p12EmpDisc_sq_update_sub_le {n : ℕ} (k : Fin n) (z : Fin 2 → ℝ)
    (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    |(p12EmpDisc n (Function.update ω k z) x y) ^ 2 - (p12EmpDisc n ω x y) ^ 2|
      ≤ 6 * (n : ℝ)⁻¹ := by
  have h := abs_p12EmpDisc_sq_sub_le_of_perturb (ω := ω) (ω' := Function.update ω k z) (k := k)
    (fun i hi => by rw [Function.update_of_ne hi]) x y
  rw [abs_sub_comm]
  exact h

/-- **The `update`-form sensitivity on the good event**: with both the original and the
replaced sample good,
`|G(ω[k↦z]) − G(ω)| ≤ 6(3M+M²)/(n√n)` — the `n^{-3/2}` δ-scale used in the conditional-mean
estimate. -/
theorem abs_p12EmpDisc_sq_update_sub_le_good {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    (k : Fin n) (z : Fin 2 → ℝ) (ω : Fin n → Fin 2 → ℝ)
    (hω : InCube ω) (hω' : InCube (Function.update ω k z))
    (hG : p12Good n M ω) (hG' : p12Good n M (Function.update ω k z)) (x y : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(p12EmpDisc n (Function.update ω k z) x y) ^ 2 - (p12EmpDisc n ω x y) ^ 2|
      ≤ 6 * (3 * M + M ^ 2) / (Real.sqrt (n : ℝ) * (n : ℝ)) := by
  have h := abs_p12EmpDisc_sq_sub_le_of_perturb_good (n := n) hn hM
    (ω := ω) (ω' := Function.update ω k z) (k := k)
    (fun i hi => by rw [Function.update_of_ne hi]) hω hω' hG hG' hx hy
  rw [abs_sub_comm]
  exact h


open MeasureTheory

/-- The one-coordinate increment of the discrepancy at a fixed evaluation point:
`δ(ω,z,x,y) = D_n(ω[k↦z],x,y) − D_n(ω,x,y)`. -/
noncomputable def p12Delta (n : ℕ) (k : Fin n) (ω : Fin n → Fin 2 → ℝ) (z : Fin 2 → ℝ)
    (x y : ℝ) : ℝ :=
  p12EmpDisc n (Function.update ω k z) x y - p12EmpDisc n ω x y

/-- The increment is `O(1/n)` uniformly in the evaluation point. -/
theorem abs_p12Delta_le {n : ℕ} (k : Fin n) (ω : Fin n → Fin 2 → ℝ) (z : Fin 2 → ℝ)
    (x y : ℝ) : |p12Delta n k ω z x y| ≤ 3 * (n : ℝ)⁻¹ :=
  abs_p12EmpDisc_update_sub_le k z ω x y

/-- From `|a| ≤ c` and `0 ≤ c`, conclude `a² ≤ c²`. -/
theorem p12_sq_le_sq_of_abs_le {a c : ℝ} (hc : 0 ≤ c) (h : |a| ≤ c) : a ^ 2 ≤ c ^ 2 := by
  have hle := abs_le.mp h
  have hprod : 0 ≤ (c - a) * (c + a) :=
    mul_nonneg (sub_nonneg.mpr hle.2) (by linarith [hle.1])
  nlinarith [hprod]

/-- **The pointwise product bound**: `(D·δ)² ≤ D²·(3/n)²`. -/
theorem p12_D_delta_sq_le {n : ℕ} (k : Fin n) (ω : Fin n → Fin 2 → ℝ) (z : Fin 2 → ℝ)
    (x y : ℝ) :
    (p12EmpDisc n ω x y * p12Delta n k ω z x y) ^ 2
      ≤ (p12EmpDisc n ω x y) ^ 2 * (3 * (n : ℝ)⁻¹) ^ 2 := by
  have hδ : |p12Delta n k ω z x y| ≤ 3 * (n : ℝ)⁻¹ := abs_p12Delta_le k ω z x y
  have hc : (0 : ℝ) ≤ 3 * (n : ℝ)⁻¹ := by positivity
  have hsq : (p12Delta n k ω z x y) ^ 2 ≤ (3 * (n : ℝ)⁻¹) ^ 2 :=
    p12_sq_le_sq_of_abs_le hc hδ
  calc (p12EmpDisc n ω x y * p12Delta n k ω z x y) ^ 2
      = (p12EmpDisc n ω x y) ^ 2 * (p12Delta n k ω z x y) ^ 2 := by ring
    _ ≤ (p12EmpDisc n ω x y) ^ 2 * (3 * (n : ℝ)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

/-- **The `j`-integral of the product is `(3/n)²` times the population statistic.** -/
theorem p12_inner_D_delta_sq_le {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (ω : Fin n → Fin 2 → ℝ) (z : Fin 2 → ℝ) :
    (∫ j : CvMIndex 2, (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
        ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
        * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2))
      ≤ (3 * (n : ℝ)⁻¹) ^ 2 * ∫ j : CvMIndex 2,
          (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnR
  have hc3 : 3 * (n : ℝ)⁻¹ ≤ 3 := by nlinarith
  have hcpos : (0 : ℝ) ≤ 3 * (n : ℝ)⁻¹ := by positivity
  have hc9 : (3 * (n : ℝ)⁻¹) ^ 2 ≤ 9 := by
    have hprod : 0 ≤ (3 - 3 * (n : ℝ)⁻¹) * (3 + 3 * (n : ℝ)⁻¹) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have hD1 : ∀ x y : ℝ, (p12EmpDisc n ω x y) ^ 2 ≤ 1 := by
    intro x y
    simpa using p12_sq_le_sq_of_abs_le (by norm_num : (0:ℝ) ≤ 1)
      (abs_p12EmpDisc_le_one ω x y)
  have hδ2 : ∀ x y : ℝ, (p12Delta n k ω z x y) ^ 2 ≤ (3 * (n : ℝ)⁻¹) ^ 2 :=
    fun x y => p12_sq_le_sq_of_abs_le hcpos (abs_p12Delta_le k ω z x y)
  have hδ9 : ∀ x y : ℝ, (p12Delta n k ω z x y) ^ 2 ≤ 9 :=
    fun x y => (hδ2 x y).trans hc9
  have hmeas1 : AEStronglyMeasurable (fun j : CvMIndex 2 =>
      (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
        ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
        * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2) (cvmIndexMeasure 2) := by
    unfold p12Delta
    exact ((measurable_p12EmpDisc_cvmIndex ω).mul
      ((measurable_p12EmpDisc_cvmIndex (Function.update ω k z)).sub
        (measurable_p12EmpDisc_cvmIndex ω))).pow_const 2 |>.aestronglyMeasurable
  have hint1 : Integrable (fun j : CvMIndex 2 =>
      (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
        ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
        * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2) (cvmIndexMeasure 2) := by
    refine Integrable.of_bound (f := fun j : CvMIndex 2 =>
      (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
        ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
        * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2) hmeas1 9 (ae_of_all _ (fun j => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hD1 ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
    have h2 := hδ9 ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
    calc (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
          * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
        = (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
          * (p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
              ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 := by ring
      _ ≤ 1 * 9 := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
      _ = 9 := by norm_num
  have hmeas2 : AEStronglyMeasurable (fun j : CvMIndex 2 =>
      (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
        ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 * (3 * (n : ℝ)⁻¹) ^ 2)
      (cvmIndexMeasure 2) :=
    (((measurable_p12EmpDisc_cvmIndex ω).pow_const 2).mul_const _).aestronglyMeasurable
  have hint2 : Integrable (fun j : CvMIndex 2 =>
      (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
        ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 * (3 * (n : ℝ)⁻¹) ^ 2)
      (cvmIndexMeasure 2) := by
    refine Integrable.of_bound (f := fun j : CvMIndex 2 =>
      (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
        ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 * (3 * (n : ℝ)⁻¹) ^ 2)
      hmeas2 9 (ae_of_all _ (fun j => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 := hD1 ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
    have h2 : (3 * (n : ℝ)⁻¹) ^ 2 ≤ 9 := hc9
    nlinarith
  calc ∫ j : CvMIndex 2, (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
        ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
        * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2)
      ≤ ∫ j : CvMIndex 2, (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 * (3 * (n : ℝ)⁻¹) ^ 2
          ∂(cvmIndexMeasure 2) := by
        apply integral_mono hint1 hint2
        intro j
        exact p12_D_delta_sq_le k ω z _ _
    _ = (3 * (n : ℝ)⁻¹) ^ 2 * ∫ j : CvMIndex 2,
          (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2) := by
        rw [integral_mul_const, mul_comm]




/-- **The population (index) integral of `(D·δ)²`, averaged over the resampled coordinate and the
sample, is `O(1/n³)`.** The `1/n²` comes from `|δ| ≤ 3/n`, the extra `1/n` from
`∫ ω, p12StatPop n ω ≤ 4/n`. -/
theorem p12_D_delta_sq_integral_le {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    ∫ ω, ∫ z, (∫ j : CvMIndex 2,
        (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
          * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2))
      ∂(cvmP 2) ∂(cvmSampleMeasure 2 n) ≤ 36 / (n : ℝ) ^ 3 := by
  have hnpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hG : Integrable (fun ω => (3 * (n : ℝ)⁻¹) ^ 2 * p12StatPop n ω)
      (cvmSampleMeasure 2 n) := by
    have h : Integrable (p12StatPop n) (cvmSampleMeasure 2 n) := by
      refine Integrable.of_bound (f := p12StatPop n) (measurable_p12StatPop (n := n)).aestronglyMeasurable 1
        (ae_of_all _ (fun ω => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (p12StatPop_mem_Icc ω).1]
      exact (p12StatPop_mem_Icc ω).2
    exact h.const_mul _
  have hF_nonneg : 0 ≤ᵐ[cvmSampleMeasure 2 n] (fun ω => ∫ z : Fin 2 → ℝ,
      (∫ j : CvMIndex 2,
        (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
          * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2))
      ∂(cvmP 2)) :=
    ae_of_all _ (fun ω => integral_nonneg (fun z => integral_nonneg (fun j => sq_nonneg _)))
  have hFG : (fun ω => ∫ z : Fin 2 → ℝ,
      (∫ j : CvMIndex 2,
        (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
          * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2))
      ∂(cvmP 2))
      ≤ᵐ[cvmSampleMeasure 2 n] (fun ω => (3 * (n : ℝ)⁻¹) ^ 2 * p12StatPop n ω) := by
    filter_upwards with ω
    calc ∫ z : Fin 2 → ℝ, (∫ j : CvMIndex 2,
          (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
            * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
              ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2))
          ∂(cvmP 2)
        ≤ ∫ _z : Fin 2 → ℝ, (3 * (n : ℝ)⁻¹) ^ 2 * p12StatPop n ω ∂(cvmP 2) := by
          apply integral_mono_of_nonneg
            (ae_of_all _ (fun z => integral_nonneg (fun j => sq_nonneg _)))
            (integrable_const _)
          filter_upwards with z
          calc ∫ j : CvMIndex 2,
                (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
                  ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
                  * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
                    ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2)
              ≤ (3 * (n : ℝ)⁻¹) ^ 2 * ∫ j : CvMIndex 2,
                  (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
                    ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2) :=
                p12_inner_D_delta_sq_le hn k ω z
            _ = (3 * (n : ℝ)⁻¹) ^ 2 * p12StatPop n ω := by
                rw [← p12StatPop_eq_integral_p12EmpDisc]
      _ = (3 * (n : ℝ)⁻¹) ^ 2 * p12StatPop n ω := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  calc ∫ ω, ∫ z, (∫ j : CvMIndex 2,
        (p12EmpDisc n ω ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
          ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
          * p12Delta n k ω z ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2 ∂(cvmIndexMeasure 2))
      ∂(cvmP 2) ∂(cvmSampleMeasure 2 n)
      ≤ ∫ ω, (3 * (n : ℝ)⁻¹) ^ 2 * p12StatPop n ω ∂(cvmSampleMeasure 2 n) :=
        integral_mono_of_nonneg hF_nonneg hG hFG
    _ = (3 * (n : ℝ)⁻¹) ^ 2 * ∫ ω, p12StatPop n ω ∂(cvmSampleMeasure 2 n) := by
        rw [integral_const_mul]
    _ ≤ (3 * (n : ℝ)⁻¹) ^ 2 * (4 / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (p12StatPop_integral_le hnpos) (by positivity)
    _ = 36 / (n : ℝ) ^ 3 := by
        field_simp
        ring



/-- **The diagonal (`m = k`) term.** When the resampled coordinate is also the evaluation point,
`D^2` changes by at most `1` (both values lie in `[-1,1]`, so both squares lie in `[0,1]`). -/
theorem abs_p12EmpDisc_sq_diag_sub_le {n : ℕ} (k : Fin n) (z : Fin 2 → ℝ)
    (ω : Fin n → Fin 2 → ℝ) :
    |(p12EmpDisc n (Function.update ω k z) (z 0) (z 1)) ^ 2
        - (p12EmpDisc n ω (ω k 0) (ω k 1)) ^ 2| ≤ 1 := by
  have h1 := abs_p12EmpDisc_le_one (Function.update ω k z) (z 0) (z 1)
  have h2 := abs_p12EmpDisc_le_one ω (ω k 0) (ω k 1)
  have h1a := abs_le.mp h1
  have h2a := abs_le.mp h2
  have hs1 : (0:ℝ) ≤ (p12EmpDisc n (Function.update ω k z) (z 0) (z 1)) ^ 2 := sq_nonneg _
  have hs2 : (0:ℝ) ≤ (p12EmpDisc n ω (ω k 0) (ω k 1)) ^ 2 := sq_nonneg _
  have hu1 : (p12EmpDisc n (Function.update ω k z) (z 0) (z 1)) ^ 2 ≤ 1 := by nlinarith
  have hu2 : (p12EmpDisc n ω (ω k 0) (ω k 1)) ^ 2 ≤ 1 := by nlinarith
  rw [abs_le]
  constructor <;> linarith


open MeasureTheory

/-- `Finset.sum_sub_distrib` in the unbounded-`univ` form used below. -/
theorem p12_sum_sub_distrib_univ {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    ∑ i : ι, (f i - g i) = ∑ i : ι, f i - ∑ i : ι, g i := by
  simpa using (Finset.sum_sub_distrib (s := Finset.univ) f g)

/-- **The exact cancellation identity.**  With `φ = D_n(ω,·)²`, `φ' = D_n(ω[k↦z],·)²`, the
resampling increment of the signed gap is the empirical-minus-population integral of `φ' − φ`
plus the one-point (diagonal) correction.  The population term is *inside* the `(P_n − P)`
difference; it is not a separate `O_P(n^{-3/2})` object. -/
theorem p12GapS_update_sub_eq {n : ℕ} (k : Fin n) (z : Fin 2 → ℝ)
    (ω : Fin n → Fin 2 → ℝ) :
    p12GapS n (Function.update ω k z) - p12GapS n ω
      = ((n : ℝ)⁻¹ * ∑ m : Fin n,
            ((p12EmpDisc n (Function.update ω k z) (ω m 0) (ω m 1)) ^ 2
              - (p12EmpDisc n ω (ω m 0) (ω m 1)) ^ 2)
          - ∫ j : CvMIndex 2,
              ((p12EmpDisc n (Function.update ω k z)
                  ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
                - (p12EmpDisc n ω
                    ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2)
              ∂(cvmIndexMeasure 2))
        + (n : ℝ)⁻¹ *
            ((p12EmpDisc n (Function.update ω k z) (z 0) (z 1)) ^ 2
              - (p12EmpDisc n (Function.update ω k z) (ω k 0) (ω k 1)) ^ 2) := by
  have hmeas' : AEStronglyMeasurable (fun j : CvMIndex 2 =>
      (p12EmpDisc n (Function.update ω k z)
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2)
      (cvmIndexMeasure 2) :=
    ((measurable_p12EmpDisc_cvmIndex (Function.update ω k z)).pow_const 2).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun j : CvMIndex 2 =>
      (p12EmpDisc n ω
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2)
      (cvmIndexMeasure 2) :=
    ((measurable_p12EmpDisc_cvmIndex ω).pow_const 2).aestronglyMeasurable
  have hint' : Integrable (fun j : CvMIndex 2 =>
      (p12EmpDisc n (Function.update ω k z)
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2)
      (cvmIndexMeasure 2) := by
    refine Integrable.of_bound (f := fun j : CvMIndex 2 =>
      (p12EmpDisc n (Function.update ω k z)
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2) hmeas' 1
      (ae_of_all _ (fun j => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_p12EmpDisc_le_one (Function.update ω k z)
      ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ),
      abs_nonneg (p12EmpDisc n (Function.update ω k z)
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)),
      sq_abs (p12EmpDisc n (Function.update ω k z)
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ))]
  have hint : Integrable (fun j : CvMIndex 2 =>
      (p12EmpDisc n ω
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2)
      (cvmIndexMeasure 2) := by
    refine Integrable.of_bound (f := fun j : CvMIndex 2 =>
      (p12EmpDisc n ω
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2) hmeas 1
      (ae_of_all _ (fun j => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_p12EmpDisc_le_one ω
      ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ),
      abs_nonneg (p12EmpDisc n ω
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)),
      sq_abs (p12EmpDisc n ω
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ))]
  have hupd_k : (Function.update ω k z) k = z := by simp [Function.update]
  -- the sum comparison: only the `m = k` term survives
  have hsum : ∑ m : Fin n,
        ((p12EmpDisc n (Function.update ω k z) ((Function.update ω k z) m 0)
            ((Function.update ω k z) m 1)) ^ 2
          - (p12EmpDisc n (Function.update ω k z) (ω m 0) (ω m 1)) ^ 2)
      = (p12EmpDisc n (Function.update ω k z) ((Function.update ω k z) k 0)
            ((Function.update ω k z) k 1)) ^ 2
        - (p12EmpDisc n (Function.update ω k z) (ω k 0) (ω k 1)) ^ 2 := by
    refine Finset.sum_eq_single (f := fun m : Fin n =>
      ((p12EmpDisc n (Function.update ω k z) ((Function.update ω k z) m 0)
          ((Function.update ω k z) m 1)) ^ 2
        - (p12EmpDisc n (Function.update ω k z) (ω m 0) (ω m 1)) ^ 2)) k ?_ ?_
    · intro m _ hm
      have hupd : (Function.update ω k z) m = ω m := by simp [Function.update, hm]
      rw [hupd]
      ring
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [p12GapS, p12GapS, bkrStat_eq_sum_p12EmpDisc, bkrStat_eq_sum_p12EmpDisc,
    p12StatPop_eq_integral_p12EmpDisc, p12StatPop_eq_integral_p12EmpDisc]
  have hsplit : ∑ m : Fin n,
        (p12EmpDisc n (Function.update ω k z) ((Function.update ω k z) m 0)
          ((Function.update ω k z) m 1)) ^ 2
      = ∑ m : Fin n,
          (p12EmpDisc n (Function.update ω k z) (ω m 0) (ω m 1)) ^ 2
        + ((p12EmpDisc n (Function.update ω k z) ((Function.update ω k z) k 0)
              ((Function.update ω k z) k 1)) ^ 2
            - (p12EmpDisc n (Function.update ω k z) (ω k 0) (ω k 1)) ^ 2) := by
    have h := hsum
    rw [p12_sum_sub_distrib_univ] at h
    linarith
  have hsum2 : ∑ m : Fin n,
        ((p12EmpDisc n (Function.update ω k z) (ω m 0) (ω m 1)) ^ 2
          - (p12EmpDisc n ω (ω m 0) (ω m 1)) ^ 2)
      = ∑ m : Fin n, (p12EmpDisc n (Function.update ω k z) (ω m 0) (ω m 1)) ^ 2
        - ∑ m : Fin n, (p12EmpDisc n ω (ω m 0) (ω m 1)) ^ 2 :=
    p12_sum_sub_distrib_univ _ _
  have hdiff : ∫ j : CvMIndex 2,
        (p12EmpDisc n (Function.update ω k z)
          ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
        ∂(cvmIndexMeasure 2)
      - ∫ j : CvMIndex 2,
        (p12EmpDisc n ω
          ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
        ∂(cvmIndexMeasure 2)
      = ∫ j : CvMIndex 2,
          ((p12EmpDisc n (Function.update ω k z)
              ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
            - (p12EmpDisc n ω
                ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2)
          ∂(cvmIndexMeasure 2) :=
    (integral_sub hint' hint).symm
  rw [hsplit, hupd_k, hsum2]
  nlinarith [hdiff]


open MeasureTheory

/-- The population mean of a leave-one-out profile. -/
noncomputable def p12LOMean {n : ℕ} (g : (Fin n → Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (ω : Fin n → Fin 2 → ℝ) : ℝ :=
  ∫ z, g ω z ∂(cvmP 2)

/-- The squared deviation at the sample point `ω k`. -/
noncomputable def p12LOF {n : ℕ} (g : (Fin n → Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (k : Fin n)
    (ω : Fin n → Fin 2 → ℝ) : ℝ :=
  (g ω (ω k) - p12LOMean g ω) ^ 2

theorem measurable_p12LOMean {n : ℕ} {g : (Fin n → Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    (hgm : Measurable (Function.uncurry g)) : Measurable (p12LOMean g) := by
  unfold p12LOMean
  exact (hgm.stronglyMeasurable.integral_prod_right (ν := cvmP 2)).measurable

/-- The population mean of a bounded profile is bounded by the same constant. -/
theorem p12_LOMean_abs_le {n : ℕ} {g : (Fin n → Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    (hgm : Measurable (Function.uncurry g)) {B : ℝ} (hgb : ∀ ω z, |g ω z| ≤ B)
    (ω : Fin n → Fin 2 → ℝ) : |p12LOMean g ω| ≤ B := by
  unfold p12LOMean
  have hint : Integrable (fun z => |g ω z|) (cvmP 2) := by
    refine Integrable.of_bound (f := fun z => |g ω z|) ?_ B (ae_of_all _ (fun z => ?_))
    · exact ((hgm.comp (measurable_const.prodMk measurable_id)).abs).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      exact hgb ω z
  calc |∫ z, g ω z ∂(cvmP 2)| ≤ ∫ z, |g ω z| ∂(cvmP 2) := abs_integral_le_integral_abs
    _ ≤ ∫ _z, B ∂(cvmP 2) := by
        apply integral_mono hint (integrable_const B)
        exact fun z => hgb ω z
    _ = B := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- **The leave-one-out variance identity.**  If `g` ignores the `k`-th coordinate, then the
sample-point deviation `g ω (ω k) − ∫ g ω` has exactly the population variance of `g ω`:
conditioning on the other coordinates, `ω k` is a fresh `cvmP 2`-draw. -/
theorem p12_leaveOneOut_variance {n : ℕ} (k : Fin n)
    (g : (Fin n → Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (hg : ∀ (ω : Fin n → Fin 2 → ℝ) (z : Fin 2 → ℝ), g (Function.update ω k z) = g ω)
    (hgm : Measurable (Function.uncurry g))
    {B : ℝ} (hB0 : 0 ≤ B) (hgb : ∀ ω z, |g ω z| ≤ B) :
    ∫ ω, p12LOF g k ω ∂(cvmSampleMeasure 2 n)
      = ∫ ω, ∫ z, (g ω z - p12LOMean g ω) ^ 2 ∂(cvmP 2) ∂(cvmSampleMeasure 2 n) := by
  have hcm : Measurable (p12LOMean g) := measurable_p12LOMean hgm
  have hgmeas : Measurable (fun ω : Fin n → Fin 2 → ℝ => g ω (ω k)) :=
    hgm.comp (measurable_id.prodMk (measurable_pi_apply k))
  have hFmeas : Measurable (p12LOF g k) := by
    unfold p12LOF
    exact (hgmeas.sub hcm).pow_const 2
  -- bounds
  have hcB : ∀ ω, |p12LOMean g ω| ≤ B := fun ω => p12_LOMean_abs_le hgm hgb ω
  have hFb : ∀ ω, |p12LOF g k ω| ≤ (2 * B) ^ 2 := by
    intro ω
    unfold p12LOF
    have h1 : |g ω (ω k)| ≤ B := hgb ω (ω k)
    have h2 : |p12LOMean g ω| ≤ B := hcB ω
    have h3 : |g ω (ω k) - p12LOMean g ω| ≤ 2 * B := by
      calc |g ω (ω k) - p12LOMean g ω|
            = |g ω (ω k) + -(p12LOMean g ω)| := by ring_nf
        _ ≤ |g ω (ω k)| + |-(p12LOMean g ω)| := abs_add_le _ _
        _ = |g ω (ω k)| + |p12LOMean g ω| := by rw [abs_neg]
        _ ≤ B + B := by linarith
        _ = 2 * B := by ring
    calc |(g ω (ω k) - p12LOMean g ω) ^ 2|
        = (g ω (ω k) - p12LOMean g ω) ^ 2 := abs_of_nonneg (sq_nonneg _)
      _ = |g ω (ω k) - p12LOMean g ω| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * B) ^ 2 := by
          nlinarith [abs_nonneg (g ω (ω k) - p12LOMean g ω)]
  have hFint : Integrable (p12LOF g k) (cvmSampleMeasure 2 n) :=
    Integrable.of_bound hFmeas.aestronglyMeasurable ((2 * B) ^ 2)
      (ae_of_all _ hFb)
  -- change of variables `ω = update ω' k z`
  have hφmeas : Measurable (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) =>
      Function.update p.2 k p.1) :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  have hφ : AEMeasurable (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) =>
      Function.update p.2 k p.1) ((cvmP 2).prod (cvmSampleMeasure 2 n)) :=
    hφmeas.aemeasurable
  have hchange : ∫ ω, p12LOF g k ω ∂(cvmSampleMeasure 2 n)
      = ∫ p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ), p12LOF g k (Function.update p.2 k p.1)
          ∂((cvmP 2).prod (cvmSampleMeasure 2 n)) := by
    conv_lhs => rw [← p12_map_update_prod n k]
    exact integral_map hφ hFmeas.aestronglyMeasurable
  rw [hchange]
  -- Fubini over `(z, ω)`
  have hFφmeas : Measurable (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) =>
      p12LOF g k (Function.update p.2 k p.1)) :=
    hFmeas.comp hφmeas
  have hFφb : ∀ p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ),
      |p12LOF g k (Function.update p.2 k p.1)| ≤ (2 * B) ^ 2 :=
    fun p => hFb _
  have hFφint : Integrable (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) =>
      p12LOF g k (Function.update p.2 k p.1)) ((cvmP 2).prod (cvmSampleMeasure 2 n)) :=
    Integrable.of_bound hFφmeas.aestronglyMeasurable ((2 * B) ^ 2) (ae_of_all _ hFφb)
  rw [integral_prod _ hFφint]
  -- pointwise: `p12LOF g k (update ω k z) = (g ω z − mean g ω)²`
  have hpt : ∀ (z : Fin 2 → ℝ) (ω : Fin n → Fin 2 → ℝ),
      p12LOF g k (Function.update ω k z) = (g ω z - p12LOMean g ω) ^ 2 := by
    intro z ω
    have h1 : g (Function.update ω k z) = g ω := hg ω z
    simp only [p12LOF, p12LOMean, h1, Function.update_self]
  simp_rw [hpt]
  -- swap the two probability integrals
  have hfinmeas : Measurable (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) =>
      (g p.2 p.1 - p12LOMean g p.2) ^ 2) := by
    have h1 : Measurable (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) => g p.2 p.1) :=
      hgm.comp (measurable_snd.prodMk measurable_fst)
    exact (h1.sub (hcm.comp measurable_snd)).pow_const 2
  have hfinb : ∀ p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ),
      |(g p.2 p.1 - p12LOMean g p.2) ^ 2| ≤ (2 * B) ^ 2 := by
    intro p
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |g p.2 p.1| ≤ B := hgb p.2 p.1
    have h2 : |p12LOMean g p.2| ≤ B := hcB p.2
    have h3 : |g p.2 p.1 - p12LOMean g p.2| ≤ 2 * B := by
      calc |g p.2 p.1 - p12LOMean g p.2|
            = |g p.2 p.1 + -(p12LOMean g p.2)| := by ring_nf
        _ ≤ |g p.2 p.1| + |-(p12LOMean g p.2)| := abs_add_le _ _
        _ = |g p.2 p.1| + |p12LOMean g p.2| := by rw [abs_neg]
        _ ≤ B + B := by linarith
        _ = 2 * B := by ring
    nlinarith [abs_nonneg (g p.2 p.1 - p12LOMean g p.2)]
  have hfinint : Integrable (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) =>
      (g p.2 p.1 - p12LOMean g p.2) ^ 2) ((cvmP 2).prod (cvmSampleMeasure 2 n)) :=
    Integrable.of_bound hfinmeas.aestronglyMeasurable ((2 * B) ^ 2) (ae_of_all _ hfinb)
  rw [← integral_prod (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) =>
        (g p.2 p.1 - p12LOMean g p.2) ^ 2) hfinint,
    integral_prod_symm (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) =>
        (g p.2 p.1 - p12LOMean g p.2) ^ 2) hfinint]

/-- Pointwise Jensen for an average: `((1/n)Σ a)² ≤ (1/n)Σ a²`. -/
theorem p12_avg_sq_le {ι : Type*} [Fintype ι] (hι : 0 < Fintype.card ι) (a : ι → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i, a i) ^ 2
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, (a i) ^ 2 := by
  have h : (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := a))
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hι
  calc ((Fintype.card ι : ℝ)⁻¹ * ∑ i, a i) ^ 2
      = (Fintype.card ι : ℝ)⁻¹ ^ 2 * (∑ i, a i) ^ 2 := by ring
    _ ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * ∑ i, (a i) ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (a i) ^ 2 := by
        field_simp

/-- **The averaged leave-one-out variance bound** (the form needed for the gap). -/
theorem p12_leaveOneOut_average_variance {n : ℕ} (hn : 1 ≤ n)
    (g : Fin n → (Fin n → Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (hg : ∀ (m : Fin n) (ω : Fin n → Fin 2 → ℝ) (z : Fin 2 → ℝ),
      g m (Function.update ω m z) = g m ω)
    (hgm : ∀ m, Measurable (Function.uncurry (g m)))
    {B : ℝ} (hB0 : 0 ≤ B) (hgb : ∀ m ω z, |g m ω z| ≤ B) :
    ∫ ω, ((n : ℝ)⁻¹ * ∑ m : Fin n,
        (g m ω (ω m) - p12LOMean (g m) ω)) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ (n : ℝ)⁻¹ * ∑ m : Fin n,
          ∫ ω, ∫ z, (g m ω z - p12LOMean (g m) ω) ^ 2
            ∂(cvmP 2) ∂(cvmSampleMeasure 2 n) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  -- measurability and bounds of the summands
  have hterm_meas : ∀ m : Fin n, Measurable (fun ω : Fin n → Fin 2 → ℝ =>
      (g m ω (ω m) - p12LOMean (g m) ω) ^ 2) := by
    intro m
    have h1 : Measurable (fun ω : Fin n → Fin 2 → ℝ => g m ω (ω m)) :=
      (hgm m).comp (measurable_id.prodMk (measurable_pi_apply m))
    exact ((h1.sub (measurable_p12LOMean (hgm m))).pow_const 2)
  have hterm_b : ∀ (m : Fin n) (ω : Fin n → Fin 2 → ℝ),
      |(g m ω (ω m) - p12LOMean (g m) ω) ^ 2| ≤ (2 * B) ^ 2 := by
    intro m ω
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |g m ω (ω m)| ≤ B := hgb m ω (ω m)
    have h2 : |p12LOMean (g m) ω| ≤ B := p12_LOMean_abs_le (hgm m) (hgb m) ω
    have h3 : |g m ω (ω m) - p12LOMean (g m) ω| ≤ 2 * B := by
      calc |g m ω (ω m) - p12LOMean (g m) ω|
            = |g m ω (ω m) + -(p12LOMean (g m) ω)| := by ring_nf
        _ ≤ |g m ω (ω m)| + |-(p12LOMean (g m) ω)| := abs_add_le _ _
        _ = |g m ω (ω m)| + |p12LOMean (g m) ω| := by rw [abs_neg]
        _ ≤ B + B := by linarith
        _ = 2 * B := by ring
    nlinarith [abs_nonneg (g m ω (ω m) - p12LOMean (g m) ω)]
  have hint : ∀ m : Fin n, Integrable (fun ω : Fin n → Fin 2 → ℝ =>
      (g m ω (ω m) - p12LOMean (g m) ω) ^ 2) (cvmSampleMeasure 2 n) :=
    fun m => Integrable.of_bound (hterm_meas m).aestronglyMeasurable ((2 * B) ^ 2)
      (ae_of_all _ (hterm_b m))
  -- pointwise Jensen
  have hpt : ∀ ω : Fin n → Fin 2 → ℝ,
      ((n : ℝ)⁻¹ * ∑ m : Fin n, (g m ω (ω m) - p12LOMean (g m) ω)) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ m : Fin n, (g m ω (ω m) - p12LOMean (g m) ω) ^ 2 := by
    intro ω
    have h := p12_avg_sq_le (ι := Fin n) (by simpa using hn0)
      (fun m : Fin n => g m ω (ω m) - p12LOMean (g m) ω)
    simpa [Fintype.card_fin] using h
  calc ∫ ω, ((n : ℝ)⁻¹ * ∑ m : Fin n,
        (g m ω (ω m) - p12LOMean (g m) ω)) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ m : Fin n,
          (g m ω (ω m) - p12LOMean (g m) ω) ^ 2 ∂(cvmSampleMeasure 2 n) := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun ω => sq_nonneg _))
          ((integrable_finsetSum Finset.univ (fun m _ => hint m)).const_mul ((n : ℝ)⁻¹))
          (ae_of_all _ hpt)
    _ = (n : ℝ)⁻¹ * ∑ m : Fin n,
          ∫ ω, (g m ω (ω m) - p12LOMean (g m) ω) ^ 2 ∂(cvmSampleMeasure 2 n) := by
        rw [integral_const_mul, integral_finsetSum]
        exact fun m _ => hint m
    _ = (n : ℝ)⁻¹ * ∑ m : Fin n,
          ∫ ω, ∫ z, (g m ω z - p12LOMean (g m) ω) ^ 2
            ∂(cvmP 2) ∂(cvmSampleMeasure 2 n) := by
        congr 1
        exact Finset.sum_congr rfl (fun m _ =>
          p12_leaveOneOut_variance m (g m) (hg m) (hgm m) hB0 (hgb m))


open MeasureTheory

/-- **Scaling identity for dropping a coordinate**: the `n`-point average is `((n-1)/n)` times
the `(n-1)`-point average over the dropped sample plus `(1/n)` times the deleted value. -/
theorem p12_sum_drop_scale {n : ℕ} (hn : 1 ≤ n) (m : Fin n) (f : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, f i
      = (((n - 1 : ℕ) : ℝ) / (n : ℝ))
          * (((n - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n - 1), f (p12Drop n m j))
        + (n : ℝ)⁻¹ * f m := by
  rcases Nat.eq_or_lt_of_le hn with h1 | h2
  · subst h1
    have hm : m = 0 := Subsingleton.elim m 0
    subst hm
    simp
  · have hn2 : 2 ≤ n := by omega
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hcR : (((n - 1 : ℕ) : ℝ)) ≠ 0 := by
      have : 0 < n - 1 := by omega
      exact_mod_cast Nat.pos_iff_ne_zero.mp this
    rw [sum_p12Drop]
    field_simp
    ring

/-- The joint EDF decomposition under deleting coordinate `m`. -/
theorem jointEdf_drop {n : ℕ} (hn : 1 ≤ n) (m : Fin n) (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ x y ω
      = (((n - 1 : ℕ) : ℝ) / (n : ℝ))
          * jointEdf (fun i _ => ω (p12Drop n m i) 0) (fun i _ => ω (p12Drop n m i) 1)
              Finset.univ x y (fun i => ω (p12Drop n m i))
        + (n : ℝ)⁻¹ *
            ((if ω m 0 ≤ x then (1 : ℝ) else 0) * (if ω m 1 ≤ y then (1 : ℝ) else 0)) := by
  unfold jointEdf
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  exact p12_sum_drop_scale hn m (fun i => (if ω i 0 ≤ x then (1 : ℝ) else 0)
    * (if ω i 1 ≤ y then (1 : ℝ) else 0))

/-- The `X`-marginal EDF decomposition under deleting coordinate `m`. -/
theorem margEdfX_drop {n : ℕ} (hn : 1 ≤ n) (m : Fin n) (ω : Fin n → Fin 2 → ℝ) (x : ℝ) :
    margEdfX (fun i _ => ω i 0) Finset.univ x ω
      = (((n - 1 : ℕ) : ℝ) / (n : ℝ))
          * margEdfX (fun i _ => ω (p12Drop n m i) 0) Finset.univ x (fun i => ω (p12Drop n m i))
        + (n : ℝ)⁻¹ * (if ω m 0 ≤ x then (1 : ℝ) else 0) := by
  unfold margEdfX
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  exact p12_sum_drop_scale hn m (fun i => (if ω i 0 ≤ x then (1 : ℝ) else 0))

/-- The `Y`-marginal EDF decomposition under deleting coordinate `m`. -/
theorem margEdfY_drop {n : ℕ} (hn : 1 ≤ n) (m : Fin n) (ω : Fin n → Fin 2 → ℝ) (y : ℝ) :
    margEdfY (fun i _ => ω i 1) Finset.univ y ω
      = (((n - 1 : ℕ) : ℝ) / (n : ℝ))
          * margEdfY (fun i _ => ω (p12Drop n m i) 1) Finset.univ y (fun i => ω (p12Drop n m i))
        + (n : ℝ)⁻¹ * (if ω m 1 ≤ y then (1 : ℝ) else 0) := by
  unfold margEdfY
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  exact p12_sum_drop_scale hn m (fun i => (if ω i 1 ≤ y then (1 : ℝ) else 0))


/-- **The pointwise decomposition bound** `|D_n(ω) − D_{n−1}(ω_{-m})| ≤ 3/n`: deleting one
point from the sample moves the normalized discrepancy by at most `3/n`, uniformly in `(x,y)`. -/
theorem abs_p12EmpDisc_sub_drop_le {n : ℕ} (hn : 1 ≤ n) (m : Fin n)
    (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    |p12EmpDisc n ω x y
      - p12EmpDisc (n - 1) (fun i => ω (p12Drop n m i)) x y| ≤ 3 * (n : ℝ)⁻¹ := by
  have hJ := jointEdf_drop hn m ω x y
  have hX := margEdfX_drop hn m ω x
  have hY := margEdfY_drop hn m ω y
  set J' : ℝ := jointEdf (fun i _ => ω (p12Drop n m i) 0)
    (fun i _ => ω (p12Drop n m i) 1) Finset.univ x y (fun i => ω (p12Drop n m i)) with hJ'
  set X' : ℝ := margEdfX (fun i _ => ω (p12Drop n m i) 0) Finset.univ x
    (fun i => ω (p12Drop n m i)) with hX'
  set Y' : ℝ := margEdfY (fun i _ => ω (p12Drop n m i) 1) Finset.univ y
    (fun i => ω (p12Drop n m i)) with hY'
  set j : ℝ := (if ω m 0 ≤ x then (1 : ℝ) else 0) * (if ω m 1 ≤ y then (1 : ℝ) else 0) with hj
  set xm : ℝ := (if ω m 0 ≤ x then (1 : ℝ) else 0) with hxm
  set ym : ℝ := (if ω m 1 ≤ y then (1 : ℝ) else 0) with hym
  set a : ℝ := (((n - 1 : ℕ) : ℝ) / (n : ℝ)) with ha
  set b : ℝ := (n : ℝ)⁻¹ with hb
  have hab : a + b = 1 := by
    rw [ha, hb]
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hcast : (((n - 1 : ℕ) : ℝ)) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      norm_num
    field_simp
    linarith
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hJb : J' ∈ Set.Icc (0 : ℝ) 1 := by rw [hJ']; exact jointEdf_mem_Icc _ x y
  have hXb : X' ∈ Set.Icc (0 : ℝ) 1 := by rw [hX']; exact margEdfX_mem_Icc _ x
  have hYb : Y' ∈ Set.Icc (0 : ℝ) 1 := by rw [hY']; exact margEdfY_mem_Icc _ y
  have hjm : j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hj]; constructor
    · positivity
    · nlinarith [show (if ω m 0 ≤ x then (1 : ℝ) else 0) ≤ 1 by split <;> norm_num,
        show (0:ℝ) ≤ (if ω m 0 ≤ x then (1 : ℝ) else 0) by positivity,
        show (if ω m 1 ≤ y then (1 : ℝ) else 0) ≤ 1 by split <;> norm_num,
        show (0:ℝ) ≤ (if ω m 1 ≤ y then (1 : ℝ) else 0) by positivity]
  have hxmm : xm ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hxm]; exact ⟨by positivity, by split <;> norm_num⟩
  have hymm : ym ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hym]; exact ⟨by positivity, by split <;> norm_num⟩
  have hb2 : b = 1 - a := by linarith
  -- first factor
  have h1 : |(a * J' + b * j) - J'| ≤ b := by
    have he : (a * J' + b * j) - J' = b * (j - J') := by rw [hb2]; ring
    rw [he, abs_mul, abs_of_nonneg hb0]
    exact mul_le_of_le_one_right hb0 (by
      rw [abs_le]; constructor <;> linarith [hjm.1, hjm.2, hJb.1, hJb.2])
  -- second factor
  have h2 : |(a * X' + b * xm) * (a * Y' + b * ym) - X' * Y'| ≤ 2 * b := by
    have he : (a * X' + b * xm) * (a * Y' + b * ym) - X' * Y'
        = ((a * X' + b * xm) - X') * (a * Y' + b * ym)
          + X' * ((a * Y' + b * ym) - Y') := by ring
    rw [he]
    have hXdiff : |(a * X' + b * xm) - X'| ≤ b := by
      have h := h1
      -- same algebra with X', xm
      have he2 : (a * X' + b * xm) - X' = b * (xm - X') := by rw [hb2]; ring
      rw [he2, abs_mul, abs_of_nonneg hb0]
      exact mul_le_of_le_one_right hb0 (by
        rw [abs_le]; constructor <;> linarith [hxmm.1, hxmm.2, hXb.1, hXb.2])
    have hYdiff : |(a * Y' + b * ym) - Y'| ≤ b := by
      have he2 : (a * Y' + b * ym) - Y' = b * (ym - Y') := by rw [hb2]; ring
      rw [he2, abs_mul, abs_of_nonneg hb0]
      exact mul_le_of_le_one_right hb0 (by
        rw [abs_le]; constructor <;> linarith [hymm.1, hymm.2, hYb.1, hYb.2])
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hYn : |a * Y' + b * ym| ≤ 1 := by
      rw [abs_of_nonneg (by nlinarith [hYb.1, hymm.1, ha0, hb0])]
      nlinarith [hYb.2, hymm.2, ha0, hb0, hab]
    have hXle : |X'| ≤ 1 := by rw [abs_of_nonneg hXb.1]; exact hXb.2
    calc |((a * X' + b * xm) - X') * (a * Y' + b * ym) + X' * ((a * Y' + b * ym) - Y')|
        ≤ |((a * X' + b * xm) - X') * (a * Y' + b * ym)|
            + |X' * ((a * Y' + b * ym) - Y')| := abs_add_le _ _
      _ = |(a * X' + b * xm) - X'| * |a * Y' + b * ym|
            + |X'| * |(a * Y' + b * ym) - Y'| := by rw [abs_mul, abs_mul]
      _ ≤ b * 1 + 1 * b := by
          apply add_le_add
          · exact mul_le_mul hXdiff hYn (abs_nonneg _) hb0
          · exact mul_le_mul hXle hYdiff (abs_nonneg _) (by norm_num)
      _ = 2 * b := by ring
  rw [p12EmpDisc, p12EmpDisc, hJ, hX, hY]
  rw [← hJ', ← hX', ← hY']
  rw [show (3 : ℝ) * (n : ℝ)⁻¹ = 3 * b from by rw [hb]]
  calc |(a * J' + b * j) - (a * X' + b * xm) * (a * Y' + b * ym) - (J' - X' * Y')|
      = |((a * J' + b * j) - J') - ((a * X' + b * xm) * (a * Y' + b * ym) - X' * Y')| := by
          ring_nf
    _ ≤ |(a * J' + b * j) - J'| + |(a * X' + b * xm) * (a * Y' + b * ym) - X' * Y'| := by
          rw [abs_le]
          constructor <;> linarith [le_abs_self ((a * J' + b * j) - J'),
            neg_abs_le ((a * J' + b * j) - J'),
            le_abs_self ((a * X' + b * xm) * (a * Y' + b * ym) - X' * Y'),
            neg_abs_le ((a * X' + b * xm) * (a * Y' + b * ym) - X' * Y')]
    _ ≤ b + 2 * b := add_le_add h1 h2
    _ = 3 * b := by ring


open MeasureTheory

/-- The `Z`-indicator pair, as a function of a point. -/
theorem p12_az_meas (x : ℝ) : Measurable (fun z : Fin 2 → ℝ => (if z 0 ≤ x then (1 : ℝ) else 0)) :=
  Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
    measurable_const measurable_const

theorem p12_bz_meas (y : ℝ) : Measurable (fun z : Fin 2 → ℝ => (if z 1 ≤ y then (1 : ℝ) else 0)) :=
  Measurable.ite (measurableSet_le (measurable_pi_apply 1) measurable_const)
    measurable_const measurable_const

theorem p12_az_bound (x : ℝ) (z : Fin 2 → ℝ) :
    |(if z 0 ≤ x then (1 : ℝ) else 0)| ≤ 1 := by
  split <;> norm_num

theorem p12_bz_bound (y : ℝ) (z : Fin 2 → ℝ) :
    |(if z 1 ≤ y then (1 : ℝ) else 0)| ≤ 1 := by
  split <;> norm_num

/-- **The first-order Hoeffding projection of the pair kernel is NOT zero.**
For the difference kernel `K(z_i, z_j) = (A_i − A_j)(B_i − B_j)`, integrating out `z_j` gives
`(A_i − x)(B_i − y)`, not `0`. This is the exact correction to the claim that the kernel is
first-order degenerate. -/
theorem p12_kernel_first_projection {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (a : Fin 2 → ℝ) :
    (∫ z : Fin 2 → ℝ,
      ((if a 0 ≤ x then (1 : ℝ) else 0) - (if z 0 ≤ x then (1 : ℝ) else 0))
        * ((if a 1 ≤ y then (1 : ℝ) else 0) - (if z 1 ≤ y then (1 : ℝ) else 0))
      ∂(cvmP 2))
      = ((if a 0 ≤ x then (1 : ℝ) else 0) - x)
        * ((if a 1 ≤ y then (1 : ℝ) else 0) - y) := by
  set A : ℝ := (if a 0 ≤ x then (1 : ℝ) else 0) with hA
  set B : ℝ := (if a 1 ≤ y then (1 : ℝ) else 0) with hB
  have hAz : Measurable (fun z : Fin 2 → ℝ => (if z 0 ≤ x then (1 : ℝ) else 0)) := p12_az_meas x
  have hBz : Measurable (fun z : Fin 2 → ℝ => (if z 1 ≤ y then (1 : ℝ) else 0)) := p12_bz_meas y
  have hAzI : Integrable (fun z : Fin 2 → ℝ => (if z 0 ≤ x then (1 : ℝ) else 0)) (cvmP 2) :=
    Integrable.of_bound hAz.aestronglyMeasurable 1 (ae_of_all _ (p12_az_bound x))
  have hBzI : Integrable (fun z : Fin 2 → ℝ => (if z 1 ≤ y then (1 : ℝ) else 0)) (cvmP 2) :=
    Integrable.of_bound hBz.aestronglyMeasurable 1 (ae_of_all _ (p12_bz_bound y))
  have hABI : Integrable (fun z : Fin 2 → ℝ =>
      (if z 0 ≤ x then (1 : ℝ) else 0) * (if z 1 ≤ y then (1 : ℝ) else 0)) (cvmP 2) := by
    refine Integrable.of_bound (f := fun z : Fin 2 → ℝ =>
      (if z 0 ≤ x then (1 : ℝ) else 0) * (if z 1 ≤ y then (1 : ℝ) else 0))
      (hAz.mul hBz).aestronglyMeasurable 1 (ae_of_all _ (fun z => ?_))
    rw [Real.norm_eq_abs]
    calc |(if z 0 ≤ x then (1 : ℝ) else 0) * (if z 1 ≤ y then (1 : ℝ) else 0)|
        = |(if z 0 ≤ x then (1 : ℝ) else 0)| * |(if z 1 ≤ y then (1 : ℝ) else 0)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (p12_az_bound x z) (p12_bz_bound y z) (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hExp : (fun z : Fin 2 → ℝ =>
      (A - (if z 0 ≤ x then (1 : ℝ) else 0)) * (B - (if z 1 ≤ y then (1 : ℝ) else 0)))
      = fun z : Fin 2 → ℝ =>
          A * B * 1 - A * (if z 1 ≤ y then (1 : ℝ) else 0)
            - B * (if z 0 ≤ x then (1 : ℝ) else 0)
            + ((if z 0 ≤ x then (1 : ℝ) else 0) * (if z 1 ≤ y then (1 : ℝ) else 0)) := by
    funext z
    ring
  rw [hExp]
  have h1 : Integrable (fun z : Fin 2 → ℝ => A * B * 1) (cvmP 2) := integrable_const _
  have h2 : Integrable (fun z : Fin 2 → ℝ => A * (if z 1 ≤ y then (1 : ℝ) else 0)) (cvmP 2) :=
    hBzI.const_mul A
  have h3 : Integrable (fun z : Fin 2 → ℝ => B * (if z 0 ≤ x then (1 : ℝ) else 0)) (cvmP 2) :=
    hAzI.const_mul B
  have h4 : Integrable (fun z : Fin 2 → ℝ =>
      (if z 0 ≤ x then (1 : ℝ) else 0) * (if z 1 ≤ y then (1 : ℝ) else 0)) (cvmP 2) := hABI
  rw [integral_add (f := fun z : Fin 2 → ℝ => A * B * 1 - A * (if z 1 ≤ y then (1 : ℝ) else 0)
        - B * (if z 0 ≤ x then (1 : ℝ) else 0))
      (g := fun z : Fin 2 → ℝ =>
        (if z 0 ≤ x then (1 : ℝ) else 0) * (if z 1 ≤ y then (1 : ℝ) else 0))
      ((h1.sub h2).sub h3) h4]
  rw [integral_sub (f := fun z : Fin 2 → ℝ => A * B * 1 - A * (if z 1 ≤ y then (1 : ℝ) else 0))
      (g := fun z : Fin 2 → ℝ => B * (if z 0 ≤ x then (1 : ℝ) else 0)) (h1.sub h2) h3]
  rw [integral_sub (f := fun z : Fin 2 → ℝ => A * B * 1)
      (g := fun z : Fin 2 → ℝ => A * (if z 1 ≤ y then (1 : ℝ) else 0)) h1 h2]
  rw [integral_const, integral_const_mul, integral_const_mul]
  have huniv : (cvmP 2).real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  rw [integral_p12X hx, integral_p12Y hy]
  have hJ : (∫ z : Fin 2 → ℝ,
      (if z 0 ≤ x then (1 : ℝ) else 0) * (if z 1 ≤ y then (1 : ℝ) else 0) ∂(cvmP 2)) = x * y := by
    simpa only [p12J] using integral_p12J hx hy
  rw [hJ, huniv]
  simp only [smul_eq_mul, mul_one]
  ring

/-- **The projection is genuinely nonzero**: at a point above both thresholds it equals
`(1−x)(1−y) > 0`, so the kernel is not first-order degenerate. -/
theorem p12_kernel_first_projection_pos {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (∫ z : Fin 2 → ℝ,
      ((if (0 : Fin 2 → ℝ) 0 ≤ x then (1 : ℝ) else 0) - (if z 0 ≤ x then (1 : ℝ) else 0))
        * ((if (0 : Fin 2 → ℝ) 1 ≤ y then (1 : ℝ) else 0) - (if z 1 ≤ y then (1 : ℝ) else 0))
      ∂(cvmP 2)) := by
  rw [p12_kernel_first_projection (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy)]
  have h0 : (0 : Fin 2 → ℝ) 0 ≤ x := by
    show (0 : ℝ) ≤ x
    exact le_of_lt hx.1
  have h1 : (0 : Fin 2 → ℝ) 1 ≤ y := by
    show (0 : ℝ) ≤ y
    exact le_of_lt hy.1
  rw [if_pos h0, if_pos h1]
  nlinarith [hx.1, hx.2, hy.1, hy.2]


open MeasureTheory

/-- **The exact deleted-coordinate increment.**  With `a = (n−1)/n`, `b = 1/n`,
`J', X', Y'` the leave-one-out EDFs and `j, x_m, y_m` the deleted point's indicators,
`D_n − D^{(-m)} = b·R_m` with
`R_m = j − J' − (x_m − X')·(aY' + b y_m) − X'·(y_m − Y')` and `|R_m| ≤ 3`.

The identity (rather than only the `3/n` bound) shows that `δ_m` scales with the *leave-one-out
EDFs*: its `Z_{-m}`-fluctuation is `b·O_P(n^{-1/2}) = O_P(n^{-3/2})`, and the `−J'`/`X'Y'`
pieces are the same objects whose covariance with `D^{(-m)}` is `O(n^{-1})`. This is what makes
`Cov(D^{(-m)}, δ_m) = n^{-2}`, not `n^{-3/2}`. -/
theorem p12EmpDisc_sub_drop_eq {n : ℕ} (hn : 1 ≤ n) (m : Fin n)
    (ω : Fin n → Fin 2 → ℝ) (x y : ℝ) :
    p12EmpDisc n ω x y
      - p12EmpDisc (n - 1) (fun i => ω (p12Drop n m i)) x y
      = (n : ℝ)⁻¹ *
          ((if ω m 0 ≤ x then (1 : ℝ) else 0) * (if ω m 1 ≤ y then (1 : ℝ) else 0)
            - jointEdf (fun i _ => ω (p12Drop n m i) 0)
                (fun i _ => ω (p12Drop n m i) 1) Finset.univ x y (fun i => ω (p12Drop n m i))
            - ((if ω m 0 ≤ x then (1 : ℝ) else 0)
                - margEdfX (fun i _ => ω (p12Drop n m i) 0) Finset.univ x
                    (fun i => ω (p12Drop n m i)))
              * ((((n - 1 : ℕ) : ℝ) / (n : ℝ))
                  * margEdfY (fun i _ => ω (p12Drop n m i) 1) Finset.univ y
                      (fun i => ω (p12Drop n m i))
                + (n : ℝ)⁻¹ * (if ω m 1 ≤ y then (1 : ℝ) else 0))
            - margEdfX (fun i _ => ω (p12Drop n m i) 0) Finset.univ x
                  (fun i => ω (p12Drop n m i))
              * ((if ω m 1 ≤ y then (1 : ℝ) else 0)
                - margEdfY (fun i _ => ω (p12Drop n m i) 1) Finset.univ y
                    (fun i => ω (p12Drop n m i)))) := by
  have hJ := jointEdf_drop hn m ω x y
  have hX := margEdfX_drop hn m ω x
  have hY := margEdfY_drop hn m ω y
  set J' : ℝ := jointEdf (fun i _ => ω (p12Drop n m i) 0)
    (fun i _ => ω (p12Drop n m i) 1) Finset.univ x y (fun i => ω (p12Drop n m i)) with hJ'
  set X' : ℝ := margEdfX (fun i _ => ω (p12Drop n m i) 0) Finset.univ x
    (fun i => ω (p12Drop n m i)) with hX'
  set Y' : ℝ := margEdfY (fun i _ => ω (p12Drop n m i) 1) Finset.univ y
    (fun i => ω (p12Drop n m i)) with hY'
  set j : ℝ := (if ω m 0 ≤ x then (1 : ℝ) else 0) * (if ω m 1 ≤ y then (1 : ℝ) else 0) with hj
  set xm : ℝ := (if ω m 0 ≤ x then (1 : ℝ) else 0) with hxm
  set ym : ℝ := (if ω m 1 ≤ y then (1 : ℝ) else 0) with hym
  set a : ℝ := (((n - 1 : ℕ) : ℝ) / (n : ℝ)) with ha
  set b : ℝ := (n : ℝ)⁻¹ with hb
  have hab : a + b = 1 := by
    rw [ha, hb]
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hcast : (((n - 1 : ℕ) : ℝ)) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      norm_num
    field_simp
    linarith
  have hb2 : b = 1 - a := by linarith
  rw [p12EmpDisc, p12EmpDisc, hJ, hX, hY]
  rw [← hJ', ← hX', ← hY']
  rw [show b = 1 - a from hb2]
  ring


theorem p12_integral_drop (n : ℕ) (hn : 1 ≤ n) (m : Fin n) :
    Measure.map (fun ω : Fin n → Fin 2 → ℝ => fun i : Fin (n - 1) => ω (p12Drop n m i))
      (cvmSampleMeasure 2 n) = cvmSampleMeasure 2 (n - 1) := by
  set s : Finset ℕ := (Finset.range n).erase (m : ℕ) with hs
  have hms : (m : ℕ) ∈ Finset.range n := Finset.mem_range.mpr m.isLt
  let eFun : Fin (n - 1) → ↥s := fun j =>
    ⟨p12Drop n m j, Finset.mem_erase.mpr ⟨fun h => p12Drop_ne m j (Fin.ext h),
      Finset.mem_range.mpr (p12Drop n m j).isLt⟩⟩
  have hinj : Function.Injective eFun := by
    intro a b h
    exact p12Drop_injective m (Fin.ext (Subtype.ext_iff.mp h))
  have hcard : Fintype.card (Fin (n - 1)) = Fintype.card ↥s := by
    simp [hs, Finset.card_erase_of_mem hms, Finset.card_range]
  have hbij : Function.Bijective eFun :=
    (Fintype.bijective_iff_injective_and_card eFun).mpr ⟨hinj, hcard⟩
  let e : Fin (n - 1) ≃ ↥s := Equiv.ofBijective eFun hbij
  set F := MeasurableEquiv.piCongrLeft (fun _ : ↥s => Fin 2 → ℝ) e with hFdef
  rw [cvmSampleMeasure_eq_infinitePi_map_restrict 2 n]
  have hg : Measurable (fun ω : ℕ → (Fin 2 → ℝ) => fun i : Fin n => ω (i : ℕ)) :=
    Measurable.of_eval (fun i => measurable_pi_apply _)
  have hf : Measurable (fun x : Fin n → Fin 2 → ℝ => fun j : Fin (n - 1) => x (p12Drop n m j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply _)
  rw [Measure.map_map hf hg]
  change Measure.map (fun ω : ℕ → (Fin 2 → ℝ) => fun j : Fin (n - 1) => ω (p12Drop n m j))
    (Measure.infinitePi (fun _ => cvmP 2)) = cvmSampleMeasure 2 (n - 1)
  have hcomp : (fun ω : ℕ → (Fin 2 → ℝ) => fun j : Fin (n - 1) => ω (p12Drop n m j))
      = F.symm ∘ s.restrict := by
    funext ω j
    rfl
  rw [hcomp]
  rw [← Measure.map_map F.symm.measurable (Finset.measurable_restrict s)]
  rw [Measure.infinitePi_map_restrict]
  rw [← Measure.pi_map_piCongrLeft (β := fun _ : ↥s => Fin 2 → ℝ)
    (μ := fun _ : ↥s => cvmP 2) e]
  rw [Measure.map_map F.symm.measurable F.measurable]
  have hid : (⇑F.symm ∘ ⇑F) = id := by
    funext x
    exact F.symm_apply_apply x
  rw [hid, Measure.map_id]
  rfl


theorem p12EmpDisc_drop_sq_integral_le {n : ℕ} (hn : 2 ≤ n) (m : Fin n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω : Fin n → Fin 2 → ℝ,
        (p12EmpDisc (n - 1) (fun i => ω (p12Drop n m i)) x y) ^ 2 ∂(cvmSampleMeasure 2 n))
      ≤ 4 / ((n - 1 : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hpos : 0 < n - 1 := by omega
  have hmap := p12_integral_drop n (by omega) m
  have hφ : AEMeasurable (fun ω : Fin n → Fin 2 → ℝ => fun i : Fin (n - 1) => ω (p12Drop n m i))
      (cvmSampleMeasure 2 n) :=
    (Measurable.of_eval (fun i => measurable_pi_apply _)).aemeasurable
  have hf : AEStronglyMeasurable
      (fun η : Fin (n - 1) → Fin 2 → ℝ => (p12EmpDisc (n - 1) η x y) ^ 2)
      (Measure.map (fun ω : Fin n → Fin 2 → ℝ => fun i : Fin (n - 1) => ω (p12Drop n m i))
        (cvmSampleMeasure 2 n)) := by
    rw [hmap]
    exact (((measurable_p12EmpDisc_uncurry_real (n := n - 1)).comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))).pow_const 2).aestronglyMeasurable
  have h := integral_map hφ hf
  rw [hmap] at h
  rw [← h]
  exact p12EmpDisc_sq_integral_le hpos hx hy

/-! ## 23. The covariance with a one-coordinate test function: exact identity, and why the
`n^{-4}` rate cannot hold

This section closes the *structural* half of item 4 (`p12CovInput`, `AnovaRates.lean`,
`AnovaRates.lean:253`) and records the rate audit. Nothing here assumes an unproved input.

### The exact identity

Let `E^{(i)}` be the conditional expectation given all coordinates but `i`, i.e.
`E^{(i)}f(ω) = ∫ z, f(ω[i↦z]) ∂(cvmP 2)`. Two facts are used:

* `p12_map_update_prod` — replacing one coordinate by a fresh `cvmP 2`-draw preserves
  `cvmSampleMeasure 2 n`, hence `E^{(i)}` is a genuine conditional expectation and
  `∫ E^{(i)}f = ∫ f` (`condExpExceptCoord_expectation`);
* `condExpExceptCoord_update` — `E^{(i)}f` does not depend on coordinate `i`.

Consequently, for measurable `h` with `|h| ≤ 1`,

```
p12_integral_condExp_mul_eval :
  ∫ ω, E^{(i)}gap(ω)·h(ω i) ∂μ = (∫ gap ∂μ)·(∫ h ∂ν₂)
```

(the change of variables `ω ↦ ω[i↦z]` factorizes the integrand into `h z · E^{(i)}gap ω`,
and `∫ E^{(i)}gap = ∫ gap`), and therefore

```
p12_cov_eq_neg_replacement :
  ∫ ω, gap·h(ω i) ∂μ − (∫ gap ∂μ)(∫ h ∂ν₂)
    = −∫ ω, (∫ z, (gap(ω[i↦z]) − gap ω) ∂ν₂(z))·h(ω i) ∂μ .
```

**The weight is `h(ω i)`, not `h(ω i) − h(z)`.** The `z`-integral of the increment already
has mean zero, so the only admissible "centering" of the test function is against the
*constant* `∫ h ∂ν₂`; a `z`-dependent weight `h(z)` cannot be inserted. This is the precise
sense in which the `E_z R_1^fl = 0` step of the proposed route cannot manufacture a higher
power of `n`: the identity above is exact, and its right-hand side is a genuine
`n`-term average of the one-point replacement increments.

### The rate: what the increment bound gives, and what the truth is

`abs_p12GapS_update_sub_le` records the deterministic increment bound

```
|gap(ω[i↦z]) − gap ω| ≤ 14/n      for every ω, z, n ≥ 1,
```

(`6/n` from the `n` squared-discrepancy increments `abs_p12EmpDisc_sq_update_sub_le`,
`6/n` from the population integral, `2/n` from the displaced sample point), hence

```
p12_abs_cov_le :  |∫ gap·h(ω i) − (∫ gap)(∫ h)| ≤ 14/n .
```

This is the sharpest bound the sup-norm (good-event-free) machinery can give, and it is
three powers of `n` from `p12CovInput`'s `C/n⁴`. **The true order is `n^{-2}`, so
`p12CovInput` is false.** The exact source of the `n^{-2}` term is the *displaced sample
point* of `bkrStat`: the last summand of `p12GapS_update_sub_eq` is
`(1/n)(G(z;ω[i↦z]) − G(ω i;ω[i↦z]))` with `G = D_n²`, and

* `∫ ω, ∫ z, G(z;ω[i↦z]) ∂ν₂(z) ∂μ = ∫ p12StatPop ∂μ` (change of variables),
* `∫ ω, ∫ z, G(ω i;ω[i↦z]) ∂ν₂(z) ∂μ = ∫ z, (∫ ω, D_n(z;ω)² ∂μ) h(z) ∂ν₂(z)` (the point
  `ω i` is independent of the resampled sample),

so this single term contributes `−(1/n)∫ h(z)·E[D_n(z)²] ∂ν₂(z)` to the covariance. Writing
`D_n = u − B·C` with `u = (1/n)Σ_k (1{X_k≤z₁}−z₁)(1{Y_k≤z₂}−z₂)`, the pointwise second moment
is (algebra, *not formalized in this file*)

```
E[D_n(z)²] = ((n−1)/n²)·z₁(1−z₁)z₂(1−z₂)       [E[u²] = V/n, E[u·BC] = V/n², E[(BC)²] = V/n²]
```

with `V = z₁(1−z₁)z₂(1−z₂)`; it was checked numerically to three digits at `n = 4, 8, 16`.
Hence that term equals

```
((n−1)/n³)·∫ h(z)·z₁(1−z₁)z₂(1−z₂) ∂ν₂(z) .
```

For `h(z) = cos(2π z₁)` the coefficient is `−1/(12π²) ≈ −0.00844`. A Monte Carlo of the
literal statistic (exact per-sample evaluation on the `n×n` grid, cross-checked against a
fine-grid quadrature of the same statistic) gives `n²·Cov = −0.0065, −0.0070, −0.0084,
−0.0085` at `n = 4, 8, 16, 32` (`120 000` samples, `n²·se ≈ 8·10⁻⁴` at `n = 32`) and
`−0.0094, −0.0087, −0.0082` at `n = 16, 32, 64` — all within Monte Carlo error of
`−0.00844`. The same run reproduces `n^{3/2}·sd(gap) ≈ 0.069` at `n = 32`, matching the
paper's `0.068`. The covariance is `Θ(n⁻²)`; `C/n⁴` is unattainable.

The residual (non-displaced) part of the increment carries an `n^{-2}` term of its own for
test functions that are not of the form `h(z₁)`: for `h(z) = (z₁−½)(z₂−½)` the displaced term
contributes `0` (since `∫ (t−½)t(1−t) dt = 0`) while the numerics give
`n²·Cov ≈ 0.0033` at `n = 16, 32, 64`. Both are `n^{-2}`; neither is `n^{-4}`.
-/

open MeasureTheory

/-- **The one-coordinate average of the gap is `17/16`-bounded.** -/
theorem abs_integral_p12GapS_update_le {n : ℕ} (i : Fin n) (ω : Fin n → Fin 2 → ℝ) :
    |∫ z : Fin 2 → ℝ, p12GapS n (Function.update ω i z) ∂(cvmP 2)| ≤ 17 / 16 := by
  have hupd : Measurable (fun z : Fin 2 → ℝ => Function.update ω i z) :=
    (measurable_update' (a := i)).comp (measurable_const.prodMk measurable_id)
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ z : Fin 2 → ℝ, |p12GapS n (Function.update ω i z)| ∂(cvmP 2)
      ≤ ∫ _z : Fin 2 → ℝ, (17 / 16 : ℝ) ∂(cvmP 2) := by
        apply integral_mono
        · exact (integrable_const (17 / 16)).mono'
            ((measurable_p12GapS n).comp hupd).abs.aestronglyMeasurable
            (ae_of_all _ (fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
              exact p12GapS_bounded n _))
        · exact integrable_const _
        · exact fun z => p12GapS_bounded n _
    _ = 17 / 16 := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- **The one-coordinate conditional expectation does not see a fresh test function.**  For
measurable `h` with `|h| ≤ 1`,

`∫ ω, E^{(i)}gap(ω)·h(ω i) ∂μ = (∫ gap ∂μ)·(∫ h ∂ν₂)`.

Route: `ω ↦ ω[i↦z]` preserves `cvmSampleMeasure 2 n` (`p12_map_update_prod`); the change of
variables factorizes the integrand into `h z · E^{(i)}gap ω` (using
`condExpExceptCoord_update` and `Function.update_self`), the `(z, ω)`-integral factorizes
(`integral_prod_mul`), and `∫ E^{(i)}gap = ∫ gap`. -/
theorem p12_integral_condExp_mul_eval {n : ℕ} (i : Fin n) {h : (Fin 2 → ℝ) → ℝ}
    (hm : Measurable h) (_hh : ∀ z, |h z| ≤ 1) :
    ∫ ω, condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12GapS n) ω * h (ω i)
        ∂(cvmSampleMeasure 2 n)
      = (∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)) * (∫ z, h z ∂(cvmP 2)) := by
  set G : (Fin n → Fin 2 → ℝ) → ℝ := p12GapS n with hGdef
  have hGm : Measurable G := measurable_p12GapS n
  have hGint : Integrable G (cvmSampleMeasure 2 n) := by
    refine Integrable.of_bound hGm.aestronglyMeasurable (17 / 16) (ae_of_all _ ?_)
    intro ω
    rw [Real.norm_eq_abs]
    exact p12GapS_bounded n ω
  have hEmeas : Measurable (condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i G) :=
    (condExpExceptCoord_stronglyMeasurable (μs := fun _ : Fin n => cvmP 2)
      (i := i) (f := G) hGm.stronglyMeasurable).measurable
  have hEbound : ∀ ω : Fin n → Fin 2 → ℝ,
      |condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i G ω| ≤ 17 / 16 :=
    fun ω => abs_integral_p12GapS_update_le i ω
  have hhmeas : Measurable (fun ω : Fin n → Fin 2 → ℝ => h (ω i)) :=
    hm.comp (measurable_pi_apply i)
  have hmap : Measure.map
      (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) => Function.update p.2 i p.1)
      ((cvmP 2).prod (cvmSampleMeasure 2 n)) = cvmSampleMeasure 2 n :=
    p12_map_update_prod n i
  set f : (Fin n → Fin 2 → ℝ) → ℝ :=
    fun ω => condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i G ω * h (ω i) with hfdef
  have hfm : AEStronglyMeasurable f (cvmSampleMeasure 2 n) :=
    (hEmeas.mul hhmeas).aestronglyMeasurable
  have hφm : Measurable
      (fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) => Function.update p.2 i p.1) :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  have hchange : ∫ ω, f ω ∂(cvmSampleMeasure 2 n)
      = ∫ p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ), f (Function.update p.2 i p.1)
          ∂((cvmP 2).prod (cvmSampleMeasure 2 n)) := by
    have h := integral_map (μ := (cvmP 2).prod (cvmSampleMeasure 2 n)) (φ :=
      fun p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) => Function.update p.2 i p.1)
      hφm.aemeasurable (f := f) (by rw [hmap]; exact hfm)
    rw [hmap] at h
    exact h
  rw [hchange]
  have hsimp : ∀ p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ),
      f (Function.update p.2 i p.1)
        = h p.1 * condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i G p.2 := by
    intro p
    simp only [hfdef, Function.update_self]
    rw [condExpExceptCoord_update]
    ring
  simp_rw [hsimp]
  have htower : ∫ y : Fin n → Fin 2 → ℝ,
      condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i G y ∂(cvmSampleMeasure 2 n)
      = ∫ ω, G ω ∂(cvmSampleMeasure 2 n) :=
    condExpExceptCoord_expectation (μs := fun _ : Fin n => cvmP 2) i G hGint
  rw [integral_prod_mul, htower, mul_comm]

/-- **The exact covariance identity**: the covariance of the gap with a one-coordinate test
function is minus the `μ`-average of the one-point replacement increment, tested against
`h(ω i)`. No centering of the test by `h(z)` is available; see the section docstring. -/
theorem p12_cov_eq_neg_replacement {n : ℕ} (_hn : 1 ≤ n) (i : Fin n) {h : (Fin 2 → ℝ) → ℝ}
    (hm : Measurable h) (hh : ∀ z, |h z| ≤ 1) :
    ∫ ω, p12GapS n ω * h (ω i) ∂(cvmSampleMeasure 2 n)
      - (∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)) * (∫ z, h z ∂(cvmP 2))
    = -∫ ω, (∫ z, (p12GapS n (Function.update ω i z) - p12GapS n ω) ∂(cvmP 2))
        * h (ω i) ∂(cvmSampleMeasure 2 n) := by
  have hkey := p12_integral_condExp_mul_eval (n := n) i hm hh
  have hGint : Integrable (p12GapS n) (cvmSampleMeasure 2 n) := by
    refine Integrable.of_bound (measurable_p12GapS n).aestronglyMeasurable (17 / 16)
      (ae_of_all _ ?_)
    intro ω
    rw [Real.norm_eq_abs]
    exact p12GapS_bounded n ω
  have hEint : Integrable
      (condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12GapS n))
      (cvmSampleMeasure 2 n) := by
    refine Integrable.of_bound
      (condExpExceptCoord_stronglyMeasurable (μs := fun _ : Fin n => cvmP 2) (i := i)
        (f := p12GapS n) (measurable_p12GapS n).stronglyMeasurable).aestronglyMeasurable
      (17 / 16) (ae_of_all _ ?_)
    intro ω
    rw [Real.norm_eq_abs]
    exact abs_integral_p12GapS_update_le i ω
  have hhmeas : Measurable (fun ω : Fin n → Fin 2 → ℝ => h (ω i)) :=
    hm.comp (measurable_pi_apply i)
  have hpt : ∀ ω : Fin n → Fin 2 → ℝ,
      ∫ z, (p12GapS n (Function.update ω i z) - p12GapS n ω) ∂(cvmP 2)
        = condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12GapS n) ω
          - p12GapS n ω := by
    intro ω
    have hslice : Integrable (fun z : Fin 2 → ℝ => p12GapS n (Function.update ω i z))
        (cvmP 2) := by
      refine Integrable.of_bound
        ((measurable_p12GapS n).comp
          ((measurable_update' (a := i)).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (17 / 16) (ae_of_all _ ?_)
      intro z
      rw [Real.norm_eq_abs]
      exact p12GapS_bounded n _
    rw [integral_sub hslice (integrable_const _), integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul]
    rfl
  rw [show (fun ω : Fin n → Fin 2 → ℝ =>
        (∫ z, (p12GapS n (Function.update ω i z) - p12GapS n ω) ∂(cvmP 2)) * h (ω i))
      = fun ω => (condExpExceptCoord (μs := fun _ : Fin n => cvmP 2) i (p12GapS n) ω
          - p12GapS n ω) * h (ω i) from by
    funext ω; rw [hpt ω]]
  simp_rw [sub_mul]
  rw [integral_sub
    (hEint.mul_bdd hhmeas.aestronglyMeasurable
      (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hh _)))
    (hGint.mul_bdd hhmeas.aestronglyMeasurable
      (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hh _))), hkey]
  ring

/-- **The deterministic one-coordinate replacement increment of the gap is `14/n`.**
Three pieces: the `n` squared-discrepancy increments (`6/n` each, summed to `6/n` after the
`1/n` average), the population integral (`6/n`), and the displaced sample point (`2/n`). -/
theorem abs_p12GapS_update_sub_le {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (ω : Fin n → Fin 2 → ℝ) (z : Fin 2 → ℝ) :
    |p12GapS n (Function.update ω i z) - p12GapS n ω| ≤ 14 * (n : ℝ)⁻¹ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have h6 : (0 : ℝ) ≤ 6 * (n : ℝ)⁻¹ := by positivity
  have h2 : (0 : ℝ) ≤ 2 * (n : ℝ)⁻¹ := by positivity
  -- the three pieces
  set A : ℝ := (n : ℝ)⁻¹ * ∑ m : Fin n,
      ((p12EmpDisc n (Function.update ω i z) (ω m 0) (ω m 1)) ^ 2
        - (p12EmpDisc n ω (ω m 0) (ω m 1)) ^ 2) with hA
  set B : ℝ := ∫ j : CvMIndex 2,
      ((p12EmpDisc n (Function.update ω i z)
          ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
        - (p12EmpDisc n ω
            ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2)
      ∂(cvmIndexMeasure 2) with hB
  set C : ℝ := (n : ℝ)⁻¹ *
      ((p12EmpDisc n (Function.update ω i z) (z 0) (z 1)) ^ 2
        - (p12EmpDisc n (Function.update ω i z) (ω i 0) (ω i 1)) ^ 2) with hC
  have hA_bound : |A| ≤ 6 * (n : ℝ)⁻¹ := by
    have hterm : ∀ m : Fin n,
        |(p12EmpDisc n (Function.update ω i z) (ω m 0) (ω m 1)) ^ 2
          - (p12EmpDisc n ω (ω m 0) (ω m 1)) ^ 2| ≤ 6 * (n : ℝ)⁻¹ :=
      fun m => abs_p12EmpDisc_sq_update_sub_le i z ω (ω m 0) (ω m 1)
    rw [hA, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ)⁻¹)]
    calc (n : ℝ)⁻¹ * |∑ m : Fin n,
          ((p12EmpDisc n (Function.update ω i z) (ω m 0) (ω m 1)) ^ 2
            - (p12EmpDisc n ω (ω m 0) (ω m 1)) ^ 2)|
        ≤ (n : ℝ)⁻¹ * ∑ m : Fin n, 6 * (n : ℝ)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (fun m _ => hterm m))
      _ = 6 * (n : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hnn : (0:ℝ) < (n:ℝ) := hnpos
          field_simp
  have hB_bound : |B| ≤ 6 * (n : ℝ)⁻¹ := by
    have hpt : ∀ j : CvMIndex 2,
        |(p12EmpDisc n (Function.update ω i z)
              ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
          - (p12EmpDisc n ω
              ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2|
          ≤ 6 * (n : ℝ)⁻¹ :=
      fun j => abs_p12EmpDisc_sq_update_sub_le i z ω _ _
    have hmeas : AEStronglyMeasurable (fun j : CvMIndex 2 =>
        ((p12EmpDisc n (Function.update ω i z)
            ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
          - (p12EmpDisc n ω
              ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2))
        (cvmIndexMeasure 2) :=
      (((measurable_p12EmpDisc_cvmIndex (Function.update ω i z)).pow_const 2).sub
        ((measurable_p12EmpDisc_cvmIndex ω).pow_const 2)).aestronglyMeasurable
    have hint : Integrable (fun j : CvMIndex 2 =>
        ((p12EmpDisc n (Function.update ω i z)
            ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
          - (p12EmpDisc n ω
              ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2))
        (cvmIndexMeasure 2) :=
      Integrable.of_bound hmeas (6 * (n : ℝ)⁻¹)
        (ae_of_all _ (fun j => by rw [Real.norm_eq_abs]; exact hpt j))
    rw [hB]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ j : CvMIndex 2,
          |(p12EmpDisc n (Function.update ω i z)
              ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
            - (p12EmpDisc n ω
                ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2|
          ∂(cvmIndexMeasure 2)
        ≤ ∫ _j : CvMIndex 2, 6 * (n : ℝ)⁻¹ ∂(cvmIndexMeasure 2) := by
          apply integral_mono hint.abs (integrable_const _)
          exact fun j => hpt j
      _ = 6 * (n : ℝ)⁻¹ := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hC_bound : |C| ≤ 2 * (n : ℝ)⁻¹ := by
    have h1 : |(p12EmpDisc n (Function.update ω i z) (z 0) (z 1)) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_p12EmpDisc_le_one (Function.update ω i z) (z 0) (z 1),
        abs_nonneg (p12EmpDisc n (Function.update ω i z) (z 0) (z 1))]
    have h2' : |(p12EmpDisc n (Function.update ω i z) (ω i 0) (ω i 1)) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_p12EmpDisc_le_one (Function.update ω i z) (ω i 0) (ω i 1),
        abs_nonneg (p12EmpDisc n (Function.update ω i z) (ω i 0) (ω i 1))]
    rw [hC, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ)⁻¹)]
    calc (n : ℝ)⁻¹ * |(p12EmpDisc n (Function.update ω i z) (z 0) (z 1)) ^ 2
          - (p12EmpDisc n (Function.update ω i z) (ω i 0) (ω i 1)) ^ 2|
        ≤ (n : ℝ)⁻¹ * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc |(p12EmpDisc n (Function.update ω i z) (z 0) (z 1)) ^ 2
                - (p12EmpDisc n (Function.update ω i z) (ω i 0) (ω i 1)) ^ 2|
              ≤ |(p12EmpDisc n (Function.update ω i z) (z 0) (z 1)) ^ 2|
                + |(p12EmpDisc n (Function.update ω i z) (ω i 0) (ω i 1)) ^ 2| := abs_sub _ _
            _ ≤ 1 + 1 := by linarith
            _ = 2 := by norm_num
      _ = 2 * (n : ℝ)⁻¹ := by ring
  rw [p12GapS_update_sub_eq i z ω]
  rw [show ((n : ℝ)⁻¹ * ∑ m : Fin n,
        ((p12EmpDisc n (Function.update ω i z) (ω m 0) (ω m 1)) ^ 2
          - (p12EmpDisc n ω (ω m 0) (ω m 1)) ^ 2)
      - ∫ j : CvMIndex 2,
          ((p12EmpDisc n (Function.update ω i z)
              ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2
            - (p12EmpDisc n ω
                ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)) ^ 2)
          ∂(cvmIndexMeasure 2))
      + (n : ℝ)⁻¹ *
          ((p12EmpDisc n (Function.update ω i z) (z 0) (z 1)) ^ 2
            - (p12EmpDisc n (Function.update ω i z) (ω i 0) (ω i 1)) ^ 2)
      = A - B + C from by rw [hA, hB, hC]]
  calc |A - B + C| ≤ |A - B| + |C| := abs_add_le _ _
    _ ≤ (|A| + |B|) + |C| := by
        have h := abs_sub A B
        linarith
    _ ≤ 6 * (n : ℝ)⁻¹ + 6 * (n : ℝ)⁻¹ + 2 * (n : ℝ)⁻¹ := by linarith
    _ = 14 * (n : ℝ)⁻¹ := by ring

/-- **The covariance bound the sup-norm machinery gives**: `14/n`, for every measurable test
function bounded by `1`. Three powers of `n` short of `p12CovInput`'s `C/n⁴`; the true order
is `n^{-2}` (see the section docstring). -/
theorem p12_abs_cov_le {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {h : (Fin 2 → ℝ) → ℝ}
    (hm : Measurable h) (hh : ∀ z, |h z| ≤ 1) :
    |∫ ω, p12GapS n ω * h (ω i) ∂(cvmSampleMeasure 2 n)
      - (∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)) * (∫ z, h z ∂(cvmP 2))|
      ≤ 14 * (n : ℝ)⁻¹ := by
  rw [p12_cov_eq_neg_replacement hn i hm hh, abs_neg]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hhmeas : Measurable (fun ω : Fin n → Fin 2 → ℝ => h (ω i)) :=
    hm.comp (measurable_pi_apply i)
  have hbound : ∀ ω : Fin n → Fin 2 → ℝ,
      |(∫ z, (p12GapS n (Function.update ω i z) - p12GapS n ω) ∂(cvmP 2)) * h (ω i)|
        ≤ 14 * (n : ℝ)⁻¹ := by
    intro ω
    rw [abs_mul]
    calc |∫ z, (p12GapS n (Function.update ω i z) - p12GapS n ω) ∂(cvmP 2)| * |h (ω i)|
        ≤ (14 * (n : ℝ)⁻¹) * 1 := by
          apply mul_le_mul _ (hh _) (abs_nonneg _) (by positivity)
          have h := abs_p12GapS_update_sub_le hn i ω
          -- `|Δ|` is the z-integral bound
          calc |∫ z, (p12GapS n (Function.update ω i z) - p12GapS n ω) ∂(cvmP 2)|
              ≤ ∫ z, |p12GapS n (Function.update ω i z) - p12GapS n ω| ∂(cvmP 2) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _z : Fin 2 → ℝ, 14 * (n : ℝ)⁻¹ ∂(cvmP 2) := by
                apply integral_mono
                · refine Integrable.of_bound ?_ (14 * (n : ℝ)⁻¹) (ae_of_all _ ?_)
                  · exact (((measurable_p12GapS n).comp
                      ((measurable_update' (a := i)).comp
                        (measurable_const.prodMk measurable_id))).sub
                      measurable_const).abs.aestronglyMeasurable
                  · intro zz
                    rw [Real.norm_eq_abs, abs_abs]
                    exact abs_p12GapS_update_sub_le hn i ω zz
                · exact integrable_const _
                · exact fun zz => abs_p12GapS_update_sub_le hn i ω zz
            _ = 14 * (n : ℝ)⁻¹ := by
                rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      _ = 14 * (n : ℝ)⁻¹ := by ring
  calc |∫ ω, (∫ z, (p12GapS n (Function.update ω i z) - p12GapS n ω) ∂(cvmP 2))
        * h (ω i) ∂(cvmSampleMeasure 2 n)|
      ≤ ∫ ω, |(∫ z, (p12GapS n (Function.update ω i z) - p12GapS n ω) ∂(cvmP 2))
          * h (ω i)| ∂(cvmSampleMeasure 2 n) := abs_integral_le_integral_abs
    _ ≤ ∫ _ω : Fin n → Fin 2 → ℝ, 14 * (n : ℝ)⁻¹ ∂(cvmSampleMeasure 2 n) := by
        apply integral_mono
        · refine Integrable.of_bound ?_ (14 * (n : ℝ)⁻¹)
            (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hbound ω))
          have h2 : Measurable (fun p : (Fin n → Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              p12GapS n (Function.update p.1 i p.2) - p12GapS n p.1) :=
            ((measurable_p12GapS n).comp measurable_update').sub
              ((measurable_p12GapS n).comp measurable_fst)
          have hIntMeas : Measurable (fun ω : Fin n → Fin 2 → ℝ =>
              ∫ z, (p12GapS n (Function.update ω i z) - p12GapS n ω) ∂(cvmP 2)) :=
            (h2.stronglyMeasurable.integral_prod_right (ν := cvmP 2)).measurable
          exact (hIntMeas.mul hhmeas).abs.aestronglyMeasurable
        · exact integrable_const _
        · exact hbound
    _ = 14 * (n : ℝ)⁻¹ := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

end SteinGate
