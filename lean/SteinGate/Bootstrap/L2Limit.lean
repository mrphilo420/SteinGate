/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The $L^2$ Limit $S^{(2)}$ of the Second-Difference Bootstrap Series

Lean 4 artifact for the paper "A spatial Cramér–von Mises test for
independence of random fields", supplementary material (Lemmas S2–S3:
the centered series $S^{(2)} = \sum_j c_j (Z_j^2 - 1)$ is a well-defined
$L^2$ random variable).

`BootstrapSum.lean` gave the finite truncations $S_J$ and the variance
bound $\mathrm{Var}(S_J - S_B) \le \mathrm{remainderVar}(B)$.  This file
upgrades the truncations to the **limit object**:

* `integral_sq_bootRem` — $\mathbb{E}[(S_J - S_B)^2] = \mathrm{Var}(S_J - S_B)$.
* `secondMoment_bootSum_sub_le` — the truncations are Cauchy in second moment:
  $\mathbb{E}[(S_J - S_B)^2] \le \mathrm{remainderVar}(B) \to 0$.
* `cauchySeq_bootSumLp` — the truncations are Cauchy in $L^2(\mathbb{P})$.
* `exists_L2_limit_bootSum` — **the limit exists**: there is $S \in L^2(\mathbb{P})$
  with $S_J \to S$ in $L^2$ — the supplement's $S^{(2)}$, obtained from completeness of
  $L^2$ (roadmap item M3).

Hypotheses as in `BootstrapSum.lean`: the summands $\xi_j$ are centered,
square-integrable, pairwise independent, with $\mathrm{Var}(\xi_j) = 2$.
-/
import Mathlib
import SteinGate.Bootstrap.BootstrapSum

namespace SteinGate

open Real MeasureTheory ProbabilityTheory Finset Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : ℕ → Ω → ℝ}
variable (hmem : ∀ j, MemLp (ξ j) 2 P) (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0)
variable (hindep : Pairwise fun i j => IndepFun (ξ i) (ξ j) P)
variable (hvar : ∀ j, variance (ξ j) P = 2)

omit [IsProbabilityMeasure P] in
include hmem in
/--
**Square-integrability of $S_J$.** *$S_J \in L^2(\mathbb{P})$ for every finite
truncation $J$.* A finite sum of square-integrable terms multiplied by constants is
square-integrable (`memLp_finsetSum`).
-/
theorem memLp_bootSum (J : ℕ) : MemLp (bootSum ξ J) 2 P := by
  unfold bootSum
  exact memLp_finsetSum _ fun j _ => (hmem j).const_mul (c j)

omit [IsProbabilityMeasure P] in
include hmem in
/--
**Square-integrability of $R_{B, J}$.** *$R_{B, J} \in L^2(\mathbb{P})$.* Same argument
as `memLp_bootSum`.
-/
theorem memLp_bootRem (B J : ℕ) : MemLp (bootRem ξ B J) 2 P := by
  unfold bootRem
  exact memLp_finsetSum _ fun j _ => (hmem j).const_mul (c j)

include hmem hmean in
/--
**Second-moment = variance for centered remainders.** *For the centered random
variable $R_{B, J}$, $\mathbb{E}[R_{B, J}^2] = \mathrm{Var}(R_{B, J})$.* Since
$\mathbb{E}[R_{B, J}] = 0$ by `integral_bootRem`, the variance is just the second
moment.
-/
theorem integral_sq_bootRem (B J : ℕ) :
    ∫ ω, (bootRem ξ B J ω) ^ 2 ∂P = variance (bootRem ξ B J) P := by
  rw [variance_eq_integral
    (memLp_bootRem hmem B J).aestronglyMeasurable.aemeasurable,
    integral_bootRem hmem hmean]
  simp

include hmem hmean hindep hvar in
/--
**Cauchy in second moment.** *For all $B \le J$:*

$$\mathbb{E}\bigl[(S_J - S_B)^2\bigr] \;\le\; \mathrm{remainderVar}(B).$$

**Sketch:** Since $S_J - S_B = R_{B, J}$ (`bootSum_add_bootRem`) and
$\mathbb{E}[R_{B, J}] = 0$ (`integral_bootRem`), the second moment equals the variance
(`integral_sq_bootRem`), which is bounded by `variance_bootRem_le`
(`BootstrapSum.lean`).

**Reference.** For centered $X$, $\mathbb{E}[X^2] = \mathrm{Var}(X)$.
-/
theorem secondMoment_bootSum_sub_le {B J : ℕ} (hBJ : B ≤ J) :
    ∫ ω, (bootSum ξ J ω - bootSum ξ B ω) ^ 2 ∂P ≤ remainderVar B := by
  have hpt : ∀ ω, bootSum ξ J ω - bootSum ξ B ω = bootRem ξ B J ω := by
    intro ω
    have := bootSum_add_bootRem (ξ := ξ) hBJ ω
    linarith
  calc ∫ ω, (bootSum ξ J ω - bootSum ξ B ω) ^ 2 ∂P
      = ∫ ω, (bootRem ξ B J ω) ^ 2 ∂P := by
        congr 1; funext ω; rw [hpt ω]
    _ = variance (bootRem ξ B J) P := integral_sq_bootRem hmem hmean B J
    _ ≤ remainderVar B := variance_bootRem_le hmem hindep hvar B J

/--
**Truncations in $L^2(\mathbb{P})$.** *The bootSum truncation, lifted to the Hilbert
space $L^2(\mathbb{P})$ via `MemLp.toLp`.*
-/
noncomputable def bootSumLp (hmem : ∀ j, MemLp (ξ j) 2 P) (J : ℕ) :
    Lp ℝ 2 P :=
  (memLp_bootSum hmem J).toLp _

include hmem hmean hindep hvar in
/--
**$L^2$ distance between truncations is bounded by the tail variance.** *For all
$B \le J$:* $\|S_J - S_B\|_{L^2}^2 \le \mathrm{remainderVar}(B)$.

**Sketch:** Combines `secondMoment_bootSum_sub_le` with
$\|f\|_{L^2}^2 = \mathbb{E}[f^2]$ and the `toLp_sub` coercion rule.
-/
theorem norm_bootSumLp_sub_sq_le {B J : ℕ} (hBJ : B ≤ J) :
    ‖bootSumLp hmem J - bootSumLp hmem B‖ ^ 2 ≤ remainderVar B := by
  have hJ := memLp_bootSum hmem J
  have hB := memLp_bootSum hmem B
  have hsub : bootSumLp hmem J - bootSumLp hmem B
      = (hJ.sub hB).toLp (bootSum ξ J - bootSum ξ B) := by
    rw [bootSumLp, bootSumLp, MemLp.toLp_sub]
  rw [hsub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcoe := (hJ.sub hB).coeFn_toLp
  calc ∫ ω, inner ℝ (((hJ.sub hB).toLp (bootSum ξ J - bootSum ξ B)) ω)
        (((hJ.sub hB).toLp (bootSum ξ J - bootSum ξ B)) ω) ∂P
      = ∫ ω, (bootSum ξ J ω - bootSum ξ B ω) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hcoe] with ω hω
        rw [hω]
        simp [Pi.sub_apply]
    _ ≤ remainderVar B := secondMoment_bootSum_sub_le hmem hmean hindep hvar hBJ

include hmem hmean hindep hvar in
/--
**Truncations are Cauchy in $L^2(\mathbb{P})$.** *The sequence $(S_J)_{J \ge 1}$ is
Cauchy in $L^2(\mathbb{P})$:*
$\|S_J - S_B\|_{L^2}^2 \le \mathrm{remainderVar}(B) \to 0$ as $B \to \infty$.

**Sketch:** Combines `norm_bootSumLp_sub_sq_le` with
`tendsto_tail_variance.eventually_lt_const` from `Bootstrap.lean`.
-/
theorem cauchySeq_bootSumLp : CauchySeq (bootSumLp (ξ := ξ) hmem) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have h0 : ∀ᶠ B in atTop, remainderVar B < ε ^ 2 :=
    tendsto_tail_variance.eventually_lt_const (by positivity)
  obtain ⟨N, hN⟩ := h0.exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖bootSumLp hmem n - bootSumLp hmem N‖ ^ 2 ≤ remainderVar N :=
    norm_bootSumLp_sub_sq_le hmem hmean hindep hvar hn
  have hRN : remainderVar N < ε ^ 2 := hN N le_rfl
  nlinarith [norm_nonneg (bootSumLp (ξ := ξ) hmem n - bootSumLp hmem N)]

include hmem hmean hindep hvar in
/--
**M3 — the supplement's $S^{(2)}$ exists in $L^2(\mathbb{P})$.** *The truncated
bootstrap sums converge in $L^2(\mathbb{P})$ to a limit $S^{(2)} \in L^2(\mathbb{P})$.*

**Sketch:** $L^2(\mathbb{P})$ is a complete Hilbert space (Riesz–Fischer).
`cauchySeq_bootSumLp` shows $(S_J)$ is a Cauchy sequence in $L^2$; by completeness, it
converges in $L^2$ to a limit $S^{(2)}$.

**Reference.** Rudin, *Real and Complex Analysis*, Theorem 3.11 (Riesz–Fischer: $L^2$ is complete).
-/
theorem exists_L2_limit_bootSum :
    ∃ S : Lp ℝ 2 P, Tendsto (bootSumLp (ξ := ξ) hmem) atTop (𝓝 S) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_bootSumLp hmem hmean hindep hvar)

end SteinGate
