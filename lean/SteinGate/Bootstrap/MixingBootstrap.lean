/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Bounded-case discharge of the `StationaryAlphaMixing` variance bound (Davydov via M2a)

`lean/SteinGate/BorelCantelli.lean` carries the N3 hypothesis interface
`StationaryAlphaMixing` (Künsch 1989, Theorem 2), whose analytic residue is the
per-`B` variance bound

    Var(R_B) ≤ mixRemainderVar Γ B = (Σ'_d Γ d) · remainderVar B

against a summable covariance envelope `Γ`.  The interface docstring notes that
"the `R_B` are sums of bounded functions of the mixing field" — and for *bounded*
summands the Davydov step degenerates to the bounded covariance bound M2a
(`abs_cov_le_four_mul_alphaMixCoef`, `lean/SteinGate/CovarianceBound.lean`), whose
finite-family consequence `abs_var_sum_le_sum_covBound` is already kernel-proved
in `lean/SteinGate/BlockingCLT.lean`.  This file closes the gap between the two:

* `sum_dist_le_two_tsum` — the lag-collection bound
  `Σ_{k ∈ s} Γ(dist j k) ≤ 2 Σ'_d Γ d` (each lag is attained by at most two
  sites, one on each side of `j`);
* `double_sum_c_covBound_le` — the weighted double sum
  `Σ_{j,k ∈ [B,J)} c_j c_k Γ(dist j k) ≤ mixRemainderVar Γ B`
  (AM–GM `c_j c_k ≤ (c_j² + c_k²)/2`, lag symmetry, and the `c²`-tail);
* `variance_truncSum_le_mixRemainderVar` — **the discharged `hvar` field**: for
  uniformly bounded measurable summands `ξ_j` with per-pair covariance bound
  `|Cov(ξ_j, ξ_k)| ≤ Γ(dist j k)`, the truncated remainder
  `R_B = Σ_{j ∈ [B,J)} c_j ξ_j` satisfies `Var(R_B) ≤ mixRemainderVar Γ B`;
* `StationaryAlphaMixing.ofBoundedCov` — the constructor: the same data
  (plus centering and the Künsch rate-condition bookkeeping fields) assembles a
  full `StationaryAlphaMixing` structure, so
  `bootstrap_remainder_tendsto_ae_of_stationary_mixing` applies with **no
  user-side variance analysis left**.  For field functionals the per-pair
  hypothesis is exactly M2a with `Γ d = 4 M² α(d)`: summability of `Γ` reduces
  to summability of `α`.

What remains user-side after this file: the per-pair covariance bound itself
(M2a supplies it for σ-algebra-measurable bounded functionals of a mixing
field), the centering, and the Künsch condition-(H) bookkeeping `Σ_k
α(k)^{δ/(2+δ)} < ∞` carried by the structure for documentation.  The genuinely
unbounded Davydov inequality (moment case) stays open — it is the same gap as
the `BoundedFunctoriality` unbounded half (Rio 2017 §1.4).
-/
import Mathlib
import SteinGate.Bootstrap.BorelCantelli
import SteinGate.Lattice.BlockingCLT
import SteinGate.Lattice.Mixing
import SteinGate.Lattice.KunschDecay

namespace SteinGate

open Real Filter Topology MeasureTheory ProbabilityTheory

/-- **Lag-collection bound.** *For nonnegative summable `Γ` and any site `j`,*
`Σ_{k ∈ s} Γ(dist j k) ≤ 2 Σ'_d Γ d` *— each lag `d` is attained by at most two
`k` (namely `j − d` and `j + d`), one in each of the half-ranges `k ≤ j`,
`j < k`.* -/
theorem sum_dist_le_two_tsum {Γ : ℕ → ℝ} (hΓ0 : ∀ d, 0 ≤ Γ d)
    (hΓs : Summable Γ) (j : ℕ) (s : Finset ℕ) :
    ∑ k ∈ s, Γ (Nat.dist j k) ≤ 2 * ∑' d, Γ d := by
  classical
  have hsplit := Finset.filter_union_filter_not_eq (fun k => k ≤ j) s
  have hdisj := Finset.disjoint_filter_filter_not s s (fun k => k ≤ j)
  have hside : ∀ t : Finset ℕ, Set.InjOn (fun k => Nat.dist j k) t →
      ∑ k ∈ t, Γ (Nat.dist j k) ≤ ∑' d, Γ d := by
    intro t hinj
    calc ∑ k ∈ t, Γ (Nat.dist j k)
        = ∑ d ∈ t.image (fun k => Nat.dist j k), Γ d :=
          (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑' d, Γ d := hΓs.sum_le_tsum _ (fun d _ => hΓ0 d)
  have h1 : ∑ k ∈ s.filter (fun k => k ≤ j), Γ (Nat.dist j k) ≤ ∑' d, Γ d := by
    refine hside _ ?_
    intro x hx y hy h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    dsimp only at h
    rw [Nat.dist_eq_sub_of_le_right hx.2, Nat.dist_eq_sub_of_le_right hy.2] at h
    omega
  have h2 : ∑ k ∈ s.filter (fun k => ¬ k ≤ j), Γ (Nat.dist j k) ≤ ∑' d, Γ d := by
    refine hside _ ?_
    intro x hx y hy h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    dsimp only at h
    rw [Nat.dist_eq_sub_of_le (le_of_not_ge hx.2),
      Nat.dist_eq_sub_of_le (le_of_not_ge hy.2)] at h
    omega
  calc ∑ k ∈ s, Γ (Nat.dist j k)
      = ∑ k ∈ s.filter (fun k => k ≤ j), Γ (Nat.dist j k)
        + ∑ k ∈ s.filter (fun k => ¬ k ≤ j), Γ (Nat.dist j k) := by
        rw [← Finset.sum_union hdisj, hsplit]
    _ ≤ 2 * ∑' d, Γ d := by linarith

/-- **The weighted double sum against the covariance envelope.**
*`Σ_{j,k ∈ [B,J)} c_j c_k Γ(dist j k) ≤ mixRemainderVar Γ B`.*  AM–GM
`c_j c_k ≤ (c_j² + c_k²)/2` symmetrizes the weight to `c_j²`; the lag-collection
bound handles the inner sum; the `c²`-tail closes with
`remainderVar B = 2 Σ'_i c_{i+B}²`. -/
theorem double_sum_c_covBound_le {Γ : ℕ → ℝ} (hΓ0 : ∀ d, 0 ≤ Γ d)
    (hΓs : Summable Γ) (B J : ℕ) :
    ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J, c j * c k * Γ (Nat.dist j k)
      ≤ mixRemainderVar Γ B := by
  have htsum0 : 0 ≤ ∑' d, Γ d := tsum_nonneg hΓ0
  -- AM–GM pointwise, then split and symmetrize
  have hAM : ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
      c j * c k * Γ (Nat.dist j k)
      ≤ ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
        c j ^ 2 * Γ (Nat.dist j k) := by
    have hsymm : ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
        c k ^ 2 * Γ (Nat.dist j k)
        = ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
          c j ^ 2 * Γ (Nat.dist j k) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [Nat.dist_comm]
    have hpt : ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
        c j * c k * Γ (Nat.dist j k)
        ≤ ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
          ((c j ^ 2 + c k ^ 2) / 2) * Γ (Nat.dist j k) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      have h1 : c j * c k ≤ (c j ^ 2 + c k ^ 2) / 2 := by nlinarith [sq_nonneg (c j - c k)]
      exact mul_le_mul_of_nonneg_right h1 (hΓ0 _)
    have hsplitsum : ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
        ((c j ^ 2 + c k ^ 2) / 2) * Γ (Nat.dist j k)
        = (∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
            c j ^ 2 * Γ (Nat.dist j k)
          + ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
            c k ^ 2 * Γ (Nat.dist j k)) / 2 := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    calc ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
        c j * c k * Γ (Nat.dist j k)
        ≤ ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
          ((c j ^ 2 + c k ^ 2) / 2) * Γ (Nat.dist j k) := hpt
      _ = (∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
            c j ^ 2 * Γ (Nat.dist j k)
          + ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
            c k ^ 2 * Γ (Nat.dist j k)) / 2 := hsplitsum
      _ = ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
            c j ^ 2 * Γ (Nat.dist j k) := by rw [hsymm]; ring
  -- inner lag-collection bound and the c²-tail
  have hinner : ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
      c j ^ 2 * Γ (Nat.dist j k)
      ≤ (2 * ∑' d, Γ d) * ∑ j ∈ Finset.Ico B J, c j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    calc c j ^ 2 * ∑ k ∈ Finset.Ico B J, Γ (Nat.dist j k)
        ≤ c j ^ 2 * (2 * ∑' d, Γ d) :=
          mul_le_mul_of_nonneg_left
            (sum_dist_le_two_tsum hΓ0 hΓs j _) (sq_nonneg _)
      _ = (2 * ∑' d, Γ d) * c j ^ 2 := by ring
  have htail : ∑ j ∈ Finset.Ico B J, c j ^ 2 ≤ ∑' i, c (i + B) ^ 2 := by
    have hsum : Summable (fun i => c (i + B) ^ 2) :=
      (summable_nat_add_iff B).mpr summable_c_sq
    calc ∑ j ∈ Finset.Ico B J, c j ^ 2
        = ∑ i ∈ Finset.range (J - B), c (B + i) ^ 2 :=
          Finset.sum_Ico_eq_sum_range (fun j => c j ^ 2) B J
      _ = ∑ i ∈ Finset.range (J - B), c (i + B) ^ 2 := by
          exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
      _ ≤ ∑' i, c (i + B) ^ 2 := hsum.sum_le_tsum _ (fun i _ => sq_nonneg _)
  calc ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
      c j * c k * Γ (Nat.dist j k)
      ≤ ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
        c j ^ 2 * Γ (Nat.dist j k) := hAM
    _ ≤ (2 * ∑' d, Γ d) * ∑ j ∈ Finset.Ico B J, c j ^ 2 := hinner
    _ ≤ (2 * ∑' d, Γ d) * ∑' i, c (i + B) ^ 2 :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (∑' d, Γ d) * (2 * ∑' i, c (i + B) ^ 2) := by ring
    _ = mixRemainderVar Γ B := by rw [mixRemainderVar, remainderVar]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The discharged `hvar` field (bounded-case Davydov).** *For uniformly
bounded measurable summands `ξ_j` with the per-pair covariance bound
`|Cov(ξ_j, ξ_k)| ≤ Γ(dist j k)` (supplied by M2a,
`abs_cov_le_four_mul_alphaMixCoef`, with `Γ d = 4 M² α(d)` for field
functionals), the truncated bootstrap remainder `R_B = Σ_{j ∈ [B,J)} c_j ξ_j`
satisfies* `Var(R_B) ≤ mixRemainderVar Γ B`. -/
theorem variance_truncSum_le_mixRemainderVar
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (ξ j))
    {M : ℝ} (hbound : ∀ j ω, |ξ j ω| ≤ M)
    {Γ : ℕ → ℝ} (hΓ0 : ∀ d, 0 ≤ Γ d) (hΓs : Summable Γ)
    (hcov : ∀ j k,
      |(∫ ω, ξ j ω * ξ k ω ∂P) - (∫ ω, ξ j ω ∂P) * (∫ ω, ξ k ω ∂P)|
        ≤ Γ (Nat.dist j k))
    (B J : ℕ) :
    variance (fun ω => ∑ j ∈ Finset.Ico B J, c j * ξ j ω) P
      ≤ mixRemainderVar Γ B := by
  set W : ℕ → Ω → ℝ := fun j ω => c j * ξ j ω with hW
  have hWm : ∀ j, Measurable (W j) := fun j => (hmeas j).const_mul (c j)
  have hWb : ∀ j ω, |W j ω| ≤ c j * M := fun j ω => by
    rw [hW]
    simp only [abs_mul, abs_of_nonneg (c_nonneg j)]
    exact mul_le_mul_of_nonneg_left (hbound j ω) (c_nonneg j)
  -- per-pair covariance bound for the weighted summands
  have hWcov : ∀ j ∈ Finset.Ico B J, ∀ k ∈ Finset.Ico B J,
      |(∫ ω, W j ω * W k ω ∂P) - (∫ ω, W j ω ∂P) * (∫ ω, W k ω ∂P)|
        ≤ c j * c k * Γ (Nat.dist j k) := by
    intro j _ k _
    have hint1 : (∫ ω, W j ω * W k ω ∂P)
        = c j * c k * ∫ ω, ξ j ω * ξ k ω ∂P := by
      rw [hW]
      simp only []
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    have hint2 : (∫ ω, W j ω ∂P) = c j * ∫ ω, ξ j ω ∂P := by
      rw [hW]; exact integral_const_mul _ _
    have hint3 : (∫ ω, W k ω ∂P) = c k * ∫ ω, ξ k ω ∂P := by
      rw [hW]; exact integral_const_mul _ _
    rw [hint1, hint2, hint3]
    have hfactor : c j * c k * (∫ ω, ξ j ω * ξ k ω ∂P)
        - c j * (∫ ω, ξ j ω ∂P) * (c k * ∫ ω, ξ k ω ∂P)
        = c j * c k * ((∫ ω, ξ j ω * ξ k ω ∂P)
            - (∫ ω, ξ j ω ∂P) * (∫ ω, ξ k ω ∂P)) := by ring
    rw [hfactor, abs_mul, abs_of_nonneg (mul_nonneg (c_nonneg j) (c_nonneg k))]
    exact mul_le_mul_of_nonneg_left (hcov j k)
      (mul_nonneg (c_nonneg j) (c_nonneg k))
  -- the finite-family variance expansion (BlockingCLT engine)
  have hengine := abs_var_sum_le_sum_covBound (μ := P) (Finset.Ico B J) W hWm
    (C := fun j => c j * M) hWb hWcov
  -- identify the variance with the second-moment difference
  have hSm : Measurable (fun ω => ∑ j ∈ Finset.Ico B J, W j ω) :=
    Finset.measurable_sum _ (fun j _ => hWm j)
  have hSb : ∀ ω, ‖∑ j ∈ Finset.Ico B J, W j ω‖
      ≤ ∑ j ∈ Finset.Ico B J, c j * M := fun ω => by
    rw [Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => hWb j ω)
  have hSmem : MemLp (fun ω => ∑ j ∈ Finset.Ico B J, W j ω) 2 P :=
    MemLp.of_bound hSm.aestronglyMeasurable _
      (Filter.Eventually.of_forall hSb)
  have hvar_eq : variance (fun ω => ∑ j ∈ Finset.Ico B J, W j ω) P
      = (∫ ω, (∑ j ∈ Finset.Ico B J, W j ω) ^ 2 ∂P)
        - (∫ ω, ∑ j ∈ Finset.Ico B J, W j ω ∂P) ^ 2 := by
    rw [variance_eq_sub hSmem]
    congr 1
  calc variance (fun ω => ∑ j ∈ Finset.Ico B J, W j ω) P
      = (∫ ω, (∑ j ∈ Finset.Ico B J, W j ω) ^ 2 ∂P)
        - (∫ ω, ∑ j ∈ Finset.Ico B J, W j ω ∂P) ^ 2 := hvar_eq
    _ ≤ |(∫ ω, (∑ j ∈ Finset.Ico B J, W j ω) ^ 2 ∂P)
        - (∫ ω, ∑ j ∈ Finset.Ico B J, W j ω ∂P) ^ 2| := le_abs_self _
    _ ≤ ∑ j ∈ Finset.Ico B J, ∑ k ∈ Finset.Ico B J,
          c j * c k * Γ (Nat.dist j k) := hengine
    _ ≤ mixRemainderVar Γ B := double_sum_c_covBound_le hΓ0 hΓs B J

/-- **Bounded-case constructor for the N3 interface** (Künsch 1989 Theorem 2,
bounded summands).  *Given uniformly bounded, measurable, centered summands
`ξ_j` with the per-pair covariance bound `|Cov(ξ_j, ξ_k)| ≤ Γ(dist j k)`
against a nonnegative summable envelope `Γ`, and a truncation schedule `J`,
the truncated remainders `R_B = Σ_{j ∈ [B, J B)} c_j ξ_j` form a
`StationaryAlphaMixing` structure* — so
`bootstrap_remainder_tendsto_ae_of_stationary_mixing` yields `R_B → 0` a.s.
with no user-side variance analysis.

The Davydov step is replaced by the kernel-proved bounded covariance route
(M2a → `abs_var_sum_le_sum_covBound` → `variance_truncSum_le_mixRemainderVar`);
for field functionals the canonical instantiation is `Γ d = 4 M² α(d)`
(`abs_cov_le_four_mul_alphaMixCoef`), so `Summable Γ` reduces to `Summable α`.
The `α`/`δ` fields record Künsch's condition (H) and stay the user's
bookkeeping, exactly as in the raw structure. -/
noncomputable def StationaryAlphaMixing.ofBoundedCov
    (α : ℕ → ℝ) (α_nonneg : ∀ k, 0 ≤ α k)
    (δ : ℝ) (δ_pos : 0 < δ)
    (summable_α_pow : Summable (fun k : ℕ => α k ^ ((δ : ℝ) / (2 + δ))))
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (ξ j))
    {M : ℝ} (hbound : ∀ j ω, |ξ j ω| ≤ M)
    (hcent : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    {Γ : ℕ → ℝ} (hΓ0 : ∀ d, 0 ≤ Γ d) (hΓs : Summable Γ)
    (hcov : ∀ j k,
      |(∫ ω, ξ j ω * ξ k ω ∂P) - (∫ ω, ξ j ω ∂P) * (∫ ω, ξ k ω ∂P)|
        ≤ Γ (Nat.dist j k))
    (J : ℕ → ℕ) :
    StationaryAlphaMixing Ω ‹MeasurableSpace Ω› P
      (fun B ω => ∑ j ∈ Finset.Ico B (J B), c j * ξ j ω) where
  α := α
  α_nonneg := α_nonneg
  δ := δ
  δ_pos := δ_pos
  summable_α_pow := summable_α_pow
  hmem := by
    intro B
    have hm : Measurable (fun ω => ∑ j ∈ Finset.Ico B (J B), c j * ξ j ω) :=
      Finset.measurable_sum _ (fun j _ => (hmeas j).const_mul (c j))
    refine MemLp.of_bound hm.aestronglyMeasurable
      (∑ j ∈ Finset.Ico B (J B), c j * M)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (c_nonneg j)]
    exact mul_le_mul_of_nonneg_left (hbound j ω) (c_nonneg j)
  hmean := by
    intro B
    have hint : ∀ j ∈ Finset.Ico B (J B),
        Integrable (fun ω => c j * ξ j ω) P := by
      intro j _
      refine Integrable.mono' (integrable_const (|c j| * M))
        ((hmeas j).const_mul (c j)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound j ω) (abs_nonneg _)
    rw [integral_finsetSum _ hint]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hcent j, mul_zero]
  Γ := Γ
  Γ_nonneg := hΓ0
  summable_Γ := hΓs
  hvar := fun B =>
    variance_truncSum_le_mixRemainderVar ξ hmeas hbound hΓ0 hΓs hcov B (J B)

/-! ## N3 CLOSED: instantiation against the paper's own σ-algebra mixing coefficient

`ofBoundedCov` above still leaves the covariance envelope `Γ` and the per-pair
bound `hcov` as user-supplied data — for a *field functional*, the natural
`Γ` is `4M²·α(d)` for the genuine σ-algebra mixing coefficient `alphaMixCoef`
of `lean/SteinGate/Mixing.lean` (M2a, `abs_cov_le_four_mul_alphaMixCoef`), and
`hcov` is exactly what that theorem delivers once the sequence `ξ` is shown
to be sequentially α-mixing (`alphaMixCoef (comap (ξ j)) (comap (ξ k)) ≤
φ (dist j k)`) in the same style as `Assumption poly-mixing` /
`Assumption exp-mixing` of the paper (Section 2.2), just for a
one-dimensional index instead of a `ℤ^d` lattice. This section closes that
last gap:

* `StationaryAlphaMixing.ofSequentialAlphaMixing` — the general instantiation:
  from a bounded, measurable, centered sequence `ξ`, a σ-algebra-level
  sequential mixing rate `φ` with `Summable φ`, and the sequential mixing
  hypothesis itself, produces a full `StationaryAlphaMixing` structure with
  **no leftover `Γ`/`hcov` analysis** — `Γ := 4M²φ`, and `hcov` is M2a
  composed with the mixing hypothesis.
* `StationaryAlphaMixing.ofSequentialExpMixing` — convenience corollary for
  exponential mixing `φ(k) = C_μ·exp(-c·k)` (`Summable φ` via
  `expDecay_implies_summable`).
* `StationaryAlphaMixing.ofSequentialPolyMixing` — convenience corollary for
  polynomial mixing `φ(k) = C_α·(k+1)^{-θ}`, `θ > 1` (`Summable φ` via
  `Real.summable_nat_rpow`, shifted by one index so `φ(0)` is finite and
  nonzero — the `k = 0` term is `Cov(ξ_j, ξ_j) = Var(ξ_j)`, which a bare
  `k^{-θ}` rate would force to `0`, degenerate).

This is the N3 obligation closed to the same standard already met by H-CLT
(#1) and M2c (#3): the residual is now a plain, falsifiable mixing-rate
summability condition — exactly the paper's own hypothesis, not an opaque
per-application covariance analysis. -/

/-- **N3 closed, general form.** *Given a bounded, measurable, centered
sequence `ξ : ℕ → Ω → ℝ` that is sequentially α-mixing — the σ-algebra
mixing coefficient between the single-site σ-algebras satisfies
`alphaMixCoef (comap (ξ j)) (comap (ξ k)) ≤ φ (dist j k)` for a nonnegative,
summable rate `φ` — the truncated bootstrap remainders `R_B = Σ_{j ∈ [B,J B)}
c_j ξ_j` form a `StationaryAlphaMixing` structure.* The covariance envelope
`Γ = 4M²φ` and the per-pair bound `hcov` are both derived in the kernel from
M2a (`abs_cov_le_four_mul_alphaMixCoef`) applied to `X = ξ j`, `Y = ξ k`
against the single-site σ-algebras `comap (ξ j)`, `comap (ξ k)` (which are
`≤` the ambient σ-algebra by `Measurable.comap_le`, and `ξ j`/`ξ k` are
measurable with respect to their own comap by `comap_measurable`); no
covariance analysis is left to the user beyond stating the mixing rate
`φ` itself. -/
noncomputable def StationaryAlphaMixing.ofSequentialAlphaMixing
    (α : ℕ → ℝ) (α_nonneg : ∀ k, 0 ≤ α k)
    (δ : ℝ) (δ_pos : 0 < δ)
    (summable_α_pow : Summable (fun k : ℕ => α k ^ ((δ : ℝ) / (2 + δ))))
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (ξ j))
    {M : ℝ} (hbound : ∀ j ω, |ξ j ω| ≤ M) (hM0 : 0 ≤ M)
    (hcent : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (hφs : Summable φ)
    (hmix : ∀ j k, alphaMixCoef P (MeasurableSpace.comap (ξ j) inferInstance)
        (MeasurableSpace.comap (ξ k) inferInstance) ≤ φ (Nat.dist j k))
    (J : ℕ → ℕ) :
    StationaryAlphaMixing Ω ‹MeasurableSpace Ω› P
      (fun B ω => ∑ j ∈ Finset.Ico B (J B), c j * ξ j ω) :=
  StationaryAlphaMixing.ofBoundedCov α α_nonneg δ δ_pos summable_α_pow ξ hmeas hbound hcent
    (Γ := fun d => 4 * M ^ 2 * φ d)
    (hΓ0 := fun d => mul_nonneg (by positivity) (hφ0 d))
    (hΓs := hφs.mul_left (4 * M ^ 2))
    (hcov := fun j k => by
      have hmM : MeasurableSpace.comap (ξ j) inferInstance ≤ ‹MeasurableSpace Ω› :=
        (hmeas j).comap_le
      have hmN : MeasurableSpace.comap (ξ k) inferInstance ≤ ‹MeasurableSpace Ω› :=
        (hmeas k).comap_le
      have hXm : Measurable[MeasurableSpace.comap (ξ j) inferInstance] (ξ j) :=
        comap_measurable (ξ j)
      have hYm : Measurable[MeasurableSpace.comap (ξ k) inferInstance] (ξ k) :=
        comap_measurable (ξ k)
      calc |(∫ ω, ξ j ω * ξ k ω ∂P) - (∫ ω, ξ j ω ∂P) * (∫ ω, ξ k ω ∂P)|
          ≤ 4 * M * M * alphaMixCoef P (MeasurableSpace.comap (ξ j) inferInstance)
              (MeasurableSpace.comap (ξ k) inferInstance) :=
            abs_cov_le_four_mul_alphaMixCoef hmM hmN hXm hYm (hbound j) (hbound k) hM0 hM0
        _ ≤ 4 * M * M * φ (Nat.dist j k) :=
            mul_le_mul_of_nonneg_left (hmix j k) (by positivity)
        _ = 4 * M ^ 2 * φ (Nat.dist j k) := by ring)
    J

/-- **N3 closed, exponential-mixing corollary.** *Same as
`ofSequentialAlphaMixing`, specialized to exponential sequential mixing
`alphaMixCoef (comap (ξ j)) (comap (ξ k)) ≤ C_μ · exp(-c_rate · dist j k)`.*
Matches `Assumption exp-mixing` of the paper for a one-dimensional index;
`Summable φ` is `expDecay_implies_summable` (`KunschDecay.lean`). -/
noncomputable def StationaryAlphaMixing.ofSequentialExpMixing
    (α : ℕ → ℝ) (α_nonneg : ∀ k, 0 ≤ α k)
    (δ : ℝ) (δ_pos : 0 < δ)
    (summable_α_pow : Summable (fun k : ℕ => α k ^ ((δ : ℝ) / (2 + δ))))
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (ξ j))
    {M : ℝ} (hbound : ∀ j ω, |ξ j ω| ≤ M) (hM0 : 0 ≤ M)
    (hcent : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    {Cμ cRate : ℝ} (hCμ : 0 ≤ Cμ) (hcRate : 0 < cRate)
    (hmix : ∀ j k, alphaMixCoef P (MeasurableSpace.comap (ξ j) inferInstance)
        (MeasurableSpace.comap (ξ k) inferInstance)
        ≤ Cμ * Real.exp (-cRate * (Nat.dist j k : ℝ)))
    (J : ℕ → ℕ) :
    StationaryAlphaMixing Ω ‹MeasurableSpace Ω› P
      (fun B ω => ∑ j ∈ Finset.Ico B (J B), c j * ξ j ω) :=
  StationaryAlphaMixing.ofSequentialAlphaMixing α α_nonneg δ δ_pos summable_α_pow ξ hmeas
    hbound hM0 hcent
    (φ := fun k => Cμ * Real.exp (-cRate * (k : ℝ)))
    (hφ0 := fun k => mul_nonneg hCμ (Real.exp_nonneg _))
    (hφs := (expDecay_implies_summable hcRate).mul_left Cμ)
    hmix J

/-- **N3 closed, polynomial-mixing corollary.** *Same as
`ofSequentialAlphaMixing`, specialized to polynomial sequential mixing
`alphaMixCoef (comap (ξ j)) (comap (ξ k)) ≤ C_α · (dist j k + 1)^{-θ}` for
`θ > 1`.* Matches `Assumption poly-mixing` of the paper (one-dimensional
threshold `θ > 1`, the `d = 1` case of the `Z^d` threshold `θ > d`); the
`+1` shift keeps `φ(0)` finite and nonzero (the `d = 0` lag is `Var(ξ_j)`
itself, which a bare `k^{-θ}` rate would force to `0`). `Summable φ` is
`Real.summable_nat_rpow` (`p = -θ < -1`) composed with the index shift
`summable_nat_add_iff`. -/
noncomputable def StationaryAlphaMixing.ofSequentialPolyMixing
    (α : ℕ → ℝ) (α_nonneg : ∀ k, 0 ≤ α k)
    (δ : ℝ) (δ_pos : 0 < δ)
    (summable_α_pow : Summable (fun k : ℕ => α k ^ ((δ : ℝ) / (2 + δ))))
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ j, Measurable (ξ j))
    {M : ℝ} (hbound : ∀ j ω, |ξ j ω| ≤ M) (hM0 : 0 ≤ M)
    (hcent : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    {Cα θ : ℝ} (hCα : 0 ≤ Cα) (hθ : 1 < θ)
    (hmix : ∀ j k, alphaMixCoef P (MeasurableSpace.comap (ξ j) inferInstance)
        (MeasurableSpace.comap (ξ k) inferInstance)
        ≤ Cα * ((Nat.dist j k : ℝ) + 1) ^ (-θ))
    (J : ℕ → ℕ) :
    StationaryAlphaMixing Ω ‹MeasurableSpace Ω› P
      (fun B ω => ∑ j ∈ Finset.Ico B (J B), c j * ξ j ω) := by
  have hsummable : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-θ)) := by
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-θ)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have hshift := (summable_nat_add_iff 1).mpr hbase
    refine hshift.congr (fun k => ?_)
    norm_num
  exact StationaryAlphaMixing.ofSequentialAlphaMixing α α_nonneg δ δ_pos summable_α_pow ξ hmeas
    hbound hM0 hcent
    (φ := fun k => Cα * ((k : ℝ) + 1) ^ (-θ))
    (hφ0 := fun k => mul_nonneg hCα (Real.rpow_nonneg (by positivity) _))
    (hφs := hsummable.mul_left Cα)
    hmix J

end SteinGate
