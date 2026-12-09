/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12-EXT-D: General d-field multivariate independence Cramér–von Mises statistic

This module closes the finite-sample, rank-invariance, null-factorization, randomisation
invariance, and continuum-integrated closed-form foundations of the general `d`-field
multivariate independence Cramér–von Mises test (`OPEN_OBLIGATIONS.md` row 37, extending
`bkrStat` from `k = 2` to arbitrary `d` co-located random fields). It consumes the
bivariate benchmark (`SteinGate.CvM.BivariateIndependenceCvM`), the general-`d` unit-cube
Fubini/computing infrastructure (`SteinGate.CvM.GeneralDCvMComputingFormula`), and the
permutation-reindexing machinery (`SteinGate.Spatial.IndependenceOfComponents`).

Two complementary representations are formalized in parallel:
1. The finite-sample rank-based Blum–Kiefer–Rosenblatt-style statistic `dFieldBkrStat`
   for `d` co-located fields `X : Fin d → ι → Ω → ℝ` over a finite site set `s : Finset ι`,
   reducing to an exact `O(n² d)` closed form in terms of `dFieldJointRankCount` and
   `dFieldRankCount` (`dFieldBkrStat_computing_formula`), recovering `bkrStat` at `d = 2`
   (`dFieldBkrStat_d2_eq_bkrStat`), lying in `[0, 1]`, satisfying separate strictly-monotone
   rank invariance (`dFieldBkrStat_comp_strictMono`), and admitting population-level null
   factorization and `d`-field permutation invariance under `iIndepFun`.
2. The continuum-integrated `[0,1]^d` `d`-field independence statistic `dFieldContIndepCvM`,
   whose squared discrepancy integrates by Fubini factorization over `unitCube d` into an
   exact `O(n² d)` closed form (`dFieldContIndepCvM_computing_formula`).

What this file does NOT claim: no asymptotic null distribution, empirical-process weak
convergence, or Karhunen–Loève weighted chi-square limit is formalized for `dFieldBkrStat`
or `dFieldContIndepCvM`.

## Roadmap

- ✔ `dFieldJointEdf`, `dFieldMargEdf`, `dFieldBkrStat` — empirical CDFs and `d`-field statistic
- ✔ `dFieldJointRankCount`, `dFieldRankCount` — `d`-field joint and marginal rank counts
- ✔ `dFieldBkrStat_computing_formula` — exact `O(n² d)` rank-count closed form for `1 ≤ d`
- ✔ `dFieldBkrStat_nonneg`, `dFieldBkrStat_le_one` — deterministic `[0, 1]` range bounds
- ✔ `dFieldBkrStat_d2_eq_bkrStat` — exact regression to `bkrStat` at `d = 2`
- ✔ `dFieldBkrStat_comp_strictMono` — invariance under coordinatewise strictly monotone maps
- ✔ `dFieldJointRankCount_eq_of_comonotone`, `dFieldBkrStat_eq_zero_of_product_ranks` — structural extremes
- ✔ `dField_integral_jointThreshold_eq_prod_of_iIndepFun`,
  `dField_integral_jointIndicator_eq_prod_of_iIndepFun`,
  `dField_integral_jointRankCount_eq_of_iIndepFun` — population null factorization
- ✔ `identDistrib_dField_perm_of_iIndepFun`, `identDistrib_dFieldStat_perm_of_iIndepFun`,
  `identDistrib_dFieldBkrStat_perm_of_iIndepFun` — randomisation invariance across `d` fields
- ✔ `dFieldCubeJointEdf`, `dFieldCubeMargEdf`, `dFieldContIndepCvM` — continuum `[0,1]^d` statistic
- ✔ `integral_dFieldCubeJointEdf_sq`, `dFieldContIndepCvM_computing_formula` — Fubini `O(n² d)` closed forms
- ⏳ asymptotic null law (multivariate Donsker tightness and product-bridge KL/χ² spectrum) — open downstream work
- ✗ finite-sample critical values and mixing extensions — deliberately not formalized here

Status markers: `✔` formalized and building clean, `✗` deliberately not
formalized, `⏳` pending (a downstream file owns it), `🔄` in progress.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.CopulaGoodnessOfFitCvM
import SteinGate.Spatial.IndependenceOfComponents

open MeasureTheory ProbabilityTheory Finset

namespace SteinGate

/-! ## Definitions for `d` co-located fields -/

/-- **Empirical joint CDF** of `d` co-located fields `X : Fin d → ι → Ω → ℝ` over the finite
sample `s : Finset ι`, evaluated at threshold vector `x : Fin d → ℝ`. -/
noncomputable def dFieldJointEdf {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s, ∏ m : Fin d, if X m a ω ≤ x m then (1 : ℝ) else 0

/-- **Empirical marginal CDF** of field `m : Fin d` over `s : Finset ι`, at threshold `t : ℝ`. -/
noncomputable def dFieldMargEdf {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (m : Fin d) (s : Finset ι) (t : ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s, if X m a ω ≤ t then (1 : ℝ) else 0

/-- **The `d`-field multivariate independence CvM statistic**: the average squared empirical
discrepancy between the `d`-field joint EDF and the product of the `d` marginal EDFs,
evaluated at the `n` observed sample tuples `(X 0 k ω, …, X (d-1) k ω)`. -/
noncomputable def dFieldBkrStat {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ k ∈ s,
    (dFieldJointEdf X s (fun m => X m k ω) ω -
      ∏ m : Fin d, dFieldMargEdf X m s (X m k ω) ω) ^ 2

/-- **`d`-field joint rank count**: the number of sample sites `a ∈ s` dominated by `k` in
every field `m : Fin d`, i.e. `∀ m, X m a ω ≤ X m k ω`. -/
noncomputable def dFieldJointRankCount {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) : ℕ :=
  (s.filter (fun a => ∀ m : Fin d, X m a ω ≤ X m k ω)).card

/-- **Marginal rank count** of field `m : Fin d` at sample site `k`. -/
noncomputable def dFieldRankCount {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (m : Fin d) (s : Finset ι) (k : ι) (ω : Ω) : ℕ :=
  (s.filter (fun a => X m a ω ≤ X m k ω)).card

/-! ## Exact `O(n² d)` rank-count computing formula -/

private theorem prod_ite_zero_eq {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    [Decidable (∀ m : Fin d, P m)] :
    (∏ m : Fin d, if P m then (1 : ℝ) else 0) = if ∀ m : Fin d, P m then 1 else 0 := by
  by_cases h : ∀ m : Fin d, P m
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun m _ => ite_eq_left (h m)
  · rw [ite_eq_right h]
    obtain ⟨m₀, hm₀⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ m₀) (ite_eq_right hm₀)

/-- Express `dFieldJointEdf` evaluated at sample point `k` in terms of `dFieldJointRankCount`. -/
theorem dFieldJointEdf_eq_jointRankCount {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    dFieldJointEdf X s (fun m => X m k ω) ω
      = (s.card : ℝ)⁻¹ * (dFieldJointRankCount X s k ω : ℝ) := by
  unfold dFieldJointEdf dFieldJointRankCount
  congr 1
  have hsum : (∑ a ∈ s, ∏ m : Fin d, if X m a ω ≤ X m k ω then (1 : ℝ) else 0)
      = ∑ a ∈ s, if (∀ m : Fin d, X m a ω ≤ X m k ω) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun a _ => prod_ite_zero_eq (fun m => X m a ω ≤ X m k ω)
  rw [hsum, Finset.sum_boole]

/-- Express `dFieldMargEdf` evaluated at sample point `k` in terms of `dFieldRankCount`. -/
theorem dFieldMargEdf_eq_rankCount {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (m : Fin d) (s : Finset ι) (k : ι) (ω : Ω) :
    dFieldMargEdf X m s (X m k ω) ω
      = (s.card : ℝ)⁻¹ * (dFieldRankCount X m s k ω : ℝ) := by
  unfold dFieldMargEdf dFieldRankCount
  congr 1
  rw [Finset.sum_boole]

/-- **Exact `O(n² d)` closed-form computing formula for `dFieldBkrStat`.**
For `1 ≤ d` and any nonempty finite sample `s` of size `n = s.card`,
$$\mathrm{dFieldBkrStat}(X, s)(\omega)
  = \frac{1}{n^{2d+1}} \sum_{k \in s} \Bigl(n^{d-1} N_k - \prod_{m=0}^{d-1} R_{k,m}\Bigr)^2,$$
where `N_k` is `dFieldJointRankCount` and `R_{k,m}` is `dFieldRankCount`. The `1 ≤ d` guard is
essential: at `d = 0`, `n^(0 - 1) = 1` whereas the empty marginal product is `1`, so `n·1 - 1`
would mismatch `1 - 1 = 0`. -/
theorem dFieldBkrStat_computing_formula {d : ℕ} (hd : 1 ≤ d) {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (hs : s.Nonempty) (ω : Ω) :
    dFieldBkrStat X s ω =
      (∑ k ∈ s, ((s.card : ℝ) ^ (d - 1) * (dFieldJointRankCount X s k ω : ℝ)
          - ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ)) ^ 2)
        / (s.card : ℝ) ^ (2 * d + 1) := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hn_ne : (s.card : ℝ) ≠ 0 := hn_pos.ne'
  have hpow_ne : (s.card : ℝ) ^ d ≠ 0 := pow_ne_zero d hn_ne
  have hd_pow : (s.card : ℝ) ^ d = (s.card : ℝ) ^ (d - 1) * (s.card : ℝ) := by
    calc (s.card : ℝ) ^ d
        = (s.card : ℝ) ^ ((d - 1) + 1) := by rw [Nat.sub_add_cancel hd]
      _ = (s.card : ℝ) ^ (d - 1) * (s.card : ℝ) := pow_succ _ _
  unfold dFieldBkrStat
  have hterm : ∀ k ∈ s,
      (dFieldJointEdf X s (fun m => X m k ω) ω
        - ∏ m : Fin d, dFieldMargEdf X m s (X m k ω) ω) ^ 2
        = ((s.card : ℝ) ^ (d - 1) * (dFieldJointRankCount X s k ω : ℝ)
            - ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ)) ^ 2
          / (s.card : ℝ) ^ (2 * d) := by
    intro k _
    rw [dFieldJointEdf_eq_jointRankCount,
      Finset.prod_congr rfl (fun m _ => dFieldMargEdf_eq_rankCount X m s k ω)]
    have hprod : (∏ m : Fin d, (s.card : ℝ)⁻¹ * (dFieldRankCount X m s k ω : ℝ))
        = ((s.card : ℝ) ^ d)⁻¹ * ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    have hdiff : (s.card : ℝ)⁻¹ * (dFieldJointRankCount X s k ω : ℝ)
        - ((s.card : ℝ) ^ d)⁻¹ * ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ)
        = ((s.card : ℝ) ^ (d - 1) * (dFieldJointRankCount X s k ω : ℝ)
            - ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ)) / (s.card : ℝ) ^ d := by
      rw [eq_div_iff hpow_ne, sub_mul]
      have h1 : (s.card : ℝ)⁻¹ * (dFieldJointRankCount X s k ω : ℝ) * (s.card : ℝ) ^ d
          = (s.card : ℝ) ^ (d - 1) * (dFieldJointRankCount X s k ω : ℝ) := by
        rw [hd_pow]
        calc (s.card : ℝ)⁻¹ * (dFieldJointRankCount X s k ω : ℝ)
              * ((s.card : ℝ) ^ (d - 1) * (s.card : ℝ))
            = ((s.card : ℝ)⁻¹ * (s.card : ℝ))
                * ((s.card : ℝ) ^ (d - 1) * (dFieldJointRankCount X s k ω : ℝ)) := by ring
          _ = (s.card : ℝ) ^ (d - 1) * (dFieldJointRankCount X s k ω : ℝ) := by
              rw [inv_mul_cancel₀ hn_ne, one_mul]
      have h2 : ((s.card : ℝ) ^ d)⁻¹ * (∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ))
            * (s.card : ℝ) ^ d
          = ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ) := by
        calc ((s.card : ℝ) ^ d)⁻¹ * (∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ))
              * (s.card : ℝ) ^ d
            = (((s.card : ℝ) ^ d)⁻¹ * (s.card : ℝ) ^ d)
                * ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ) := by ring
          _ = ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ) := by
              rw [inv_mul_cancel₀ hpow_ne, one_mul]
      rw [h1, h2]
    rw [hprod, hdiff, div_pow, ← pow_mul, mul_comm d 2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, inv_mul_eq_div, div_div, ← pow_succ]

/-! ## Bounds, `d = 2` regression, rank invariance, and structural extremes -/

/-- `dFieldBkrStat` is always nonnegative. -/
theorem dFieldBkrStat_nonneg {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (ω : Ω) :
    0 ≤ dFieldBkrStat X s ω := by
  unfold dFieldBkrStat
  positivity

/-- `dFieldJointEdf` is always nonnegative. -/
theorem dFieldJointEdf_nonneg {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (x : Fin d → ℝ) (ω : Ω) :
    0 ≤ dFieldJointEdf X s x ω := by
  unfold dFieldJointEdf
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- `dFieldJointEdf` never exceeds `1`. -/
theorem dFieldJointEdf_le_one {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (x : Fin d → ℝ) (ω : Ω) :
    dFieldJointEdf X s x ω ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [dFieldJointEdf]
  · have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    unfold dFieldJointEdf
    have hsum : (∑ a ∈ s, ∏ m : Fin d, if X m a ω ≤ x m then (1 : ℝ) else 0) ≤ (s.card : ℝ) := by
      calc ∑ a ∈ s, ∏ m : Fin d, (if X m a ω ≤ x m then (1 : ℝ) else 0)
          ≤ ∑ _a ∈ s, (1 : ℝ) := Finset.sum_le_sum fun _ _ =>
            Finset.prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num)
              (fun _ _ => by split_ifs <;> norm_num)
        _ = (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    calc (s.card : ℝ)⁻¹ * ∑ a ∈ s, ∏ m : Fin d, (if X m a ω ≤ x m then (1 : ℝ) else 0)
        ≤ (s.card : ℝ)⁻¹ * (s.card : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- `dFieldMargEdf` is always nonnegative. -/
theorem dFieldMargEdf_nonneg {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (m : Fin d) (s : Finset ι) (t : ℝ) (ω : Ω) :
    0 ≤ dFieldMargEdf X m s t ω := by
  unfold dFieldMargEdf
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- `dFieldMargEdf` never exceeds `1`. -/
theorem dFieldMargEdf_le_one {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (m : Fin d) (s : Finset ι) (t : ℝ) (ω : Ω) :
    dFieldMargEdf X m s t ω ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [dFieldMargEdf]
  · have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    unfold dFieldMargEdf
    have hsum : (∑ a ∈ s, if X m a ω ≤ t then (1 : ℝ) else 0) ≤ (s.card : ℝ) := by
      calc ∑ a ∈ s, (if X m a ω ≤ t then (1 : ℝ) else 0)
          ≤ ∑ _a ∈ s, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    calc (s.card : ℝ)⁻¹ * ∑ a ∈ s, (if X m a ω ≤ t then (1 : ℝ) else 0)
        ≤ (s.card : ℝ)⁻¹ * (s.card : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- **Uniform `[0, 1]` range bound for `dFieldBkrStat`**: `dFieldBkrStat X s ω ≤ 1` for every
dimension `d`, finite sample `s` (including `∅`), and `ω`. -/
theorem dFieldBkrStat_le_one {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (ω : Ω) :
    dFieldBkrStat X s ω ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [dFieldBkrStat]
  · have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    unfold dFieldBkrStat
    have hterm : ∀ k ∈ s,
        (dFieldJointEdf X s (fun m => X m k ω) ω
          - ∏ m : Fin d, dFieldMargEdf X m s (X m k ω) ω) ^ 2 ≤ 1 := by
      intro k _
      have hj0 := dFieldJointEdf_nonneg X s (fun m => X m k ω) ω
      have hj1 := dFieldJointEdf_le_one X s (fun m => X m k ω) ω
      have hp0 : 0 ≤ ∏ m : Fin d, dFieldMargEdf X m s (X m k ω) ω :=
        Finset.prod_nonneg fun m _ => dFieldMargEdf_nonneg X m s (X m k ω) ω
      have hp1 : (∏ m : Fin d, dFieldMargEdf X m s (X m k ω) ω) ≤ 1 :=
        Finset.prod_le_one₀ (fun m _ => dFieldMargEdf_nonneg X m s (X m k ω) ω)
          (fun m _ => dFieldMargEdf_le_one X m s (X m k ω) ω)
      set u : ℝ := dFieldJointEdf X s (fun m => X m k ω) ω
        - ∏ m : Fin d, dFieldMargEdf X m s (X m k ω) ω
      have hu : 0 ≤ (1 - u) * (1 + u) := mul_nonneg (by linarith) (by linarith)
      linarith [show u ^ 2 = 1 - (1 - u) * (1 + u) by ring]
    have hsum : (∑ k ∈ s,
        (dFieldJointEdf X s (fun m => X m k ω) ω
          - ∏ m : Fin d, dFieldMargEdf X m s (X m k ω) ω) ^ 2) ≤ (s.card : ℝ) := by
      calc ∑ k ∈ s, (dFieldJointEdf X s (fun m => X m k ω) ω
            - ∏ m : Fin d, dFieldMargEdf X m s (X m k ω) ω) ^ 2
          ≤ ∑ _k ∈ s, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    calc (s.card : ℝ)⁻¹ * ∑ k ∈ s, (dFieldJointEdf X s (fun m => X m k ω) ω
            - ∏ m : Fin d, dFieldMargEdf X m s (X m k ω) ω) ^ 2
        ≤ (s.card : ℝ)⁻¹ * (s.card : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- **`d = 2` regression**: `dFieldBkrStat ![X, Y] s ω = bkrStat X Y s ω`. -/
theorem dFieldBkrStat_d2_eq_bkrStat {Ω ι : Type*}
    (X Y : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) :
    dFieldBkrStat ![X, Y] s ω = bkrStat X Y s ω := by
  unfold dFieldBkrStat bkrStat
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hj : dFieldJointEdf ![X, Y] s (fun m => ![X, Y] m k ω) ω
      = jointEdf X Y s (X k ω) (Y k ω) ω := by
    unfold dFieldJointEdf jointEdf
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    by_cases h1 : X a ω ≤ X k ω <;> by_cases h2 : Y a ω ≤ Y k ω <;> simp [h1, h2]
  have hm0 : dFieldMargEdf ![X, Y] 0 s (![X, Y] 0 k ω) ω = margEdfX X s (X k ω) ω := by
    unfold dFieldMargEdf margEdfX
    dsimp only [Matrix.cons_val_zero, Matrix.head_cons]
    congr 1
  have hm1 : dFieldMargEdf ![X, Y] 1 s (![X, Y] 1 k ω) ω = margEdfY Y s (Y k ω) ω := by
    unfold dFieldMargEdf margEdfY
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
    congr 1
  rw [Fin.prod_univ_two, hj, hm0, hm1]

/-- Marginal rank counts are invariant under strictly monotone reparametrization of field `m`. -/
theorem dFieldRankCount_comp_strictMono {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (m : Fin d) (s : Finset ι) (k : ι) (ω : Ω)
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ m', StrictMono (φ m')) :
    dFieldRankCount (fun m' i ω' => φ m' (X m' i ω')) m s k ω = dFieldRankCount X m s k ω := by
  unfold dFieldRankCount
  congr 1
  exact Finset.filter_congr fun _ _ => (hφ m).le_iff_le

/-- Joint rank counts are invariant under separate strictly monotone reparametrizations. -/
theorem dFieldJointRankCount_comp_strictMono {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ m, StrictMono (φ m)) :
    dFieldJointRankCount (fun m i ω' => φ m (X m i ω')) s k ω = dFieldJointRankCount X s k ω := by
  unfold dFieldJointRankCount
  congr 1
  exact Finset.filter_congr fun _ _ => forall_congr' fun m => (hφ m).le_iff_le

/-- The `d`-field joint EDF at a transformed sample point equals the original joint EDF. -/
theorem dFieldJointEdf_comp_strictMono {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ m, StrictMono (φ m)) :
    dFieldJointEdf (fun m i ω' => φ m (X m i ω')) s (fun m => φ m (X m k ω)) ω
      = dFieldJointEdf X s (fun m => X m k ω) ω := by
  unfold dFieldJointEdf
  congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun m _ => ?_
  exact if_congr (hφ m).le_iff_le rfl rfl

/-- Each marginal EDF at a transformed sample point equals the original marginal EDF. -/
theorem dFieldMargEdf_comp_strictMono {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (m : Fin d) (s : Finset ι) (k : ι) (ω : Ω)
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ m', StrictMono (φ m')) :
    dFieldMargEdf (fun m' i ω' => φ m' (X m' i ω')) m s (φ m (X m k ω)) ω
      = dFieldMargEdf X m s (X m k ω) ω := by
  unfold dFieldMargEdf
  congr 1
  exact Finset.sum_congr rfl fun _ _ => if_congr (hφ m).le_iff_le rfl rfl

/-- **Rank invariance of `dFieldBkrStat`**: invariant under separate strictly monotone
reparametrizations `φ m` applied independently to each field `m : Fin d`. -/
theorem dFieldBkrStat_comp_strictMono {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (ω : Ω)
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ m, StrictMono (φ m)) :
    dFieldBkrStat (fun m i ω' => φ m (X m i ω')) s ω = dFieldBkrStat X s ω := by
  unfold dFieldBkrStat
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dFieldJointEdf_comp_strictMono X s k ω hφ,
    Finset.prod_congr rfl (fun m _ => dFieldMargEdf_comp_strictMono X m s k ω hφ)]

/-- **Comonotonic collapse**: if all `d` fields induce the same weak comparison against sample
point `k` as field `m₀` on `s`, then the joint rank count equals the marginal rank count of
field `m₀`. -/
theorem dFieldJointRankCount_eq_of_comonotone {d : ℕ} {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (m₀ : Fin d) (s : Finset ι) (k : ι) (ω : Ω)
    (hcomon : ∀ m a, a ∈ s → (X m a ω ≤ X m k ω ↔ X m₀ a ω ≤ X m₀ k ω)) :
    dFieldJointRankCount X s k ω = dFieldRankCount X m₀ s k ω := by
  unfold dFieldJointRankCount dFieldRankCount
  congr 1
  exact Finset.filter_congr fun a ha =>
    ⟨fun h => h m₀, fun h m => (hcomon m a ha).mpr h⟩

/-- **Product-rank vanishing**: if `n^(d-1) · N_k = ∏_m R_{k,m}` at every sample site `k ∈ s`
(with `1 ≤ d`), then `dFieldBkrStat X s ω = 0`. -/
theorem dFieldBkrStat_eq_zero_of_product_ranks {d : ℕ} (hd : 1 ≤ d) {Ω ι : Type*}
    (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (ω : Ω)
    (hprod : ∀ k ∈ s, (s.card : ℝ) ^ (d - 1) * (dFieldJointRankCount X s k ω : ℝ)
        = ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ)) :
    dFieldBkrStat X s ω = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · unfold dFieldBkrStat
    simp
  · rw [dFieldBkrStat_computing_formula hd X s hs ω]
    have hnum : ∑ k ∈ s, ((s.card : ℝ) ^ (d - 1) * (dFieldJointRankCount X s k ω : ℝ)
        - ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ)) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hprod k hk]
      ring
    rw [hnum]
    simp

/-! ## Population null factorization and randomisation invariance under `iIndepFun` -/

private lemma integrable_prod_ite_one_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (P : Fin d → Ω → Prop)
    [∀ m, DecidablePred (P m)]
    (hP : ∀ m, MeasurableSet {ω | P m ω}) :
    Integrable (fun ω => ∏ m : Fin d, if P m ω then (1 : ℝ) else 0) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
  · exact (Finset.measurable_prod Finset.univ fun m _ =>
      Measurable.ite (hP m) measurable_const measurable_const).aestronglyMeasurable
  · refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ ∏ m : Fin d, if P m ω then (1 : ℝ) else 0 :=
      Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num
    have h1 : (∏ m : Fin d, if P m ω then (1 : ℝ) else 0) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num)
        (fun _ _ => by split_ifs <;> norm_num)
    exact ⟨by linarith, h1⟩

/-- **Fixed-threshold null factorization**: under mutual independence of the `d` fields
(`iIndepFun (fun m ω a => X m a ω) μ`), the expectation of the joint threshold indicator at
any site `a : ι` and threshold `x : Fin d → ℝ` factors into the product of marginal expectations. -/
theorem dField_integral_jointThreshold_eq_prod_of_iIndepFun
    {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Fin d → ι → Ω → ℝ)
    (hXmeas : ∀ m, Measurable (fun ω a => X m a ω))
    (hIndep : iIndepFun (fun m ω a => X m a ω) μ)
    (a : ι) (x : Fin d → ℝ) :
    ∫ ω, (∏ m : Fin d, if X m a ω ≤ x m then (1 : ℝ) else 0) ∂μ
      = ∏ m : Fin d, ∫ ω, (if X m a ω ≤ x m then (1 : ℝ) else 0) ∂μ := by
  let g : Fin d → (ι → ℝ) → ℝ := fun m h => if h a ≤ x m then (1 : ℝ) else 0
  have hg_meas : ∀ m, Measurable (g m) := fun m =>
    Measurable.ite (measurableSet_le (measurable_pi_apply a) measurable_const)
      measurable_const measurable_const
  have hY_indep : iIndepFun (fun m ω => g m (fun i => X m i ω)) μ :=
    hIndep.comp g hg_meas
  have hY_aesm : ∀ m, AEStronglyMeasurable (fun ω => g m (fun i => X m i ω)) μ :=
    fun m => ((hg_meas m).comp (hXmeas m)).aestronglyMeasurable
  exact hY_indep.integral_fun_prod_eq_prod_integral hY_aesm

/-- **Rank-indicator null factorization**: under mutual independence of the `d` fields, the
expectation of the joint rank indicator `∏_m 1{X_m(a) ≤ X_m(k)}` factors across `m : Fin d`
for every pair of sites `a, k : ι`. -/
theorem dField_integral_jointIndicator_eq_prod_of_iIndepFun
    {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Fin d → ι → Ω → ℝ)
    (hXmeas : ∀ m, Measurable (fun ω a => X m a ω))
    (hIndep : iIndepFun (fun m ω a => X m a ω) μ)
    (a k : ι) :
    ∫ ω, (∏ m : Fin d, if X m a ω ≤ X m k ω then (1 : ℝ) else 0) ∂μ
      = ∏ m : Fin d, ∫ ω, (if X m a ω ≤ X m k ω then (1 : ℝ) else 0) ∂μ := by
  let g : Fin d → (ι → ℝ) → ℝ := fun _ h => if h a ≤ h k then (1 : ℝ) else 0
  have hg_meas : ∀ m, Measurable (g m) := fun _ =>
    Measurable.ite (measurableSet_le (measurable_pi_apply a) (measurable_pi_apply k))
      measurable_const measurable_const
  have hY_indep : iIndepFun (fun m ω => g m (fun i => X m i ω)) μ :=
    hIndep.comp g hg_meas
  have hY_aesm : ∀ m, AEStronglyMeasurable (fun ω => g m (fun i => X m i ω)) μ :=
    fun m => ((hg_meas m).comp (hXmeas m)).aestronglyMeasurable
  exact hY_indep.integral_fun_prod_eq_prod_integral hY_aesm

/-- **Expected joint rank count under mutual field independence**:
`E[dFieldJointRankCount X s k] = ∑ a ∈ s, ∏ m, E[1{X m a ≤ X m k}]`. -/
theorem dField_integral_jointRankCount_eq_of_iIndepFun
    {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Fin d → ι → Ω → ℝ)
    (hXmeas : ∀ m, Measurable (fun ω a => X m a ω))
    (hIndep : iIndepFun (fun m ω a => X m a ω) μ)
    (s : Finset ι) (k : ι) :
    ∫ ω, (dFieldJointRankCount X s k ω : ℝ) ∂μ
      = ∑ a ∈ s, ∏ m : Fin d, ∫ ω, (if X m a ω ≤ X m k ω then (1 : ℝ) else 0) ∂μ := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hpt : ∀ ω, (dFieldJointRankCount X s k ω : ℝ)
      = ∑ a ∈ s, ∏ m : Fin d, if X m a ω ≤ X m k ω then (1 : ℝ) else 0 := by
    intro ω
    unfold dFieldJointRankCount
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (prod_ite_zero_eq (fun m => X m a ω ≤ X m k ω)).symm
  simp_rw [hpt]
  have hint : ∀ a ∈ s, Integrable
      (fun ω => ∏ m : Fin d, if X m a ω ≤ X m k ω then (1 : ℝ) else 0) μ := fun a _ =>
    integrable_prod_ite_one_zero (fun m ω => X m a ω ≤ X m k ω) fun m =>
      measurableSet_le ((measurable_pi_apply a).comp (hXmeas m))
        ((measurable_pi_apply k).comp (hXmeas m))
  rw [MeasureTheory.integral_finsetSum s hint]
  exact Finset.sum_congr rfl fun a _ =>
    dField_integral_jointIndicator_eq_prod_of_iIndepFun X hXmeas hIndep a k

/-- **Expected joint EDF under mutual field independence**. -/
theorem dField_integral_jointEdf_eq_prod_of_iIndepFun
    {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Fin d → ι → Ω → ℝ)
    (hXmeas : ∀ m, Measurable (fun ω a => X m a ω))
    (hIndep : iIndepFun (fun m ω a => X m a ω) μ)
    (s : Finset ι) (x : Fin d → ℝ) :
    ∫ ω, dFieldJointEdf X s x ω ∂μ
      = (s.card : ℝ)⁻¹ * ∑ a ∈ s, ∏ m : Fin d, ∫ ω, (if X m a ω ≤ x m then (1 : ℝ) else 0) ∂μ := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  unfold dFieldJointEdf
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hint : ∀ a ∈ s, Integrable
      (fun ω => ∏ m : Fin d, if X m a ω ≤ x m then (1 : ℝ) else 0) μ := fun a _ =>
    integrable_prod_ite_one_zero (fun m ω => X m a ω ≤ x m) fun m =>
      measurableSet_le ((measurable_pi_apply a).comp (hXmeas m)) measurable_const
  rw [MeasureTheory.integral_finsetSum s hint]
  exact Finset.sum_congr rfl fun a _ =>
    dField_integral_jointThreshold_eq_prod_of_iIndepFun X hXmeas hIndep a x

/-- **Joint law invariance under independent per-field permutations**: if `d` fields are mutually
independent (`iIndepFun`) and each `τ m : Equiv.Perm ι` preserves the law of field `m`, then the
joint law of all `d` fields is unchanged by applying `τ m` to field `m`. -/
theorem identDistrib_dField_perm_of_iIndepFun
    {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Fin d → ι → Ω → ℝ}
    (hX : ∀ m, AEMeasurable (fun ω i => X m i ω) μ)
    (hIndep : iIndepFun (fun m ω i => X m i ω) μ)
    (τ : Fin d → Equiv.Perm ι)
    (hXperm : ∀ m, Measure.map (permuteIndex (τ m)) (Measure.map (fun ω i => X m i ω) μ)
        = Measure.map (fun ω i => X m i ω) μ) :
    IdentDistrib (fun ω m i => X m i ω) (fun ω m i => X m (τ m i) ω) μ μ := by
  have hXvec : AEMeasurable (fun ω m i => X m i ω) μ :=
    AEMeasurable.of_eval hX
  have hXτ : ∀ m, AEMeasurable (fun ω i => X m (τ m i) ω) μ := fun m =>
    (measurable_permuteIndex (τ m)).comp_aemeasurable (hX m)
  have hXτvec : AEMeasurable (fun ω m i => X m (τ m i) ω) μ :=
    AEMeasurable.of_eval hXτ
  have hIndepτ : iIndepFun (fun m ω i => X m (τ m i) ω) μ :=
    hIndep.comp (fun m => permuteIndex (τ m)) (fun m => measurable_permuteIndex (τ m))
  have hmap1 : Measure.map (fun ω m i => X m i ω) μ
      = Measure.pi (fun m => Measure.map (fun ω i => X m i ω) μ) :=
    hIndep.map_fun_eq_pi_map hX
  have hmap2 : Measure.map (fun ω m i => X m (τ m i) ω) μ
      = Measure.pi (fun m => Measure.map (fun ω i => X m (τ m i) ω) μ) :=
    hIndepτ.map_fun_eq_pi_map hXτ
  have hXmap : ∀ m, Measure.map (fun ω i => X m (τ m i) ω) μ
      = Measure.map (fun ω i => X m i ω) μ := by
    intro m
    change Measure.map (permuteIndex (τ m) ∘ (fun ω i => X m i ω)) μ
      = Measure.map (fun ω i => X m i ω) μ
    rw [← AEMeasurable.map_map_of_aemeasurable
      (measurable_permuteIndex (τ m)).aemeasurable (hX m)]
    exact hXperm m
  refine ⟨hXvec, hXτvec, ?_⟩
  rw [hmap1, hmap2]
  congr 1
  funext m
  exact (hXmap m).symm

/-- **Randomisation invariance of any measurable `d`-field statistic** under mutual field
independence and marginal law-preserving permutations. -/
theorem identDistrib_dFieldStat_perm_of_iIndepFun
    {d : ℕ} {Ω ι γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] {μ : Measure Ω}
    {X : Fin d → ι → Ω → ℝ}
    (hX : ∀ m, AEMeasurable (fun ω i => X m i ω) μ)
    (hIndep : iIndepFun (fun m ω i => X m i ω) μ)
    (τ : Fin d → Equiv.Perm ι)
    (hXperm : ∀ m, Measure.map (permuteIndex (τ m)) (Measure.map (fun ω i => X m i ω) μ)
        = Measure.map (fun ω i => X m i ω) μ)
    (T : (Fin d → ι → ℝ) → γ) (hT : Measurable T) :
    IdentDistrib
      (fun ω => T (fun m i => X m i ω))
      (fun ω => T (fun m i => X m (τ m i) ω)) μ μ :=
  (identDistrib_dField_perm_of_iIndepFun hX hIndep τ hXperm).comp hT

/-- **Joint law invariance for mutually independent fields with i.i.d. sites**. -/
theorem identDistrib_dField_perm_of_iid
    {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {X : Fin d → ι → Ω → ℝ} {ν : Fin d → Measure ℝ}
    [∀ m, IsProbabilityMeasure (ν m)]
    (hIndep : iIndepFun (fun m ω i => X m i ω) μ)
    (hX_indep : ∀ m, iIndepFun (X m) μ)
    (hX_meas : ∀ m i, AEMeasurable (X m i) μ)
    (hX_law : ∀ m i, Measure.map (X m i) μ = ν m)
    (τ : Fin d → Equiv.Perm ι) :
    IdentDistrib (fun ω m i => X m i ω) (fun ω m i => X m (τ m i) ω) μ μ := by
  have hXvec : ∀ m, AEMeasurable (fun ω i => X m i ω) μ :=
    fun m => AEMeasurable.of_eval (hX_meas m)
  refine identDistrib_dField_perm_of_iIndepFun hXvec hIndep τ fun m => ?_
  have hlaw : Measure.map (fun ω i => X m i ω) μ = Measure.pi (fun _ : ι => ν m) := by
    rw [(hX_indep m).map_fun_eq_pi_map (hX_meas m)]
    simp only [hX_law]
  rw [hlaw]
  exact (measurePreserving_permuteIndex_pi (ν m) (τ m)).map_eq

/-- **Randomisation invariance of any measurable statistic for mutually independent fields with
i.i.d. sites**. -/
theorem identDistrib_dFieldStat_perm_of_iid
    {d : ℕ} {Ω ι γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] [Fintype ι]
    {μ : Measure Ω} {X : Fin d → ι → Ω → ℝ} {ν : Fin d → Measure ℝ}
    [∀ m, IsProbabilityMeasure (ν m)]
    (hIndep : iIndepFun (fun m ω i => X m i ω) μ)
    (hX_indep : ∀ m, iIndepFun (X m) μ)
    (hX_meas : ∀ m i, AEMeasurable (X m i) μ)
    (hX_law : ∀ m i, Measure.map (X m i) μ = ν m)
    (T : (Fin d → ι → ℝ) → γ) (hT : Measurable T)
    (τ : Fin d → Equiv.Perm ι) :
    IdentDistrib
      (fun ω => T (fun m i => X m i ω))
      (fun ω => T (fun m i => X m (τ m i) ω)) μ μ :=
  (identDistrib_dField_perm_of_iid hIndep hX_indep hX_meas hX_law τ).comp hT

/-- `dFieldBkrStat` is measurable as a function of the `d`-field sample configuration
`Fin d → ι → ℝ`. -/
theorem measurable_dFieldBkrStat {d : ℕ} {ι : Type*} (s : Finset ι) :
    Measurable (fun x : Fin d → ι → ℝ =>
      dFieldBkrStat (fun m i (_ : Unit) => x m i) s ()) := by
  unfold dFieldBkrStat dFieldJointEdf dFieldMargEdf
  refine Measurable.const_mul (Finset.measurable_sum s fun k _ => ?_) _
  have hcoord : ∀ m (a : ι), Measurable (fun x : Fin d → ι → ℝ => x m a) :=
    fun m a => (measurable_pi_apply a).comp (measurable_pi_apply m)
  have hind : ∀ m (a : ι),
      Measurable (fun x : Fin d → ι → ℝ => if x m a ≤ x m k then (1 : ℝ) else 0) :=
    fun m a => Measurable.ite (measurableSet_le (hcoord m a) (hcoord m k))
      measurable_const measurable_const
  have hjoint : Measurable (fun x : Fin d → ι → ℝ =>
      (s.card : ℝ)⁻¹ * ∑ a ∈ s, ∏ m : Fin d, if x m a ≤ x m k then (1 : ℝ) else 0) :=
    Measurable.const_mul
      (Finset.measurable_sum s fun a _ => Finset.measurable_prod Finset.univ fun m _ => hind m a) _
  have hmarg : ∀ m : Fin d, Measurable (fun x : Fin d → ι → ℝ =>
      (s.card : ℝ)⁻¹ * ∑ a ∈ s, if x m a ≤ x m k then (1 : ℝ) else 0) :=
    fun m => Measurable.const_mul (Finset.measurable_sum s fun a _ => hind m a) _
  exact (hjoint.sub (Finset.measurable_prod Finset.univ fun m _ => hmarg m)).pow_const 2

/-- **Distributional invariance of `dFieldBkrStat`** under independent per-field permutations
preserving each field's law. -/
theorem identDistrib_dFieldBkrStat_perm_of_iIndepFun
    {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Fin d → ι → Ω → ℝ}
    (hX : ∀ m, AEMeasurable (fun ω i => X m i ω) μ)
    (hIndep : iIndepFun (fun m ω i => X m i ω) μ)
    (τ : Fin d → Equiv.Perm ι)
    (hXperm : ∀ m, Measure.map (permuteIndex (τ m)) (Measure.map (fun ω i => X m i ω) μ)
        = Measure.map (fun ω i => X m i ω) μ)
    (s : Finset ι) :
    IdentDistrib
      (fun ω => dFieldBkrStat X s ω)
      (fun ω => dFieldBkrStat (fun m i ω => X m (τ m i) ω) s ω) μ μ :=
  identDistrib_dFieldStat_perm_of_iIndepFun hX hIndep τ hXperm
    (fun x => dFieldBkrStat (fun m i (_ : Unit) => x m i) s ())
    (measurable_dFieldBkrStat s)

/-! ## Continuum-integrated `[0,1]^d` `d`-field independence statistic and Fubini closed form -/

/-- **Unit-cube joint EDF** for `n` observations in `ℝ^d`. -/
noncomputable def dFieldCubeJointEdf {d n : ℕ} (X : Fin n → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∏ m : Fin d, if X i m ≤ x m then (1 : ℝ) else 0

/-- **Unit-cube marginal EDF** for coordinate `m : Fin d`. -/
noncomputable def dFieldCubeMargEdf {d n : ℕ} (X : Fin n → Fin d → ℝ) (m : Fin d) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if X i m ≤ t then (1 : ℝ) else 0

/-- **Continuum-integrated `[0,1]^d` `d`-field independence Cramér–von Mises statistic**:
the squared `L²([0,1]^d)` discrepancy between `dFieldCubeJointEdf` and the product of the
`d` marginal EDFs `∏ m, dFieldCubeMargEdf X m (x m)`. -/
noncomputable def dFieldContIndepCvM {d n : ℕ} (X : Fin n → Fin d → ℝ) : ℝ :=
  ∫ x in unitCube d, (dFieldCubeJointEdf X x - ∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ^ 2

/-- `dFieldContIndepCvM` is always nonnegative. -/
theorem dFieldContIndepCvM_nonneg {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    0 ≤ dFieldContIndepCvM X := by
  unfold dFieldContIndepCvM
  exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)

/-- `dFieldCubeJointEdf` coincides with `edf (c0 d)` at the base corner `c0 d`. -/
theorem dFieldCubeJointEdf_eq_edf {d n : ℕ} (X : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    dFieldCubeJointEdf X x = edf (c0 d) X x := by
  unfold dFieldCubeJointEdf edf
  rw [div_eq_inv_mul]
  congr 1
  have hsum : (∑ i : Fin n, ∏ m : Fin d, if X i m ≤ x m then (1 : ℝ) else 0)
      = ∑ i : Fin n, if cornerLe (c0 d) (X i) x then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prod_ite_zero_eq]
    have hiff : (∀ m : Fin d, X i m ≤ x m) ↔ cornerLe (c0 d) (X i) x := by
      unfold cornerLe c0
      simp
    exact if_congr hiff rfl rfl
  rw [hsum, Finset.sum_boole]

private lemma unitCube_restrict_eq_pi (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ))
    (fun _ => Set.Icc (0 : ℝ) 1)

private lemma isFiniteMeasure_unitCube (d : ℕ) :
    IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) := by
  constructor
  rw [MeasureTheory.Measure.restrict_apply_univ]
  unfold unitCube
  rw [MeasureTheory.volume_pi_pi]
  apply ENNReal.prod_lt_top
  intro _ _
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private lemma isFiniteMeasure_Icc01 :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private lemma measurable_cube_ind {d : ℕ} (a : ℝ) (m : Fin d) :
    Measurable (fun x : Fin d → ℝ => if a ≤ x m then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply m))
    measurable_const measurable_const

private lemma measurable_cube_ind_prod {d n : ℕ} (X : Fin n → Fin d → ℝ) (i : Fin n) :
    Measurable (fun x : Fin d → ℝ => ∏ m : Fin d, if X i m ≤ x m then (1 : ℝ) else 0) :=
  Finset.measurable_prod Finset.univ fun m _ => measurable_cube_ind (X i m) m

private lemma measurable_cube_margEdf {d n : ℕ} (X : Fin n → Fin d → ℝ) (m : Fin d) :
    Measurable (fun t : ℝ => dFieldCubeMargEdf X m t) := by
  unfold dFieldCubeMargEdf
  exact Measurable.const_mul
    (Finset.measurable_sum Finset.univ fun i _ =>
      Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const) _

private lemma measurable_cube_jointEdf {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    Measurable (dFieldCubeJointEdf X) := by
  unfold dFieldCubeJointEdf
  exact Measurable.const_mul
    (Finset.measurable_sum Finset.univ fun i _ => measurable_cube_ind_prod X i) _

private lemma cube_ind_prod_mem_Icc {d n : ℕ} (X : Fin n → Fin d → ℝ) (i : Fin n)
    (x : Fin d → ℝ) :
    0 ≤ (∏ m : Fin d, if X i m ≤ x m then (1 : ℝ) else 0) ∧
      (∏ m : Fin d, if X i m ≤ x m then (1 : ℝ) else 0) ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num,
   Finset.prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num)
     (fun _ _ => by split_ifs <;> norm_num)⟩

private lemma cube_margEdf_mem_Icc {d n : ℕ} (X : Fin n → Fin d → ℝ) (m : Fin d) (t : ℝ) :
    0 ≤ dFieldCubeMargEdf X m t ∧ dFieldCubeMargEdf X m t ≤ 1 := by
  unfold dFieldCubeMargEdf
  constructor
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsum : (∑ i : Fin n, if X i m ≤ t then (1 : ℝ) else 0) ≤ (n : ℝ) := by
        calc ∑ i : Fin n, (if X i m ≤ t then (1 : ℝ) else 0)
            ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, (if X i m ≤ t then (1 : ℝ) else 0)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'

private lemma cube_jointEdf_mem_Icc {d n : ℕ} (X : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    0 ≤ dFieldCubeJointEdf X x ∧ dFieldCubeJointEdf X x ≤ 1 := by
  unfold dFieldCubeJointEdf
  constructor
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ => (cube_ind_prod_mem_Icc X i x).1)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsum : (∑ i : Fin n, ∏ m : Fin d, if X i m ≤ x m then (1 : ℝ) else 0) ≤ (n : ℝ) := by
        calc ∑ i : Fin n, ∏ m : Fin d, (if X i m ≤ x m then (1 : ℝ) else 0)
            ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              (cube_ind_prod_mem_Icc X i x).2
          _ = (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∏ m : Fin d, (if X i m ≤ x m then (1 : ℝ) else 0)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'

private lemma norm_mul_le_one_of_Icc {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ‖a * b‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [mul_nonneg ha0 hb0], (mul_le_of_le_one_left hb0 ha1).trans hb1⟩

private lemma norm_sq_le_one_of_Icc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖a ^ 2‖ ≤ 1 := by
  rw [sq]
  exact norm_mul_le_one_of_Icc ha0 ha1 ha0 ha1

private lemma integrable_of_bounded_unitCube {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_bound : ∀ x, ‖f x‖ ≤ 1) :
    Integrable f ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) := by
  have := isFiniteMeasure_unitCube d
  exact (MemLp.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bound)).integrable
    (le_refl 1)

private lemma integrable_of_bounded_Icc01 {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bound : ∀ t, ‖f t‖ ≤ 1) :
    Integrable f ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Icc01
  exact (MemLp.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bound)).integrable
    (le_refl 1)

private lemma integrable_Icc01_ind_mul_ind (a b : ℝ) :
    Integrable (fun t : ℝ => (if a ≤ t then (1 : ℝ) else 0) * (if b ≤ t then (1 : ℝ) else 0))
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  integrable_of_bounded_Icc01
    ((Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const).mul
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const))
    (fun _ => norm_mul_le_one_of_Icc
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

private lemma int_Icc01_ind_mul_ind {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in Set.Icc (0 : ℝ) 1, (if a ≤ t then (1 : ℝ) else 0) * (if b ≤ t then (1 : ℝ) else 0)
      = 1 - max a b := by
  have hrw : (fun t => (if a ≤ t then (1 : ℝ) else 0) * (if b ≤ t then (1 : ℝ) else 0))
      = (Set.Ici (max a b)).indicator (fun _ => (1 : ℝ)) := by
    funext t
    by_cases ht : max a b ≤ t
    · have h := max_le_iff.mp ht
      simp [h.1, h.2, ht]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ici] using ht)]
      rcases not_and_or.mp (mt max_le_iff.mpr ht) with h1 | h2
      · simp [h1]
      · simp [h2]
  rw [hrw, MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have hmax0 : 0 ≤ max a b := le_max_of_le_left ha.1
  have hmax1 : max a b ≤ 1 := max_le ha.2 hb.2
  have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Ici (max a b) = Set.Icc (max a b) 1 := by
    ext t
    constructor
    · rintro ⟨⟨_, ht1⟩, hta⟩; exact ⟨hta, ht1⟩
    · rintro ⟨hat, ht1⟩; exact ⟨⟨hmax0.trans hat, ht1⟩, hat⟩
  rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hmax1, smul_eq_mul]
  ring

private lemma int_cube_ind_mul_ind {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ m, b m ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in unitCube d,
      (∏ m : Fin d, if a m ≤ x m then (1 : ℝ) else 0) *
      (∏ m : Fin d, if b m ≤ x m then (1 : ℝ) else 0)
      = ∏ m : Fin d, (1 - max (a m) (b m)) := by
  have hrw : ∀ x : Fin d → ℝ,
      (∏ m : Fin d, if a m ≤ x m then (1 : ℝ) else 0) *
      (∏ m : Fin d, if b m ≤ x m then (1 : ℝ) else 0)
      = ∏ m : Fin d, ((if a m ≤ x m then (1 : ℝ) else 0) * (if b m ≤ x m then (1 : ℝ) else 0)) :=
    fun x => (Finset.prod_mul_distrib).symm
  simp_rw [hrw]
  show ∫ x, (∏ m : Fin d,
      ((if a m ≤ x m then (1 : ℝ) else 0) * (if b m ≤ x m then (1 : ℝ) else 0)))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (fun m : Fin d => fun t : ℝ => (if a m ≤ t then (1 : ℝ) else 0) * (if b m ≤ t then (1 : ℝ) else 0))]
  exact Finset.prod_congr rfl fun m _ => int_Icc01_ind_mul_ind (ha m) (hb m)

/-- **Fubini closed form for the integrated squared joint EDF** on `[0,1]^d`:
$$\int_{[0,1]^d} \widehat F_n(x)^2\,dx
  = \frac{1}{n^2}\sum_{i,j=1}^n \prod_{m=0}^{d-1}\bigl(1 - \max(X_{i,m}, X_{j,m})\bigr).$$ -/
theorem integral_dFieldCubeJointEdf_sq {d n : ℕ} (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    ∫ x in unitCube d, (dFieldCubeJointEdf X x) ^ 2
      = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∏ m : Fin d, (1 - max (X i m) (X j m)) := by
  have hsq : ∀ x : Fin d → ℝ,
      (dFieldCubeJointEdf X x) ^ 2
        = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
            (∏ m : Fin d, if X i m ≤ x m then (1 : ℝ) else 0) *
            (∏ m : Fin d, if X j m ≤ x m then (1 : ℝ) else 0) := by
    intro x
    unfold dFieldCubeJointEdf
    set S : ℝ := ∑ i : Fin n, ∏ m : Fin d, if X i m ≤ x m then (1 : ℝ) else 0
    have hcast : ((n : ℝ)⁻¹ * S) ^ 2 = (1 / (n : ℝ) ^ 2) * (S * S) := by
      rw [← one_div (n : ℝ)]
      ring
    rw [hcast, Finset.sum_mul_sum]
  have hint : ∀ i j : Fin n, Integrable
      (fun x : Fin d → ℝ =>
        (∏ m : Fin d, if X i m ≤ x m then (1 : ℝ) else 0) *
        (∏ m : Fin d, if X j m ≤ x m then (1 : ℝ) else 0))
      ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) := fun i j =>
    integrable_of_bounded_unitCube
      ((measurable_cube_ind_prod X i).mul (measurable_cube_ind_prod X j))
      (fun x => norm_mul_le_one_of_Icc
        (cube_ind_prod_mem_Icc X i x).1 (cube_ind_prod_mem_Icc X i x).2
        (cube_ind_prod_mem_Icc X j x).1 (cube_ind_prod_mem_Icc X j x).2)
  simp_rw [hsq]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun i _ => MeasureTheory.integrable_finsetSum Finset.univ fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hint i j)]
  exact Finset.sum_congr rfl fun j _ => int_cube_ind_mul_ind (X i) (X j) (hX i) (hX j)

/-- **Fubini closed form for the cross term** `∫_{[0,1]^d} F̂_n(x) ∏_m F̂_{n,m}(x_m) dx`,
factoring into an `O(n² d)` expression without expanding `n^d` tuples. -/
theorem integral_dFieldCubeJointEdf_mul_prod_margEdf {d n : ℕ}
    (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    ∫ x in unitCube d, dFieldCubeJointEdf X x * ∏ m : Fin d, dFieldCubeMargEdf X m (x m)
      = (1 / (n : ℝ)) * ∑ i : Fin n, ∏ m : Fin d,
          ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X i m) (X j m))) := by
  have hpt : ∀ x : Fin d → ℝ,
      dFieldCubeJointEdf X x * ∏ m : Fin d, dFieldCubeMargEdf X m (x m)
        = (n : ℝ)⁻¹ * ∑ i : Fin n, ∏ m : Fin d,
            ((if X i m ≤ x m then (1 : ℝ) else 0) * dFieldCubeMargEdf X m (x m)) := by
    intro x
    unfold dFieldCubeJointEdf
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
  have hint : ∀ i : Fin n, Integrable
      (fun x : Fin d → ℝ => ∏ m : Fin d,
        ((if X i m ≤ x m then (1 : ℝ) else 0) * dFieldCubeMargEdf X m (x m)))
      ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) := by
    intro i
    refine integrable_of_bounded_unitCube
      (Finset.measurable_prod Finset.univ fun m _ =>
        (measurable_cube_ind (X i m) m).mul
          ((measurable_cube_margEdf X m).comp (measurable_pi_apply m)))
      (fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ ∏ m : Fin d,
        ((if X i m ≤ x m then (1 : ℝ) else 0) * dFieldCubeMargEdf X m (x m)) :=
      Finset.prod_nonneg fun m _ => mul_nonneg (by split_ifs <;> norm_num)
        (cube_margEdf_mem_Icc X m (x m)).1
    have h1 : (∏ m : Fin d,
        ((if X i m ≤ x m then (1 : ℝ) else 0) * dFieldCubeMargEdf X m (x m))) ≤ 1 :=
      Finset.prod_le_one₀
        (fun m _ => mul_nonneg (by split_ifs <;> norm_num) (cube_margEdf_mem_Icc X m (x m)).1)
        (fun m _ => (mul_le_of_le_one_left (cube_margEdf_mem_Icc X m (x m)).1
          (by split_ifs <;> norm_num)).trans (cube_margEdf_mem_Icc X m (x m)).2)
    exact ⟨by linarith, h1⟩
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, ← one_div (n : ℝ)]
  congr 1
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∫ x, (∏ m : Fin d, ((if X i m ≤ x m then (1 : ℝ) else 0) * dFieldCubeMargEdf X m (x m)))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (fun m : Fin d => fun t : ℝ => (if X i m ≤ t then (1 : ℝ) else 0) * dFieldCubeMargEdf X m t)]
  refine Finset.prod_congr rfl fun m _ => ?_
  have h1d : ∀ t : ℝ,
      (if X i m ≤ t then (1 : ℝ) else 0) * dFieldCubeMargEdf X m t
        = (n : ℝ)⁻¹ * ∑ j : Fin n,
            (if X i m ≤ t then (1 : ℝ) else 0) * (if X j m ≤ t then (1 : ℝ) else 0) := by
    intro t
    unfold dFieldCubeMargEdf
    rw [mul_left_comm, Finset.mul_sum]
  simp_rw [h1d]
  rw [MeasureTheory.integral_const_mul, ← one_div (n : ℝ)]
  congr 1
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun j _ => integrable_Icc01_ind_mul_ind (X i m) (X j m))]
  exact Finset.sum_congr rfl fun j _ => int_Icc01_ind_mul_ind (hX i m) (hX j m)

/-- **Fubini closed form for the squared marginal product**
`∫_{[0,1]^d} (∏_m F̂_{n,m}(x_m))² dx`, factoring per coordinate into an `O(n² d)` product. -/
theorem integral_dFieldCubeMargEdf_prod_sq {d n : ℕ}
    (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    ∫ x in unitCube d, (∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ^ 2
      = ∏ m : Fin d, ((1 / (n : ℝ) ^ 2) * ∑ a : Fin n, ∑ b : Fin n,
          (1 - max (X a m) (X b m))) := by
  have hpow : ∀ x : Fin d → ℝ,
      (∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ^ 2
        = ∏ m : Fin d, (dFieldCubeMargEdf X m (x m)) ^ 2 :=
    fun x => (Finset.prod_pow Finset.univ 2 (fun m => dFieldCubeMargEdf X m (x m))).symm
  simp_rw [hpow]
  show ∫ x, (∏ m : Fin d, (dFieldCubeMargEdf X m (x m)) ^ 2)
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (fun m : Fin d => fun t : ℝ => (dFieldCubeMargEdf X m t) ^ 2)]
  refine Finset.prod_congr rfl fun m _ => ?_
  have hsq1d : ∀ t : ℝ,
      (dFieldCubeMargEdf X m t) ^ 2
        = (1 / (n : ℝ) ^ 2) * ∑ a : Fin n, ∑ b : Fin n,
            (if X a m ≤ t then (1 : ℝ) else 0) * (if X b m ≤ t then (1 : ℝ) else 0) := by
    intro t
    unfold dFieldCubeMargEdf
    set S : ℝ := ∑ a : Fin n, if X a m ≤ t then (1 : ℝ) else 0
    have hcast : ((n : ℝ)⁻¹ * S) ^ 2 = (1 / (n : ℝ) ^ 2) * (S * S) := by
      rw [← one_div (n : ℝ)]
      ring
    rw [hcast, Finset.sum_mul_sum]
  simp_rw [hsq1d]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun a _ => MeasureTheory.integrable_finsetSum Finset.univ fun b _ =>
      integrable_Icc01_ind_mul_ind (X a m) (X b m))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun b _ => integrable_Icc01_ind_mul_ind (X a m) (X b m))]
  exact Finset.sum_congr rfl fun b _ => int_Icc01_ind_mul_ind (hX a m) (hX b m)

/-- **Exact `O(n² d)` closed-form computing formula for the continuum `[0,1]^d` `d`-field
independence statistic `dFieldContIndepCvM`.**
For any sample `X : Fin n → Fin d → ℝ` in `[0,1]^d` (`hX : InCube X`, arbitrary `d, n : ℕ`),
$$\mathrm{dFieldContIndepCvM}(X)
  = \frac{1}{n^2}\sum_{i,j} \prod_{m} \bigl(1 - \max(X_{i,m}, X_{j,m})\bigr)
  - \frac{2}{n}\sum_i \prod_m \Bigl(\frac{1}{n}\sum_j \bigl(1 - \max(X_{i,m}, X_{j,m})\bigr)\Bigr)
  + \prod_m \Bigl(\frac{1}{n^2}\sum_{a,b} \bigl(1 - \max(X_{a,m}, X_{b,m})\bigr)\Bigr).$$ -/
theorem dFieldContIndepCvM_computing_formula {d n : ℕ}
    (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    dFieldContIndepCvM X
      = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∏ m : Fin d, (1 - max (X i m) (X j m))
        - (2 / (n : ℝ)) * ∑ i : Fin n, ∏ m : Fin d,
            ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X i m) (X j m)))
        + ∏ m : Fin d, ((1 / (n : ℝ) ^ 2) * ∑ a : Fin n, ∑ b : Fin n,
            (1 - max (X a m) (X b m))) := by
  have hJmeas : Measurable (dFieldCubeJointEdf X) := measurable_cube_jointEdf X
  have hMmeas : Measurable (fun x : Fin d → ℝ => ∏ m : Fin d, dFieldCubeMargEdf X m (x m)) :=
    Finset.measurable_prod Finset.univ fun m _ =>
      (measurable_cube_margEdf X m).comp (measurable_pi_apply m)
  have hM_mem : ∀ x : Fin d → ℝ,
      0 ≤ (∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ∧
        (∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ≤ 1 := fun x =>
    ⟨Finset.prod_nonneg fun m _ => (cube_margEdf_mem_Icc X m (x m)).1,
     Finset.prod_le_one₀ (fun m _ => (cube_margEdf_mem_Icc X m (x m)).1)
       (fun m _ => (cube_margEdf_mem_Icc X m (x m)).2)⟩
  have hI1 : Integrable (fun x : Fin d → ℝ => (dFieldCubeJointEdf X x) ^ 2)
      ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) :=
    integrable_of_bounded_unitCube (hJmeas.pow_const 2) fun x =>
      norm_sq_le_one_of_Icc (cube_jointEdf_mem_Icc X x).1 (cube_jointEdf_mem_Icc X x).2
  have hIcross : Integrable
      (fun x : Fin d → ℝ => dFieldCubeJointEdf X x * ∏ m : Fin d, dFieldCubeMargEdf X m (x m))
      ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) :=
    integrable_of_bounded_unitCube (hJmeas.mul hMmeas) fun x =>
      norm_mul_le_one_of_Icc (cube_jointEdf_mem_Icc X x).1 (cube_jointEdf_mem_Icc X x).2
        (hM_mem x).1 (hM_mem x).2
  have hI2 : Integrable
      (fun x : Fin d → ℝ => 2 * (dFieldCubeJointEdf X x * ∏ m : Fin d, dFieldCubeMargEdf X m (x m)))
      ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) :=
    hIcross.const_mul 2
  have hI3 : Integrable
      (fun x : Fin d → ℝ => (∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ^ 2)
      ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) :=
    integrable_of_bounded_unitCube (hMmeas.pow_const 2) fun x =>
      norm_sq_le_one_of_Icc (hM_mem x).1 (hM_mem x).2
  have hexp : ∀ x : Fin d → ℝ,
      (dFieldCubeJointEdf X x - ∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ^ 2
        = (dFieldCubeJointEdf X x) ^ 2
          - 2 * (dFieldCubeJointEdf X x * ∏ m : Fin d, dFieldCubeMargEdf X m (x m))
          + (∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ^ 2 := fun x => by ring
  unfold dFieldContIndepCvM
  simp_rw [hexp]
  have step1 : ∫ x in unitCube d,
      ((dFieldCubeJointEdf X x) ^ 2
        - 2 * (dFieldCubeJointEdf X x * ∏ m : Fin d, dFieldCubeMargEdf X m (x m))
        + (∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ^ 2)
      = (∫ x in unitCube d,
          ((dFieldCubeJointEdf X x) ^ 2
            - 2 * (dFieldCubeJointEdf X x * ∏ m : Fin d, dFieldCubeMargEdf X m (x m))))
        + ∫ x in unitCube d, (∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ^ 2 :=
    MeasureTheory.integral_add (hI1.sub hI2) hI3
  have step2 : ∫ x in unitCube d,
      ((dFieldCubeJointEdf X x) ^ 2
        - 2 * (dFieldCubeJointEdf X x * ∏ m : Fin d, dFieldCubeMargEdf X m (x m)))
      = (∫ x in unitCube d, (dFieldCubeJointEdf X x) ^ 2)
        - ∫ x in unitCube d,
            2 * (dFieldCubeJointEdf X x * ∏ m : Fin d, dFieldCubeMargEdf X m (x m)) :=
    MeasureTheory.integral_sub hI1 hI2
  rw [step1, step2,
    MeasureTheory.integral_const_mul,
    integral_dFieldCubeJointEdf_sq X hX,
    integral_dFieldCubeJointEdf_mul_prod_margEdf X hX,
    integral_dFieldCubeMargEdf_prod_sq X hX]
  have h2 : 2 * ((1 / (n : ℝ)) * ∑ i : Fin n, ∏ m : Fin d,
        ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X i m) (X j m))))
      = (2 / (n : ℝ)) * ∑ i : Fin n, ∏ m : Fin d,
          ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X i m) (X j m))) := by
    ring
  rw [h2]

/-! ## Copula–Independence Connection (`CopulaGoodnessOfFitCvM` unification) -/

theorem lowerCorner_eq_c0 (d : ℕ) : lowerCorner d = c0 d := rfl

/-- The continuum `[0, 1]^d` `d`-field independence statistic `dFieldContIndepCvM` is literally
the lower-corner copula CvM goodness-of-fit functional `copulaCvm` evaluated at the product of
empirical marginal CDFs `x ↦ ∏ m, dFieldCubeMargEdf X m (x m)`. -/
theorem dFieldContIndepCvM_eq_copulaCvm {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    dFieldContIndepCvM X =
      copulaCvm (fun x => ∏ m : Fin d, dFieldCubeMargEdf X m (x m)) X := by
  unfold dFieldContIndepCvM copulaCvm copulaCvmAtCorner
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_unitCube d) fun x _ => ?_
  simp only [dFieldCubeJointEdf_eq_edf, lowerCorner_eq_c0]

/-- Testing against the independence copula `x ↦ ∏ k, x k` coincides with `cvmAtCorner (c0 d)`. -/
theorem copulaCvm_indepProduct_eq_cvmAtCorner_c0 {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    copulaCvm (fun x => ∏ k : Fin d, x k) X = cvmAtCorner (c0 d) X := by
  have hfun : (fun x : Fin d → ℝ => ∏ k : Fin d, x k) = cornerCdf (lowerCorner d) := by
    funext x
    exact (cornerCdf_lowerCorner x).symm
  rw [hfun, copulaCvm_uniform, lowerCorner_eq_c0]

end SteinGate
