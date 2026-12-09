/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A genuine multi-level chaining instance of Ossiander's Theorem 3.3 for the CvM process

`CvMOssianderSubGaussian.lean` established `cvmProcessRel`'s genuine (mathlib-standard,
unrestricted-`t`) sub-Gaussianity via crude Hoeffding. This file assembles that into a
`K`-independent chaining tightness bound, adapting
`lean/SteinGate/GineNickl/OssianderMultiLevelInstance.lean`'s 1-D construction to CvM's
`d`-dimensional dyadic net (`cvmExplicitDyadicNets`/`cvmProj`), following the same template:
per-edge uniform sub-Gaussianity (here from `hasSubgaussianMGF_cvmProcessRel`, constant
parameter `4` regardless of level or distance) plus growing per-level thresholds `η_k =
a·√(k+1)` in a tail-probability union bound, summed into a geometric series that stays
bounded **independent of `K`** once `a` is large enough relative to `CvMChainingGrowthRate.
lean`'s net-cardinality growth rate.
-/
import Mathlib
import SteinGate.CvM.CvMOssianderSubGaussian
import SteinGate.CvM.CvMChainingGrowthRate
import SteinGate.GineNickl.Ossiander
import SteinGate.GineNickl.GineNicklOssianderConcreteInstance

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- **The difference identity**: `cvmProcessRel l0 n b − cvmProcessRel l0 n a = cvmProcessRel a
n b`, from `cvmIncrement`'s cocycle property. This turns any edge in a chaining tree rooted at a
fixed `l0` into a single `cvmProcessRel` instance, letting `hasSubgaussianMGF_cvmProcessRel`
apply directly to every edge. -/
theorem cvmProcessRel_sub_eq {d : ℕ} (l0 a b : CvMIndex d) (n : ℕ)
    (ω : Fin n → (Fin d → ℝ)) :
    cvmProcessRel l0 n b ω - cvmProcessRel l0 n a ω = cvmProcessRel a n b ω := by
  unfold cvmProcessRel
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold cvmIncrement
  ring

variable {d : ℕ} {D : ℝ} (hD : 0 < D)

/-- **The level-`k` net, `Fin`-indexed.** -/
noncomputable def cvmOssianderNet (k : ℕ) :
    Fin ((cvmExplicitDyadicNets hD d).nets k).card → CvMIndex d :=
  fun i => (((cvmExplicitDyadicNets hD d).nets k).equivFin.symm i : CvMIndex d)

theorem cvmOssianderNet_mem (k : ℕ) (i : Fin ((cvmExplicitDyadicNets hD d).nets k).card) :
    cvmOssianderNet hD k i ∈ (cvmExplicitDyadicNets hD d).nets k :=
  (((cvmExplicitDyadicNets hD d).nets k).equivFin.symm i).2

/-- **The parent map**: the level-`k` `Fin`-index of `cvmProj dn k` applied to a level-`(k+1)`
net point. -/
noncomputable def cvmOssianderParent (k : ℕ)
    (j : Fin ((cvmExplicitDyadicNets hD d).nets (k+1)).card) :
    Fin ((cvmExplicitDyadicNets hD d).nets k).card :=
  ((cvmExplicitDyadicNets hD d).nets k).equivFin
    ⟨cvmProj (cvmExplicitDyadicNets hD d) k (cvmOssianderNet hD (k+1) j),
      cvmProj_mem (cvmExplicitDyadicNets hD d) k (cvmOssianderNet hD (k+1) j)⟩

theorem cvmOssianderNet_parent_eq (k : ℕ)
    (j : Fin ((cvmExplicitDyadicNets hD d).nets (k+1)).card) :
    cvmOssianderNet hD k (cvmOssianderParent hD k j)
      = cvmProj (cvmExplicitDyadicNets hD d) k (cvmOssianderNet hD (k+1) j) := by
  unfold cvmOssianderNet cvmOssianderParent
  rw [Equiv.symm_apply_apply]
  rfl

/-- **Uniform sub-Gaussianity of `cvmProcessRel` edge increments** — the fact making a genuine
multi-level tree instance tractable with a single constant `δ_k ≡ 1` across every level,
regardless of the grid distance, exactly as `OssianderMultiLevelInstance.lean`'s indicator-CDF
analogue. -/
theorem hasSubgaussianMGF_cvmProcessRel_edge {n : ℕ} (hn : 0 < n) (l0 a b : CvMIndex d) :
    HasSubgaussianMGF (fun ω => cvmProcessRel l0 n b ω - cvmProcessRel l0 n a ω)
      (4 : ℝ≥0) (cvmSampleMeasure d n) := by
  have heq : (fun ω => cvmProcessRel l0 n b ω - cvmProcessRel l0 n a ω)
      = cvmProcessRel a n b := funext fun ω => cvmProcessRel_sub_eq l0 a b n ω
  rw [heq]
  exact hasSubgaussianMGF_cvmProcessRel a b hn

/-- **The `K`-level stratified bad-event union bound for the CvM process**: the event that some
single chaining-tree edge (relative to a fixed root `l0`) exceeds its own growing per-level
threshold `a·√(k+1)` is bounded by the stratified sum. -/
theorem cvmOssiander_stratified_bound {n : ℕ} (hn : 0 < n) (l0 : CvMIndex d) (K : ℕ)
    (a : ℝ) (ha : 0 < a) :
    (cvmSampleMeasure d n) {ω | ∃ k : Fin K,
        ∃ j : Fin ((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card,
        a * Real.sqrt ((k:ℕ)+1) <
          |cvmProcessRel l0 n (cvmOssianderNet hD (k.succ:ℕ) j) ω
            - cvmProcessRel l0 n (cvmOssianderNet hD (k.castSucc:ℕ)
                (cvmOssianderParent hD (k:ℕ) j)) ω|}
      ≤ ∑ k : Fin K, ENNReal.ofReal
          (2 * ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
            * Real.exp (-(a^2 * ((k:ℕ)+1)) / 8)) := by
  have hkey := ossiander_stratified_union_bound (F := CvMIndex d) (cvmSampleMeasure d n)
    (fun ω x => cvmProcessRel l0 n x ω)
    (m := fun k : Fin (K+1) => ((cvmExplicitDyadicNets hD d).nets (k:ℕ)).card)
    (net := fun k i => cvmOssianderNet hD (k:ℕ) i)
    (parent := fun k j => cvmOssianderParent hD (k:ℕ) j)
    (δ := fun _ => (1:ℝ))
    (η := fun k => a * Real.sqrt ((k:ℕ)+1))
    (fun k => by positivity)
    (by
      intro k j t ht
      have hsubG := hasSubgaussianMGF_cvmProcessRel_edge hn l0
        (cvmOssianderNet hD (k.castSucc:ℕ) (cvmOssianderParent hD (k:ℕ) j))
        (cvmOssianderNet hD (k.succ:ℕ) j)
      have hle := abs_tail_le_of_hasSubgaussianMGF hsubG ht
      have h24 : (2 * ((4 : ℝ≥0) : ℝ)) = 2 * (2 * (1 : ℝ)) ^ 2 := by norm_num
      rwa [h24] at hle)
  refine hkey.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro k _
  have hknn : (0:ℝ) ≤ (k:ℕ) + 1 := by positivity
  have hexp : -(a * Real.sqrt ((k:ℕ)+1)) ^ 2 / (2 * (2 * (1:ℝ)) ^ 2) = -(a^2 * ((k:ℕ)+1)) / 8 := by
    rw [mul_pow, Real.sq_sqrt hknn]; ring
  rw [hexp]

/-- **The genuine tightness content**: the stratified sum's right-hand side is bounded
**independent of `K`** once `a` is large enough (`a² > 8d·log 4`, so the per-level net-growth
factor `4^d` — `CvMChainingGrowthRate.lean::cvmExplicitDyadicNets_card_le_pow4`'s bound — is
beaten by the per-level exponential decay) — a finite geometric-series bound, the CvM analogue
of `OssianderMultiLevelInstance.lean::stratified_sum_le_of_a_large`. -/
theorem cvmOssiander_geometric_bound (hd : 1 ≤ d) (K : ℕ) (a : ℝ)
    (ha2 : Real.log 4 * (8 * d) < a ^ 2) :
    ∑ k : Fin K, ENNReal.ofReal
        (2 * ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
          * Real.exp (-(a ^ 2 * ((k:ℕ)+1)) / 8))
      ≤ ENNReal.ofReal (2 * ((2:ℝ) ^ d * ((d:ℝ) / D ^ 2 + 3) ^ d)
          * ((4:ℝ) ^ d * Real.exp (-a ^ 2 / 8))
          / (1 - (4:ℝ) ^ d * Real.exp (-a ^ 2 / 8))) := by
  set C₀ : ℝ := (2:ℝ) ^ d * ((d:ℝ) / D ^ 2 + 3) ^ d with hC₀def
  set r : ℝ := (4:ℝ) ^ d * Real.exp (-a ^ 2 / 8) with hrdef
  have hC₀_pos : 0 < C₀ := by rw [hC₀def]; positivity
  have hr_pos : 0 < r := by rw [hrdef]; positivity
  have h4d_pos : (0:ℝ) < (4:ℝ) ^ d := by positivity
  have hr_lt : r < 1 := by
    have hlt : -(a ^ 2 / 8) < -((d:ℝ) * Real.log 4) := by nlinarith [ha2]
    have hexp_lt : Real.exp (-(a ^ 2 / 8)) < Real.exp (-((d:ℝ) * Real.log 4)) :=
      Real.exp_lt_exp.mpr hlt
    have heq4 : Real.exp (-((d:ℝ) * Real.log 4)) = ((4:ℝ) ^ d)⁻¹ := by
      rw [Real.exp_neg]
      congr 1
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 4)]
    rw [heq4] at hexp_lt
    have hstep : (4:ℝ) ^ d * Real.exp (-(a ^ 2 / 8)) < (4:ℝ) ^ d * ((4:ℝ) ^ d)⁻¹ :=
      mul_lt_mul_of_pos_left hexp_lt h4d_pos
    rw [mul_inv_cancel₀ h4d_pos.ne'] at hstep
    rw [hrdef]
    convert hstep using 2
    ring_nf
  have hcard_le : ∀ k : Fin K,
      ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
        ≤ C₀ * ((4:ℝ) ^ d) ^ ((k:ℕ)+1) := by
    intro k
    have hbase := cvmExplicitDyadicNets_card_le_pow4 (d := d) hD ((k.succ:ℕ))
    have hksucc : (k.succ:ℕ) = (k:ℕ) + 1 := Fin.val_succ k
    rw [hksucc] at hbase
    have heq4d : (4:ℝ) ^ (((k:ℕ) + 1) * d) = ((4:ℝ) ^ d) ^ ((k:ℕ) + 1) := by
      rw [← pow_mul, mul_comm]
    rw [heq4d] at hbase
    rw [hC₀def]
    exact hbase
  have hterm_le : ∀ k : Fin K,
      2 * ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
        * Real.exp (-(a ^ 2 * ((k:ℕ)+1)) / 8)
      ≤ 2 * C₀ * r ^ ((k:ℕ)+1) := by
    intro k
    have hexp_eq : Real.exp (-(a ^ 2 * ((k:ℕ)+1)) / 8) = (Real.exp (-a^2/8)) ^ ((k:ℕ)+1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hr_pow : r ^ ((k:ℕ)+1) = ((4:ℝ) ^ d) ^ ((k:ℕ)+1) * (Real.exp (-a^2/8)) ^ ((k:ℕ)+1) := by
      rw [hrdef, mul_pow]
    have hpow_nonneg : (0:ℝ) ≤ (Real.exp (-a^2/8)) ^ ((k:ℕ)+1) := by positivity
    have hcardk := hcard_le k
    calc 2 * ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
          * Real.exp (-(a ^ 2 * ((k:ℕ)+1)) / 8)
        = 2 * ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
            * (Real.exp (-a^2/8)) ^ ((k:ℕ)+1) := by rw [hexp_eq]
      _ ≤ 2 * (C₀ * ((4:ℝ) ^ d) ^ ((k:ℕ)+1)) * (Real.exp (-a^2/8)) ^ ((k:ℕ)+1) :=
          mul_le_mul_of_nonneg_right (by nlinarith [hcardk]) hpow_nonneg
      _ = 2 * C₀ * r ^ ((k:ℕ)+1) := by rw [hr_pow]; ring
  have hsum_le : ∑ k : Fin K, (2 * ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
      * Real.exp (-(a ^ 2 * ((k:ℕ)+1)) / 8))
      ≤ 2 * C₀ * (r / (1 - r)) := by
    have hstep1 : ∑ k : Fin K, (2 * ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
          * Real.exp (-(a ^ 2 * ((k:ℕ)+1)) / 8))
        ≤ ∑ k : Fin K, 2 * C₀ * r ^ ((k:ℕ)+1) := Finset.sum_le_sum (fun k _ => hterm_le k)
    have hstep2 : ∑ k : Fin K, 2 * C₀ * r ^ ((k:ℕ)+1) = 2 * C₀ * ∑ k : Fin K, r ^ ((k:ℕ)+1) := by
      rw [Finset.mul_sum]
    have hconv : ∑ k : Fin K, r ^ ((k:ℕ)+1) = r * ∑ i ∈ Finset.range K, r ^ i := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => r^(k+1))]
      apply Finset.sum_congr rfl
      intro i _; ring
    have hgeom_bound : ∑ i ∈ Finset.range K, r ^ i ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq (by linarith)]
      have heq2 : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      rw [heq2, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [pow_nonneg hr_pos.le K]
    have hstep3 : 2 * C₀ * ∑ k : Fin K, r ^ ((k:ℕ)+1) ≤ 2 * C₀ * (r / (1 - r)) := by
      rw [hconv, div_eq_mul_inv]
      have hCr_nonneg : (0:ℝ) ≤ 2 * C₀ * r := by positivity
      nlinarith [hgeom_bound, hCr_nonneg]
    calc ∑ k : Fin K, (2 * ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
          * Real.exp (-(a ^ 2 * ((k:ℕ)+1)) / 8))
        ≤ ∑ k : Fin K, 2 * C₀ * r ^ ((k:ℕ)+1) := hstep1
      _ = 2 * C₀ * ∑ k : Fin K, r ^ ((k:ℕ)+1) := hstep2
      _ ≤ 2 * C₀ * (r / (1 - r)) := hstep3
  have hfin_eq : ∑ k : Fin K, ENNReal.ofReal
        (2 * ((((cvmExplicitDyadicNets hD d).nets (k.succ:ℕ)).card : ℕ):ℝ)
          * Real.exp (-(a ^ 2 * ((k:ℕ)+1)) / 8))
      = ENNReal.ofReal (∑ k : Fin K, (2 * ((((cvmExplicitDyadicNets hD d).nets
          (k.succ:ℕ)).card : ℕ):ℝ) * Real.exp (-(a ^ 2 * ((k:ℕ)+1)) / 8))) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro k _
    positivity
  rw [hfin_eq]
  refine (ENNReal.ofReal_le_ofReal hsum_le).trans (le_of_eq ?_)
  rw [hC₀def, hrdef]
  ring_nf

end SteinGate
