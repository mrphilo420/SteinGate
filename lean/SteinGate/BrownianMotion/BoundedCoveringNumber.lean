/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded internal covering number

This file formalizes **Definition 4.22** and **Lemma 4.23** of
Degenne, Ledvinka, Marion, Pfaffelhuber, *Formalization of Brownian motion in Lean*
(arXiv:2511.20118v2, 2025), following Krätschmer–Urusov (2023).

A set `T` in a pseudo-emetric space has **bounded internal covering number** with
constant `c > 0` and exponent `d ≥ 0` if for all `ε ∈ (0, diam(T)]`,
`N_ε(T) ≤ c ε^{-d}`, where `N_ε(T)` is the (internal) covering number
(`Metric.coveringNumber`).

The exponent `d` is a measure of the dimensionality of `T`: for instance
`T = [0,1]^m` with the Euclidean distance has bounded covering number with
exponent `d = m`.

Covering numbers are not monotone for set inclusion, but
`Metric.coveringNumber_subset_le` gives `N_ε(A) ≤ N_{ε/2}(B)` whenever `A ⊆ B`.
This yields the subset lemma: if `T` has bounded covering number with constant
`c` and exponent `d`, then every `T' ⊆ T` has bounded covering number with
constant `2^d c` and the same exponent `d`.

## Main definitions

* `SteinGate.HasBoundedInternalCoveringNumber`: the predicate.

## Main statements

* `HasBoundedInternalCoveringNumber.subset`: Lemma 4.23 of the paper.

## References

* [Degenne, Ledvinka, Marion, Pfaffelhuber, *Formalization of Brownian motion in Lean*][degenne2025brownian]
* [Krätschmer, Urusov, *A Kolmogorov–Chentsov type theorem on general metric spaces*][kratschmer_urusov2023]
-/

namespace SteinGate

open Metric Set
open scoped ENNReal NNReal

variable {X : Type*} [PseudoEMetricSpace X]

/-- **Definition 4.22** (HasBoundedInternalCoveringNumber).
A set `T` has bounded internal covering number with constant `c > 0` and
exponent `d ≥ 0` if for all `ε ∈ (0, diam(T)]`, the internal covering number
`N_ε(T)` satisfies `N_ε(T) ≤ c * ε^{-d}`.

This is the main hypothesis on the index set `T` in the Kolmogorov–Chentsov
theorem (Theorem 4.20 of the paper). The exponent `d` measures the
dimensionality of `T`. -/
structure HasBoundedInternalCoveringNumber (T : Set X) (c : ℝ≥0) (d : ℝ) : Prop where
  /-- The constant `c` is strictly positive. -/
  c_pos : 0 < c
  /-- The exponent `d` is non-negative. -/
  d_nonneg : 0 ≤ d
  /-- For all `ε ∈ (0, diam(T)]`, `N_ε(T) ≤ c * ε^{-d}` (compared in `ℝ≥0∞`). -/
  bound : ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ≥0∞) ≤ ediam T →
    (coveringNumber ε T : ℝ≥0∞) ≤ (c : ℝ≥0∞) * (ENNReal.ofReal ε) ^ (-d)

namespace HasBoundedInternalCoveringNumber

variable {T T' : Set X} {c : ℝ≥0} {d : ℝ}

/-- **Lemma 4.23** (HasBoundedInternalCoveringNumber.subset).
Let `T` be a set with bounded covering number with constant `c` and exponent
`d`, and let `T' ⊆ T`. Then `T'` has bounded covering number with constant
`2^d * c` and the same exponent `d`.

This follows from `Metric.coveringNumber_subset_le`: if `T' ⊆ T` then
`N_ε(T') ≤ N_{ε/2}(T)`, and the bound `N_{ε/2}(T) ≤ c (ε/2)^{-d} = c 2^d ε^{-d}`
gives the result with constant `2^d c`. -/
lemma subset (hT : HasBoundedInternalCoveringNumber T c d) (hTT' : T' ⊆ T) :
    HasBoundedInternalCoveringNumber T' (2 ^ d * c) d where
  c_pos := by
    have h2d_nnreal : 0 < (2 ^ d : ℝ≥0) := by
      have h_pos : (0 : ℝ) < 2 ^ d := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) d
      exact NNReal.coe_pos.mpr h_pos
    exact mul_pos h2d_nnreal hT.c_pos
  d_nonneg := hT.d_nonneg
  bound := by
    intro ε hε hε_diam
    -- `ediam T' ≤ ediam T` since `T' ⊆ T`.
    have h_diam' : ediam T' ≤ ediam T := ediam_mono hTT'
    -- `ε ≤ ediam T` follows from `ε ≤ ediam T' ≤ ediam T`.
    have hε_diam_T : (ε : ℝ≥0∞) ≤ ediam T := hε_diam.trans h_diam'
    by_cases hε_diam' : (ε : ℝ≥0∞) ≤ ediam T'
    · -- Case ε ≤ ediam T': use coveringNumber_subset_le
      have hε2_pos : 0 < ε / 2 := half_pos hε
      have hε2_le_ε : (ε / 2 : ℝ≥0) ≤ ε := half_le_self hε.le
      have hε2_diam : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≤ ediam T := by
        have : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
          exact mod_cast hε2_le_ε
        exact this.trans hε_diam_T
      have h_key : (coveringNumber (ε / 2) T : ℝ≥0∞) ≤
          (c : ℝ≥0∞) * (ENNReal.ofReal (ε / 2)) ^ (-d) :=
        hT.bound (ε / 2) hε2_pos hε2_diam
      have h_subset_le : (coveringNumber ε T' : ℝ≥0∞) ≤
          (coveringNumber (ε / 2) T : ℝ≥0∞) := by
        have := coveringNumber_subset_le (ε := ε) hTT'
        exact mod_cast this
      -- The key identity: (ε/2)^{-d} = ε^{-d} * 2^d, so
      -- c * (ε/2)^{-d} = c * ε^{-d} * 2^d = (2^d * c) * ε^{-d}.
      -- We prove this via ENNReal arithmetic.
      have h_ε2_eq : ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε * (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
        simp only [ENNReal.ofReal_coe_nnreal]
        norm_num
      have h_2d_coe : ((2 ^ d * c : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ d * (c : ℝ≥0∞) := by
        rw [ENNReal.coe_mul]
        congr 1
        exact ENNReal.coe_rpow_of_nonneg (2 : ℝ≥0) hT.d_nonneg
      -- (ε * 2⁻¹)^{-d} = ε^{-d} * (2⁻¹)^{-d} = ε^{-d} * 2^d
      -- using ENNReal.mul_rpow_of_ne_top (both ε and 2⁻¹ are ≠ ⊤)
      have h_ε_ne_top : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
      have h_2inv_ne_top : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by
        rw [ENNReal.inv_ne_top]
        simp
      have h_rpow_split : (ENNReal.ofReal ε * (2 : ℝ≥0∞)⁻¹) ^ (-d) =
          (ENNReal.ofReal ε) ^ (-d) * ((2 : ℝ≥0∞)⁻¹) ^ (-d) :=
        ENNReal.mul_rpow_of_ne_top h_ε_ne_top h_2inv_ne_top (-d)
      have h_2inv_rpow : ((2 : ℝ≥0∞)⁻¹) ^ (-d) = (2 : ℝ≥0∞) ^ d := by
        -- (2⁻¹)^(-d) = (2^(-d))⁻¹  [by inv_rpow]
        -- 2^(-d) = (2^d)⁻¹          [by rpow_neg]
        -- so (2⁻¹)^(-d) = ((2^d)⁻¹)⁻¹ = 2^d
        rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
      calc (coveringNumber ε T' : ℝ≥0∞)
        _ ≤ (coveringNumber (ε / 2) T : ℝ≥0∞) := h_subset_le
        _ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal (ε / 2)) ^ (-d) := h_key
        _ = (c : ℝ≥0∞) * (ENNReal.ofReal ε * (2 : ℝ≥0∞)⁻¹) ^ (-d) := by rw [h_ε2_eq]
        _ = (c : ℝ≥0∞) * ((ENNReal.ofReal ε) ^ (-d) * ((2 : ℝ≥0∞)⁻¹) ^ (-d)) := by
          rw [h_rpow_split]
        _ = (c : ℝ≥0∞) * (ENNReal.ofReal ε) ^ (-d) * (2 : ℝ≥0∞) ^ d := by rw [h_2inv_rpow]; ring
        _ = ((2 ^ d * c : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal ε) ^ (-d) := by
          rw [h_2d_coe]; ring
    · -- Case ediam T' < ε ≤ ediam T: N_ε(T') ≤ 1.
      rcases Set.eq_empty_or_nonempty T' with rfl | hT'ne
      · simp [coveringNumber_empty]
      · have h1 : (coveringNumber ε T' : ℝ≥0∞) ≤ 1 := by
          have := coveringNumber_le_one_of_ediam_le (le_of_lt (not_le.mp hε_diam'))
          exact mod_cast this
        have hTne : T.Nonempty := hT'ne.mono hTT'
        have hNεT : (1 : ℝ≥0∞) ≤ (coveringNumber ε T : ℝ≥0∞) := by
          have h_pos : 0 < coveringNumber ε T := coveringNumber_pos_iff.mpr hTne
          have h_one_le : 1 ≤ coveringNumber ε T :=
            Order.one_le_iff_ne_zero.mpr (ne_of_gt h_pos)
          exact mod_cast h_one_le
        have hbound_T : (coveringNumber ε T : ℝ≥0∞) ≤
            (c : ℝ≥0∞) * (ENNReal.ofReal ε) ^ (-d) :=
          hT.bound ε hε hε_diam_T
        have h1le : (1 : ℝ≥0∞) ≤ (c : ℝ≥0∞) * (ENNReal.ofReal ε) ^ (-d) :=
          hNεT.trans hbound_T
        -- 1 ≤ 2^d as ℝ≥0∞ (since 1 ≤ 2 and 0 ≤ d)
        have h2d_ennreal : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d := by
          have h2ge1 : (1 : ℝ) ≤ 2 := by norm_num
          have h1le_2d : (1 : ℝ) ≤ 2 ^ d := Real.one_le_rpow h2ge1 hT.d_nonneg
          have h_ofReal : 1 ≤ ENNReal.ofReal (2 ^ d) := ENNReal.one_le_ofReal.mpr h1le_2d
          rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hT.d_nonneg] at h_ofReal
          simpa using h_ofReal
        -- c ≤ 2^d * c (as ℝ≥0∞)
        have h2c : (c : ℝ≥0∞) ≤ ((2 ^ d * c : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hT.d_nonneg, mul_comm]
          exact le_mul_of_one_le_right (by positivity : (0 : ℝ≥0∞) ≤ c) h2d_ennreal
        calc (coveringNumber ε T' : ℝ≥0∞)
          _ ≤ 1 := h1
          _ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal ε) ^ (-d) := h1le
          _ ≤ ((2 ^ d * c : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal ε) ^ (-d) := by
            exact mul_le_mul_left h2c _

end HasBoundedInternalCoveringNumber

end SteinGate