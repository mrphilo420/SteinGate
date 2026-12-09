/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-CDFTRANSPORT: the per-cell real-mass transports for the CDF certificate

Ledger item 12.21c, the certificate rewire.  For each term `j` and cell `k` the
committed cell theorem `d2_cdf_cell@J@_@K@` brackets the true cell mass by the
table entries; this module rewrites the true mass to `d2_realMass j k`
(`d2_realMass_eq`) and states the two transports used by `foldFhi_mono` /
`foldFlo_mono`.

## Roadmap

- ✔ `d2_cdf_transport_@J@_@K@` — one conjunction per cell (768 total).
- ✔ `d2_cdf_transport_hi_@J@` / `d2_cdf_transport_lo_@J@` — the `∀ m` forms.
-/

import SteinGate.Numerics.D2CDFCertificate
import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.GaussianTailCell1
import SteinGate.Numerics.GaussianTailCell2
import SteinGate.Numerics.GaussianTailCell3
import SteinGate.Numerics.GaussianTailCell4
import SteinGate.Numerics.GaussianTailCell5
import SteinGate.Numerics.GaussianTailCell6
import SteinGate.Numerics.GaussianTailCell7
import SteinGate.Numerics.GaussianTailCell8
import SteinGate.Numerics.GaussianTailCell9
import SteinGate.Numerics.GaussianTailCell10
import SteinGate.Numerics.GaussianTailCell11
import SteinGate.Numerics.D2Transport

open Matrix Polynomial MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open SteinGate

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace SteinGate

/-! ## §1 The per-cell transports -/


/-- Cell `(0, 0)`: both transports at once. -/
theorem d2_cdf_transport_0_0 :
    d2_realMass 0 0 ≤ ((d2_cdfHiFun 0 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 0 : ℚ) : ℝ) ≤ d2_realMass 0 0 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_0.2
  · rw [d2_cdfLoFun0_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 1)`: both transports at once. -/
theorem d2_cdf_transport_0_1 :
    d2_realMass 0 1 ≤ ((d2_cdfHiFun 0 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 1 : ℚ) : ℝ) ≤ d2_realMass 0 1 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_1.2
  · rw [d2_cdfLoFun0_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 2)`: both transports at once. -/
theorem d2_cdf_transport_0_2 :
    d2_realMass 0 2 ≤ ((d2_cdfHiFun 0 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 2 : ℚ) : ℝ) ≤ d2_realMass 0 2 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_2.2
  · rw [d2_cdfLoFun0_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 3)`: both transports at once. -/
theorem d2_cdf_transport_0_3 :
    d2_realMass 0 3 ≤ ((d2_cdfHiFun 0 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 3 : ℚ) : ℝ) ≤ d2_realMass 0 3 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_3.2
  · rw [d2_cdfLoFun0_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 4)`: both transports at once. -/
theorem d2_cdf_transport_0_4 :
    d2_realMass 0 4 ≤ ((d2_cdfHiFun 0 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 4 : ℚ) : ℝ) ≤ d2_realMass 0 4 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_4.2
  · rw [d2_cdfLoFun0_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 5)`: both transports at once. -/
theorem d2_cdf_transport_0_5 :
    d2_realMass 0 5 ≤ ((d2_cdfHiFun 0 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 5 : ℚ) : ℝ) ≤ d2_realMass 0 5 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_5.2
  · rw [d2_cdfLoFun0_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 6)`: both transports at once. -/
theorem d2_cdf_transport_0_6 :
    d2_realMass 0 6 ≤ ((d2_cdfHiFun 0 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 6 : ℚ) : ℝ) ≤ d2_realMass 0 6 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_6.2
  · rw [d2_cdfLoFun0_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 7)`: both transports at once. -/
theorem d2_cdf_transport_0_7 :
    d2_realMass 0 7 ≤ ((d2_cdfHiFun 0 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 7 : ℚ) : ℝ) ≤ d2_realMass 0 7 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_7.2
  · rw [d2_cdfLoFun0_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 8)`: both transports at once. -/
theorem d2_cdf_transport_0_8 :
    d2_realMass 0 8 ≤ ((d2_cdfHiFun 0 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 8 : ℚ) : ℝ) ≤ d2_realMass 0 8 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_8.2
  · rw [d2_cdfLoFun0_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 9)`: both transports at once. -/
theorem d2_cdf_transport_0_9 :
    d2_realMass 0 9 ≤ ((d2_cdfHiFun 0 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 9 : ℚ) : ℝ) ≤ d2_realMass 0 9 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_9.2
  · rw [d2_cdfLoFun0_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 10)`: both transports at once. -/
theorem d2_cdf_transport_0_10 :
    d2_realMass 0 10 ≤ ((d2_cdfHiFun 0 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 10 : ℚ) : ℝ) ≤ d2_realMass 0 10 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_10.2
  · rw [d2_cdfLoFun0_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 11)`: both transports at once. -/
theorem d2_cdf_transport_0_11 :
    d2_realMass 0 11 ≤ ((d2_cdfHiFun 0 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 11 : ℚ) : ℝ) ≤ d2_realMass 0 11 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_11.2
  · rw [d2_cdfLoFun0_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 12)`: both transports at once. -/
theorem d2_cdf_transport_0_12 :
    d2_realMass 0 12 ≤ ((d2_cdfHiFun 0 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 12 : ℚ) : ℝ) ≤ d2_realMass 0 12 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_12.2
  · rw [d2_cdfLoFun0_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 13)`: both transports at once. -/
theorem d2_cdf_transport_0_13 :
    d2_realMass 0 13 ≤ ((d2_cdfHiFun 0 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 13 : ℚ) : ℝ) ≤ d2_realMass 0 13 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_13.2
  · rw [d2_cdfLoFun0_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 14)`: both transports at once. -/
theorem d2_cdf_transport_0_14 :
    d2_realMass 0 14 ≤ ((d2_cdfHiFun 0 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 14 : ℚ) : ℝ) ≤ d2_realMass 0 14 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_14.2
  · rw [d2_cdfLoFun0_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 15)`: both transports at once. -/
theorem d2_cdf_transport_0_15 :
    d2_realMass 0 15 ≤ ((d2_cdfHiFun 0 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 15 : ℚ) : ℝ) ≤ d2_realMass 0 15 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_15.2
  · rw [d2_cdfLoFun0_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 16)`: both transports at once. -/
theorem d2_cdf_transport_0_16 :
    d2_realMass 0 16 ≤ ((d2_cdfHiFun 0 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 16 : ℚ) : ℝ) ≤ d2_realMass 0 16 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_16.2
  · rw [d2_cdfLoFun0_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 17)`: both transports at once. -/
theorem d2_cdf_transport_0_17 :
    d2_realMass 0 17 ≤ ((d2_cdfHiFun 0 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 17 : ℚ) : ℝ) ≤ d2_realMass 0 17 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_17.2
  · rw [d2_cdfLoFun0_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 18)`: both transports at once. -/
theorem d2_cdf_transport_0_18 :
    d2_realMass 0 18 ≤ ((d2_cdfHiFun 0 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 18 : ℚ) : ℝ) ≤ d2_realMass 0 18 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_18.2
  · rw [d2_cdfLoFun0_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 19)`: both transports at once. -/
theorem d2_cdf_transport_0_19 :
    d2_realMass 0 19 ≤ ((d2_cdfHiFun 0 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 19 : ℚ) : ℝ) ≤ d2_realMass 0 19 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_19.2
  · rw [d2_cdfLoFun0_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 20)`: both transports at once. -/
theorem d2_cdf_transport_0_20 :
    d2_realMass 0 20 ≤ ((d2_cdfHiFun 0 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 20 : ℚ) : ℝ) ≤ d2_realMass 0 20 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_20.2
  · rw [d2_cdfLoFun0_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 21)`: both transports at once. -/
theorem d2_cdf_transport_0_21 :
    d2_realMass 0 21 ≤ ((d2_cdfHiFun 0 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 21 : ℚ) : ℝ) ≤ d2_realMass 0 21 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_21.2
  · rw [d2_cdfLoFun0_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 22)`: both transports at once. -/
theorem d2_cdf_transport_0_22 :
    d2_realMass 0 22 ≤ ((d2_cdfHiFun 0 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 22 : ℚ) : ℝ) ≤ d2_realMass 0 22 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_22.2
  · rw [d2_cdfLoFun0_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 23)`: both transports at once. -/
theorem d2_cdf_transport_0_23 :
    d2_realMass 0 23 ≤ ((d2_cdfHiFun 0 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 23 : ℚ) : ℝ) ≤ d2_realMass 0 23 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_23.2
  · rw [d2_cdfLoFun0_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 24)`: both transports at once. -/
theorem d2_cdf_transport_0_24 :
    d2_realMass 0 24 ≤ ((d2_cdfHiFun 0 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 24 : ℚ) : ℝ) ≤ d2_realMass 0 24 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_24.2
  · rw [d2_cdfLoFun0_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 25)`: both transports at once. -/
theorem d2_cdf_transport_0_25 :
    d2_realMass 0 25 ≤ ((d2_cdfHiFun 0 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 25 : ℚ) : ℝ) ≤ d2_realMass 0 25 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_25.2
  · rw [d2_cdfLoFun0_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 26)`: both transports at once. -/
theorem d2_cdf_transport_0_26 :
    d2_realMass 0 26 ≤ ((d2_cdfHiFun 0 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 26 : ℚ) : ℝ) ≤ d2_realMass 0 26 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_26.2
  · rw [d2_cdfLoFun0_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 27)`: both transports at once. -/
theorem d2_cdf_transport_0_27 :
    d2_realMass 0 27 ≤ ((d2_cdfHiFun 0 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 27 : ℚ) : ℝ) ≤ d2_realMass 0 27 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_27.2
  · rw [d2_cdfLoFun0_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 28)`: both transports at once. -/
theorem d2_cdf_transport_0_28 :
    d2_realMass 0 28 ≤ ((d2_cdfHiFun 0 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 28 : ℚ) : ℝ) ≤ d2_realMass 0 28 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_28.2
  · rw [d2_cdfLoFun0_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 29)`: both transports at once. -/
theorem d2_cdf_transport_0_29 :
    d2_realMass 0 29 ≤ ((d2_cdfHiFun 0 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 29 : ℚ) : ℝ) ≤ d2_realMass 0 29 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_29.2
  · rw [d2_cdfLoFun0_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 30)`: both transports at once. -/
theorem d2_cdf_transport_0_30 :
    d2_realMass 0 30 ≤ ((d2_cdfHiFun 0 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 30 : ℚ) : ℝ) ≤ d2_realMass 0 30 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_30.2
  · rw [d2_cdfLoFun0_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 31)`: both transports at once. -/
theorem d2_cdf_transport_0_31 :
    d2_realMass 0 31 ≤ ((d2_cdfHiFun 0 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 31 : ℚ) : ℝ) ≤ d2_realMass 0 31 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_31.2
  · rw [d2_cdfLoFun0_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 32)`: both transports at once. -/
theorem d2_cdf_transport_0_32 :
    d2_realMass 0 32 ≤ ((d2_cdfHiFun 0 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 32 : ℚ) : ℝ) ≤ d2_realMass 0 32 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_32.2
  · rw [d2_cdfLoFun0_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 33)`: both transports at once. -/
theorem d2_cdf_transport_0_33 :
    d2_realMass 0 33 ≤ ((d2_cdfHiFun 0 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 33 : ℚ) : ℝ) ≤ d2_realMass 0 33 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_33.2
  · rw [d2_cdfLoFun0_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 34)`: both transports at once. -/
theorem d2_cdf_transport_0_34 :
    d2_realMass 0 34 ≤ ((d2_cdfHiFun 0 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 34 : ℚ) : ℝ) ≤ d2_realMass 0 34 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_34.2
  · rw [d2_cdfLoFun0_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 35)`: both transports at once. -/
theorem d2_cdf_transport_0_35 :
    d2_realMass 0 35 ≤ ((d2_cdfHiFun 0 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 35 : ℚ) : ℝ) ≤ d2_realMass 0 35 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_35.2
  · rw [d2_cdfLoFun0_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 36)`: both transports at once. -/
theorem d2_cdf_transport_0_36 :
    d2_realMass 0 36 ≤ ((d2_cdfHiFun 0 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 36 : ℚ) : ℝ) ≤ d2_realMass 0 36 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_36.2
  · rw [d2_cdfLoFun0_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 37)`: both transports at once. -/
theorem d2_cdf_transport_0_37 :
    d2_realMass 0 37 ≤ ((d2_cdfHiFun 0 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 37 : ℚ) : ℝ) ≤ d2_realMass 0 37 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_37.2
  · rw [d2_cdfLoFun0_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 38)`: both transports at once. -/
theorem d2_cdf_transport_0_38 :
    d2_realMass 0 38 ≤ ((d2_cdfHiFun 0 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 38 : ℚ) : ℝ) ≤ d2_realMass 0 38 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_38.2
  · rw [d2_cdfLoFun0_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 39)`: both transports at once. -/
theorem d2_cdf_transport_0_39 :
    d2_realMass 0 39 ≤ ((d2_cdfHiFun 0 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 39 : ℚ) : ℝ) ≤ d2_realMass 0 39 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_39.2
  · rw [d2_cdfLoFun0_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 40)`: both transports at once. -/
theorem d2_cdf_transport_0_40 :
    d2_realMass 0 40 ≤ ((d2_cdfHiFun 0 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 40 : ℚ) : ℝ) ≤ d2_realMass 0 40 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_40.2
  · rw [d2_cdfLoFun0_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 41)`: both transports at once. -/
theorem d2_cdf_transport_0_41 :
    d2_realMass 0 41 ≤ ((d2_cdfHiFun 0 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 41 : ℚ) : ℝ) ≤ d2_realMass 0 41 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_41.2
  · rw [d2_cdfLoFun0_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 42)`: both transports at once. -/
theorem d2_cdf_transport_0_42 :
    d2_realMass 0 42 ≤ ((d2_cdfHiFun 0 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 42 : ℚ) : ℝ) ≤ d2_realMass 0 42 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_42.2
  · rw [d2_cdfLoFun0_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 43)`: both transports at once. -/
theorem d2_cdf_transport_0_43 :
    d2_realMass 0 43 ≤ ((d2_cdfHiFun 0 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 43 : ℚ) : ℝ) ≤ d2_realMass 0 43 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_43.2
  · rw [d2_cdfLoFun0_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 44)`: both transports at once. -/
theorem d2_cdf_transport_0_44 :
    d2_realMass 0 44 ≤ ((d2_cdfHiFun 0 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 44 : ℚ) : ℝ) ≤ d2_realMass 0 44 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_44.2
  · rw [d2_cdfLoFun0_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 45)`: both transports at once. -/
theorem d2_cdf_transport_0_45 :
    d2_realMass 0 45 ≤ ((d2_cdfHiFun 0 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 45 : ℚ) : ℝ) ≤ d2_realMass 0 45 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_45.2
  · rw [d2_cdfLoFun0_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 46)`: both transports at once. -/
theorem d2_cdf_transport_0_46 :
    d2_realMass 0 46 ≤ ((d2_cdfHiFun 0 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 46 : ℚ) : ℝ) ≤ d2_realMass 0 46 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_46.2
  · rw [d2_cdfLoFun0_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 47)`: both transports at once. -/
theorem d2_cdf_transport_0_47 :
    d2_realMass 0 47 ≤ ((d2_cdfHiFun 0 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 47 : ℚ) : ℝ) ≤ d2_realMass 0 47 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_47.2
  · rw [d2_cdfLoFun0_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 48)`: both transports at once. -/
theorem d2_cdf_transport_0_48 :
    d2_realMass 0 48 ≤ ((d2_cdfHiFun 0 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 48 : ℚ) : ℝ) ≤ d2_realMass 0 48 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_48.2
  · rw [d2_cdfLoFun0_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 49)`: both transports at once. -/
theorem d2_cdf_transport_0_49 :
    d2_realMass 0 49 ≤ ((d2_cdfHiFun 0 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 49 : ℚ) : ℝ) ≤ d2_realMass 0 49 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_49.2
  · rw [d2_cdfLoFun0_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 50)`: both transports at once. -/
theorem d2_cdf_transport_0_50 :
    d2_realMass 0 50 ≤ ((d2_cdfHiFun 0 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 50 : ℚ) : ℝ) ≤ d2_realMass 0 50 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_50.2
  · rw [d2_cdfLoFun0_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 51)`: both transports at once. -/
theorem d2_cdf_transport_0_51 :
    d2_realMass 0 51 ≤ ((d2_cdfHiFun 0 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 51 : ℚ) : ℝ) ≤ d2_realMass 0 51 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_51.2
  · rw [d2_cdfLoFun0_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 52)`: both transports at once. -/
theorem d2_cdf_transport_0_52 :
    d2_realMass 0 52 ≤ ((d2_cdfHiFun 0 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 52 : ℚ) : ℝ) ≤ d2_realMass 0 52 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_52.2
  · rw [d2_cdfLoFun0_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 53)`: both transports at once. -/
theorem d2_cdf_transport_0_53 :
    d2_realMass 0 53 ≤ ((d2_cdfHiFun 0 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 53 : ℚ) : ℝ) ≤ d2_realMass 0 53 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_53.2
  · rw [d2_cdfLoFun0_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 54)`: both transports at once. -/
theorem d2_cdf_transport_0_54 :
    d2_realMass 0 54 ≤ ((d2_cdfHiFun 0 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 54 : ℚ) : ℝ) ≤ d2_realMass 0 54 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_54.2
  · rw [d2_cdfLoFun0_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 55)`: both transports at once. -/
theorem d2_cdf_transport_0_55 :
    d2_realMass 0 55 ≤ ((d2_cdfHiFun 0 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 55 : ℚ) : ℝ) ≤ d2_realMass 0 55 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_55.2
  · rw [d2_cdfLoFun0_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 56)`: both transports at once. -/
theorem d2_cdf_transport_0_56 :
    d2_realMass 0 56 ≤ ((d2_cdfHiFun 0 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 56 : ℚ) : ℝ) ≤ d2_realMass 0 56 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_56.2
  · rw [d2_cdfLoFun0_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 57)`: both transports at once. -/
theorem d2_cdf_transport_0_57 :
    d2_realMass 0 57 ≤ ((d2_cdfHiFun 0 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 57 : ℚ) : ℝ) ≤ d2_realMass 0 57 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_57.2
  · rw [d2_cdfLoFun0_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 58)`: both transports at once. -/
theorem d2_cdf_transport_0_58 :
    d2_realMass 0 58 ≤ ((d2_cdfHiFun 0 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 58 : ℚ) : ℝ) ≤ d2_realMass 0 58 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_58.2
  · rw [d2_cdfLoFun0_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 59)`: both transports at once. -/
theorem d2_cdf_transport_0_59 :
    d2_realMass 0 59 ≤ ((d2_cdfHiFun 0 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 59 : ℚ) : ℝ) ≤ d2_realMass 0 59 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_59.2
  · rw [d2_cdfLoFun0_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 60)`: both transports at once. -/
theorem d2_cdf_transport_0_60 :
    d2_realMass 0 60 ≤ ((d2_cdfHiFun 0 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 60 : ℚ) : ℝ) ≤ d2_realMass 0 60 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_60.2
  · rw [d2_cdfLoFun0_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 61)`: both transports at once. -/
theorem d2_cdf_transport_0_61 :
    d2_realMass 0 61 ≤ ((d2_cdfHiFun 0 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 61 : ℚ) : ℝ) ≤ d2_realMass 0 61 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_61.2
  · rw [d2_cdfLoFun0_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 62)`: both transports at once. -/
theorem d2_cdf_transport_0_62 :
    d2_realMass 0 62 ≤ ((d2_cdfHiFun 0 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 62 : ℚ) : ℝ) ≤ d2_realMass 0 62 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_62.2
  · rw [d2_cdfLoFun0_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(0, 63)`: both transports at once. -/
theorem d2_cdf_transport_0_63 :
    d2_realMass 0 63 ≤ ((d2_cdfHiFun 0 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 0 63 : ℚ) : ℝ) ≤ d2_realMass 0 63 := by
  have hset : {z : ℝ | d2_thetaFun 0 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta0 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 0 = d2_theta0 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun0_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell0_63.2
  · rw [d2_cdfLoFun0_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table0CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table0CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell0_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 0)`: both transports at once. -/
theorem d2_cdf_transport_1_0 :
    d2_realMass 1 0 ≤ ((d2_cdfHiFun 1 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 0 : ℚ) : ℝ) ≤ d2_realMass 1 0 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_0.2
  · rw [d2_cdfLoFun1_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 1)`: both transports at once. -/
theorem d2_cdf_transport_1_1 :
    d2_realMass 1 1 ≤ ((d2_cdfHiFun 1 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 1 : ℚ) : ℝ) ≤ d2_realMass 1 1 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_1.2
  · rw [d2_cdfLoFun1_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 2)`: both transports at once. -/
theorem d2_cdf_transport_1_2 :
    d2_realMass 1 2 ≤ ((d2_cdfHiFun 1 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 2 : ℚ) : ℝ) ≤ d2_realMass 1 2 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_2.2
  · rw [d2_cdfLoFun1_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 3)`: both transports at once. -/
theorem d2_cdf_transport_1_3 :
    d2_realMass 1 3 ≤ ((d2_cdfHiFun 1 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 3 : ℚ) : ℝ) ≤ d2_realMass 1 3 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_3.2
  · rw [d2_cdfLoFun1_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 4)`: both transports at once. -/
theorem d2_cdf_transport_1_4 :
    d2_realMass 1 4 ≤ ((d2_cdfHiFun 1 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 4 : ℚ) : ℝ) ≤ d2_realMass 1 4 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_4.2
  · rw [d2_cdfLoFun1_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 5)`: both transports at once. -/
theorem d2_cdf_transport_1_5 :
    d2_realMass 1 5 ≤ ((d2_cdfHiFun 1 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 5 : ℚ) : ℝ) ≤ d2_realMass 1 5 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_5.2
  · rw [d2_cdfLoFun1_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 6)`: both transports at once. -/
theorem d2_cdf_transport_1_6 :
    d2_realMass 1 6 ≤ ((d2_cdfHiFun 1 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 6 : ℚ) : ℝ) ≤ d2_realMass 1 6 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_6.2
  · rw [d2_cdfLoFun1_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 7)`: both transports at once. -/
theorem d2_cdf_transport_1_7 :
    d2_realMass 1 7 ≤ ((d2_cdfHiFun 1 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 7 : ℚ) : ℝ) ≤ d2_realMass 1 7 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_7.2
  · rw [d2_cdfLoFun1_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 8)`: both transports at once. -/
theorem d2_cdf_transport_1_8 :
    d2_realMass 1 8 ≤ ((d2_cdfHiFun 1 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 8 : ℚ) : ℝ) ≤ d2_realMass 1 8 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_8.2
  · rw [d2_cdfLoFun1_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 9)`: both transports at once. -/
theorem d2_cdf_transport_1_9 :
    d2_realMass 1 9 ≤ ((d2_cdfHiFun 1 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 9 : ℚ) : ℝ) ≤ d2_realMass 1 9 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_9.2
  · rw [d2_cdfLoFun1_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 10)`: both transports at once. -/
theorem d2_cdf_transport_1_10 :
    d2_realMass 1 10 ≤ ((d2_cdfHiFun 1 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 10 : ℚ) : ℝ) ≤ d2_realMass 1 10 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_10.2
  · rw [d2_cdfLoFun1_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 11)`: both transports at once. -/
theorem d2_cdf_transport_1_11 :
    d2_realMass 1 11 ≤ ((d2_cdfHiFun 1 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 11 : ℚ) : ℝ) ≤ d2_realMass 1 11 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_11.2
  · rw [d2_cdfLoFun1_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 12)`: both transports at once. -/
theorem d2_cdf_transport_1_12 :
    d2_realMass 1 12 ≤ ((d2_cdfHiFun 1 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 12 : ℚ) : ℝ) ≤ d2_realMass 1 12 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_12.2
  · rw [d2_cdfLoFun1_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 13)`: both transports at once. -/
theorem d2_cdf_transport_1_13 :
    d2_realMass 1 13 ≤ ((d2_cdfHiFun 1 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 13 : ℚ) : ℝ) ≤ d2_realMass 1 13 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_13.2
  · rw [d2_cdfLoFun1_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 14)`: both transports at once. -/
theorem d2_cdf_transport_1_14 :
    d2_realMass 1 14 ≤ ((d2_cdfHiFun 1 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 14 : ℚ) : ℝ) ≤ d2_realMass 1 14 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_14.2
  · rw [d2_cdfLoFun1_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 15)`: both transports at once. -/
theorem d2_cdf_transport_1_15 :
    d2_realMass 1 15 ≤ ((d2_cdfHiFun 1 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 15 : ℚ) : ℝ) ≤ d2_realMass 1 15 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_15.2
  · rw [d2_cdfLoFun1_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 16)`: both transports at once. -/
theorem d2_cdf_transport_1_16 :
    d2_realMass 1 16 ≤ ((d2_cdfHiFun 1 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 16 : ℚ) : ℝ) ≤ d2_realMass 1 16 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_16.2
  · rw [d2_cdfLoFun1_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 17)`: both transports at once. -/
theorem d2_cdf_transport_1_17 :
    d2_realMass 1 17 ≤ ((d2_cdfHiFun 1 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 17 : ℚ) : ℝ) ≤ d2_realMass 1 17 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_17.2
  · rw [d2_cdfLoFun1_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 18)`: both transports at once. -/
theorem d2_cdf_transport_1_18 :
    d2_realMass 1 18 ≤ ((d2_cdfHiFun 1 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 18 : ℚ) : ℝ) ≤ d2_realMass 1 18 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_18.2
  · rw [d2_cdfLoFun1_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 19)`: both transports at once. -/
theorem d2_cdf_transport_1_19 :
    d2_realMass 1 19 ≤ ((d2_cdfHiFun 1 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 19 : ℚ) : ℝ) ≤ d2_realMass 1 19 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_19.2
  · rw [d2_cdfLoFun1_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 20)`: both transports at once. -/
theorem d2_cdf_transport_1_20 :
    d2_realMass 1 20 ≤ ((d2_cdfHiFun 1 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 20 : ℚ) : ℝ) ≤ d2_realMass 1 20 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_20.2
  · rw [d2_cdfLoFun1_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 21)`: both transports at once. -/
theorem d2_cdf_transport_1_21 :
    d2_realMass 1 21 ≤ ((d2_cdfHiFun 1 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 21 : ℚ) : ℝ) ≤ d2_realMass 1 21 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_21.2
  · rw [d2_cdfLoFun1_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 22)`: both transports at once. -/
theorem d2_cdf_transport_1_22 :
    d2_realMass 1 22 ≤ ((d2_cdfHiFun 1 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 22 : ℚ) : ℝ) ≤ d2_realMass 1 22 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_22.2
  · rw [d2_cdfLoFun1_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 23)`: both transports at once. -/
theorem d2_cdf_transport_1_23 :
    d2_realMass 1 23 ≤ ((d2_cdfHiFun 1 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 23 : ℚ) : ℝ) ≤ d2_realMass 1 23 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_23.2
  · rw [d2_cdfLoFun1_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 24)`: both transports at once. -/
theorem d2_cdf_transport_1_24 :
    d2_realMass 1 24 ≤ ((d2_cdfHiFun 1 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 24 : ℚ) : ℝ) ≤ d2_realMass 1 24 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_24.2
  · rw [d2_cdfLoFun1_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 25)`: both transports at once. -/
theorem d2_cdf_transport_1_25 :
    d2_realMass 1 25 ≤ ((d2_cdfHiFun 1 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 25 : ℚ) : ℝ) ≤ d2_realMass 1 25 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_25.2
  · rw [d2_cdfLoFun1_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 26)`: both transports at once. -/
theorem d2_cdf_transport_1_26 :
    d2_realMass 1 26 ≤ ((d2_cdfHiFun 1 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 26 : ℚ) : ℝ) ≤ d2_realMass 1 26 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_26.2
  · rw [d2_cdfLoFun1_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 27)`: both transports at once. -/
theorem d2_cdf_transport_1_27 :
    d2_realMass 1 27 ≤ ((d2_cdfHiFun 1 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 27 : ℚ) : ℝ) ≤ d2_realMass 1 27 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_27.2
  · rw [d2_cdfLoFun1_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 28)`: both transports at once. -/
theorem d2_cdf_transport_1_28 :
    d2_realMass 1 28 ≤ ((d2_cdfHiFun 1 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 28 : ℚ) : ℝ) ≤ d2_realMass 1 28 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_28.2
  · rw [d2_cdfLoFun1_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 29)`: both transports at once. -/
theorem d2_cdf_transport_1_29 :
    d2_realMass 1 29 ≤ ((d2_cdfHiFun 1 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 29 : ℚ) : ℝ) ≤ d2_realMass 1 29 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_29.2
  · rw [d2_cdfLoFun1_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 30)`: both transports at once. -/
theorem d2_cdf_transport_1_30 :
    d2_realMass 1 30 ≤ ((d2_cdfHiFun 1 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 30 : ℚ) : ℝ) ≤ d2_realMass 1 30 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_30.2
  · rw [d2_cdfLoFun1_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 31)`: both transports at once. -/
theorem d2_cdf_transport_1_31 :
    d2_realMass 1 31 ≤ ((d2_cdfHiFun 1 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 31 : ℚ) : ℝ) ≤ d2_realMass 1 31 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_31.2
  · rw [d2_cdfLoFun1_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 32)`: both transports at once. -/
theorem d2_cdf_transport_1_32 :
    d2_realMass 1 32 ≤ ((d2_cdfHiFun 1 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 32 : ℚ) : ℝ) ≤ d2_realMass 1 32 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_32.2
  · rw [d2_cdfLoFun1_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 33)`: both transports at once. -/
theorem d2_cdf_transport_1_33 :
    d2_realMass 1 33 ≤ ((d2_cdfHiFun 1 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 33 : ℚ) : ℝ) ≤ d2_realMass 1 33 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_33.2
  · rw [d2_cdfLoFun1_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 34)`: both transports at once. -/
theorem d2_cdf_transport_1_34 :
    d2_realMass 1 34 ≤ ((d2_cdfHiFun 1 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 34 : ℚ) : ℝ) ≤ d2_realMass 1 34 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_34.2
  · rw [d2_cdfLoFun1_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 35)`: both transports at once. -/
theorem d2_cdf_transport_1_35 :
    d2_realMass 1 35 ≤ ((d2_cdfHiFun 1 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 35 : ℚ) : ℝ) ≤ d2_realMass 1 35 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_35.2
  · rw [d2_cdfLoFun1_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 36)`: both transports at once. -/
theorem d2_cdf_transport_1_36 :
    d2_realMass 1 36 ≤ ((d2_cdfHiFun 1 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 36 : ℚ) : ℝ) ≤ d2_realMass 1 36 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_36.2
  · rw [d2_cdfLoFun1_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 37)`: both transports at once. -/
theorem d2_cdf_transport_1_37 :
    d2_realMass 1 37 ≤ ((d2_cdfHiFun 1 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 37 : ℚ) : ℝ) ≤ d2_realMass 1 37 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_37.2
  · rw [d2_cdfLoFun1_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 38)`: both transports at once. -/
theorem d2_cdf_transport_1_38 :
    d2_realMass 1 38 ≤ ((d2_cdfHiFun 1 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 38 : ℚ) : ℝ) ≤ d2_realMass 1 38 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_38.2
  · rw [d2_cdfLoFun1_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 39)`: both transports at once. -/
theorem d2_cdf_transport_1_39 :
    d2_realMass 1 39 ≤ ((d2_cdfHiFun 1 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 39 : ℚ) : ℝ) ≤ d2_realMass 1 39 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_39.2
  · rw [d2_cdfLoFun1_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 40)`: both transports at once. -/
theorem d2_cdf_transport_1_40 :
    d2_realMass 1 40 ≤ ((d2_cdfHiFun 1 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 40 : ℚ) : ℝ) ≤ d2_realMass 1 40 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_40.2
  · rw [d2_cdfLoFun1_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 41)`: both transports at once. -/
theorem d2_cdf_transport_1_41 :
    d2_realMass 1 41 ≤ ((d2_cdfHiFun 1 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 41 : ℚ) : ℝ) ≤ d2_realMass 1 41 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_41.2
  · rw [d2_cdfLoFun1_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 42)`: both transports at once. -/
theorem d2_cdf_transport_1_42 :
    d2_realMass 1 42 ≤ ((d2_cdfHiFun 1 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 42 : ℚ) : ℝ) ≤ d2_realMass 1 42 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_42.2
  · rw [d2_cdfLoFun1_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 43)`: both transports at once. -/
theorem d2_cdf_transport_1_43 :
    d2_realMass 1 43 ≤ ((d2_cdfHiFun 1 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 43 : ℚ) : ℝ) ≤ d2_realMass 1 43 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_43.2
  · rw [d2_cdfLoFun1_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 44)`: both transports at once. -/
theorem d2_cdf_transport_1_44 :
    d2_realMass 1 44 ≤ ((d2_cdfHiFun 1 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 44 : ℚ) : ℝ) ≤ d2_realMass 1 44 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_44.2
  · rw [d2_cdfLoFun1_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 45)`: both transports at once. -/
theorem d2_cdf_transport_1_45 :
    d2_realMass 1 45 ≤ ((d2_cdfHiFun 1 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 45 : ℚ) : ℝ) ≤ d2_realMass 1 45 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_45.2
  · rw [d2_cdfLoFun1_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 46)`: both transports at once. -/
theorem d2_cdf_transport_1_46 :
    d2_realMass 1 46 ≤ ((d2_cdfHiFun 1 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 46 : ℚ) : ℝ) ≤ d2_realMass 1 46 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_46.2
  · rw [d2_cdfLoFun1_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 47)`: both transports at once. -/
theorem d2_cdf_transport_1_47 :
    d2_realMass 1 47 ≤ ((d2_cdfHiFun 1 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 47 : ℚ) : ℝ) ≤ d2_realMass 1 47 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_47.2
  · rw [d2_cdfLoFun1_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 48)`: both transports at once. -/
theorem d2_cdf_transport_1_48 :
    d2_realMass 1 48 ≤ ((d2_cdfHiFun 1 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 48 : ℚ) : ℝ) ≤ d2_realMass 1 48 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_48.2
  · rw [d2_cdfLoFun1_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 49)`: both transports at once. -/
theorem d2_cdf_transport_1_49 :
    d2_realMass 1 49 ≤ ((d2_cdfHiFun 1 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 49 : ℚ) : ℝ) ≤ d2_realMass 1 49 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_49.2
  · rw [d2_cdfLoFun1_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 50)`: both transports at once. -/
theorem d2_cdf_transport_1_50 :
    d2_realMass 1 50 ≤ ((d2_cdfHiFun 1 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 50 : ℚ) : ℝ) ≤ d2_realMass 1 50 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_50.2
  · rw [d2_cdfLoFun1_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 51)`: both transports at once. -/
theorem d2_cdf_transport_1_51 :
    d2_realMass 1 51 ≤ ((d2_cdfHiFun 1 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 51 : ℚ) : ℝ) ≤ d2_realMass 1 51 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_51.2
  · rw [d2_cdfLoFun1_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 52)`: both transports at once. -/
theorem d2_cdf_transport_1_52 :
    d2_realMass 1 52 ≤ ((d2_cdfHiFun 1 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 52 : ℚ) : ℝ) ≤ d2_realMass 1 52 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_52.2
  · rw [d2_cdfLoFun1_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 53)`: both transports at once. -/
theorem d2_cdf_transport_1_53 :
    d2_realMass 1 53 ≤ ((d2_cdfHiFun 1 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 53 : ℚ) : ℝ) ≤ d2_realMass 1 53 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_53.2
  · rw [d2_cdfLoFun1_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 54)`: both transports at once. -/
theorem d2_cdf_transport_1_54 :
    d2_realMass 1 54 ≤ ((d2_cdfHiFun 1 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 54 : ℚ) : ℝ) ≤ d2_realMass 1 54 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_54.2
  · rw [d2_cdfLoFun1_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 55)`: both transports at once. -/
theorem d2_cdf_transport_1_55 :
    d2_realMass 1 55 ≤ ((d2_cdfHiFun 1 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 55 : ℚ) : ℝ) ≤ d2_realMass 1 55 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_55.2
  · rw [d2_cdfLoFun1_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 56)`: both transports at once. -/
theorem d2_cdf_transport_1_56 :
    d2_realMass 1 56 ≤ ((d2_cdfHiFun 1 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 56 : ℚ) : ℝ) ≤ d2_realMass 1 56 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_56.2
  · rw [d2_cdfLoFun1_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 57)`: both transports at once. -/
theorem d2_cdf_transport_1_57 :
    d2_realMass 1 57 ≤ ((d2_cdfHiFun 1 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 57 : ℚ) : ℝ) ≤ d2_realMass 1 57 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_57.2
  · rw [d2_cdfLoFun1_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 58)`: both transports at once. -/
theorem d2_cdf_transport_1_58 :
    d2_realMass 1 58 ≤ ((d2_cdfHiFun 1 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 58 : ℚ) : ℝ) ≤ d2_realMass 1 58 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_58.2
  · rw [d2_cdfLoFun1_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 59)`: both transports at once. -/
theorem d2_cdf_transport_1_59 :
    d2_realMass 1 59 ≤ ((d2_cdfHiFun 1 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 59 : ℚ) : ℝ) ≤ d2_realMass 1 59 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_59.2
  · rw [d2_cdfLoFun1_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 60)`: both transports at once. -/
theorem d2_cdf_transport_1_60 :
    d2_realMass 1 60 ≤ ((d2_cdfHiFun 1 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 60 : ℚ) : ℝ) ≤ d2_realMass 1 60 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_60.2
  · rw [d2_cdfLoFun1_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 61)`: both transports at once. -/
theorem d2_cdf_transport_1_61 :
    d2_realMass 1 61 ≤ ((d2_cdfHiFun 1 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 61 : ℚ) : ℝ) ≤ d2_realMass 1 61 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_61.2
  · rw [d2_cdfLoFun1_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 62)`: both transports at once. -/
theorem d2_cdf_transport_1_62 :
    d2_realMass 1 62 ≤ ((d2_cdfHiFun 1 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 62 : ℚ) : ℝ) ≤ d2_realMass 1 62 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_62.2
  · rw [d2_cdfLoFun1_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(1, 63)`: both transports at once. -/
theorem d2_cdf_transport_1_63 :
    d2_realMass 1 63 ≤ ((d2_cdfHiFun 1 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 1 63 : ℚ) : ℝ) ≤ d2_realMass 1 63 := by
  have hset : {z : ℝ | d2_thetaFun 1 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta1 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 1 = d2_theta1 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun1_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell1_63.2
  · rw [d2_cdfLoFun1_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table1CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table1CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell1_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 0)`: both transports at once. -/
theorem d2_cdf_transport_2_0 :
    d2_realMass 2 0 ≤ ((d2_cdfHiFun 2 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 0 : ℚ) : ℝ) ≤ d2_realMass 2 0 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_0.2
  · rw [d2_cdfLoFun2_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 1)`: both transports at once. -/
theorem d2_cdf_transport_2_1 :
    d2_realMass 2 1 ≤ ((d2_cdfHiFun 2 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 1 : ℚ) : ℝ) ≤ d2_realMass 2 1 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_1.2
  · rw [d2_cdfLoFun2_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 2)`: both transports at once. -/
theorem d2_cdf_transport_2_2 :
    d2_realMass 2 2 ≤ ((d2_cdfHiFun 2 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 2 : ℚ) : ℝ) ≤ d2_realMass 2 2 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_2.2
  · rw [d2_cdfLoFun2_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 3)`: both transports at once. -/
theorem d2_cdf_transport_2_3 :
    d2_realMass 2 3 ≤ ((d2_cdfHiFun 2 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 3 : ℚ) : ℝ) ≤ d2_realMass 2 3 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_3.2
  · rw [d2_cdfLoFun2_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 4)`: both transports at once. -/
theorem d2_cdf_transport_2_4 :
    d2_realMass 2 4 ≤ ((d2_cdfHiFun 2 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 4 : ℚ) : ℝ) ≤ d2_realMass 2 4 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_4.2
  · rw [d2_cdfLoFun2_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 5)`: both transports at once. -/
theorem d2_cdf_transport_2_5 :
    d2_realMass 2 5 ≤ ((d2_cdfHiFun 2 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 5 : ℚ) : ℝ) ≤ d2_realMass 2 5 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_5.2
  · rw [d2_cdfLoFun2_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 6)`: both transports at once. -/
theorem d2_cdf_transport_2_6 :
    d2_realMass 2 6 ≤ ((d2_cdfHiFun 2 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 6 : ℚ) : ℝ) ≤ d2_realMass 2 6 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_6.2
  · rw [d2_cdfLoFun2_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 7)`: both transports at once. -/
theorem d2_cdf_transport_2_7 :
    d2_realMass 2 7 ≤ ((d2_cdfHiFun 2 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 7 : ℚ) : ℝ) ≤ d2_realMass 2 7 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_7.2
  · rw [d2_cdfLoFun2_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 8)`: both transports at once. -/
theorem d2_cdf_transport_2_8 :
    d2_realMass 2 8 ≤ ((d2_cdfHiFun 2 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 8 : ℚ) : ℝ) ≤ d2_realMass 2 8 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_8.2
  · rw [d2_cdfLoFun2_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 9)`: both transports at once. -/
theorem d2_cdf_transport_2_9 :
    d2_realMass 2 9 ≤ ((d2_cdfHiFun 2 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 9 : ℚ) : ℝ) ≤ d2_realMass 2 9 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_9.2
  · rw [d2_cdfLoFun2_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 10)`: both transports at once. -/
theorem d2_cdf_transport_2_10 :
    d2_realMass 2 10 ≤ ((d2_cdfHiFun 2 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 10 : ℚ) : ℝ) ≤ d2_realMass 2 10 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_10.2
  · rw [d2_cdfLoFun2_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 11)`: both transports at once. -/
theorem d2_cdf_transport_2_11 :
    d2_realMass 2 11 ≤ ((d2_cdfHiFun 2 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 11 : ℚ) : ℝ) ≤ d2_realMass 2 11 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_11.2
  · rw [d2_cdfLoFun2_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 12)`: both transports at once. -/
theorem d2_cdf_transport_2_12 :
    d2_realMass 2 12 ≤ ((d2_cdfHiFun 2 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 12 : ℚ) : ℝ) ≤ d2_realMass 2 12 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_12.2
  · rw [d2_cdfLoFun2_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 13)`: both transports at once. -/
theorem d2_cdf_transport_2_13 :
    d2_realMass 2 13 ≤ ((d2_cdfHiFun 2 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 13 : ℚ) : ℝ) ≤ d2_realMass 2 13 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_13.2
  · rw [d2_cdfLoFun2_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 14)`: both transports at once. -/
theorem d2_cdf_transport_2_14 :
    d2_realMass 2 14 ≤ ((d2_cdfHiFun 2 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 14 : ℚ) : ℝ) ≤ d2_realMass 2 14 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_14.2
  · rw [d2_cdfLoFun2_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 15)`: both transports at once. -/
theorem d2_cdf_transport_2_15 :
    d2_realMass 2 15 ≤ ((d2_cdfHiFun 2 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 15 : ℚ) : ℝ) ≤ d2_realMass 2 15 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_15.2
  · rw [d2_cdfLoFun2_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 16)`: both transports at once. -/
theorem d2_cdf_transport_2_16 :
    d2_realMass 2 16 ≤ ((d2_cdfHiFun 2 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 16 : ℚ) : ℝ) ≤ d2_realMass 2 16 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_16.2
  · rw [d2_cdfLoFun2_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 17)`: both transports at once. -/
theorem d2_cdf_transport_2_17 :
    d2_realMass 2 17 ≤ ((d2_cdfHiFun 2 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 17 : ℚ) : ℝ) ≤ d2_realMass 2 17 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_17.2
  · rw [d2_cdfLoFun2_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 18)`: both transports at once. -/
theorem d2_cdf_transport_2_18 :
    d2_realMass 2 18 ≤ ((d2_cdfHiFun 2 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 18 : ℚ) : ℝ) ≤ d2_realMass 2 18 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_18.2
  · rw [d2_cdfLoFun2_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 19)`: both transports at once. -/
theorem d2_cdf_transport_2_19 :
    d2_realMass 2 19 ≤ ((d2_cdfHiFun 2 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 19 : ℚ) : ℝ) ≤ d2_realMass 2 19 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_19.2
  · rw [d2_cdfLoFun2_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 20)`: both transports at once. -/
theorem d2_cdf_transport_2_20 :
    d2_realMass 2 20 ≤ ((d2_cdfHiFun 2 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 20 : ℚ) : ℝ) ≤ d2_realMass 2 20 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_20.2
  · rw [d2_cdfLoFun2_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 21)`: both transports at once. -/
theorem d2_cdf_transport_2_21 :
    d2_realMass 2 21 ≤ ((d2_cdfHiFun 2 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 21 : ℚ) : ℝ) ≤ d2_realMass 2 21 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_21.2
  · rw [d2_cdfLoFun2_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 22)`: both transports at once. -/
theorem d2_cdf_transport_2_22 :
    d2_realMass 2 22 ≤ ((d2_cdfHiFun 2 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 22 : ℚ) : ℝ) ≤ d2_realMass 2 22 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_22.2
  · rw [d2_cdfLoFun2_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 23)`: both transports at once. -/
theorem d2_cdf_transport_2_23 :
    d2_realMass 2 23 ≤ ((d2_cdfHiFun 2 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 23 : ℚ) : ℝ) ≤ d2_realMass 2 23 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_23.2
  · rw [d2_cdfLoFun2_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 24)`: both transports at once. -/
theorem d2_cdf_transport_2_24 :
    d2_realMass 2 24 ≤ ((d2_cdfHiFun 2 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 24 : ℚ) : ℝ) ≤ d2_realMass 2 24 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_24.2
  · rw [d2_cdfLoFun2_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 25)`: both transports at once. -/
theorem d2_cdf_transport_2_25 :
    d2_realMass 2 25 ≤ ((d2_cdfHiFun 2 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 25 : ℚ) : ℝ) ≤ d2_realMass 2 25 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_25.2
  · rw [d2_cdfLoFun2_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 26)`: both transports at once. -/
theorem d2_cdf_transport_2_26 :
    d2_realMass 2 26 ≤ ((d2_cdfHiFun 2 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 26 : ℚ) : ℝ) ≤ d2_realMass 2 26 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_26.2
  · rw [d2_cdfLoFun2_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 27)`: both transports at once. -/
theorem d2_cdf_transport_2_27 :
    d2_realMass 2 27 ≤ ((d2_cdfHiFun 2 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 27 : ℚ) : ℝ) ≤ d2_realMass 2 27 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_27.2
  · rw [d2_cdfLoFun2_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 28)`: both transports at once. -/
theorem d2_cdf_transport_2_28 :
    d2_realMass 2 28 ≤ ((d2_cdfHiFun 2 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 28 : ℚ) : ℝ) ≤ d2_realMass 2 28 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_28.2
  · rw [d2_cdfLoFun2_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 29)`: both transports at once. -/
theorem d2_cdf_transport_2_29 :
    d2_realMass 2 29 ≤ ((d2_cdfHiFun 2 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 29 : ℚ) : ℝ) ≤ d2_realMass 2 29 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_29.2
  · rw [d2_cdfLoFun2_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 30)`: both transports at once. -/
theorem d2_cdf_transport_2_30 :
    d2_realMass 2 30 ≤ ((d2_cdfHiFun 2 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 30 : ℚ) : ℝ) ≤ d2_realMass 2 30 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_30.2
  · rw [d2_cdfLoFun2_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 31)`: both transports at once. -/
theorem d2_cdf_transport_2_31 :
    d2_realMass 2 31 ≤ ((d2_cdfHiFun 2 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 31 : ℚ) : ℝ) ≤ d2_realMass 2 31 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_31.2
  · rw [d2_cdfLoFun2_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 32)`: both transports at once. -/
theorem d2_cdf_transport_2_32 :
    d2_realMass 2 32 ≤ ((d2_cdfHiFun 2 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 32 : ℚ) : ℝ) ≤ d2_realMass 2 32 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_32.2
  · rw [d2_cdfLoFun2_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 33)`: both transports at once. -/
theorem d2_cdf_transport_2_33 :
    d2_realMass 2 33 ≤ ((d2_cdfHiFun 2 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 33 : ℚ) : ℝ) ≤ d2_realMass 2 33 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_33.2
  · rw [d2_cdfLoFun2_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 34)`: both transports at once. -/
theorem d2_cdf_transport_2_34 :
    d2_realMass 2 34 ≤ ((d2_cdfHiFun 2 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 34 : ℚ) : ℝ) ≤ d2_realMass 2 34 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_34.2
  · rw [d2_cdfLoFun2_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 35)`: both transports at once. -/
theorem d2_cdf_transport_2_35 :
    d2_realMass 2 35 ≤ ((d2_cdfHiFun 2 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 35 : ℚ) : ℝ) ≤ d2_realMass 2 35 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_35.2
  · rw [d2_cdfLoFun2_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 36)`: both transports at once. -/
theorem d2_cdf_transport_2_36 :
    d2_realMass 2 36 ≤ ((d2_cdfHiFun 2 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 36 : ℚ) : ℝ) ≤ d2_realMass 2 36 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_36.2
  · rw [d2_cdfLoFun2_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 37)`: both transports at once. -/
theorem d2_cdf_transport_2_37 :
    d2_realMass 2 37 ≤ ((d2_cdfHiFun 2 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 37 : ℚ) : ℝ) ≤ d2_realMass 2 37 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_37.2
  · rw [d2_cdfLoFun2_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 38)`: both transports at once. -/
theorem d2_cdf_transport_2_38 :
    d2_realMass 2 38 ≤ ((d2_cdfHiFun 2 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 38 : ℚ) : ℝ) ≤ d2_realMass 2 38 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_38.2
  · rw [d2_cdfLoFun2_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 39)`: both transports at once. -/
theorem d2_cdf_transport_2_39 :
    d2_realMass 2 39 ≤ ((d2_cdfHiFun 2 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 39 : ℚ) : ℝ) ≤ d2_realMass 2 39 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_39.2
  · rw [d2_cdfLoFun2_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 40)`: both transports at once. -/
theorem d2_cdf_transport_2_40 :
    d2_realMass 2 40 ≤ ((d2_cdfHiFun 2 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 40 : ℚ) : ℝ) ≤ d2_realMass 2 40 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_40.2
  · rw [d2_cdfLoFun2_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 41)`: both transports at once. -/
theorem d2_cdf_transport_2_41 :
    d2_realMass 2 41 ≤ ((d2_cdfHiFun 2 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 41 : ℚ) : ℝ) ≤ d2_realMass 2 41 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_41.2
  · rw [d2_cdfLoFun2_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 42)`: both transports at once. -/
theorem d2_cdf_transport_2_42 :
    d2_realMass 2 42 ≤ ((d2_cdfHiFun 2 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 42 : ℚ) : ℝ) ≤ d2_realMass 2 42 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_42.2
  · rw [d2_cdfLoFun2_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 43)`: both transports at once. -/
theorem d2_cdf_transport_2_43 :
    d2_realMass 2 43 ≤ ((d2_cdfHiFun 2 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 43 : ℚ) : ℝ) ≤ d2_realMass 2 43 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_43.2
  · rw [d2_cdfLoFun2_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 44)`: both transports at once. -/
theorem d2_cdf_transport_2_44 :
    d2_realMass 2 44 ≤ ((d2_cdfHiFun 2 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 44 : ℚ) : ℝ) ≤ d2_realMass 2 44 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_44.2
  · rw [d2_cdfLoFun2_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 45)`: both transports at once. -/
theorem d2_cdf_transport_2_45 :
    d2_realMass 2 45 ≤ ((d2_cdfHiFun 2 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 45 : ℚ) : ℝ) ≤ d2_realMass 2 45 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_45.2
  · rw [d2_cdfLoFun2_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 46)`: both transports at once. -/
theorem d2_cdf_transport_2_46 :
    d2_realMass 2 46 ≤ ((d2_cdfHiFun 2 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 46 : ℚ) : ℝ) ≤ d2_realMass 2 46 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_46.2
  · rw [d2_cdfLoFun2_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 47)`: both transports at once. -/
theorem d2_cdf_transport_2_47 :
    d2_realMass 2 47 ≤ ((d2_cdfHiFun 2 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 47 : ℚ) : ℝ) ≤ d2_realMass 2 47 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_47.2
  · rw [d2_cdfLoFun2_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 48)`: both transports at once. -/
theorem d2_cdf_transport_2_48 :
    d2_realMass 2 48 ≤ ((d2_cdfHiFun 2 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 48 : ℚ) : ℝ) ≤ d2_realMass 2 48 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_48.2
  · rw [d2_cdfLoFun2_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 49)`: both transports at once. -/
theorem d2_cdf_transport_2_49 :
    d2_realMass 2 49 ≤ ((d2_cdfHiFun 2 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 49 : ℚ) : ℝ) ≤ d2_realMass 2 49 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_49.2
  · rw [d2_cdfLoFun2_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 50)`: both transports at once. -/
theorem d2_cdf_transport_2_50 :
    d2_realMass 2 50 ≤ ((d2_cdfHiFun 2 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 50 : ℚ) : ℝ) ≤ d2_realMass 2 50 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_50.2
  · rw [d2_cdfLoFun2_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 51)`: both transports at once. -/
theorem d2_cdf_transport_2_51 :
    d2_realMass 2 51 ≤ ((d2_cdfHiFun 2 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 51 : ℚ) : ℝ) ≤ d2_realMass 2 51 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_51.2
  · rw [d2_cdfLoFun2_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 52)`: both transports at once. -/
theorem d2_cdf_transport_2_52 :
    d2_realMass 2 52 ≤ ((d2_cdfHiFun 2 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 52 : ℚ) : ℝ) ≤ d2_realMass 2 52 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_52.2
  · rw [d2_cdfLoFun2_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 53)`: both transports at once. -/
theorem d2_cdf_transport_2_53 :
    d2_realMass 2 53 ≤ ((d2_cdfHiFun 2 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 53 : ℚ) : ℝ) ≤ d2_realMass 2 53 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_53.2
  · rw [d2_cdfLoFun2_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 54)`: both transports at once. -/
theorem d2_cdf_transport_2_54 :
    d2_realMass 2 54 ≤ ((d2_cdfHiFun 2 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 54 : ℚ) : ℝ) ≤ d2_realMass 2 54 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_54.2
  · rw [d2_cdfLoFun2_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 55)`: both transports at once. -/
theorem d2_cdf_transport_2_55 :
    d2_realMass 2 55 ≤ ((d2_cdfHiFun 2 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 55 : ℚ) : ℝ) ≤ d2_realMass 2 55 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_55.2
  · rw [d2_cdfLoFun2_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 56)`: both transports at once. -/
theorem d2_cdf_transport_2_56 :
    d2_realMass 2 56 ≤ ((d2_cdfHiFun 2 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 56 : ℚ) : ℝ) ≤ d2_realMass 2 56 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_56.2
  · rw [d2_cdfLoFun2_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 57)`: both transports at once. -/
theorem d2_cdf_transport_2_57 :
    d2_realMass 2 57 ≤ ((d2_cdfHiFun 2 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 57 : ℚ) : ℝ) ≤ d2_realMass 2 57 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_57.2
  · rw [d2_cdfLoFun2_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 58)`: both transports at once. -/
theorem d2_cdf_transport_2_58 :
    d2_realMass 2 58 ≤ ((d2_cdfHiFun 2 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 58 : ℚ) : ℝ) ≤ d2_realMass 2 58 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_58.2
  · rw [d2_cdfLoFun2_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 59)`: both transports at once. -/
theorem d2_cdf_transport_2_59 :
    d2_realMass 2 59 ≤ ((d2_cdfHiFun 2 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 59 : ℚ) : ℝ) ≤ d2_realMass 2 59 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_59.2
  · rw [d2_cdfLoFun2_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 60)`: both transports at once. -/
theorem d2_cdf_transport_2_60 :
    d2_realMass 2 60 ≤ ((d2_cdfHiFun 2 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 60 : ℚ) : ℝ) ≤ d2_realMass 2 60 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_60.2
  · rw [d2_cdfLoFun2_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 61)`: both transports at once. -/
theorem d2_cdf_transport_2_61 :
    d2_realMass 2 61 ≤ ((d2_cdfHiFun 2 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 61 : ℚ) : ℝ) ≤ d2_realMass 2 61 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_61.2
  · rw [d2_cdfLoFun2_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 62)`: both transports at once. -/
theorem d2_cdf_transport_2_62 :
    d2_realMass 2 62 ≤ ((d2_cdfHiFun 2 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 62 : ℚ) : ℝ) ≤ d2_realMass 2 62 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_62.2
  · rw [d2_cdfLoFun2_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(2, 63)`: both transports at once. -/
theorem d2_cdf_transport_2_63 :
    d2_realMass 2 63 ≤ ((d2_cdfHiFun 2 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 2 63 : ℚ) : ℝ) ≤ d2_realMass 2 63 := by
  have hset : {z : ℝ | d2_thetaFun 2 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta2 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 2 = d2_theta2 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun2_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell2_63.2
  · rw [d2_cdfLoFun2_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table2CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table2CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell2_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 0)`: both transports at once. -/
theorem d2_cdf_transport_3_0 :
    d2_realMass 3 0 ≤ ((d2_cdfHiFun 3 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 0 : ℚ) : ℝ) ≤ d2_realMass 3 0 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_0.2
  · rw [d2_cdfLoFun3_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 1)`: both transports at once. -/
theorem d2_cdf_transport_3_1 :
    d2_realMass 3 1 ≤ ((d2_cdfHiFun 3 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 1 : ℚ) : ℝ) ≤ d2_realMass 3 1 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_1.2
  · rw [d2_cdfLoFun3_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 2)`: both transports at once. -/
theorem d2_cdf_transport_3_2 :
    d2_realMass 3 2 ≤ ((d2_cdfHiFun 3 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 2 : ℚ) : ℝ) ≤ d2_realMass 3 2 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_2.2
  · rw [d2_cdfLoFun3_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 3)`: both transports at once. -/
theorem d2_cdf_transport_3_3 :
    d2_realMass 3 3 ≤ ((d2_cdfHiFun 3 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 3 : ℚ) : ℝ) ≤ d2_realMass 3 3 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_3.2
  · rw [d2_cdfLoFun3_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 4)`: both transports at once. -/
theorem d2_cdf_transport_3_4 :
    d2_realMass 3 4 ≤ ((d2_cdfHiFun 3 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 4 : ℚ) : ℝ) ≤ d2_realMass 3 4 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_4.2
  · rw [d2_cdfLoFun3_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 5)`: both transports at once. -/
theorem d2_cdf_transport_3_5 :
    d2_realMass 3 5 ≤ ((d2_cdfHiFun 3 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 5 : ℚ) : ℝ) ≤ d2_realMass 3 5 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_5.2
  · rw [d2_cdfLoFun3_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 6)`: both transports at once. -/
theorem d2_cdf_transport_3_6 :
    d2_realMass 3 6 ≤ ((d2_cdfHiFun 3 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 6 : ℚ) : ℝ) ≤ d2_realMass 3 6 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_6.2
  · rw [d2_cdfLoFun3_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 7)`: both transports at once. -/
theorem d2_cdf_transport_3_7 :
    d2_realMass 3 7 ≤ ((d2_cdfHiFun 3 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 7 : ℚ) : ℝ) ≤ d2_realMass 3 7 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_7.2
  · rw [d2_cdfLoFun3_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 8)`: both transports at once. -/
theorem d2_cdf_transport_3_8 :
    d2_realMass 3 8 ≤ ((d2_cdfHiFun 3 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 8 : ℚ) : ℝ) ≤ d2_realMass 3 8 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_8.2
  · rw [d2_cdfLoFun3_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 9)`: both transports at once. -/
theorem d2_cdf_transport_3_9 :
    d2_realMass 3 9 ≤ ((d2_cdfHiFun 3 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 9 : ℚ) : ℝ) ≤ d2_realMass 3 9 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_9.2
  · rw [d2_cdfLoFun3_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 10)`: both transports at once. -/
theorem d2_cdf_transport_3_10 :
    d2_realMass 3 10 ≤ ((d2_cdfHiFun 3 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 10 : ℚ) : ℝ) ≤ d2_realMass 3 10 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_10.2
  · rw [d2_cdfLoFun3_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 11)`: both transports at once. -/
theorem d2_cdf_transport_3_11 :
    d2_realMass 3 11 ≤ ((d2_cdfHiFun 3 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 11 : ℚ) : ℝ) ≤ d2_realMass 3 11 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_11.2
  · rw [d2_cdfLoFun3_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 12)`: both transports at once. -/
theorem d2_cdf_transport_3_12 :
    d2_realMass 3 12 ≤ ((d2_cdfHiFun 3 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 12 : ℚ) : ℝ) ≤ d2_realMass 3 12 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_12.2
  · rw [d2_cdfLoFun3_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 13)`: both transports at once. -/
theorem d2_cdf_transport_3_13 :
    d2_realMass 3 13 ≤ ((d2_cdfHiFun 3 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 13 : ℚ) : ℝ) ≤ d2_realMass 3 13 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_13.2
  · rw [d2_cdfLoFun3_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 14)`: both transports at once. -/
theorem d2_cdf_transport_3_14 :
    d2_realMass 3 14 ≤ ((d2_cdfHiFun 3 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 14 : ℚ) : ℝ) ≤ d2_realMass 3 14 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_14.2
  · rw [d2_cdfLoFun3_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 15)`: both transports at once. -/
theorem d2_cdf_transport_3_15 :
    d2_realMass 3 15 ≤ ((d2_cdfHiFun 3 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 15 : ℚ) : ℝ) ≤ d2_realMass 3 15 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_15.2
  · rw [d2_cdfLoFun3_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 16)`: both transports at once. -/
theorem d2_cdf_transport_3_16 :
    d2_realMass 3 16 ≤ ((d2_cdfHiFun 3 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 16 : ℚ) : ℝ) ≤ d2_realMass 3 16 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_16.2
  · rw [d2_cdfLoFun3_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 17)`: both transports at once. -/
theorem d2_cdf_transport_3_17 :
    d2_realMass 3 17 ≤ ((d2_cdfHiFun 3 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 17 : ℚ) : ℝ) ≤ d2_realMass 3 17 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_17.2
  · rw [d2_cdfLoFun3_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 18)`: both transports at once. -/
theorem d2_cdf_transport_3_18 :
    d2_realMass 3 18 ≤ ((d2_cdfHiFun 3 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 18 : ℚ) : ℝ) ≤ d2_realMass 3 18 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_18.2
  · rw [d2_cdfLoFun3_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 19)`: both transports at once. -/
theorem d2_cdf_transport_3_19 :
    d2_realMass 3 19 ≤ ((d2_cdfHiFun 3 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 19 : ℚ) : ℝ) ≤ d2_realMass 3 19 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_19.2
  · rw [d2_cdfLoFun3_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 20)`: both transports at once. -/
theorem d2_cdf_transport_3_20 :
    d2_realMass 3 20 ≤ ((d2_cdfHiFun 3 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 20 : ℚ) : ℝ) ≤ d2_realMass 3 20 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_20.2
  · rw [d2_cdfLoFun3_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 21)`: both transports at once. -/
theorem d2_cdf_transport_3_21 :
    d2_realMass 3 21 ≤ ((d2_cdfHiFun 3 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 21 : ℚ) : ℝ) ≤ d2_realMass 3 21 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_21.2
  · rw [d2_cdfLoFun3_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 22)`: both transports at once. -/
theorem d2_cdf_transport_3_22 :
    d2_realMass 3 22 ≤ ((d2_cdfHiFun 3 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 22 : ℚ) : ℝ) ≤ d2_realMass 3 22 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_22.2
  · rw [d2_cdfLoFun3_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 23)`: both transports at once. -/
theorem d2_cdf_transport_3_23 :
    d2_realMass 3 23 ≤ ((d2_cdfHiFun 3 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 23 : ℚ) : ℝ) ≤ d2_realMass 3 23 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_23.2
  · rw [d2_cdfLoFun3_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 24)`: both transports at once. -/
theorem d2_cdf_transport_3_24 :
    d2_realMass 3 24 ≤ ((d2_cdfHiFun 3 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 24 : ℚ) : ℝ) ≤ d2_realMass 3 24 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_24.2
  · rw [d2_cdfLoFun3_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 25)`: both transports at once. -/
theorem d2_cdf_transport_3_25 :
    d2_realMass 3 25 ≤ ((d2_cdfHiFun 3 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 25 : ℚ) : ℝ) ≤ d2_realMass 3 25 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_25.2
  · rw [d2_cdfLoFun3_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 26)`: both transports at once. -/
theorem d2_cdf_transport_3_26 :
    d2_realMass 3 26 ≤ ((d2_cdfHiFun 3 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 26 : ℚ) : ℝ) ≤ d2_realMass 3 26 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_26.2
  · rw [d2_cdfLoFun3_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 27)`: both transports at once. -/
theorem d2_cdf_transport_3_27 :
    d2_realMass 3 27 ≤ ((d2_cdfHiFun 3 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 27 : ℚ) : ℝ) ≤ d2_realMass 3 27 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_27.2
  · rw [d2_cdfLoFun3_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 28)`: both transports at once. -/
theorem d2_cdf_transport_3_28 :
    d2_realMass 3 28 ≤ ((d2_cdfHiFun 3 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 28 : ℚ) : ℝ) ≤ d2_realMass 3 28 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_28.2
  · rw [d2_cdfLoFun3_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 29)`: both transports at once. -/
theorem d2_cdf_transport_3_29 :
    d2_realMass 3 29 ≤ ((d2_cdfHiFun 3 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 29 : ℚ) : ℝ) ≤ d2_realMass 3 29 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_29.2
  · rw [d2_cdfLoFun3_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 30)`: both transports at once. -/
theorem d2_cdf_transport_3_30 :
    d2_realMass 3 30 ≤ ((d2_cdfHiFun 3 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 30 : ℚ) : ℝ) ≤ d2_realMass 3 30 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_30.2
  · rw [d2_cdfLoFun3_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 31)`: both transports at once. -/
theorem d2_cdf_transport_3_31 :
    d2_realMass 3 31 ≤ ((d2_cdfHiFun 3 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 31 : ℚ) : ℝ) ≤ d2_realMass 3 31 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_31.2
  · rw [d2_cdfLoFun3_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 32)`: both transports at once. -/
theorem d2_cdf_transport_3_32 :
    d2_realMass 3 32 ≤ ((d2_cdfHiFun 3 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 32 : ℚ) : ℝ) ≤ d2_realMass 3 32 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_32.2
  · rw [d2_cdfLoFun3_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 33)`: both transports at once. -/
theorem d2_cdf_transport_3_33 :
    d2_realMass 3 33 ≤ ((d2_cdfHiFun 3 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 33 : ℚ) : ℝ) ≤ d2_realMass 3 33 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_33.2
  · rw [d2_cdfLoFun3_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 34)`: both transports at once. -/
theorem d2_cdf_transport_3_34 :
    d2_realMass 3 34 ≤ ((d2_cdfHiFun 3 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 34 : ℚ) : ℝ) ≤ d2_realMass 3 34 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_34.2
  · rw [d2_cdfLoFun3_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 35)`: both transports at once. -/
theorem d2_cdf_transport_3_35 :
    d2_realMass 3 35 ≤ ((d2_cdfHiFun 3 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 35 : ℚ) : ℝ) ≤ d2_realMass 3 35 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_35.2
  · rw [d2_cdfLoFun3_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 36)`: both transports at once. -/
theorem d2_cdf_transport_3_36 :
    d2_realMass 3 36 ≤ ((d2_cdfHiFun 3 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 36 : ℚ) : ℝ) ≤ d2_realMass 3 36 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_36.2
  · rw [d2_cdfLoFun3_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 37)`: both transports at once. -/
theorem d2_cdf_transport_3_37 :
    d2_realMass 3 37 ≤ ((d2_cdfHiFun 3 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 37 : ℚ) : ℝ) ≤ d2_realMass 3 37 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_37.2
  · rw [d2_cdfLoFun3_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 38)`: both transports at once. -/
theorem d2_cdf_transport_3_38 :
    d2_realMass 3 38 ≤ ((d2_cdfHiFun 3 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 38 : ℚ) : ℝ) ≤ d2_realMass 3 38 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_38.2
  · rw [d2_cdfLoFun3_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 39)`: both transports at once. -/
theorem d2_cdf_transport_3_39 :
    d2_realMass 3 39 ≤ ((d2_cdfHiFun 3 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 39 : ℚ) : ℝ) ≤ d2_realMass 3 39 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_39.2
  · rw [d2_cdfLoFun3_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 40)`: both transports at once. -/
theorem d2_cdf_transport_3_40 :
    d2_realMass 3 40 ≤ ((d2_cdfHiFun 3 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 40 : ℚ) : ℝ) ≤ d2_realMass 3 40 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_40.2
  · rw [d2_cdfLoFun3_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 41)`: both transports at once. -/
theorem d2_cdf_transport_3_41 :
    d2_realMass 3 41 ≤ ((d2_cdfHiFun 3 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 41 : ℚ) : ℝ) ≤ d2_realMass 3 41 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_41.2
  · rw [d2_cdfLoFun3_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 42)`: both transports at once. -/
theorem d2_cdf_transport_3_42 :
    d2_realMass 3 42 ≤ ((d2_cdfHiFun 3 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 42 : ℚ) : ℝ) ≤ d2_realMass 3 42 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_42.2
  · rw [d2_cdfLoFun3_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 43)`: both transports at once. -/
theorem d2_cdf_transport_3_43 :
    d2_realMass 3 43 ≤ ((d2_cdfHiFun 3 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 43 : ℚ) : ℝ) ≤ d2_realMass 3 43 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_43.2
  · rw [d2_cdfLoFun3_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 44)`: both transports at once. -/
theorem d2_cdf_transport_3_44 :
    d2_realMass 3 44 ≤ ((d2_cdfHiFun 3 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 44 : ℚ) : ℝ) ≤ d2_realMass 3 44 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_44.2
  · rw [d2_cdfLoFun3_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 45)`: both transports at once. -/
theorem d2_cdf_transport_3_45 :
    d2_realMass 3 45 ≤ ((d2_cdfHiFun 3 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 45 : ℚ) : ℝ) ≤ d2_realMass 3 45 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_45.2
  · rw [d2_cdfLoFun3_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 46)`: both transports at once. -/
theorem d2_cdf_transport_3_46 :
    d2_realMass 3 46 ≤ ((d2_cdfHiFun 3 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 46 : ℚ) : ℝ) ≤ d2_realMass 3 46 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_46.2
  · rw [d2_cdfLoFun3_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 47)`: both transports at once. -/
theorem d2_cdf_transport_3_47 :
    d2_realMass 3 47 ≤ ((d2_cdfHiFun 3 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 47 : ℚ) : ℝ) ≤ d2_realMass 3 47 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_47.2
  · rw [d2_cdfLoFun3_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 48)`: both transports at once. -/
theorem d2_cdf_transport_3_48 :
    d2_realMass 3 48 ≤ ((d2_cdfHiFun 3 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 48 : ℚ) : ℝ) ≤ d2_realMass 3 48 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_48.2
  · rw [d2_cdfLoFun3_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 49)`: both transports at once. -/
theorem d2_cdf_transport_3_49 :
    d2_realMass 3 49 ≤ ((d2_cdfHiFun 3 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 49 : ℚ) : ℝ) ≤ d2_realMass 3 49 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_49.2
  · rw [d2_cdfLoFun3_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 50)`: both transports at once. -/
theorem d2_cdf_transport_3_50 :
    d2_realMass 3 50 ≤ ((d2_cdfHiFun 3 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 50 : ℚ) : ℝ) ≤ d2_realMass 3 50 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_50.2
  · rw [d2_cdfLoFun3_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 51)`: both transports at once. -/
theorem d2_cdf_transport_3_51 :
    d2_realMass 3 51 ≤ ((d2_cdfHiFun 3 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 51 : ℚ) : ℝ) ≤ d2_realMass 3 51 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_51.2
  · rw [d2_cdfLoFun3_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 52)`: both transports at once. -/
theorem d2_cdf_transport_3_52 :
    d2_realMass 3 52 ≤ ((d2_cdfHiFun 3 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 52 : ℚ) : ℝ) ≤ d2_realMass 3 52 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_52.2
  · rw [d2_cdfLoFun3_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 53)`: both transports at once. -/
theorem d2_cdf_transport_3_53 :
    d2_realMass 3 53 ≤ ((d2_cdfHiFun 3 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 53 : ℚ) : ℝ) ≤ d2_realMass 3 53 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_53.2
  · rw [d2_cdfLoFun3_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 54)`: both transports at once. -/
theorem d2_cdf_transport_3_54 :
    d2_realMass 3 54 ≤ ((d2_cdfHiFun 3 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 54 : ℚ) : ℝ) ≤ d2_realMass 3 54 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_54.2
  · rw [d2_cdfLoFun3_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 55)`: both transports at once. -/
theorem d2_cdf_transport_3_55 :
    d2_realMass 3 55 ≤ ((d2_cdfHiFun 3 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 55 : ℚ) : ℝ) ≤ d2_realMass 3 55 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_55.2
  · rw [d2_cdfLoFun3_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 56)`: both transports at once. -/
theorem d2_cdf_transport_3_56 :
    d2_realMass 3 56 ≤ ((d2_cdfHiFun 3 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 56 : ℚ) : ℝ) ≤ d2_realMass 3 56 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_56.2
  · rw [d2_cdfLoFun3_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 57)`: both transports at once. -/
theorem d2_cdf_transport_3_57 :
    d2_realMass 3 57 ≤ ((d2_cdfHiFun 3 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 57 : ℚ) : ℝ) ≤ d2_realMass 3 57 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_57.2
  · rw [d2_cdfLoFun3_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 58)`: both transports at once. -/
theorem d2_cdf_transport_3_58 :
    d2_realMass 3 58 ≤ ((d2_cdfHiFun 3 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 58 : ℚ) : ℝ) ≤ d2_realMass 3 58 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_58.2
  · rw [d2_cdfLoFun3_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 59)`: both transports at once. -/
theorem d2_cdf_transport_3_59 :
    d2_realMass 3 59 ≤ ((d2_cdfHiFun 3 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 59 : ℚ) : ℝ) ≤ d2_realMass 3 59 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_59.2
  · rw [d2_cdfLoFun3_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 60)`: both transports at once. -/
theorem d2_cdf_transport_3_60 :
    d2_realMass 3 60 ≤ ((d2_cdfHiFun 3 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 60 : ℚ) : ℝ) ≤ d2_realMass 3 60 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_60.2
  · rw [d2_cdfLoFun3_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 61)`: both transports at once. -/
theorem d2_cdf_transport_3_61 :
    d2_realMass 3 61 ≤ ((d2_cdfHiFun 3 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 61 : ℚ) : ℝ) ≤ d2_realMass 3 61 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_61.2
  · rw [d2_cdfLoFun3_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 62)`: both transports at once. -/
theorem d2_cdf_transport_3_62 :
    d2_realMass 3 62 ≤ ((d2_cdfHiFun 3 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 62 : ℚ) : ℝ) ≤ d2_realMass 3 62 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_62.2
  · rw [d2_cdfLoFun3_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(3, 63)`: both transports at once. -/
theorem d2_cdf_transport_3_63 :
    d2_realMass 3 63 ≤ ((d2_cdfHiFun 3 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 3 63 : ℚ) : ℝ) ≤ d2_realMass 3 63 := by
  have hset : {z : ℝ | d2_thetaFun 3 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta3 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 3 = d2_theta3 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun3_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell3_63.2
  · rw [d2_cdfLoFun3_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table3CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table3CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell3_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 0)`: both transports at once. -/
theorem d2_cdf_transport_4_0 :
    d2_realMass 4 0 ≤ ((d2_cdfHiFun 4 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 0 : ℚ) : ℝ) ≤ d2_realMass 4 0 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_0.2
  · rw [d2_cdfLoFun4_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 1)`: both transports at once. -/
theorem d2_cdf_transport_4_1 :
    d2_realMass 4 1 ≤ ((d2_cdfHiFun 4 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 1 : ℚ) : ℝ) ≤ d2_realMass 4 1 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_1.2
  · rw [d2_cdfLoFun4_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 2)`: both transports at once. -/
theorem d2_cdf_transport_4_2 :
    d2_realMass 4 2 ≤ ((d2_cdfHiFun 4 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 2 : ℚ) : ℝ) ≤ d2_realMass 4 2 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_2.2
  · rw [d2_cdfLoFun4_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 3)`: both transports at once. -/
theorem d2_cdf_transport_4_3 :
    d2_realMass 4 3 ≤ ((d2_cdfHiFun 4 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 3 : ℚ) : ℝ) ≤ d2_realMass 4 3 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_3.2
  · rw [d2_cdfLoFun4_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 4)`: both transports at once. -/
theorem d2_cdf_transport_4_4 :
    d2_realMass 4 4 ≤ ((d2_cdfHiFun 4 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 4 : ℚ) : ℝ) ≤ d2_realMass 4 4 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_4.2
  · rw [d2_cdfLoFun4_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 5)`: both transports at once. -/
theorem d2_cdf_transport_4_5 :
    d2_realMass 4 5 ≤ ((d2_cdfHiFun 4 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 5 : ℚ) : ℝ) ≤ d2_realMass 4 5 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_5.2
  · rw [d2_cdfLoFun4_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 6)`: both transports at once. -/
theorem d2_cdf_transport_4_6 :
    d2_realMass 4 6 ≤ ((d2_cdfHiFun 4 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 6 : ℚ) : ℝ) ≤ d2_realMass 4 6 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_6.2
  · rw [d2_cdfLoFun4_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 7)`: both transports at once. -/
theorem d2_cdf_transport_4_7 :
    d2_realMass 4 7 ≤ ((d2_cdfHiFun 4 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 7 : ℚ) : ℝ) ≤ d2_realMass 4 7 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_7.2
  · rw [d2_cdfLoFun4_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 8)`: both transports at once. -/
theorem d2_cdf_transport_4_8 :
    d2_realMass 4 8 ≤ ((d2_cdfHiFun 4 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 8 : ℚ) : ℝ) ≤ d2_realMass 4 8 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_8.2
  · rw [d2_cdfLoFun4_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 9)`: both transports at once. -/
theorem d2_cdf_transport_4_9 :
    d2_realMass 4 9 ≤ ((d2_cdfHiFun 4 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 9 : ℚ) : ℝ) ≤ d2_realMass 4 9 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_9.2
  · rw [d2_cdfLoFun4_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 10)`: both transports at once. -/
theorem d2_cdf_transport_4_10 :
    d2_realMass 4 10 ≤ ((d2_cdfHiFun 4 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 10 : ℚ) : ℝ) ≤ d2_realMass 4 10 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_10.2
  · rw [d2_cdfLoFun4_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 11)`: both transports at once. -/
theorem d2_cdf_transport_4_11 :
    d2_realMass 4 11 ≤ ((d2_cdfHiFun 4 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 11 : ℚ) : ℝ) ≤ d2_realMass 4 11 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_11.2
  · rw [d2_cdfLoFun4_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 12)`: both transports at once. -/
theorem d2_cdf_transport_4_12 :
    d2_realMass 4 12 ≤ ((d2_cdfHiFun 4 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 12 : ℚ) : ℝ) ≤ d2_realMass 4 12 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_12.2
  · rw [d2_cdfLoFun4_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 13)`: both transports at once. -/
theorem d2_cdf_transport_4_13 :
    d2_realMass 4 13 ≤ ((d2_cdfHiFun 4 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 13 : ℚ) : ℝ) ≤ d2_realMass 4 13 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_13.2
  · rw [d2_cdfLoFun4_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 14)`: both transports at once. -/
theorem d2_cdf_transport_4_14 :
    d2_realMass 4 14 ≤ ((d2_cdfHiFun 4 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 14 : ℚ) : ℝ) ≤ d2_realMass 4 14 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_14.2
  · rw [d2_cdfLoFun4_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 15)`: both transports at once. -/
theorem d2_cdf_transport_4_15 :
    d2_realMass 4 15 ≤ ((d2_cdfHiFun 4 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 15 : ℚ) : ℝ) ≤ d2_realMass 4 15 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_15.2
  · rw [d2_cdfLoFun4_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 16)`: both transports at once. -/
theorem d2_cdf_transport_4_16 :
    d2_realMass 4 16 ≤ ((d2_cdfHiFun 4 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 16 : ℚ) : ℝ) ≤ d2_realMass 4 16 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_16.2
  · rw [d2_cdfLoFun4_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 17)`: both transports at once. -/
theorem d2_cdf_transport_4_17 :
    d2_realMass 4 17 ≤ ((d2_cdfHiFun 4 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 17 : ℚ) : ℝ) ≤ d2_realMass 4 17 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_17.2
  · rw [d2_cdfLoFun4_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 18)`: both transports at once. -/
theorem d2_cdf_transport_4_18 :
    d2_realMass 4 18 ≤ ((d2_cdfHiFun 4 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 18 : ℚ) : ℝ) ≤ d2_realMass 4 18 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_18.2
  · rw [d2_cdfLoFun4_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 19)`: both transports at once. -/
theorem d2_cdf_transport_4_19 :
    d2_realMass 4 19 ≤ ((d2_cdfHiFun 4 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 19 : ℚ) : ℝ) ≤ d2_realMass 4 19 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_19.2
  · rw [d2_cdfLoFun4_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 20)`: both transports at once. -/
theorem d2_cdf_transport_4_20 :
    d2_realMass 4 20 ≤ ((d2_cdfHiFun 4 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 20 : ℚ) : ℝ) ≤ d2_realMass 4 20 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_20.2
  · rw [d2_cdfLoFun4_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 21)`: both transports at once. -/
theorem d2_cdf_transport_4_21 :
    d2_realMass 4 21 ≤ ((d2_cdfHiFun 4 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 21 : ℚ) : ℝ) ≤ d2_realMass 4 21 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_21.2
  · rw [d2_cdfLoFun4_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 22)`: both transports at once. -/
theorem d2_cdf_transport_4_22 :
    d2_realMass 4 22 ≤ ((d2_cdfHiFun 4 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 22 : ℚ) : ℝ) ≤ d2_realMass 4 22 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_22.2
  · rw [d2_cdfLoFun4_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 23)`: both transports at once. -/
theorem d2_cdf_transport_4_23 :
    d2_realMass 4 23 ≤ ((d2_cdfHiFun 4 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 23 : ℚ) : ℝ) ≤ d2_realMass 4 23 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_23.2
  · rw [d2_cdfLoFun4_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 24)`: both transports at once. -/
theorem d2_cdf_transport_4_24 :
    d2_realMass 4 24 ≤ ((d2_cdfHiFun 4 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 24 : ℚ) : ℝ) ≤ d2_realMass 4 24 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_24.2
  · rw [d2_cdfLoFun4_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 25)`: both transports at once. -/
theorem d2_cdf_transport_4_25 :
    d2_realMass 4 25 ≤ ((d2_cdfHiFun 4 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 25 : ℚ) : ℝ) ≤ d2_realMass 4 25 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_25.2
  · rw [d2_cdfLoFun4_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 26)`: both transports at once. -/
theorem d2_cdf_transport_4_26 :
    d2_realMass 4 26 ≤ ((d2_cdfHiFun 4 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 26 : ℚ) : ℝ) ≤ d2_realMass 4 26 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_26.2
  · rw [d2_cdfLoFun4_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 27)`: both transports at once. -/
theorem d2_cdf_transport_4_27 :
    d2_realMass 4 27 ≤ ((d2_cdfHiFun 4 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 27 : ℚ) : ℝ) ≤ d2_realMass 4 27 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_27.2
  · rw [d2_cdfLoFun4_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 28)`: both transports at once. -/
theorem d2_cdf_transport_4_28 :
    d2_realMass 4 28 ≤ ((d2_cdfHiFun 4 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 28 : ℚ) : ℝ) ≤ d2_realMass 4 28 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_28.2
  · rw [d2_cdfLoFun4_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 29)`: both transports at once. -/
theorem d2_cdf_transport_4_29 :
    d2_realMass 4 29 ≤ ((d2_cdfHiFun 4 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 29 : ℚ) : ℝ) ≤ d2_realMass 4 29 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_29.2
  · rw [d2_cdfLoFun4_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 30)`: both transports at once. -/
theorem d2_cdf_transport_4_30 :
    d2_realMass 4 30 ≤ ((d2_cdfHiFun 4 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 30 : ℚ) : ℝ) ≤ d2_realMass 4 30 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_30.2
  · rw [d2_cdfLoFun4_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 31)`: both transports at once. -/
theorem d2_cdf_transport_4_31 :
    d2_realMass 4 31 ≤ ((d2_cdfHiFun 4 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 31 : ℚ) : ℝ) ≤ d2_realMass 4 31 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_31.2
  · rw [d2_cdfLoFun4_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 32)`: both transports at once. -/
theorem d2_cdf_transport_4_32 :
    d2_realMass 4 32 ≤ ((d2_cdfHiFun 4 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 32 : ℚ) : ℝ) ≤ d2_realMass 4 32 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_32.2
  · rw [d2_cdfLoFun4_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 33)`: both transports at once. -/
theorem d2_cdf_transport_4_33 :
    d2_realMass 4 33 ≤ ((d2_cdfHiFun 4 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 33 : ℚ) : ℝ) ≤ d2_realMass 4 33 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_33.2
  · rw [d2_cdfLoFun4_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 34)`: both transports at once. -/
theorem d2_cdf_transport_4_34 :
    d2_realMass 4 34 ≤ ((d2_cdfHiFun 4 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 34 : ℚ) : ℝ) ≤ d2_realMass 4 34 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_34.2
  · rw [d2_cdfLoFun4_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 35)`: both transports at once. -/
theorem d2_cdf_transport_4_35 :
    d2_realMass 4 35 ≤ ((d2_cdfHiFun 4 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 35 : ℚ) : ℝ) ≤ d2_realMass 4 35 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_35.2
  · rw [d2_cdfLoFun4_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 36)`: both transports at once. -/
theorem d2_cdf_transport_4_36 :
    d2_realMass 4 36 ≤ ((d2_cdfHiFun 4 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 36 : ℚ) : ℝ) ≤ d2_realMass 4 36 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_36.2
  · rw [d2_cdfLoFun4_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 37)`: both transports at once. -/
theorem d2_cdf_transport_4_37 :
    d2_realMass 4 37 ≤ ((d2_cdfHiFun 4 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 37 : ℚ) : ℝ) ≤ d2_realMass 4 37 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_37.2
  · rw [d2_cdfLoFun4_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 38)`: both transports at once. -/
theorem d2_cdf_transport_4_38 :
    d2_realMass 4 38 ≤ ((d2_cdfHiFun 4 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 38 : ℚ) : ℝ) ≤ d2_realMass 4 38 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_38.2
  · rw [d2_cdfLoFun4_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 39)`: both transports at once. -/
theorem d2_cdf_transport_4_39 :
    d2_realMass 4 39 ≤ ((d2_cdfHiFun 4 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 39 : ℚ) : ℝ) ≤ d2_realMass 4 39 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_39.2
  · rw [d2_cdfLoFun4_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 40)`: both transports at once. -/
theorem d2_cdf_transport_4_40 :
    d2_realMass 4 40 ≤ ((d2_cdfHiFun 4 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 40 : ℚ) : ℝ) ≤ d2_realMass 4 40 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_40.2
  · rw [d2_cdfLoFun4_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 41)`: both transports at once. -/
theorem d2_cdf_transport_4_41 :
    d2_realMass 4 41 ≤ ((d2_cdfHiFun 4 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 41 : ℚ) : ℝ) ≤ d2_realMass 4 41 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_41.2
  · rw [d2_cdfLoFun4_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 42)`: both transports at once. -/
theorem d2_cdf_transport_4_42 :
    d2_realMass 4 42 ≤ ((d2_cdfHiFun 4 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 42 : ℚ) : ℝ) ≤ d2_realMass 4 42 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_42.2
  · rw [d2_cdfLoFun4_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 43)`: both transports at once. -/
theorem d2_cdf_transport_4_43 :
    d2_realMass 4 43 ≤ ((d2_cdfHiFun 4 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 43 : ℚ) : ℝ) ≤ d2_realMass 4 43 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_43.2
  · rw [d2_cdfLoFun4_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 44)`: both transports at once. -/
theorem d2_cdf_transport_4_44 :
    d2_realMass 4 44 ≤ ((d2_cdfHiFun 4 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 44 : ℚ) : ℝ) ≤ d2_realMass 4 44 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_44.2
  · rw [d2_cdfLoFun4_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 45)`: both transports at once. -/
theorem d2_cdf_transport_4_45 :
    d2_realMass 4 45 ≤ ((d2_cdfHiFun 4 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 45 : ℚ) : ℝ) ≤ d2_realMass 4 45 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_45.2
  · rw [d2_cdfLoFun4_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 46)`: both transports at once. -/
theorem d2_cdf_transport_4_46 :
    d2_realMass 4 46 ≤ ((d2_cdfHiFun 4 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 46 : ℚ) : ℝ) ≤ d2_realMass 4 46 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_46.2
  · rw [d2_cdfLoFun4_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 47)`: both transports at once. -/
theorem d2_cdf_transport_4_47 :
    d2_realMass 4 47 ≤ ((d2_cdfHiFun 4 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 47 : ℚ) : ℝ) ≤ d2_realMass 4 47 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_47.2
  · rw [d2_cdfLoFun4_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 48)`: both transports at once. -/
theorem d2_cdf_transport_4_48 :
    d2_realMass 4 48 ≤ ((d2_cdfHiFun 4 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 48 : ℚ) : ℝ) ≤ d2_realMass 4 48 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_48.2
  · rw [d2_cdfLoFun4_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 49)`: both transports at once. -/
theorem d2_cdf_transport_4_49 :
    d2_realMass 4 49 ≤ ((d2_cdfHiFun 4 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 49 : ℚ) : ℝ) ≤ d2_realMass 4 49 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_49.2
  · rw [d2_cdfLoFun4_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 50)`: both transports at once. -/
theorem d2_cdf_transport_4_50 :
    d2_realMass 4 50 ≤ ((d2_cdfHiFun 4 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 50 : ℚ) : ℝ) ≤ d2_realMass 4 50 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_50.2
  · rw [d2_cdfLoFun4_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 51)`: both transports at once. -/
theorem d2_cdf_transport_4_51 :
    d2_realMass 4 51 ≤ ((d2_cdfHiFun 4 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 51 : ℚ) : ℝ) ≤ d2_realMass 4 51 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_51.2
  · rw [d2_cdfLoFun4_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 52)`: both transports at once. -/
theorem d2_cdf_transport_4_52 :
    d2_realMass 4 52 ≤ ((d2_cdfHiFun 4 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 52 : ℚ) : ℝ) ≤ d2_realMass 4 52 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_52.2
  · rw [d2_cdfLoFun4_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 53)`: both transports at once. -/
theorem d2_cdf_transport_4_53 :
    d2_realMass 4 53 ≤ ((d2_cdfHiFun 4 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 53 : ℚ) : ℝ) ≤ d2_realMass 4 53 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_53.2
  · rw [d2_cdfLoFun4_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 54)`: both transports at once. -/
theorem d2_cdf_transport_4_54 :
    d2_realMass 4 54 ≤ ((d2_cdfHiFun 4 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 54 : ℚ) : ℝ) ≤ d2_realMass 4 54 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_54.2
  · rw [d2_cdfLoFun4_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 55)`: both transports at once. -/
theorem d2_cdf_transport_4_55 :
    d2_realMass 4 55 ≤ ((d2_cdfHiFun 4 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 55 : ℚ) : ℝ) ≤ d2_realMass 4 55 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_55.2
  · rw [d2_cdfLoFun4_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 56)`: both transports at once. -/
theorem d2_cdf_transport_4_56 :
    d2_realMass 4 56 ≤ ((d2_cdfHiFun 4 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 56 : ℚ) : ℝ) ≤ d2_realMass 4 56 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_56.2
  · rw [d2_cdfLoFun4_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 57)`: both transports at once. -/
theorem d2_cdf_transport_4_57 :
    d2_realMass 4 57 ≤ ((d2_cdfHiFun 4 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 57 : ℚ) : ℝ) ≤ d2_realMass 4 57 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_57.2
  · rw [d2_cdfLoFun4_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 58)`: both transports at once. -/
theorem d2_cdf_transport_4_58 :
    d2_realMass 4 58 ≤ ((d2_cdfHiFun 4 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 58 : ℚ) : ℝ) ≤ d2_realMass 4 58 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_58.2
  · rw [d2_cdfLoFun4_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 59)`: both transports at once. -/
theorem d2_cdf_transport_4_59 :
    d2_realMass 4 59 ≤ ((d2_cdfHiFun 4 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 59 : ℚ) : ℝ) ≤ d2_realMass 4 59 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_59.2
  · rw [d2_cdfLoFun4_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 60)`: both transports at once. -/
theorem d2_cdf_transport_4_60 :
    d2_realMass 4 60 ≤ ((d2_cdfHiFun 4 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 60 : ℚ) : ℝ) ≤ d2_realMass 4 60 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_60.2
  · rw [d2_cdfLoFun4_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 61)`: both transports at once. -/
theorem d2_cdf_transport_4_61 :
    d2_realMass 4 61 ≤ ((d2_cdfHiFun 4 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 61 : ℚ) : ℝ) ≤ d2_realMass 4 61 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_61.2
  · rw [d2_cdfLoFun4_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 62)`: both transports at once. -/
theorem d2_cdf_transport_4_62 :
    d2_realMass 4 62 ≤ ((d2_cdfHiFun 4 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 62 : ℚ) : ℝ) ≤ d2_realMass 4 62 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_62.2
  · rw [d2_cdfLoFun4_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(4, 63)`: both transports at once. -/
theorem d2_cdf_transport_4_63 :
    d2_realMass 4 63 ≤ ((d2_cdfHiFun 4 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 4 63 : ℚ) : ℝ) ≤ d2_realMass 4 63 := by
  have hset : {z : ℝ | d2_thetaFun 4 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta4 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 4 = d2_theta4 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun4_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell4_63.2
  · rw [d2_cdfLoFun4_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table4CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table4CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell4_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 0)`: both transports at once. -/
theorem d2_cdf_transport_5_0 :
    d2_realMass 5 0 ≤ ((d2_cdfHiFun 5 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 0 : ℚ) : ℝ) ≤ d2_realMass 5 0 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_0.2
  · rw [d2_cdfLoFun5_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 1)`: both transports at once. -/
theorem d2_cdf_transport_5_1 :
    d2_realMass 5 1 ≤ ((d2_cdfHiFun 5 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 1 : ℚ) : ℝ) ≤ d2_realMass 5 1 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_1.2
  · rw [d2_cdfLoFun5_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 2)`: both transports at once. -/
theorem d2_cdf_transport_5_2 :
    d2_realMass 5 2 ≤ ((d2_cdfHiFun 5 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 2 : ℚ) : ℝ) ≤ d2_realMass 5 2 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_2.2
  · rw [d2_cdfLoFun5_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 3)`: both transports at once. -/
theorem d2_cdf_transport_5_3 :
    d2_realMass 5 3 ≤ ((d2_cdfHiFun 5 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 3 : ℚ) : ℝ) ≤ d2_realMass 5 3 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_3.2
  · rw [d2_cdfLoFun5_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 4)`: both transports at once. -/
theorem d2_cdf_transport_5_4 :
    d2_realMass 5 4 ≤ ((d2_cdfHiFun 5 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 4 : ℚ) : ℝ) ≤ d2_realMass 5 4 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_4.2
  · rw [d2_cdfLoFun5_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 5)`: both transports at once. -/
theorem d2_cdf_transport_5_5 :
    d2_realMass 5 5 ≤ ((d2_cdfHiFun 5 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 5 : ℚ) : ℝ) ≤ d2_realMass 5 5 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_5.2
  · rw [d2_cdfLoFun5_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 6)`: both transports at once. -/
theorem d2_cdf_transport_5_6 :
    d2_realMass 5 6 ≤ ((d2_cdfHiFun 5 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 6 : ℚ) : ℝ) ≤ d2_realMass 5 6 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_6.2
  · rw [d2_cdfLoFun5_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 7)`: both transports at once. -/
theorem d2_cdf_transport_5_7 :
    d2_realMass 5 7 ≤ ((d2_cdfHiFun 5 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 7 : ℚ) : ℝ) ≤ d2_realMass 5 7 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_7.2
  · rw [d2_cdfLoFun5_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 8)`: both transports at once. -/
theorem d2_cdf_transport_5_8 :
    d2_realMass 5 8 ≤ ((d2_cdfHiFun 5 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 8 : ℚ) : ℝ) ≤ d2_realMass 5 8 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_8.2
  · rw [d2_cdfLoFun5_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 9)`: both transports at once. -/
theorem d2_cdf_transport_5_9 :
    d2_realMass 5 9 ≤ ((d2_cdfHiFun 5 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 9 : ℚ) : ℝ) ≤ d2_realMass 5 9 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_9.2
  · rw [d2_cdfLoFun5_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 10)`: both transports at once. -/
theorem d2_cdf_transport_5_10 :
    d2_realMass 5 10 ≤ ((d2_cdfHiFun 5 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 10 : ℚ) : ℝ) ≤ d2_realMass 5 10 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_10.2
  · rw [d2_cdfLoFun5_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 11)`: both transports at once. -/
theorem d2_cdf_transport_5_11 :
    d2_realMass 5 11 ≤ ((d2_cdfHiFun 5 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 11 : ℚ) : ℝ) ≤ d2_realMass 5 11 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_11.2
  · rw [d2_cdfLoFun5_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 12)`: both transports at once. -/
theorem d2_cdf_transport_5_12 :
    d2_realMass 5 12 ≤ ((d2_cdfHiFun 5 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 12 : ℚ) : ℝ) ≤ d2_realMass 5 12 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_12.2
  · rw [d2_cdfLoFun5_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 13)`: both transports at once. -/
theorem d2_cdf_transport_5_13 :
    d2_realMass 5 13 ≤ ((d2_cdfHiFun 5 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 13 : ℚ) : ℝ) ≤ d2_realMass 5 13 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_13.2
  · rw [d2_cdfLoFun5_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 14)`: both transports at once. -/
theorem d2_cdf_transport_5_14 :
    d2_realMass 5 14 ≤ ((d2_cdfHiFun 5 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 14 : ℚ) : ℝ) ≤ d2_realMass 5 14 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_14.2
  · rw [d2_cdfLoFun5_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 15)`: both transports at once. -/
theorem d2_cdf_transport_5_15 :
    d2_realMass 5 15 ≤ ((d2_cdfHiFun 5 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 15 : ℚ) : ℝ) ≤ d2_realMass 5 15 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_15.2
  · rw [d2_cdfLoFun5_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 16)`: both transports at once. -/
theorem d2_cdf_transport_5_16 :
    d2_realMass 5 16 ≤ ((d2_cdfHiFun 5 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 16 : ℚ) : ℝ) ≤ d2_realMass 5 16 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_16.2
  · rw [d2_cdfLoFun5_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 17)`: both transports at once. -/
theorem d2_cdf_transport_5_17 :
    d2_realMass 5 17 ≤ ((d2_cdfHiFun 5 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 17 : ℚ) : ℝ) ≤ d2_realMass 5 17 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_17.2
  · rw [d2_cdfLoFun5_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 18)`: both transports at once. -/
theorem d2_cdf_transport_5_18 :
    d2_realMass 5 18 ≤ ((d2_cdfHiFun 5 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 18 : ℚ) : ℝ) ≤ d2_realMass 5 18 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_18.2
  · rw [d2_cdfLoFun5_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 19)`: both transports at once. -/
theorem d2_cdf_transport_5_19 :
    d2_realMass 5 19 ≤ ((d2_cdfHiFun 5 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 19 : ℚ) : ℝ) ≤ d2_realMass 5 19 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_19.2
  · rw [d2_cdfLoFun5_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 20)`: both transports at once. -/
theorem d2_cdf_transport_5_20 :
    d2_realMass 5 20 ≤ ((d2_cdfHiFun 5 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 20 : ℚ) : ℝ) ≤ d2_realMass 5 20 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_20.2
  · rw [d2_cdfLoFun5_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 21)`: both transports at once. -/
theorem d2_cdf_transport_5_21 :
    d2_realMass 5 21 ≤ ((d2_cdfHiFun 5 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 21 : ℚ) : ℝ) ≤ d2_realMass 5 21 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_21.2
  · rw [d2_cdfLoFun5_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 22)`: both transports at once. -/
theorem d2_cdf_transport_5_22 :
    d2_realMass 5 22 ≤ ((d2_cdfHiFun 5 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 22 : ℚ) : ℝ) ≤ d2_realMass 5 22 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_22.2
  · rw [d2_cdfLoFun5_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 23)`: both transports at once. -/
theorem d2_cdf_transport_5_23 :
    d2_realMass 5 23 ≤ ((d2_cdfHiFun 5 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 23 : ℚ) : ℝ) ≤ d2_realMass 5 23 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_23.2
  · rw [d2_cdfLoFun5_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 24)`: both transports at once. -/
theorem d2_cdf_transport_5_24 :
    d2_realMass 5 24 ≤ ((d2_cdfHiFun 5 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 24 : ℚ) : ℝ) ≤ d2_realMass 5 24 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_24.2
  · rw [d2_cdfLoFun5_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 25)`: both transports at once. -/
theorem d2_cdf_transport_5_25 :
    d2_realMass 5 25 ≤ ((d2_cdfHiFun 5 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 25 : ℚ) : ℝ) ≤ d2_realMass 5 25 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_25.2
  · rw [d2_cdfLoFun5_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 26)`: both transports at once. -/
theorem d2_cdf_transport_5_26 :
    d2_realMass 5 26 ≤ ((d2_cdfHiFun 5 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 26 : ℚ) : ℝ) ≤ d2_realMass 5 26 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_26.2
  · rw [d2_cdfLoFun5_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 27)`: both transports at once. -/
theorem d2_cdf_transport_5_27 :
    d2_realMass 5 27 ≤ ((d2_cdfHiFun 5 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 27 : ℚ) : ℝ) ≤ d2_realMass 5 27 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_27.2
  · rw [d2_cdfLoFun5_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 28)`: both transports at once. -/
theorem d2_cdf_transport_5_28 :
    d2_realMass 5 28 ≤ ((d2_cdfHiFun 5 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 28 : ℚ) : ℝ) ≤ d2_realMass 5 28 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_28.2
  · rw [d2_cdfLoFun5_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 29)`: both transports at once. -/
theorem d2_cdf_transport_5_29 :
    d2_realMass 5 29 ≤ ((d2_cdfHiFun 5 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 29 : ℚ) : ℝ) ≤ d2_realMass 5 29 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_29.2
  · rw [d2_cdfLoFun5_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 30)`: both transports at once. -/
theorem d2_cdf_transport_5_30 :
    d2_realMass 5 30 ≤ ((d2_cdfHiFun 5 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 30 : ℚ) : ℝ) ≤ d2_realMass 5 30 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_30.2
  · rw [d2_cdfLoFun5_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 31)`: both transports at once. -/
theorem d2_cdf_transport_5_31 :
    d2_realMass 5 31 ≤ ((d2_cdfHiFun 5 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 31 : ℚ) : ℝ) ≤ d2_realMass 5 31 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_31.2
  · rw [d2_cdfLoFun5_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 32)`: both transports at once. -/
theorem d2_cdf_transport_5_32 :
    d2_realMass 5 32 ≤ ((d2_cdfHiFun 5 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 32 : ℚ) : ℝ) ≤ d2_realMass 5 32 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_32.2
  · rw [d2_cdfLoFun5_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 33)`: both transports at once. -/
theorem d2_cdf_transport_5_33 :
    d2_realMass 5 33 ≤ ((d2_cdfHiFun 5 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 33 : ℚ) : ℝ) ≤ d2_realMass 5 33 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_33.2
  · rw [d2_cdfLoFun5_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 34)`: both transports at once. -/
theorem d2_cdf_transport_5_34 :
    d2_realMass 5 34 ≤ ((d2_cdfHiFun 5 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 34 : ℚ) : ℝ) ≤ d2_realMass 5 34 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_34.2
  · rw [d2_cdfLoFun5_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 35)`: both transports at once. -/
theorem d2_cdf_transport_5_35 :
    d2_realMass 5 35 ≤ ((d2_cdfHiFun 5 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 35 : ℚ) : ℝ) ≤ d2_realMass 5 35 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_35.2
  · rw [d2_cdfLoFun5_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 36)`: both transports at once. -/
theorem d2_cdf_transport_5_36 :
    d2_realMass 5 36 ≤ ((d2_cdfHiFun 5 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 36 : ℚ) : ℝ) ≤ d2_realMass 5 36 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_36.2
  · rw [d2_cdfLoFun5_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 37)`: both transports at once. -/
theorem d2_cdf_transport_5_37 :
    d2_realMass 5 37 ≤ ((d2_cdfHiFun 5 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 37 : ℚ) : ℝ) ≤ d2_realMass 5 37 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_37.2
  · rw [d2_cdfLoFun5_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 38)`: both transports at once. -/
theorem d2_cdf_transport_5_38 :
    d2_realMass 5 38 ≤ ((d2_cdfHiFun 5 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 38 : ℚ) : ℝ) ≤ d2_realMass 5 38 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_38.2
  · rw [d2_cdfLoFun5_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 39)`: both transports at once. -/
theorem d2_cdf_transport_5_39 :
    d2_realMass 5 39 ≤ ((d2_cdfHiFun 5 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 39 : ℚ) : ℝ) ≤ d2_realMass 5 39 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_39.2
  · rw [d2_cdfLoFun5_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 40)`: both transports at once. -/
theorem d2_cdf_transport_5_40 :
    d2_realMass 5 40 ≤ ((d2_cdfHiFun 5 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 40 : ℚ) : ℝ) ≤ d2_realMass 5 40 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_40.2
  · rw [d2_cdfLoFun5_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 41)`: both transports at once. -/
theorem d2_cdf_transport_5_41 :
    d2_realMass 5 41 ≤ ((d2_cdfHiFun 5 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 41 : ℚ) : ℝ) ≤ d2_realMass 5 41 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_41.2
  · rw [d2_cdfLoFun5_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 42)`: both transports at once. -/
theorem d2_cdf_transport_5_42 :
    d2_realMass 5 42 ≤ ((d2_cdfHiFun 5 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 42 : ℚ) : ℝ) ≤ d2_realMass 5 42 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_42.2
  · rw [d2_cdfLoFun5_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 43)`: both transports at once. -/
theorem d2_cdf_transport_5_43 :
    d2_realMass 5 43 ≤ ((d2_cdfHiFun 5 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 43 : ℚ) : ℝ) ≤ d2_realMass 5 43 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_43.2
  · rw [d2_cdfLoFun5_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 44)`: both transports at once. -/
theorem d2_cdf_transport_5_44 :
    d2_realMass 5 44 ≤ ((d2_cdfHiFun 5 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 44 : ℚ) : ℝ) ≤ d2_realMass 5 44 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_44.2
  · rw [d2_cdfLoFun5_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 45)`: both transports at once. -/
theorem d2_cdf_transport_5_45 :
    d2_realMass 5 45 ≤ ((d2_cdfHiFun 5 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 45 : ℚ) : ℝ) ≤ d2_realMass 5 45 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_45.2
  · rw [d2_cdfLoFun5_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 46)`: both transports at once. -/
theorem d2_cdf_transport_5_46 :
    d2_realMass 5 46 ≤ ((d2_cdfHiFun 5 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 46 : ℚ) : ℝ) ≤ d2_realMass 5 46 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_46.2
  · rw [d2_cdfLoFun5_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 47)`: both transports at once. -/
theorem d2_cdf_transport_5_47 :
    d2_realMass 5 47 ≤ ((d2_cdfHiFun 5 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 47 : ℚ) : ℝ) ≤ d2_realMass 5 47 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_47.2
  · rw [d2_cdfLoFun5_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 48)`: both transports at once. -/
theorem d2_cdf_transport_5_48 :
    d2_realMass 5 48 ≤ ((d2_cdfHiFun 5 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 48 : ℚ) : ℝ) ≤ d2_realMass 5 48 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_48.2
  · rw [d2_cdfLoFun5_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 49)`: both transports at once. -/
theorem d2_cdf_transport_5_49 :
    d2_realMass 5 49 ≤ ((d2_cdfHiFun 5 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 49 : ℚ) : ℝ) ≤ d2_realMass 5 49 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_49.2
  · rw [d2_cdfLoFun5_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 50)`: both transports at once. -/
theorem d2_cdf_transport_5_50 :
    d2_realMass 5 50 ≤ ((d2_cdfHiFun 5 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 50 : ℚ) : ℝ) ≤ d2_realMass 5 50 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_50.2
  · rw [d2_cdfLoFun5_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 51)`: both transports at once. -/
theorem d2_cdf_transport_5_51 :
    d2_realMass 5 51 ≤ ((d2_cdfHiFun 5 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 51 : ℚ) : ℝ) ≤ d2_realMass 5 51 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_51.2
  · rw [d2_cdfLoFun5_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 52)`: both transports at once. -/
theorem d2_cdf_transport_5_52 :
    d2_realMass 5 52 ≤ ((d2_cdfHiFun 5 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 52 : ℚ) : ℝ) ≤ d2_realMass 5 52 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_52.2
  · rw [d2_cdfLoFun5_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 53)`: both transports at once. -/
theorem d2_cdf_transport_5_53 :
    d2_realMass 5 53 ≤ ((d2_cdfHiFun 5 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 53 : ℚ) : ℝ) ≤ d2_realMass 5 53 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_53.2
  · rw [d2_cdfLoFun5_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 54)`: both transports at once. -/
theorem d2_cdf_transport_5_54 :
    d2_realMass 5 54 ≤ ((d2_cdfHiFun 5 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 54 : ℚ) : ℝ) ≤ d2_realMass 5 54 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_54.2
  · rw [d2_cdfLoFun5_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 55)`: both transports at once. -/
theorem d2_cdf_transport_5_55 :
    d2_realMass 5 55 ≤ ((d2_cdfHiFun 5 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 55 : ℚ) : ℝ) ≤ d2_realMass 5 55 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_55.2
  · rw [d2_cdfLoFun5_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 56)`: both transports at once. -/
theorem d2_cdf_transport_5_56 :
    d2_realMass 5 56 ≤ ((d2_cdfHiFun 5 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 56 : ℚ) : ℝ) ≤ d2_realMass 5 56 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_56.2
  · rw [d2_cdfLoFun5_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 57)`: both transports at once. -/
theorem d2_cdf_transport_5_57 :
    d2_realMass 5 57 ≤ ((d2_cdfHiFun 5 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 57 : ℚ) : ℝ) ≤ d2_realMass 5 57 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_57.2
  · rw [d2_cdfLoFun5_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 58)`: both transports at once. -/
theorem d2_cdf_transport_5_58 :
    d2_realMass 5 58 ≤ ((d2_cdfHiFun 5 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 58 : ℚ) : ℝ) ≤ d2_realMass 5 58 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_58.2
  · rw [d2_cdfLoFun5_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 59)`: both transports at once. -/
theorem d2_cdf_transport_5_59 :
    d2_realMass 5 59 ≤ ((d2_cdfHiFun 5 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 59 : ℚ) : ℝ) ≤ d2_realMass 5 59 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_59.2
  · rw [d2_cdfLoFun5_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 60)`: both transports at once. -/
theorem d2_cdf_transport_5_60 :
    d2_realMass 5 60 ≤ ((d2_cdfHiFun 5 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 60 : ℚ) : ℝ) ≤ d2_realMass 5 60 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_60.2
  · rw [d2_cdfLoFun5_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 61)`: both transports at once. -/
theorem d2_cdf_transport_5_61 :
    d2_realMass 5 61 ≤ ((d2_cdfHiFun 5 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 61 : ℚ) : ℝ) ≤ d2_realMass 5 61 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_61.2
  · rw [d2_cdfLoFun5_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 62)`: both transports at once. -/
theorem d2_cdf_transport_5_62 :
    d2_realMass 5 62 ≤ ((d2_cdfHiFun 5 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 62 : ℚ) : ℝ) ≤ d2_realMass 5 62 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_62.2
  · rw [d2_cdfLoFun5_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(5, 63)`: both transports at once. -/
theorem d2_cdf_transport_5_63 :
    d2_realMass 5 63 ≤ ((d2_cdfHiFun 5 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 5 63 : ℚ) : ℝ) ≤ d2_realMass 5 63 := by
  have hset : {z : ℝ | d2_thetaFun 5 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta5 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 5 = d2_theta5 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun5_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell5_63.2
  · rw [d2_cdfLoFun5_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table5CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table5CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell5_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 0)`: both transports at once. -/
theorem d2_cdf_transport_6_0 :
    d2_realMass 6 0 ≤ ((d2_cdfHiFun 6 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 0 : ℚ) : ℝ) ≤ d2_realMass 6 0 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_0.2
  · rw [d2_cdfLoFun6_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 1)`: both transports at once. -/
theorem d2_cdf_transport_6_1 :
    d2_realMass 6 1 ≤ ((d2_cdfHiFun 6 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 1 : ℚ) : ℝ) ≤ d2_realMass 6 1 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_1.2
  · rw [d2_cdfLoFun6_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 2)`: both transports at once. -/
theorem d2_cdf_transport_6_2 :
    d2_realMass 6 2 ≤ ((d2_cdfHiFun 6 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 2 : ℚ) : ℝ) ≤ d2_realMass 6 2 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_2.2
  · rw [d2_cdfLoFun6_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 3)`: both transports at once. -/
theorem d2_cdf_transport_6_3 :
    d2_realMass 6 3 ≤ ((d2_cdfHiFun 6 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 3 : ℚ) : ℝ) ≤ d2_realMass 6 3 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_3.2
  · rw [d2_cdfLoFun6_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 4)`: both transports at once. -/
theorem d2_cdf_transport_6_4 :
    d2_realMass 6 4 ≤ ((d2_cdfHiFun 6 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 4 : ℚ) : ℝ) ≤ d2_realMass 6 4 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_4.2
  · rw [d2_cdfLoFun6_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 5)`: both transports at once. -/
theorem d2_cdf_transport_6_5 :
    d2_realMass 6 5 ≤ ((d2_cdfHiFun 6 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 5 : ℚ) : ℝ) ≤ d2_realMass 6 5 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_5.2
  · rw [d2_cdfLoFun6_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 6)`: both transports at once. -/
theorem d2_cdf_transport_6_6 :
    d2_realMass 6 6 ≤ ((d2_cdfHiFun 6 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 6 : ℚ) : ℝ) ≤ d2_realMass 6 6 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_6.2
  · rw [d2_cdfLoFun6_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 7)`: both transports at once. -/
theorem d2_cdf_transport_6_7 :
    d2_realMass 6 7 ≤ ((d2_cdfHiFun 6 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 7 : ℚ) : ℝ) ≤ d2_realMass 6 7 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_7.2
  · rw [d2_cdfLoFun6_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 8)`: both transports at once. -/
theorem d2_cdf_transport_6_8 :
    d2_realMass 6 8 ≤ ((d2_cdfHiFun 6 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 8 : ℚ) : ℝ) ≤ d2_realMass 6 8 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_8.2
  · rw [d2_cdfLoFun6_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 9)`: both transports at once. -/
theorem d2_cdf_transport_6_9 :
    d2_realMass 6 9 ≤ ((d2_cdfHiFun 6 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 9 : ℚ) : ℝ) ≤ d2_realMass 6 9 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_9.2
  · rw [d2_cdfLoFun6_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 10)`: both transports at once. -/
theorem d2_cdf_transport_6_10 :
    d2_realMass 6 10 ≤ ((d2_cdfHiFun 6 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 10 : ℚ) : ℝ) ≤ d2_realMass 6 10 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_10.2
  · rw [d2_cdfLoFun6_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 11)`: both transports at once. -/
theorem d2_cdf_transport_6_11 :
    d2_realMass 6 11 ≤ ((d2_cdfHiFun 6 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 11 : ℚ) : ℝ) ≤ d2_realMass 6 11 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_11.2
  · rw [d2_cdfLoFun6_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 12)`: both transports at once. -/
theorem d2_cdf_transport_6_12 :
    d2_realMass 6 12 ≤ ((d2_cdfHiFun 6 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 12 : ℚ) : ℝ) ≤ d2_realMass 6 12 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_12.2
  · rw [d2_cdfLoFun6_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 13)`: both transports at once. -/
theorem d2_cdf_transport_6_13 :
    d2_realMass 6 13 ≤ ((d2_cdfHiFun 6 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 13 : ℚ) : ℝ) ≤ d2_realMass 6 13 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_13.2
  · rw [d2_cdfLoFun6_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 14)`: both transports at once. -/
theorem d2_cdf_transport_6_14 :
    d2_realMass 6 14 ≤ ((d2_cdfHiFun 6 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 14 : ℚ) : ℝ) ≤ d2_realMass 6 14 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_14.2
  · rw [d2_cdfLoFun6_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 15)`: both transports at once. -/
theorem d2_cdf_transport_6_15 :
    d2_realMass 6 15 ≤ ((d2_cdfHiFun 6 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 15 : ℚ) : ℝ) ≤ d2_realMass 6 15 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_15.2
  · rw [d2_cdfLoFun6_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 16)`: both transports at once. -/
theorem d2_cdf_transport_6_16 :
    d2_realMass 6 16 ≤ ((d2_cdfHiFun 6 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 16 : ℚ) : ℝ) ≤ d2_realMass 6 16 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_16.2
  · rw [d2_cdfLoFun6_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 17)`: both transports at once. -/
theorem d2_cdf_transport_6_17 :
    d2_realMass 6 17 ≤ ((d2_cdfHiFun 6 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 17 : ℚ) : ℝ) ≤ d2_realMass 6 17 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_17.2
  · rw [d2_cdfLoFun6_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 18)`: both transports at once. -/
theorem d2_cdf_transport_6_18 :
    d2_realMass 6 18 ≤ ((d2_cdfHiFun 6 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 18 : ℚ) : ℝ) ≤ d2_realMass 6 18 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_18.2
  · rw [d2_cdfLoFun6_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 19)`: both transports at once. -/
theorem d2_cdf_transport_6_19 :
    d2_realMass 6 19 ≤ ((d2_cdfHiFun 6 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 19 : ℚ) : ℝ) ≤ d2_realMass 6 19 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_19.2
  · rw [d2_cdfLoFun6_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 20)`: both transports at once. -/
theorem d2_cdf_transport_6_20 :
    d2_realMass 6 20 ≤ ((d2_cdfHiFun 6 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 20 : ℚ) : ℝ) ≤ d2_realMass 6 20 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_20.2
  · rw [d2_cdfLoFun6_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 21)`: both transports at once. -/
theorem d2_cdf_transport_6_21 :
    d2_realMass 6 21 ≤ ((d2_cdfHiFun 6 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 21 : ℚ) : ℝ) ≤ d2_realMass 6 21 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_21.2
  · rw [d2_cdfLoFun6_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 22)`: both transports at once. -/
theorem d2_cdf_transport_6_22 :
    d2_realMass 6 22 ≤ ((d2_cdfHiFun 6 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 22 : ℚ) : ℝ) ≤ d2_realMass 6 22 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_22.2
  · rw [d2_cdfLoFun6_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 23)`: both transports at once. -/
theorem d2_cdf_transport_6_23 :
    d2_realMass 6 23 ≤ ((d2_cdfHiFun 6 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 23 : ℚ) : ℝ) ≤ d2_realMass 6 23 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_23.2
  · rw [d2_cdfLoFun6_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 24)`: both transports at once. -/
theorem d2_cdf_transport_6_24 :
    d2_realMass 6 24 ≤ ((d2_cdfHiFun 6 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 24 : ℚ) : ℝ) ≤ d2_realMass 6 24 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_24.2
  · rw [d2_cdfLoFun6_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 25)`: both transports at once. -/
theorem d2_cdf_transport_6_25 :
    d2_realMass 6 25 ≤ ((d2_cdfHiFun 6 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 25 : ℚ) : ℝ) ≤ d2_realMass 6 25 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_25.2
  · rw [d2_cdfLoFun6_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 26)`: both transports at once. -/
theorem d2_cdf_transport_6_26 :
    d2_realMass 6 26 ≤ ((d2_cdfHiFun 6 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 26 : ℚ) : ℝ) ≤ d2_realMass 6 26 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_26.2
  · rw [d2_cdfLoFun6_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 27)`: both transports at once. -/
theorem d2_cdf_transport_6_27 :
    d2_realMass 6 27 ≤ ((d2_cdfHiFun 6 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 27 : ℚ) : ℝ) ≤ d2_realMass 6 27 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_27.2
  · rw [d2_cdfLoFun6_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 28)`: both transports at once. -/
theorem d2_cdf_transport_6_28 :
    d2_realMass 6 28 ≤ ((d2_cdfHiFun 6 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 28 : ℚ) : ℝ) ≤ d2_realMass 6 28 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_28.2
  · rw [d2_cdfLoFun6_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 29)`: both transports at once. -/
theorem d2_cdf_transport_6_29 :
    d2_realMass 6 29 ≤ ((d2_cdfHiFun 6 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 29 : ℚ) : ℝ) ≤ d2_realMass 6 29 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_29.2
  · rw [d2_cdfLoFun6_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 30)`: both transports at once. -/
theorem d2_cdf_transport_6_30 :
    d2_realMass 6 30 ≤ ((d2_cdfHiFun 6 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 30 : ℚ) : ℝ) ≤ d2_realMass 6 30 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_30.2
  · rw [d2_cdfLoFun6_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 31)`: both transports at once. -/
theorem d2_cdf_transport_6_31 :
    d2_realMass 6 31 ≤ ((d2_cdfHiFun 6 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 31 : ℚ) : ℝ) ≤ d2_realMass 6 31 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_31.2
  · rw [d2_cdfLoFun6_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 32)`: both transports at once. -/
theorem d2_cdf_transport_6_32 :
    d2_realMass 6 32 ≤ ((d2_cdfHiFun 6 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 32 : ℚ) : ℝ) ≤ d2_realMass 6 32 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_32.2
  · rw [d2_cdfLoFun6_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 33)`: both transports at once. -/
theorem d2_cdf_transport_6_33 :
    d2_realMass 6 33 ≤ ((d2_cdfHiFun 6 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 33 : ℚ) : ℝ) ≤ d2_realMass 6 33 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_33.2
  · rw [d2_cdfLoFun6_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 34)`: both transports at once. -/
theorem d2_cdf_transport_6_34 :
    d2_realMass 6 34 ≤ ((d2_cdfHiFun 6 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 34 : ℚ) : ℝ) ≤ d2_realMass 6 34 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_34.2
  · rw [d2_cdfLoFun6_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 35)`: both transports at once. -/
theorem d2_cdf_transport_6_35 :
    d2_realMass 6 35 ≤ ((d2_cdfHiFun 6 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 35 : ℚ) : ℝ) ≤ d2_realMass 6 35 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_35.2
  · rw [d2_cdfLoFun6_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 36)`: both transports at once. -/
theorem d2_cdf_transport_6_36 :
    d2_realMass 6 36 ≤ ((d2_cdfHiFun 6 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 36 : ℚ) : ℝ) ≤ d2_realMass 6 36 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_36.2
  · rw [d2_cdfLoFun6_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 37)`: both transports at once. -/
theorem d2_cdf_transport_6_37 :
    d2_realMass 6 37 ≤ ((d2_cdfHiFun 6 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 37 : ℚ) : ℝ) ≤ d2_realMass 6 37 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_37.2
  · rw [d2_cdfLoFun6_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 38)`: both transports at once. -/
theorem d2_cdf_transport_6_38 :
    d2_realMass 6 38 ≤ ((d2_cdfHiFun 6 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 38 : ℚ) : ℝ) ≤ d2_realMass 6 38 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_38.2
  · rw [d2_cdfLoFun6_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 39)`: both transports at once. -/
theorem d2_cdf_transport_6_39 :
    d2_realMass 6 39 ≤ ((d2_cdfHiFun 6 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 39 : ℚ) : ℝ) ≤ d2_realMass 6 39 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_39.2
  · rw [d2_cdfLoFun6_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 40)`: both transports at once. -/
theorem d2_cdf_transport_6_40 :
    d2_realMass 6 40 ≤ ((d2_cdfHiFun 6 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 40 : ℚ) : ℝ) ≤ d2_realMass 6 40 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_40.2
  · rw [d2_cdfLoFun6_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 41)`: both transports at once. -/
theorem d2_cdf_transport_6_41 :
    d2_realMass 6 41 ≤ ((d2_cdfHiFun 6 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 41 : ℚ) : ℝ) ≤ d2_realMass 6 41 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_41.2
  · rw [d2_cdfLoFun6_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 42)`: both transports at once. -/
theorem d2_cdf_transport_6_42 :
    d2_realMass 6 42 ≤ ((d2_cdfHiFun 6 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 42 : ℚ) : ℝ) ≤ d2_realMass 6 42 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_42.2
  · rw [d2_cdfLoFun6_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 43)`: both transports at once. -/
theorem d2_cdf_transport_6_43 :
    d2_realMass 6 43 ≤ ((d2_cdfHiFun 6 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 43 : ℚ) : ℝ) ≤ d2_realMass 6 43 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_43.2
  · rw [d2_cdfLoFun6_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 44)`: both transports at once. -/
theorem d2_cdf_transport_6_44 :
    d2_realMass 6 44 ≤ ((d2_cdfHiFun 6 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 44 : ℚ) : ℝ) ≤ d2_realMass 6 44 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_44.2
  · rw [d2_cdfLoFun6_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 45)`: both transports at once. -/
theorem d2_cdf_transport_6_45 :
    d2_realMass 6 45 ≤ ((d2_cdfHiFun 6 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 45 : ℚ) : ℝ) ≤ d2_realMass 6 45 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_45.2
  · rw [d2_cdfLoFun6_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 46)`: both transports at once. -/
theorem d2_cdf_transport_6_46 :
    d2_realMass 6 46 ≤ ((d2_cdfHiFun 6 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 46 : ℚ) : ℝ) ≤ d2_realMass 6 46 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_46.2
  · rw [d2_cdfLoFun6_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 47)`: both transports at once. -/
theorem d2_cdf_transport_6_47 :
    d2_realMass 6 47 ≤ ((d2_cdfHiFun 6 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 47 : ℚ) : ℝ) ≤ d2_realMass 6 47 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_47.2
  · rw [d2_cdfLoFun6_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 48)`: both transports at once. -/
theorem d2_cdf_transport_6_48 :
    d2_realMass 6 48 ≤ ((d2_cdfHiFun 6 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 48 : ℚ) : ℝ) ≤ d2_realMass 6 48 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_48.2
  · rw [d2_cdfLoFun6_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 49)`: both transports at once. -/
theorem d2_cdf_transport_6_49 :
    d2_realMass 6 49 ≤ ((d2_cdfHiFun 6 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 49 : ℚ) : ℝ) ≤ d2_realMass 6 49 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_49.2
  · rw [d2_cdfLoFun6_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 50)`: both transports at once. -/
theorem d2_cdf_transport_6_50 :
    d2_realMass 6 50 ≤ ((d2_cdfHiFun 6 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 50 : ℚ) : ℝ) ≤ d2_realMass 6 50 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_50.2
  · rw [d2_cdfLoFun6_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 51)`: both transports at once. -/
theorem d2_cdf_transport_6_51 :
    d2_realMass 6 51 ≤ ((d2_cdfHiFun 6 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 51 : ℚ) : ℝ) ≤ d2_realMass 6 51 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_51.2
  · rw [d2_cdfLoFun6_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 52)`: both transports at once. -/
theorem d2_cdf_transport_6_52 :
    d2_realMass 6 52 ≤ ((d2_cdfHiFun 6 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 52 : ℚ) : ℝ) ≤ d2_realMass 6 52 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_52.2
  · rw [d2_cdfLoFun6_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 53)`: both transports at once. -/
theorem d2_cdf_transport_6_53 :
    d2_realMass 6 53 ≤ ((d2_cdfHiFun 6 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 53 : ℚ) : ℝ) ≤ d2_realMass 6 53 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_53.2
  · rw [d2_cdfLoFun6_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 54)`: both transports at once. -/
theorem d2_cdf_transport_6_54 :
    d2_realMass 6 54 ≤ ((d2_cdfHiFun 6 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 54 : ℚ) : ℝ) ≤ d2_realMass 6 54 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_54.2
  · rw [d2_cdfLoFun6_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 55)`: both transports at once. -/
theorem d2_cdf_transport_6_55 :
    d2_realMass 6 55 ≤ ((d2_cdfHiFun 6 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 55 : ℚ) : ℝ) ≤ d2_realMass 6 55 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_55.2
  · rw [d2_cdfLoFun6_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 56)`: both transports at once. -/
theorem d2_cdf_transport_6_56 :
    d2_realMass 6 56 ≤ ((d2_cdfHiFun 6 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 56 : ℚ) : ℝ) ≤ d2_realMass 6 56 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_56.2
  · rw [d2_cdfLoFun6_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 57)`: both transports at once. -/
theorem d2_cdf_transport_6_57 :
    d2_realMass 6 57 ≤ ((d2_cdfHiFun 6 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 57 : ℚ) : ℝ) ≤ d2_realMass 6 57 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_57.2
  · rw [d2_cdfLoFun6_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 58)`: both transports at once. -/
theorem d2_cdf_transport_6_58 :
    d2_realMass 6 58 ≤ ((d2_cdfHiFun 6 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 58 : ℚ) : ℝ) ≤ d2_realMass 6 58 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_58.2
  · rw [d2_cdfLoFun6_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 59)`: both transports at once. -/
theorem d2_cdf_transport_6_59 :
    d2_realMass 6 59 ≤ ((d2_cdfHiFun 6 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 59 : ℚ) : ℝ) ≤ d2_realMass 6 59 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_59.2
  · rw [d2_cdfLoFun6_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 60)`: both transports at once. -/
theorem d2_cdf_transport_6_60 :
    d2_realMass 6 60 ≤ ((d2_cdfHiFun 6 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 60 : ℚ) : ℝ) ≤ d2_realMass 6 60 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_60.2
  · rw [d2_cdfLoFun6_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 61)`: both transports at once. -/
theorem d2_cdf_transport_6_61 :
    d2_realMass 6 61 ≤ ((d2_cdfHiFun 6 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 61 : ℚ) : ℝ) ≤ d2_realMass 6 61 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_61.2
  · rw [d2_cdfLoFun6_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 62)`: both transports at once. -/
theorem d2_cdf_transport_6_62 :
    d2_realMass 6 62 ≤ ((d2_cdfHiFun 6 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 62 : ℚ) : ℝ) ≤ d2_realMass 6 62 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_62.2
  · rw [d2_cdfLoFun6_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(6, 63)`: both transports at once. -/
theorem d2_cdf_transport_6_63 :
    d2_realMass 6 63 ≤ ((d2_cdfHiFun 6 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 6 63 : ℚ) : ℝ) ≤ d2_realMass 6 63 := by
  have hset : {z : ℝ | d2_thetaFun 6 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta6 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 6 = d2_theta6 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun6_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell6_63.2
  · rw [d2_cdfLoFun6_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table6CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table6CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell6_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 0)`: both transports at once. -/
theorem d2_cdf_transport_7_0 :
    d2_realMass 7 0 ≤ ((d2_cdfHiFun 7 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 0 : ℚ) : ℝ) ≤ d2_realMass 7 0 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_0.2
  · rw [d2_cdfLoFun7_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 1)`: both transports at once. -/
theorem d2_cdf_transport_7_1 :
    d2_realMass 7 1 ≤ ((d2_cdfHiFun 7 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 1 : ℚ) : ℝ) ≤ d2_realMass 7 1 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_1.2
  · rw [d2_cdfLoFun7_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 2)`: both transports at once. -/
theorem d2_cdf_transport_7_2 :
    d2_realMass 7 2 ≤ ((d2_cdfHiFun 7 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 2 : ℚ) : ℝ) ≤ d2_realMass 7 2 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_2.2
  · rw [d2_cdfLoFun7_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 3)`: both transports at once. -/
theorem d2_cdf_transport_7_3 :
    d2_realMass 7 3 ≤ ((d2_cdfHiFun 7 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 3 : ℚ) : ℝ) ≤ d2_realMass 7 3 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_3.2
  · rw [d2_cdfLoFun7_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 4)`: both transports at once. -/
theorem d2_cdf_transport_7_4 :
    d2_realMass 7 4 ≤ ((d2_cdfHiFun 7 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 4 : ℚ) : ℝ) ≤ d2_realMass 7 4 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_4.2
  · rw [d2_cdfLoFun7_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 5)`: both transports at once. -/
theorem d2_cdf_transport_7_5 :
    d2_realMass 7 5 ≤ ((d2_cdfHiFun 7 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 5 : ℚ) : ℝ) ≤ d2_realMass 7 5 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_5.2
  · rw [d2_cdfLoFun7_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 6)`: both transports at once. -/
theorem d2_cdf_transport_7_6 :
    d2_realMass 7 6 ≤ ((d2_cdfHiFun 7 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 6 : ℚ) : ℝ) ≤ d2_realMass 7 6 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_6.2
  · rw [d2_cdfLoFun7_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 7)`: both transports at once. -/
theorem d2_cdf_transport_7_7 :
    d2_realMass 7 7 ≤ ((d2_cdfHiFun 7 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 7 : ℚ) : ℝ) ≤ d2_realMass 7 7 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_7.2
  · rw [d2_cdfLoFun7_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 8)`: both transports at once. -/
theorem d2_cdf_transport_7_8 :
    d2_realMass 7 8 ≤ ((d2_cdfHiFun 7 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 8 : ℚ) : ℝ) ≤ d2_realMass 7 8 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_8.2
  · rw [d2_cdfLoFun7_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 9)`: both transports at once. -/
theorem d2_cdf_transport_7_9 :
    d2_realMass 7 9 ≤ ((d2_cdfHiFun 7 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 9 : ℚ) : ℝ) ≤ d2_realMass 7 9 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_9.2
  · rw [d2_cdfLoFun7_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 10)`: both transports at once. -/
theorem d2_cdf_transport_7_10 :
    d2_realMass 7 10 ≤ ((d2_cdfHiFun 7 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 10 : ℚ) : ℝ) ≤ d2_realMass 7 10 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_10.2
  · rw [d2_cdfLoFun7_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 11)`: both transports at once. -/
theorem d2_cdf_transport_7_11 :
    d2_realMass 7 11 ≤ ((d2_cdfHiFun 7 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 11 : ℚ) : ℝ) ≤ d2_realMass 7 11 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_11.2
  · rw [d2_cdfLoFun7_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 12)`: both transports at once. -/
theorem d2_cdf_transport_7_12 :
    d2_realMass 7 12 ≤ ((d2_cdfHiFun 7 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 12 : ℚ) : ℝ) ≤ d2_realMass 7 12 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_12.2
  · rw [d2_cdfLoFun7_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 13)`: both transports at once. -/
theorem d2_cdf_transport_7_13 :
    d2_realMass 7 13 ≤ ((d2_cdfHiFun 7 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 13 : ℚ) : ℝ) ≤ d2_realMass 7 13 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_13.2
  · rw [d2_cdfLoFun7_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 14)`: both transports at once. -/
theorem d2_cdf_transport_7_14 :
    d2_realMass 7 14 ≤ ((d2_cdfHiFun 7 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 14 : ℚ) : ℝ) ≤ d2_realMass 7 14 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_14.2
  · rw [d2_cdfLoFun7_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 15)`: both transports at once. -/
theorem d2_cdf_transport_7_15 :
    d2_realMass 7 15 ≤ ((d2_cdfHiFun 7 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 15 : ℚ) : ℝ) ≤ d2_realMass 7 15 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_15.2
  · rw [d2_cdfLoFun7_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 16)`: both transports at once. -/
theorem d2_cdf_transport_7_16 :
    d2_realMass 7 16 ≤ ((d2_cdfHiFun 7 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 16 : ℚ) : ℝ) ≤ d2_realMass 7 16 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_16.2
  · rw [d2_cdfLoFun7_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 17)`: both transports at once. -/
theorem d2_cdf_transport_7_17 :
    d2_realMass 7 17 ≤ ((d2_cdfHiFun 7 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 17 : ℚ) : ℝ) ≤ d2_realMass 7 17 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_17.2
  · rw [d2_cdfLoFun7_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 18)`: both transports at once. -/
theorem d2_cdf_transport_7_18 :
    d2_realMass 7 18 ≤ ((d2_cdfHiFun 7 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 18 : ℚ) : ℝ) ≤ d2_realMass 7 18 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_18.2
  · rw [d2_cdfLoFun7_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 19)`: both transports at once. -/
theorem d2_cdf_transport_7_19 :
    d2_realMass 7 19 ≤ ((d2_cdfHiFun 7 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 19 : ℚ) : ℝ) ≤ d2_realMass 7 19 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_19.2
  · rw [d2_cdfLoFun7_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 20)`: both transports at once. -/
theorem d2_cdf_transport_7_20 :
    d2_realMass 7 20 ≤ ((d2_cdfHiFun 7 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 20 : ℚ) : ℝ) ≤ d2_realMass 7 20 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_20.2
  · rw [d2_cdfLoFun7_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 21)`: both transports at once. -/
theorem d2_cdf_transport_7_21 :
    d2_realMass 7 21 ≤ ((d2_cdfHiFun 7 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 21 : ℚ) : ℝ) ≤ d2_realMass 7 21 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_21.2
  · rw [d2_cdfLoFun7_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 22)`: both transports at once. -/
theorem d2_cdf_transport_7_22 :
    d2_realMass 7 22 ≤ ((d2_cdfHiFun 7 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 22 : ℚ) : ℝ) ≤ d2_realMass 7 22 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_22.2
  · rw [d2_cdfLoFun7_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 23)`: both transports at once. -/
theorem d2_cdf_transport_7_23 :
    d2_realMass 7 23 ≤ ((d2_cdfHiFun 7 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 23 : ℚ) : ℝ) ≤ d2_realMass 7 23 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_23.2
  · rw [d2_cdfLoFun7_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 24)`: both transports at once. -/
theorem d2_cdf_transport_7_24 :
    d2_realMass 7 24 ≤ ((d2_cdfHiFun 7 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 24 : ℚ) : ℝ) ≤ d2_realMass 7 24 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_24.2
  · rw [d2_cdfLoFun7_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 25)`: both transports at once. -/
theorem d2_cdf_transport_7_25 :
    d2_realMass 7 25 ≤ ((d2_cdfHiFun 7 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 25 : ℚ) : ℝ) ≤ d2_realMass 7 25 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_25.2
  · rw [d2_cdfLoFun7_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 26)`: both transports at once. -/
theorem d2_cdf_transport_7_26 :
    d2_realMass 7 26 ≤ ((d2_cdfHiFun 7 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 26 : ℚ) : ℝ) ≤ d2_realMass 7 26 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_26.2
  · rw [d2_cdfLoFun7_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 27)`: both transports at once. -/
theorem d2_cdf_transport_7_27 :
    d2_realMass 7 27 ≤ ((d2_cdfHiFun 7 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 27 : ℚ) : ℝ) ≤ d2_realMass 7 27 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_27.2
  · rw [d2_cdfLoFun7_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 28)`: both transports at once. -/
theorem d2_cdf_transport_7_28 :
    d2_realMass 7 28 ≤ ((d2_cdfHiFun 7 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 28 : ℚ) : ℝ) ≤ d2_realMass 7 28 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_28.2
  · rw [d2_cdfLoFun7_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 29)`: both transports at once. -/
theorem d2_cdf_transport_7_29 :
    d2_realMass 7 29 ≤ ((d2_cdfHiFun 7 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 29 : ℚ) : ℝ) ≤ d2_realMass 7 29 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_29.2
  · rw [d2_cdfLoFun7_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 30)`: both transports at once. -/
theorem d2_cdf_transport_7_30 :
    d2_realMass 7 30 ≤ ((d2_cdfHiFun 7 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 30 : ℚ) : ℝ) ≤ d2_realMass 7 30 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_30.2
  · rw [d2_cdfLoFun7_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 31)`: both transports at once. -/
theorem d2_cdf_transport_7_31 :
    d2_realMass 7 31 ≤ ((d2_cdfHiFun 7 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 31 : ℚ) : ℝ) ≤ d2_realMass 7 31 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_31.2
  · rw [d2_cdfLoFun7_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 32)`: both transports at once. -/
theorem d2_cdf_transport_7_32 :
    d2_realMass 7 32 ≤ ((d2_cdfHiFun 7 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 32 : ℚ) : ℝ) ≤ d2_realMass 7 32 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_32.2
  · rw [d2_cdfLoFun7_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 33)`: both transports at once. -/
theorem d2_cdf_transport_7_33 :
    d2_realMass 7 33 ≤ ((d2_cdfHiFun 7 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 33 : ℚ) : ℝ) ≤ d2_realMass 7 33 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_33.2
  · rw [d2_cdfLoFun7_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 34)`: both transports at once. -/
theorem d2_cdf_transport_7_34 :
    d2_realMass 7 34 ≤ ((d2_cdfHiFun 7 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 34 : ℚ) : ℝ) ≤ d2_realMass 7 34 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_34.2
  · rw [d2_cdfLoFun7_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 35)`: both transports at once. -/
theorem d2_cdf_transport_7_35 :
    d2_realMass 7 35 ≤ ((d2_cdfHiFun 7 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 35 : ℚ) : ℝ) ≤ d2_realMass 7 35 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_35.2
  · rw [d2_cdfLoFun7_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 36)`: both transports at once. -/
theorem d2_cdf_transport_7_36 :
    d2_realMass 7 36 ≤ ((d2_cdfHiFun 7 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 36 : ℚ) : ℝ) ≤ d2_realMass 7 36 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_36.2
  · rw [d2_cdfLoFun7_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 37)`: both transports at once. -/
theorem d2_cdf_transport_7_37 :
    d2_realMass 7 37 ≤ ((d2_cdfHiFun 7 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 37 : ℚ) : ℝ) ≤ d2_realMass 7 37 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_37.2
  · rw [d2_cdfLoFun7_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 38)`: both transports at once. -/
theorem d2_cdf_transport_7_38 :
    d2_realMass 7 38 ≤ ((d2_cdfHiFun 7 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 38 : ℚ) : ℝ) ≤ d2_realMass 7 38 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_38.2
  · rw [d2_cdfLoFun7_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 39)`: both transports at once. -/
theorem d2_cdf_transport_7_39 :
    d2_realMass 7 39 ≤ ((d2_cdfHiFun 7 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 39 : ℚ) : ℝ) ≤ d2_realMass 7 39 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_39.2
  · rw [d2_cdfLoFun7_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 40)`: both transports at once. -/
theorem d2_cdf_transport_7_40 :
    d2_realMass 7 40 ≤ ((d2_cdfHiFun 7 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 40 : ℚ) : ℝ) ≤ d2_realMass 7 40 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_40.2
  · rw [d2_cdfLoFun7_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 41)`: both transports at once. -/
theorem d2_cdf_transport_7_41 :
    d2_realMass 7 41 ≤ ((d2_cdfHiFun 7 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 41 : ℚ) : ℝ) ≤ d2_realMass 7 41 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_41.2
  · rw [d2_cdfLoFun7_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 42)`: both transports at once. -/
theorem d2_cdf_transport_7_42 :
    d2_realMass 7 42 ≤ ((d2_cdfHiFun 7 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 42 : ℚ) : ℝ) ≤ d2_realMass 7 42 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_42.2
  · rw [d2_cdfLoFun7_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 43)`: both transports at once. -/
theorem d2_cdf_transport_7_43 :
    d2_realMass 7 43 ≤ ((d2_cdfHiFun 7 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 43 : ℚ) : ℝ) ≤ d2_realMass 7 43 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_43.2
  · rw [d2_cdfLoFun7_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 44)`: both transports at once. -/
theorem d2_cdf_transport_7_44 :
    d2_realMass 7 44 ≤ ((d2_cdfHiFun 7 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 44 : ℚ) : ℝ) ≤ d2_realMass 7 44 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_44.2
  · rw [d2_cdfLoFun7_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 45)`: both transports at once. -/
theorem d2_cdf_transport_7_45 :
    d2_realMass 7 45 ≤ ((d2_cdfHiFun 7 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 45 : ℚ) : ℝ) ≤ d2_realMass 7 45 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_45.2
  · rw [d2_cdfLoFun7_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 46)`: both transports at once. -/
theorem d2_cdf_transport_7_46 :
    d2_realMass 7 46 ≤ ((d2_cdfHiFun 7 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 46 : ℚ) : ℝ) ≤ d2_realMass 7 46 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_46.2
  · rw [d2_cdfLoFun7_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 47)`: both transports at once. -/
theorem d2_cdf_transport_7_47 :
    d2_realMass 7 47 ≤ ((d2_cdfHiFun 7 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 47 : ℚ) : ℝ) ≤ d2_realMass 7 47 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_47.2
  · rw [d2_cdfLoFun7_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 48)`: both transports at once. -/
theorem d2_cdf_transport_7_48 :
    d2_realMass 7 48 ≤ ((d2_cdfHiFun 7 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 48 : ℚ) : ℝ) ≤ d2_realMass 7 48 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_48.2
  · rw [d2_cdfLoFun7_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 49)`: both transports at once. -/
theorem d2_cdf_transport_7_49 :
    d2_realMass 7 49 ≤ ((d2_cdfHiFun 7 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 49 : ℚ) : ℝ) ≤ d2_realMass 7 49 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_49.2
  · rw [d2_cdfLoFun7_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 50)`: both transports at once. -/
theorem d2_cdf_transport_7_50 :
    d2_realMass 7 50 ≤ ((d2_cdfHiFun 7 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 50 : ℚ) : ℝ) ≤ d2_realMass 7 50 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_50.2
  · rw [d2_cdfLoFun7_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 51)`: both transports at once. -/
theorem d2_cdf_transport_7_51 :
    d2_realMass 7 51 ≤ ((d2_cdfHiFun 7 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 51 : ℚ) : ℝ) ≤ d2_realMass 7 51 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_51.2
  · rw [d2_cdfLoFun7_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 52)`: both transports at once. -/
theorem d2_cdf_transport_7_52 :
    d2_realMass 7 52 ≤ ((d2_cdfHiFun 7 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 52 : ℚ) : ℝ) ≤ d2_realMass 7 52 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_52.2
  · rw [d2_cdfLoFun7_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 53)`: both transports at once. -/
theorem d2_cdf_transport_7_53 :
    d2_realMass 7 53 ≤ ((d2_cdfHiFun 7 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 53 : ℚ) : ℝ) ≤ d2_realMass 7 53 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_53.2
  · rw [d2_cdfLoFun7_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 54)`: both transports at once. -/
theorem d2_cdf_transport_7_54 :
    d2_realMass 7 54 ≤ ((d2_cdfHiFun 7 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 54 : ℚ) : ℝ) ≤ d2_realMass 7 54 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_54.2
  · rw [d2_cdfLoFun7_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 55)`: both transports at once. -/
theorem d2_cdf_transport_7_55 :
    d2_realMass 7 55 ≤ ((d2_cdfHiFun 7 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 55 : ℚ) : ℝ) ≤ d2_realMass 7 55 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_55.2
  · rw [d2_cdfLoFun7_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 56)`: both transports at once. -/
theorem d2_cdf_transport_7_56 :
    d2_realMass 7 56 ≤ ((d2_cdfHiFun 7 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 56 : ℚ) : ℝ) ≤ d2_realMass 7 56 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_56.2
  · rw [d2_cdfLoFun7_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 57)`: both transports at once. -/
theorem d2_cdf_transport_7_57 :
    d2_realMass 7 57 ≤ ((d2_cdfHiFun 7 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 57 : ℚ) : ℝ) ≤ d2_realMass 7 57 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_57.2
  · rw [d2_cdfLoFun7_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 58)`: both transports at once. -/
theorem d2_cdf_transport_7_58 :
    d2_realMass 7 58 ≤ ((d2_cdfHiFun 7 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 58 : ℚ) : ℝ) ≤ d2_realMass 7 58 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_58.2
  · rw [d2_cdfLoFun7_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 59)`: both transports at once. -/
theorem d2_cdf_transport_7_59 :
    d2_realMass 7 59 ≤ ((d2_cdfHiFun 7 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 59 : ℚ) : ℝ) ≤ d2_realMass 7 59 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_59.2
  · rw [d2_cdfLoFun7_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 60)`: both transports at once. -/
theorem d2_cdf_transport_7_60 :
    d2_realMass 7 60 ≤ ((d2_cdfHiFun 7 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 60 : ℚ) : ℝ) ≤ d2_realMass 7 60 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_60.2
  · rw [d2_cdfLoFun7_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 61)`: both transports at once. -/
theorem d2_cdf_transport_7_61 :
    d2_realMass 7 61 ≤ ((d2_cdfHiFun 7 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 61 : ℚ) : ℝ) ≤ d2_realMass 7 61 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_61.2
  · rw [d2_cdfLoFun7_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 62)`: both transports at once. -/
theorem d2_cdf_transport_7_62 :
    d2_realMass 7 62 ≤ ((d2_cdfHiFun 7 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 62 : ℚ) : ℝ) ≤ d2_realMass 7 62 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_62.2
  · rw [d2_cdfLoFun7_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(7, 63)`: both transports at once. -/
theorem d2_cdf_transport_7_63 :
    d2_realMass 7 63 ≤ ((d2_cdfHiFun 7 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 7 63 : ℚ) : ℝ) ≤ d2_realMass 7 63 := by
  have hset : {z : ℝ | d2_thetaFun 7 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta7 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 7 = d2_theta7 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun7_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell7_63.2
  · rw [d2_cdfLoFun7_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table7CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table7CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell7_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 0)`: both transports at once. -/
theorem d2_cdf_transport_8_0 :
    d2_realMass 8 0 ≤ ((d2_cdfHiFun 8 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 0 : ℚ) : ℝ) ≤ d2_realMass 8 0 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_0.2
  · rw [d2_cdfLoFun8_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 1)`: both transports at once. -/
theorem d2_cdf_transport_8_1 :
    d2_realMass 8 1 ≤ ((d2_cdfHiFun 8 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 1 : ℚ) : ℝ) ≤ d2_realMass 8 1 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_1.2
  · rw [d2_cdfLoFun8_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 2)`: both transports at once. -/
theorem d2_cdf_transport_8_2 :
    d2_realMass 8 2 ≤ ((d2_cdfHiFun 8 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 2 : ℚ) : ℝ) ≤ d2_realMass 8 2 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_2.2
  · rw [d2_cdfLoFun8_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 3)`: both transports at once. -/
theorem d2_cdf_transport_8_3 :
    d2_realMass 8 3 ≤ ((d2_cdfHiFun 8 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 3 : ℚ) : ℝ) ≤ d2_realMass 8 3 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_3.2
  · rw [d2_cdfLoFun8_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 4)`: both transports at once. -/
theorem d2_cdf_transport_8_4 :
    d2_realMass 8 4 ≤ ((d2_cdfHiFun 8 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 4 : ℚ) : ℝ) ≤ d2_realMass 8 4 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_4.2
  · rw [d2_cdfLoFun8_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 5)`: both transports at once. -/
theorem d2_cdf_transport_8_5 :
    d2_realMass 8 5 ≤ ((d2_cdfHiFun 8 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 5 : ℚ) : ℝ) ≤ d2_realMass 8 5 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_5.2
  · rw [d2_cdfLoFun8_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 6)`: both transports at once. -/
theorem d2_cdf_transport_8_6 :
    d2_realMass 8 6 ≤ ((d2_cdfHiFun 8 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 6 : ℚ) : ℝ) ≤ d2_realMass 8 6 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_6.2
  · rw [d2_cdfLoFun8_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 7)`: both transports at once. -/
theorem d2_cdf_transport_8_7 :
    d2_realMass 8 7 ≤ ((d2_cdfHiFun 8 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 7 : ℚ) : ℝ) ≤ d2_realMass 8 7 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_7.2
  · rw [d2_cdfLoFun8_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 8)`: both transports at once. -/
theorem d2_cdf_transport_8_8 :
    d2_realMass 8 8 ≤ ((d2_cdfHiFun 8 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 8 : ℚ) : ℝ) ≤ d2_realMass 8 8 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_8.2
  · rw [d2_cdfLoFun8_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 9)`: both transports at once. -/
theorem d2_cdf_transport_8_9 :
    d2_realMass 8 9 ≤ ((d2_cdfHiFun 8 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 9 : ℚ) : ℝ) ≤ d2_realMass 8 9 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_9.2
  · rw [d2_cdfLoFun8_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 10)`: both transports at once. -/
theorem d2_cdf_transport_8_10 :
    d2_realMass 8 10 ≤ ((d2_cdfHiFun 8 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 10 : ℚ) : ℝ) ≤ d2_realMass 8 10 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_10.2
  · rw [d2_cdfLoFun8_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 11)`: both transports at once. -/
theorem d2_cdf_transport_8_11 :
    d2_realMass 8 11 ≤ ((d2_cdfHiFun 8 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 11 : ℚ) : ℝ) ≤ d2_realMass 8 11 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_11.2
  · rw [d2_cdfLoFun8_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 12)`: both transports at once. -/
theorem d2_cdf_transport_8_12 :
    d2_realMass 8 12 ≤ ((d2_cdfHiFun 8 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 12 : ℚ) : ℝ) ≤ d2_realMass 8 12 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_12.2
  · rw [d2_cdfLoFun8_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 13)`: both transports at once. -/
theorem d2_cdf_transport_8_13 :
    d2_realMass 8 13 ≤ ((d2_cdfHiFun 8 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 13 : ℚ) : ℝ) ≤ d2_realMass 8 13 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_13.2
  · rw [d2_cdfLoFun8_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 14)`: both transports at once. -/
theorem d2_cdf_transport_8_14 :
    d2_realMass 8 14 ≤ ((d2_cdfHiFun 8 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 14 : ℚ) : ℝ) ≤ d2_realMass 8 14 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_14.2
  · rw [d2_cdfLoFun8_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 15)`: both transports at once. -/
theorem d2_cdf_transport_8_15 :
    d2_realMass 8 15 ≤ ((d2_cdfHiFun 8 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 15 : ℚ) : ℝ) ≤ d2_realMass 8 15 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_15.2
  · rw [d2_cdfLoFun8_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 16)`: both transports at once. -/
theorem d2_cdf_transport_8_16 :
    d2_realMass 8 16 ≤ ((d2_cdfHiFun 8 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 16 : ℚ) : ℝ) ≤ d2_realMass 8 16 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_16.2
  · rw [d2_cdfLoFun8_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 17)`: both transports at once. -/
theorem d2_cdf_transport_8_17 :
    d2_realMass 8 17 ≤ ((d2_cdfHiFun 8 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 17 : ℚ) : ℝ) ≤ d2_realMass 8 17 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_17.2
  · rw [d2_cdfLoFun8_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 18)`: both transports at once. -/
theorem d2_cdf_transport_8_18 :
    d2_realMass 8 18 ≤ ((d2_cdfHiFun 8 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 18 : ℚ) : ℝ) ≤ d2_realMass 8 18 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_18.2
  · rw [d2_cdfLoFun8_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 19)`: both transports at once. -/
theorem d2_cdf_transport_8_19 :
    d2_realMass 8 19 ≤ ((d2_cdfHiFun 8 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 19 : ℚ) : ℝ) ≤ d2_realMass 8 19 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_19.2
  · rw [d2_cdfLoFun8_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 20)`: both transports at once. -/
theorem d2_cdf_transport_8_20 :
    d2_realMass 8 20 ≤ ((d2_cdfHiFun 8 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 20 : ℚ) : ℝ) ≤ d2_realMass 8 20 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_20.2
  · rw [d2_cdfLoFun8_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 21)`: both transports at once. -/
theorem d2_cdf_transport_8_21 :
    d2_realMass 8 21 ≤ ((d2_cdfHiFun 8 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 21 : ℚ) : ℝ) ≤ d2_realMass 8 21 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_21.2
  · rw [d2_cdfLoFun8_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 22)`: both transports at once. -/
theorem d2_cdf_transport_8_22 :
    d2_realMass 8 22 ≤ ((d2_cdfHiFun 8 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 22 : ℚ) : ℝ) ≤ d2_realMass 8 22 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_22.2
  · rw [d2_cdfLoFun8_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 23)`: both transports at once. -/
theorem d2_cdf_transport_8_23 :
    d2_realMass 8 23 ≤ ((d2_cdfHiFun 8 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 23 : ℚ) : ℝ) ≤ d2_realMass 8 23 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_23.2
  · rw [d2_cdfLoFun8_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 24)`: both transports at once. -/
theorem d2_cdf_transport_8_24 :
    d2_realMass 8 24 ≤ ((d2_cdfHiFun 8 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 24 : ℚ) : ℝ) ≤ d2_realMass 8 24 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_24.2
  · rw [d2_cdfLoFun8_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 25)`: both transports at once. -/
theorem d2_cdf_transport_8_25 :
    d2_realMass 8 25 ≤ ((d2_cdfHiFun 8 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 25 : ℚ) : ℝ) ≤ d2_realMass 8 25 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_25.2
  · rw [d2_cdfLoFun8_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 26)`: both transports at once. -/
theorem d2_cdf_transport_8_26 :
    d2_realMass 8 26 ≤ ((d2_cdfHiFun 8 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 26 : ℚ) : ℝ) ≤ d2_realMass 8 26 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_26.2
  · rw [d2_cdfLoFun8_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 27)`: both transports at once. -/
theorem d2_cdf_transport_8_27 :
    d2_realMass 8 27 ≤ ((d2_cdfHiFun 8 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 27 : ℚ) : ℝ) ≤ d2_realMass 8 27 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_27.2
  · rw [d2_cdfLoFun8_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 28)`: both transports at once. -/
theorem d2_cdf_transport_8_28 :
    d2_realMass 8 28 ≤ ((d2_cdfHiFun 8 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 28 : ℚ) : ℝ) ≤ d2_realMass 8 28 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_28.2
  · rw [d2_cdfLoFun8_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 29)`: both transports at once. -/
theorem d2_cdf_transport_8_29 :
    d2_realMass 8 29 ≤ ((d2_cdfHiFun 8 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 29 : ℚ) : ℝ) ≤ d2_realMass 8 29 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_29.2
  · rw [d2_cdfLoFun8_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 30)`: both transports at once. -/
theorem d2_cdf_transport_8_30 :
    d2_realMass 8 30 ≤ ((d2_cdfHiFun 8 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 30 : ℚ) : ℝ) ≤ d2_realMass 8 30 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_30.2
  · rw [d2_cdfLoFun8_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 31)`: both transports at once. -/
theorem d2_cdf_transport_8_31 :
    d2_realMass 8 31 ≤ ((d2_cdfHiFun 8 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 31 : ℚ) : ℝ) ≤ d2_realMass 8 31 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_31.2
  · rw [d2_cdfLoFun8_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 32)`: both transports at once. -/
theorem d2_cdf_transport_8_32 :
    d2_realMass 8 32 ≤ ((d2_cdfHiFun 8 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 32 : ℚ) : ℝ) ≤ d2_realMass 8 32 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_32.2
  · rw [d2_cdfLoFun8_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 33)`: both transports at once. -/
theorem d2_cdf_transport_8_33 :
    d2_realMass 8 33 ≤ ((d2_cdfHiFun 8 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 33 : ℚ) : ℝ) ≤ d2_realMass 8 33 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_33.2
  · rw [d2_cdfLoFun8_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 34)`: both transports at once. -/
theorem d2_cdf_transport_8_34 :
    d2_realMass 8 34 ≤ ((d2_cdfHiFun 8 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 34 : ℚ) : ℝ) ≤ d2_realMass 8 34 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_34.2
  · rw [d2_cdfLoFun8_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 35)`: both transports at once. -/
theorem d2_cdf_transport_8_35 :
    d2_realMass 8 35 ≤ ((d2_cdfHiFun 8 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 35 : ℚ) : ℝ) ≤ d2_realMass 8 35 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_35.2
  · rw [d2_cdfLoFun8_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 36)`: both transports at once. -/
theorem d2_cdf_transport_8_36 :
    d2_realMass 8 36 ≤ ((d2_cdfHiFun 8 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 36 : ℚ) : ℝ) ≤ d2_realMass 8 36 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_36.2
  · rw [d2_cdfLoFun8_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 37)`: both transports at once. -/
theorem d2_cdf_transport_8_37 :
    d2_realMass 8 37 ≤ ((d2_cdfHiFun 8 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 37 : ℚ) : ℝ) ≤ d2_realMass 8 37 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_37.2
  · rw [d2_cdfLoFun8_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 38)`: both transports at once. -/
theorem d2_cdf_transport_8_38 :
    d2_realMass 8 38 ≤ ((d2_cdfHiFun 8 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 38 : ℚ) : ℝ) ≤ d2_realMass 8 38 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_38.2
  · rw [d2_cdfLoFun8_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 39)`: both transports at once. -/
theorem d2_cdf_transport_8_39 :
    d2_realMass 8 39 ≤ ((d2_cdfHiFun 8 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 39 : ℚ) : ℝ) ≤ d2_realMass 8 39 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_39.2
  · rw [d2_cdfLoFun8_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 40)`: both transports at once. -/
theorem d2_cdf_transport_8_40 :
    d2_realMass 8 40 ≤ ((d2_cdfHiFun 8 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 40 : ℚ) : ℝ) ≤ d2_realMass 8 40 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_40.2
  · rw [d2_cdfLoFun8_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 41)`: both transports at once. -/
theorem d2_cdf_transport_8_41 :
    d2_realMass 8 41 ≤ ((d2_cdfHiFun 8 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 41 : ℚ) : ℝ) ≤ d2_realMass 8 41 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_41.2
  · rw [d2_cdfLoFun8_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 42)`: both transports at once. -/
theorem d2_cdf_transport_8_42 :
    d2_realMass 8 42 ≤ ((d2_cdfHiFun 8 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 42 : ℚ) : ℝ) ≤ d2_realMass 8 42 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_42.2
  · rw [d2_cdfLoFun8_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 43)`: both transports at once. -/
theorem d2_cdf_transport_8_43 :
    d2_realMass 8 43 ≤ ((d2_cdfHiFun 8 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 43 : ℚ) : ℝ) ≤ d2_realMass 8 43 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_43.2
  · rw [d2_cdfLoFun8_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 44)`: both transports at once. -/
theorem d2_cdf_transport_8_44 :
    d2_realMass 8 44 ≤ ((d2_cdfHiFun 8 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 44 : ℚ) : ℝ) ≤ d2_realMass 8 44 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_44.2
  · rw [d2_cdfLoFun8_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 45)`: both transports at once. -/
theorem d2_cdf_transport_8_45 :
    d2_realMass 8 45 ≤ ((d2_cdfHiFun 8 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 45 : ℚ) : ℝ) ≤ d2_realMass 8 45 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_45.2
  · rw [d2_cdfLoFun8_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 46)`: both transports at once. -/
theorem d2_cdf_transport_8_46 :
    d2_realMass 8 46 ≤ ((d2_cdfHiFun 8 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 46 : ℚ) : ℝ) ≤ d2_realMass 8 46 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_46.2
  · rw [d2_cdfLoFun8_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 47)`: both transports at once. -/
theorem d2_cdf_transport_8_47 :
    d2_realMass 8 47 ≤ ((d2_cdfHiFun 8 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 47 : ℚ) : ℝ) ≤ d2_realMass 8 47 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_47.2
  · rw [d2_cdfLoFun8_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 48)`: both transports at once. -/
theorem d2_cdf_transport_8_48 :
    d2_realMass 8 48 ≤ ((d2_cdfHiFun 8 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 48 : ℚ) : ℝ) ≤ d2_realMass 8 48 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_48.2
  · rw [d2_cdfLoFun8_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 49)`: both transports at once. -/
theorem d2_cdf_transport_8_49 :
    d2_realMass 8 49 ≤ ((d2_cdfHiFun 8 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 49 : ℚ) : ℝ) ≤ d2_realMass 8 49 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_49.2
  · rw [d2_cdfLoFun8_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 50)`: both transports at once. -/
theorem d2_cdf_transport_8_50 :
    d2_realMass 8 50 ≤ ((d2_cdfHiFun 8 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 50 : ℚ) : ℝ) ≤ d2_realMass 8 50 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_50.2
  · rw [d2_cdfLoFun8_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 51)`: both transports at once. -/
theorem d2_cdf_transport_8_51 :
    d2_realMass 8 51 ≤ ((d2_cdfHiFun 8 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 51 : ℚ) : ℝ) ≤ d2_realMass 8 51 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_51.2
  · rw [d2_cdfLoFun8_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 52)`: both transports at once. -/
theorem d2_cdf_transport_8_52 :
    d2_realMass 8 52 ≤ ((d2_cdfHiFun 8 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 52 : ℚ) : ℝ) ≤ d2_realMass 8 52 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_52.2
  · rw [d2_cdfLoFun8_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 53)`: both transports at once. -/
theorem d2_cdf_transport_8_53 :
    d2_realMass 8 53 ≤ ((d2_cdfHiFun 8 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 53 : ℚ) : ℝ) ≤ d2_realMass 8 53 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_53.2
  · rw [d2_cdfLoFun8_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 54)`: both transports at once. -/
theorem d2_cdf_transport_8_54 :
    d2_realMass 8 54 ≤ ((d2_cdfHiFun 8 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 54 : ℚ) : ℝ) ≤ d2_realMass 8 54 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_54.2
  · rw [d2_cdfLoFun8_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 55)`: both transports at once. -/
theorem d2_cdf_transport_8_55 :
    d2_realMass 8 55 ≤ ((d2_cdfHiFun 8 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 55 : ℚ) : ℝ) ≤ d2_realMass 8 55 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_55.2
  · rw [d2_cdfLoFun8_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 56)`: both transports at once. -/
theorem d2_cdf_transport_8_56 :
    d2_realMass 8 56 ≤ ((d2_cdfHiFun 8 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 56 : ℚ) : ℝ) ≤ d2_realMass 8 56 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_56.2
  · rw [d2_cdfLoFun8_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 57)`: both transports at once. -/
theorem d2_cdf_transport_8_57 :
    d2_realMass 8 57 ≤ ((d2_cdfHiFun 8 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 57 : ℚ) : ℝ) ≤ d2_realMass 8 57 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_57.2
  · rw [d2_cdfLoFun8_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 58)`: both transports at once. -/
theorem d2_cdf_transport_8_58 :
    d2_realMass 8 58 ≤ ((d2_cdfHiFun 8 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 58 : ℚ) : ℝ) ≤ d2_realMass 8 58 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_58.2
  · rw [d2_cdfLoFun8_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 59)`: both transports at once. -/
theorem d2_cdf_transport_8_59 :
    d2_realMass 8 59 ≤ ((d2_cdfHiFun 8 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 59 : ℚ) : ℝ) ≤ d2_realMass 8 59 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_59.2
  · rw [d2_cdfLoFun8_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 60)`: both transports at once. -/
theorem d2_cdf_transport_8_60 :
    d2_realMass 8 60 ≤ ((d2_cdfHiFun 8 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 60 : ℚ) : ℝ) ≤ d2_realMass 8 60 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_60.2
  · rw [d2_cdfLoFun8_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 61)`: both transports at once. -/
theorem d2_cdf_transport_8_61 :
    d2_realMass 8 61 ≤ ((d2_cdfHiFun 8 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 61 : ℚ) : ℝ) ≤ d2_realMass 8 61 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_61.2
  · rw [d2_cdfLoFun8_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 62)`: both transports at once. -/
theorem d2_cdf_transport_8_62 :
    d2_realMass 8 62 ≤ ((d2_cdfHiFun 8 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 62 : ℚ) : ℝ) ≤ d2_realMass 8 62 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_62.2
  · rw [d2_cdfLoFun8_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(8, 63)`: both transports at once. -/
theorem d2_cdf_transport_8_63 :
    d2_realMass 8 63 ≤ ((d2_cdfHiFun 8 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 8 63 : ℚ) : ℝ) ≤ d2_realMass 8 63 := by
  have hset : {z : ℝ | d2_thetaFun 8 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta8 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 8 = d2_theta8 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun8_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell8_63.2
  · rw [d2_cdfLoFun8_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table8CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table8CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell8_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 0)`: both transports at once. -/
theorem d2_cdf_transport_9_0 :
    d2_realMass 9 0 ≤ ((d2_cdfHiFun 9 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 0 : ℚ) : ℝ) ≤ d2_realMass 9 0 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_0.2
  · rw [d2_cdfLoFun9_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 1)`: both transports at once. -/
theorem d2_cdf_transport_9_1 :
    d2_realMass 9 1 ≤ ((d2_cdfHiFun 9 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 1 : ℚ) : ℝ) ≤ d2_realMass 9 1 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_1.2
  · rw [d2_cdfLoFun9_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 2)`: both transports at once. -/
theorem d2_cdf_transport_9_2 :
    d2_realMass 9 2 ≤ ((d2_cdfHiFun 9 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 2 : ℚ) : ℝ) ≤ d2_realMass 9 2 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_2.2
  · rw [d2_cdfLoFun9_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 3)`: both transports at once. -/
theorem d2_cdf_transport_9_3 :
    d2_realMass 9 3 ≤ ((d2_cdfHiFun 9 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 3 : ℚ) : ℝ) ≤ d2_realMass 9 3 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_3.2
  · rw [d2_cdfLoFun9_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 4)`: both transports at once. -/
theorem d2_cdf_transport_9_4 :
    d2_realMass 9 4 ≤ ((d2_cdfHiFun 9 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 4 : ℚ) : ℝ) ≤ d2_realMass 9 4 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_4.2
  · rw [d2_cdfLoFun9_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 5)`: both transports at once. -/
theorem d2_cdf_transport_9_5 :
    d2_realMass 9 5 ≤ ((d2_cdfHiFun 9 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 5 : ℚ) : ℝ) ≤ d2_realMass 9 5 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_5.2
  · rw [d2_cdfLoFun9_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 6)`: both transports at once. -/
theorem d2_cdf_transport_9_6 :
    d2_realMass 9 6 ≤ ((d2_cdfHiFun 9 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 6 : ℚ) : ℝ) ≤ d2_realMass 9 6 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_6.2
  · rw [d2_cdfLoFun9_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 7)`: both transports at once. -/
theorem d2_cdf_transport_9_7 :
    d2_realMass 9 7 ≤ ((d2_cdfHiFun 9 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 7 : ℚ) : ℝ) ≤ d2_realMass 9 7 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_7.2
  · rw [d2_cdfLoFun9_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 8)`: both transports at once. -/
theorem d2_cdf_transport_9_8 :
    d2_realMass 9 8 ≤ ((d2_cdfHiFun 9 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 8 : ℚ) : ℝ) ≤ d2_realMass 9 8 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_8.2
  · rw [d2_cdfLoFun9_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 9)`: both transports at once. -/
theorem d2_cdf_transport_9_9 :
    d2_realMass 9 9 ≤ ((d2_cdfHiFun 9 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 9 : ℚ) : ℝ) ≤ d2_realMass 9 9 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_9.2
  · rw [d2_cdfLoFun9_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 10)`: both transports at once. -/
theorem d2_cdf_transport_9_10 :
    d2_realMass 9 10 ≤ ((d2_cdfHiFun 9 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 10 : ℚ) : ℝ) ≤ d2_realMass 9 10 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_10.2
  · rw [d2_cdfLoFun9_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 11)`: both transports at once. -/
theorem d2_cdf_transport_9_11 :
    d2_realMass 9 11 ≤ ((d2_cdfHiFun 9 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 11 : ℚ) : ℝ) ≤ d2_realMass 9 11 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_11.2
  · rw [d2_cdfLoFun9_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 12)`: both transports at once. -/
theorem d2_cdf_transport_9_12 :
    d2_realMass 9 12 ≤ ((d2_cdfHiFun 9 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 12 : ℚ) : ℝ) ≤ d2_realMass 9 12 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_12.2
  · rw [d2_cdfLoFun9_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 13)`: both transports at once. -/
theorem d2_cdf_transport_9_13 :
    d2_realMass 9 13 ≤ ((d2_cdfHiFun 9 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 13 : ℚ) : ℝ) ≤ d2_realMass 9 13 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_13.2
  · rw [d2_cdfLoFun9_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 14)`: both transports at once. -/
theorem d2_cdf_transport_9_14 :
    d2_realMass 9 14 ≤ ((d2_cdfHiFun 9 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 14 : ℚ) : ℝ) ≤ d2_realMass 9 14 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_14.2
  · rw [d2_cdfLoFun9_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 15)`: both transports at once. -/
theorem d2_cdf_transport_9_15 :
    d2_realMass 9 15 ≤ ((d2_cdfHiFun 9 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 15 : ℚ) : ℝ) ≤ d2_realMass 9 15 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_15.2
  · rw [d2_cdfLoFun9_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 16)`: both transports at once. -/
theorem d2_cdf_transport_9_16 :
    d2_realMass 9 16 ≤ ((d2_cdfHiFun 9 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 16 : ℚ) : ℝ) ≤ d2_realMass 9 16 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_16.2
  · rw [d2_cdfLoFun9_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 17)`: both transports at once. -/
theorem d2_cdf_transport_9_17 :
    d2_realMass 9 17 ≤ ((d2_cdfHiFun 9 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 17 : ℚ) : ℝ) ≤ d2_realMass 9 17 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_17.2
  · rw [d2_cdfLoFun9_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 18)`: both transports at once. -/
theorem d2_cdf_transport_9_18 :
    d2_realMass 9 18 ≤ ((d2_cdfHiFun 9 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 18 : ℚ) : ℝ) ≤ d2_realMass 9 18 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_18.2
  · rw [d2_cdfLoFun9_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 19)`: both transports at once. -/
theorem d2_cdf_transport_9_19 :
    d2_realMass 9 19 ≤ ((d2_cdfHiFun 9 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 19 : ℚ) : ℝ) ≤ d2_realMass 9 19 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_19.2
  · rw [d2_cdfLoFun9_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 20)`: both transports at once. -/
theorem d2_cdf_transport_9_20 :
    d2_realMass 9 20 ≤ ((d2_cdfHiFun 9 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 20 : ℚ) : ℝ) ≤ d2_realMass 9 20 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_20.2
  · rw [d2_cdfLoFun9_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 21)`: both transports at once. -/
theorem d2_cdf_transport_9_21 :
    d2_realMass 9 21 ≤ ((d2_cdfHiFun 9 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 21 : ℚ) : ℝ) ≤ d2_realMass 9 21 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_21.2
  · rw [d2_cdfLoFun9_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 22)`: both transports at once. -/
theorem d2_cdf_transport_9_22 :
    d2_realMass 9 22 ≤ ((d2_cdfHiFun 9 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 22 : ℚ) : ℝ) ≤ d2_realMass 9 22 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_22.2
  · rw [d2_cdfLoFun9_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 23)`: both transports at once. -/
theorem d2_cdf_transport_9_23 :
    d2_realMass 9 23 ≤ ((d2_cdfHiFun 9 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 23 : ℚ) : ℝ) ≤ d2_realMass 9 23 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_23.2
  · rw [d2_cdfLoFun9_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 24)`: both transports at once. -/
theorem d2_cdf_transport_9_24 :
    d2_realMass 9 24 ≤ ((d2_cdfHiFun 9 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 24 : ℚ) : ℝ) ≤ d2_realMass 9 24 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_24.2
  · rw [d2_cdfLoFun9_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 25)`: both transports at once. -/
theorem d2_cdf_transport_9_25 :
    d2_realMass 9 25 ≤ ((d2_cdfHiFun 9 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 25 : ℚ) : ℝ) ≤ d2_realMass 9 25 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_25.2
  · rw [d2_cdfLoFun9_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 26)`: both transports at once. -/
theorem d2_cdf_transport_9_26 :
    d2_realMass 9 26 ≤ ((d2_cdfHiFun 9 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 26 : ℚ) : ℝ) ≤ d2_realMass 9 26 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_26.2
  · rw [d2_cdfLoFun9_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 27)`: both transports at once. -/
theorem d2_cdf_transport_9_27 :
    d2_realMass 9 27 ≤ ((d2_cdfHiFun 9 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 27 : ℚ) : ℝ) ≤ d2_realMass 9 27 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_27.2
  · rw [d2_cdfLoFun9_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 28)`: both transports at once. -/
theorem d2_cdf_transport_9_28 :
    d2_realMass 9 28 ≤ ((d2_cdfHiFun 9 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 28 : ℚ) : ℝ) ≤ d2_realMass 9 28 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_28.2
  · rw [d2_cdfLoFun9_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 29)`: both transports at once. -/
theorem d2_cdf_transport_9_29 :
    d2_realMass 9 29 ≤ ((d2_cdfHiFun 9 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 29 : ℚ) : ℝ) ≤ d2_realMass 9 29 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_29.2
  · rw [d2_cdfLoFun9_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 30)`: both transports at once. -/
theorem d2_cdf_transport_9_30 :
    d2_realMass 9 30 ≤ ((d2_cdfHiFun 9 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 30 : ℚ) : ℝ) ≤ d2_realMass 9 30 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_30.2
  · rw [d2_cdfLoFun9_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 31)`: both transports at once. -/
theorem d2_cdf_transport_9_31 :
    d2_realMass 9 31 ≤ ((d2_cdfHiFun 9 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 31 : ℚ) : ℝ) ≤ d2_realMass 9 31 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_31.2
  · rw [d2_cdfLoFun9_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 32)`: both transports at once. -/
theorem d2_cdf_transport_9_32 :
    d2_realMass 9 32 ≤ ((d2_cdfHiFun 9 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 32 : ℚ) : ℝ) ≤ d2_realMass 9 32 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_32.2
  · rw [d2_cdfLoFun9_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 33)`: both transports at once. -/
theorem d2_cdf_transport_9_33 :
    d2_realMass 9 33 ≤ ((d2_cdfHiFun 9 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 33 : ℚ) : ℝ) ≤ d2_realMass 9 33 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_33.2
  · rw [d2_cdfLoFun9_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 34)`: both transports at once. -/
theorem d2_cdf_transport_9_34 :
    d2_realMass 9 34 ≤ ((d2_cdfHiFun 9 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 34 : ℚ) : ℝ) ≤ d2_realMass 9 34 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_34.2
  · rw [d2_cdfLoFun9_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 35)`: both transports at once. -/
theorem d2_cdf_transport_9_35 :
    d2_realMass 9 35 ≤ ((d2_cdfHiFun 9 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 35 : ℚ) : ℝ) ≤ d2_realMass 9 35 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_35.2
  · rw [d2_cdfLoFun9_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 36)`: both transports at once. -/
theorem d2_cdf_transport_9_36 :
    d2_realMass 9 36 ≤ ((d2_cdfHiFun 9 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 36 : ℚ) : ℝ) ≤ d2_realMass 9 36 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_36.2
  · rw [d2_cdfLoFun9_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 37)`: both transports at once. -/
theorem d2_cdf_transport_9_37 :
    d2_realMass 9 37 ≤ ((d2_cdfHiFun 9 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 37 : ℚ) : ℝ) ≤ d2_realMass 9 37 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_37.2
  · rw [d2_cdfLoFun9_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 38)`: both transports at once. -/
theorem d2_cdf_transport_9_38 :
    d2_realMass 9 38 ≤ ((d2_cdfHiFun 9 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 38 : ℚ) : ℝ) ≤ d2_realMass 9 38 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_38.2
  · rw [d2_cdfLoFun9_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 39)`: both transports at once. -/
theorem d2_cdf_transport_9_39 :
    d2_realMass 9 39 ≤ ((d2_cdfHiFun 9 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 39 : ℚ) : ℝ) ≤ d2_realMass 9 39 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_39.2
  · rw [d2_cdfLoFun9_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 40)`: both transports at once. -/
theorem d2_cdf_transport_9_40 :
    d2_realMass 9 40 ≤ ((d2_cdfHiFun 9 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 40 : ℚ) : ℝ) ≤ d2_realMass 9 40 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_40.2
  · rw [d2_cdfLoFun9_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 41)`: both transports at once. -/
theorem d2_cdf_transport_9_41 :
    d2_realMass 9 41 ≤ ((d2_cdfHiFun 9 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 41 : ℚ) : ℝ) ≤ d2_realMass 9 41 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_41.2
  · rw [d2_cdfLoFun9_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 42)`: both transports at once. -/
theorem d2_cdf_transport_9_42 :
    d2_realMass 9 42 ≤ ((d2_cdfHiFun 9 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 42 : ℚ) : ℝ) ≤ d2_realMass 9 42 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_42.2
  · rw [d2_cdfLoFun9_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 43)`: both transports at once. -/
theorem d2_cdf_transport_9_43 :
    d2_realMass 9 43 ≤ ((d2_cdfHiFun 9 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 43 : ℚ) : ℝ) ≤ d2_realMass 9 43 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_43.2
  · rw [d2_cdfLoFun9_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 44)`: both transports at once. -/
theorem d2_cdf_transport_9_44 :
    d2_realMass 9 44 ≤ ((d2_cdfHiFun 9 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 44 : ℚ) : ℝ) ≤ d2_realMass 9 44 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_44.2
  · rw [d2_cdfLoFun9_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 45)`: both transports at once. -/
theorem d2_cdf_transport_9_45 :
    d2_realMass 9 45 ≤ ((d2_cdfHiFun 9 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 45 : ℚ) : ℝ) ≤ d2_realMass 9 45 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_45.2
  · rw [d2_cdfLoFun9_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 46)`: both transports at once. -/
theorem d2_cdf_transport_9_46 :
    d2_realMass 9 46 ≤ ((d2_cdfHiFun 9 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 46 : ℚ) : ℝ) ≤ d2_realMass 9 46 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_46.2
  · rw [d2_cdfLoFun9_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 47)`: both transports at once. -/
theorem d2_cdf_transport_9_47 :
    d2_realMass 9 47 ≤ ((d2_cdfHiFun 9 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 47 : ℚ) : ℝ) ≤ d2_realMass 9 47 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_47.2
  · rw [d2_cdfLoFun9_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 48)`: both transports at once. -/
theorem d2_cdf_transport_9_48 :
    d2_realMass 9 48 ≤ ((d2_cdfHiFun 9 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 48 : ℚ) : ℝ) ≤ d2_realMass 9 48 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_48.2
  · rw [d2_cdfLoFun9_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 49)`: both transports at once. -/
theorem d2_cdf_transport_9_49 :
    d2_realMass 9 49 ≤ ((d2_cdfHiFun 9 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 49 : ℚ) : ℝ) ≤ d2_realMass 9 49 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_49.2
  · rw [d2_cdfLoFun9_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 50)`: both transports at once. -/
theorem d2_cdf_transport_9_50 :
    d2_realMass 9 50 ≤ ((d2_cdfHiFun 9 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 50 : ℚ) : ℝ) ≤ d2_realMass 9 50 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_50.2
  · rw [d2_cdfLoFun9_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 51)`: both transports at once. -/
theorem d2_cdf_transport_9_51 :
    d2_realMass 9 51 ≤ ((d2_cdfHiFun 9 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 51 : ℚ) : ℝ) ≤ d2_realMass 9 51 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_51.2
  · rw [d2_cdfLoFun9_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 52)`: both transports at once. -/
theorem d2_cdf_transport_9_52 :
    d2_realMass 9 52 ≤ ((d2_cdfHiFun 9 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 52 : ℚ) : ℝ) ≤ d2_realMass 9 52 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_52.2
  · rw [d2_cdfLoFun9_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 53)`: both transports at once. -/
theorem d2_cdf_transport_9_53 :
    d2_realMass 9 53 ≤ ((d2_cdfHiFun 9 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 53 : ℚ) : ℝ) ≤ d2_realMass 9 53 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_53.2
  · rw [d2_cdfLoFun9_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 54)`: both transports at once. -/
theorem d2_cdf_transport_9_54 :
    d2_realMass 9 54 ≤ ((d2_cdfHiFun 9 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 54 : ℚ) : ℝ) ≤ d2_realMass 9 54 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_54.2
  · rw [d2_cdfLoFun9_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 55)`: both transports at once. -/
theorem d2_cdf_transport_9_55 :
    d2_realMass 9 55 ≤ ((d2_cdfHiFun 9 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 55 : ℚ) : ℝ) ≤ d2_realMass 9 55 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_55.2
  · rw [d2_cdfLoFun9_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 56)`: both transports at once. -/
theorem d2_cdf_transport_9_56 :
    d2_realMass 9 56 ≤ ((d2_cdfHiFun 9 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 56 : ℚ) : ℝ) ≤ d2_realMass 9 56 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_56.2
  · rw [d2_cdfLoFun9_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 57)`: both transports at once. -/
theorem d2_cdf_transport_9_57 :
    d2_realMass 9 57 ≤ ((d2_cdfHiFun 9 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 57 : ℚ) : ℝ) ≤ d2_realMass 9 57 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_57.2
  · rw [d2_cdfLoFun9_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 58)`: both transports at once. -/
theorem d2_cdf_transport_9_58 :
    d2_realMass 9 58 ≤ ((d2_cdfHiFun 9 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 58 : ℚ) : ℝ) ≤ d2_realMass 9 58 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_58.2
  · rw [d2_cdfLoFun9_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 59)`: both transports at once. -/
theorem d2_cdf_transport_9_59 :
    d2_realMass 9 59 ≤ ((d2_cdfHiFun 9 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 59 : ℚ) : ℝ) ≤ d2_realMass 9 59 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_59.2
  · rw [d2_cdfLoFun9_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 60)`: both transports at once. -/
theorem d2_cdf_transport_9_60 :
    d2_realMass 9 60 ≤ ((d2_cdfHiFun 9 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 60 : ℚ) : ℝ) ≤ d2_realMass 9 60 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_60.2
  · rw [d2_cdfLoFun9_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 61)`: both transports at once. -/
theorem d2_cdf_transport_9_61 :
    d2_realMass 9 61 ≤ ((d2_cdfHiFun 9 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 61 : ℚ) : ℝ) ≤ d2_realMass 9 61 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_61.2
  · rw [d2_cdfLoFun9_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 62)`: both transports at once. -/
theorem d2_cdf_transport_9_62 :
    d2_realMass 9 62 ≤ ((d2_cdfHiFun 9 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 62 : ℚ) : ℝ) ≤ d2_realMass 9 62 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_62.2
  · rw [d2_cdfLoFun9_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(9, 63)`: both transports at once. -/
theorem d2_cdf_transport_9_63 :
    d2_realMass 9 63 ≤ ((d2_cdfHiFun 9 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 9 63 : ℚ) : ℝ) ≤ d2_realMass 9 63 := by
  have hset : {z : ℝ | d2_thetaFun 9 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta9 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 9 = d2_theta9 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun9_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell9_63.2
  · rw [d2_cdfLoFun9_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table9CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table9CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell9_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 0)`: both transports at once. -/
theorem d2_cdf_transport_10_0 :
    d2_realMass 10 0 ≤ ((d2_cdfHiFun 10 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 0 : ℚ) : ℝ) ≤ d2_realMass 10 0 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_0.2
  · rw [d2_cdfLoFun10_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 1)`: both transports at once. -/
theorem d2_cdf_transport_10_1 :
    d2_realMass 10 1 ≤ ((d2_cdfHiFun 10 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 1 : ℚ) : ℝ) ≤ d2_realMass 10 1 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_1.2
  · rw [d2_cdfLoFun10_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 2)`: both transports at once. -/
theorem d2_cdf_transport_10_2 :
    d2_realMass 10 2 ≤ ((d2_cdfHiFun 10 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 2 : ℚ) : ℝ) ≤ d2_realMass 10 2 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_2.2
  · rw [d2_cdfLoFun10_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 3)`: both transports at once. -/
theorem d2_cdf_transport_10_3 :
    d2_realMass 10 3 ≤ ((d2_cdfHiFun 10 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 3 : ℚ) : ℝ) ≤ d2_realMass 10 3 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_3.2
  · rw [d2_cdfLoFun10_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 4)`: both transports at once. -/
theorem d2_cdf_transport_10_4 :
    d2_realMass 10 4 ≤ ((d2_cdfHiFun 10 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 4 : ℚ) : ℝ) ≤ d2_realMass 10 4 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_4.2
  · rw [d2_cdfLoFun10_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 5)`: both transports at once. -/
theorem d2_cdf_transport_10_5 :
    d2_realMass 10 5 ≤ ((d2_cdfHiFun 10 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 5 : ℚ) : ℝ) ≤ d2_realMass 10 5 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_5.2
  · rw [d2_cdfLoFun10_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 6)`: both transports at once. -/
theorem d2_cdf_transport_10_6 :
    d2_realMass 10 6 ≤ ((d2_cdfHiFun 10 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 6 : ℚ) : ℝ) ≤ d2_realMass 10 6 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_6.2
  · rw [d2_cdfLoFun10_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 7)`: both transports at once. -/
theorem d2_cdf_transport_10_7 :
    d2_realMass 10 7 ≤ ((d2_cdfHiFun 10 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 7 : ℚ) : ℝ) ≤ d2_realMass 10 7 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_7.2
  · rw [d2_cdfLoFun10_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 8)`: both transports at once. -/
theorem d2_cdf_transport_10_8 :
    d2_realMass 10 8 ≤ ((d2_cdfHiFun 10 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 8 : ℚ) : ℝ) ≤ d2_realMass 10 8 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_8.2
  · rw [d2_cdfLoFun10_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 9)`: both transports at once. -/
theorem d2_cdf_transport_10_9 :
    d2_realMass 10 9 ≤ ((d2_cdfHiFun 10 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 9 : ℚ) : ℝ) ≤ d2_realMass 10 9 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_9.2
  · rw [d2_cdfLoFun10_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 10)`: both transports at once. -/
theorem d2_cdf_transport_10_10 :
    d2_realMass 10 10 ≤ ((d2_cdfHiFun 10 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 10 : ℚ) : ℝ) ≤ d2_realMass 10 10 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_10.2
  · rw [d2_cdfLoFun10_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 11)`: both transports at once. -/
theorem d2_cdf_transport_10_11 :
    d2_realMass 10 11 ≤ ((d2_cdfHiFun 10 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 11 : ℚ) : ℝ) ≤ d2_realMass 10 11 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_11.2
  · rw [d2_cdfLoFun10_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 12)`: both transports at once. -/
theorem d2_cdf_transport_10_12 :
    d2_realMass 10 12 ≤ ((d2_cdfHiFun 10 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 12 : ℚ) : ℝ) ≤ d2_realMass 10 12 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_12.2
  · rw [d2_cdfLoFun10_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 13)`: both transports at once. -/
theorem d2_cdf_transport_10_13 :
    d2_realMass 10 13 ≤ ((d2_cdfHiFun 10 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 13 : ℚ) : ℝ) ≤ d2_realMass 10 13 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_13.2
  · rw [d2_cdfLoFun10_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 14)`: both transports at once. -/
theorem d2_cdf_transport_10_14 :
    d2_realMass 10 14 ≤ ((d2_cdfHiFun 10 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 14 : ℚ) : ℝ) ≤ d2_realMass 10 14 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_14.2
  · rw [d2_cdfLoFun10_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 15)`: both transports at once. -/
theorem d2_cdf_transport_10_15 :
    d2_realMass 10 15 ≤ ((d2_cdfHiFun 10 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 15 : ℚ) : ℝ) ≤ d2_realMass 10 15 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_15.2
  · rw [d2_cdfLoFun10_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 16)`: both transports at once. -/
theorem d2_cdf_transport_10_16 :
    d2_realMass 10 16 ≤ ((d2_cdfHiFun 10 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 16 : ℚ) : ℝ) ≤ d2_realMass 10 16 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_16.2
  · rw [d2_cdfLoFun10_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 17)`: both transports at once. -/
theorem d2_cdf_transport_10_17 :
    d2_realMass 10 17 ≤ ((d2_cdfHiFun 10 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 17 : ℚ) : ℝ) ≤ d2_realMass 10 17 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_17.2
  · rw [d2_cdfLoFun10_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 18)`: both transports at once. -/
theorem d2_cdf_transport_10_18 :
    d2_realMass 10 18 ≤ ((d2_cdfHiFun 10 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 18 : ℚ) : ℝ) ≤ d2_realMass 10 18 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_18.2
  · rw [d2_cdfLoFun10_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 19)`: both transports at once. -/
theorem d2_cdf_transport_10_19 :
    d2_realMass 10 19 ≤ ((d2_cdfHiFun 10 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 19 : ℚ) : ℝ) ≤ d2_realMass 10 19 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_19.2
  · rw [d2_cdfLoFun10_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 20)`: both transports at once. -/
theorem d2_cdf_transport_10_20 :
    d2_realMass 10 20 ≤ ((d2_cdfHiFun 10 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 20 : ℚ) : ℝ) ≤ d2_realMass 10 20 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_20.2
  · rw [d2_cdfLoFun10_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 21)`: both transports at once. -/
theorem d2_cdf_transport_10_21 :
    d2_realMass 10 21 ≤ ((d2_cdfHiFun 10 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 21 : ℚ) : ℝ) ≤ d2_realMass 10 21 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_21.2
  · rw [d2_cdfLoFun10_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 22)`: both transports at once. -/
theorem d2_cdf_transport_10_22 :
    d2_realMass 10 22 ≤ ((d2_cdfHiFun 10 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 22 : ℚ) : ℝ) ≤ d2_realMass 10 22 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_22.2
  · rw [d2_cdfLoFun10_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 23)`: both transports at once. -/
theorem d2_cdf_transport_10_23 :
    d2_realMass 10 23 ≤ ((d2_cdfHiFun 10 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 23 : ℚ) : ℝ) ≤ d2_realMass 10 23 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_23.2
  · rw [d2_cdfLoFun10_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 24)`: both transports at once. -/
theorem d2_cdf_transport_10_24 :
    d2_realMass 10 24 ≤ ((d2_cdfHiFun 10 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 24 : ℚ) : ℝ) ≤ d2_realMass 10 24 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_24.2
  · rw [d2_cdfLoFun10_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 25)`: both transports at once. -/
theorem d2_cdf_transport_10_25 :
    d2_realMass 10 25 ≤ ((d2_cdfHiFun 10 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 25 : ℚ) : ℝ) ≤ d2_realMass 10 25 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_25.2
  · rw [d2_cdfLoFun10_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 26)`: both transports at once. -/
theorem d2_cdf_transport_10_26 :
    d2_realMass 10 26 ≤ ((d2_cdfHiFun 10 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 26 : ℚ) : ℝ) ≤ d2_realMass 10 26 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_26.2
  · rw [d2_cdfLoFun10_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 27)`: both transports at once. -/
theorem d2_cdf_transport_10_27 :
    d2_realMass 10 27 ≤ ((d2_cdfHiFun 10 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 27 : ℚ) : ℝ) ≤ d2_realMass 10 27 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_27.2
  · rw [d2_cdfLoFun10_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 28)`: both transports at once. -/
theorem d2_cdf_transport_10_28 :
    d2_realMass 10 28 ≤ ((d2_cdfHiFun 10 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 28 : ℚ) : ℝ) ≤ d2_realMass 10 28 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_28.2
  · rw [d2_cdfLoFun10_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 29)`: both transports at once. -/
theorem d2_cdf_transport_10_29 :
    d2_realMass 10 29 ≤ ((d2_cdfHiFun 10 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 29 : ℚ) : ℝ) ≤ d2_realMass 10 29 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_29.2
  · rw [d2_cdfLoFun10_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 30)`: both transports at once. -/
theorem d2_cdf_transport_10_30 :
    d2_realMass 10 30 ≤ ((d2_cdfHiFun 10 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 30 : ℚ) : ℝ) ≤ d2_realMass 10 30 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_30.2
  · rw [d2_cdfLoFun10_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 31)`: both transports at once. -/
theorem d2_cdf_transport_10_31 :
    d2_realMass 10 31 ≤ ((d2_cdfHiFun 10 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 31 : ℚ) : ℝ) ≤ d2_realMass 10 31 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_31.2
  · rw [d2_cdfLoFun10_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 32)`: both transports at once. -/
theorem d2_cdf_transport_10_32 :
    d2_realMass 10 32 ≤ ((d2_cdfHiFun 10 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 32 : ℚ) : ℝ) ≤ d2_realMass 10 32 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_32.2
  · rw [d2_cdfLoFun10_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 33)`: both transports at once. -/
theorem d2_cdf_transport_10_33 :
    d2_realMass 10 33 ≤ ((d2_cdfHiFun 10 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 33 : ℚ) : ℝ) ≤ d2_realMass 10 33 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_33.2
  · rw [d2_cdfLoFun10_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 34)`: both transports at once. -/
theorem d2_cdf_transport_10_34 :
    d2_realMass 10 34 ≤ ((d2_cdfHiFun 10 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 34 : ℚ) : ℝ) ≤ d2_realMass 10 34 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_34.2
  · rw [d2_cdfLoFun10_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 35)`: both transports at once. -/
theorem d2_cdf_transport_10_35 :
    d2_realMass 10 35 ≤ ((d2_cdfHiFun 10 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 35 : ℚ) : ℝ) ≤ d2_realMass 10 35 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_35.2
  · rw [d2_cdfLoFun10_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 36)`: both transports at once. -/
theorem d2_cdf_transport_10_36 :
    d2_realMass 10 36 ≤ ((d2_cdfHiFun 10 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 36 : ℚ) : ℝ) ≤ d2_realMass 10 36 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_36.2
  · rw [d2_cdfLoFun10_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 37)`: both transports at once. -/
theorem d2_cdf_transport_10_37 :
    d2_realMass 10 37 ≤ ((d2_cdfHiFun 10 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 37 : ℚ) : ℝ) ≤ d2_realMass 10 37 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_37.2
  · rw [d2_cdfLoFun10_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 38)`: both transports at once. -/
theorem d2_cdf_transport_10_38 :
    d2_realMass 10 38 ≤ ((d2_cdfHiFun 10 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 38 : ℚ) : ℝ) ≤ d2_realMass 10 38 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_38.2
  · rw [d2_cdfLoFun10_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 39)`: both transports at once. -/
theorem d2_cdf_transport_10_39 :
    d2_realMass 10 39 ≤ ((d2_cdfHiFun 10 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 39 : ℚ) : ℝ) ≤ d2_realMass 10 39 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_39.2
  · rw [d2_cdfLoFun10_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 40)`: both transports at once. -/
theorem d2_cdf_transport_10_40 :
    d2_realMass 10 40 ≤ ((d2_cdfHiFun 10 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 40 : ℚ) : ℝ) ≤ d2_realMass 10 40 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_40.2
  · rw [d2_cdfLoFun10_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 41)`: both transports at once. -/
theorem d2_cdf_transport_10_41 :
    d2_realMass 10 41 ≤ ((d2_cdfHiFun 10 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 41 : ℚ) : ℝ) ≤ d2_realMass 10 41 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_41.2
  · rw [d2_cdfLoFun10_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 42)`: both transports at once. -/
theorem d2_cdf_transport_10_42 :
    d2_realMass 10 42 ≤ ((d2_cdfHiFun 10 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 42 : ℚ) : ℝ) ≤ d2_realMass 10 42 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_42.2
  · rw [d2_cdfLoFun10_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 43)`: both transports at once. -/
theorem d2_cdf_transport_10_43 :
    d2_realMass 10 43 ≤ ((d2_cdfHiFun 10 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 43 : ℚ) : ℝ) ≤ d2_realMass 10 43 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_43.2
  · rw [d2_cdfLoFun10_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 44)`: both transports at once. -/
theorem d2_cdf_transport_10_44 :
    d2_realMass 10 44 ≤ ((d2_cdfHiFun 10 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 44 : ℚ) : ℝ) ≤ d2_realMass 10 44 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_44.2
  · rw [d2_cdfLoFun10_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 45)`: both transports at once. -/
theorem d2_cdf_transport_10_45 :
    d2_realMass 10 45 ≤ ((d2_cdfHiFun 10 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 45 : ℚ) : ℝ) ≤ d2_realMass 10 45 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_45.2
  · rw [d2_cdfLoFun10_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 46)`: both transports at once. -/
theorem d2_cdf_transport_10_46 :
    d2_realMass 10 46 ≤ ((d2_cdfHiFun 10 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 46 : ℚ) : ℝ) ≤ d2_realMass 10 46 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_46.2
  · rw [d2_cdfLoFun10_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 47)`: both transports at once. -/
theorem d2_cdf_transport_10_47 :
    d2_realMass 10 47 ≤ ((d2_cdfHiFun 10 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 47 : ℚ) : ℝ) ≤ d2_realMass 10 47 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_47.2
  · rw [d2_cdfLoFun10_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 48)`: both transports at once. -/
theorem d2_cdf_transport_10_48 :
    d2_realMass 10 48 ≤ ((d2_cdfHiFun 10 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 48 : ℚ) : ℝ) ≤ d2_realMass 10 48 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_48.2
  · rw [d2_cdfLoFun10_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 49)`: both transports at once. -/
theorem d2_cdf_transport_10_49 :
    d2_realMass 10 49 ≤ ((d2_cdfHiFun 10 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 49 : ℚ) : ℝ) ≤ d2_realMass 10 49 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_49.2
  · rw [d2_cdfLoFun10_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 50)`: both transports at once. -/
theorem d2_cdf_transport_10_50 :
    d2_realMass 10 50 ≤ ((d2_cdfHiFun 10 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 50 : ℚ) : ℝ) ≤ d2_realMass 10 50 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_50.2
  · rw [d2_cdfLoFun10_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 51)`: both transports at once. -/
theorem d2_cdf_transport_10_51 :
    d2_realMass 10 51 ≤ ((d2_cdfHiFun 10 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 51 : ℚ) : ℝ) ≤ d2_realMass 10 51 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_51.2
  · rw [d2_cdfLoFun10_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 52)`: both transports at once. -/
theorem d2_cdf_transport_10_52 :
    d2_realMass 10 52 ≤ ((d2_cdfHiFun 10 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 52 : ℚ) : ℝ) ≤ d2_realMass 10 52 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_52.2
  · rw [d2_cdfLoFun10_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 53)`: both transports at once. -/
theorem d2_cdf_transport_10_53 :
    d2_realMass 10 53 ≤ ((d2_cdfHiFun 10 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 53 : ℚ) : ℝ) ≤ d2_realMass 10 53 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_53.2
  · rw [d2_cdfLoFun10_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 54)`: both transports at once. -/
theorem d2_cdf_transport_10_54 :
    d2_realMass 10 54 ≤ ((d2_cdfHiFun 10 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 54 : ℚ) : ℝ) ≤ d2_realMass 10 54 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_54.2
  · rw [d2_cdfLoFun10_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 55)`: both transports at once. -/
theorem d2_cdf_transport_10_55 :
    d2_realMass 10 55 ≤ ((d2_cdfHiFun 10 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 55 : ℚ) : ℝ) ≤ d2_realMass 10 55 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_55.2
  · rw [d2_cdfLoFun10_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 56)`: both transports at once. -/
theorem d2_cdf_transport_10_56 :
    d2_realMass 10 56 ≤ ((d2_cdfHiFun 10 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 56 : ℚ) : ℝ) ≤ d2_realMass 10 56 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_56.2
  · rw [d2_cdfLoFun10_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 57)`: both transports at once. -/
theorem d2_cdf_transport_10_57 :
    d2_realMass 10 57 ≤ ((d2_cdfHiFun 10 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 57 : ℚ) : ℝ) ≤ d2_realMass 10 57 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_57.2
  · rw [d2_cdfLoFun10_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 58)`: both transports at once. -/
theorem d2_cdf_transport_10_58 :
    d2_realMass 10 58 ≤ ((d2_cdfHiFun 10 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 58 : ℚ) : ℝ) ≤ d2_realMass 10 58 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_58.2
  · rw [d2_cdfLoFun10_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 59)`: both transports at once. -/
theorem d2_cdf_transport_10_59 :
    d2_realMass 10 59 ≤ ((d2_cdfHiFun 10 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 59 : ℚ) : ℝ) ≤ d2_realMass 10 59 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_59.2
  · rw [d2_cdfLoFun10_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 60)`: both transports at once. -/
theorem d2_cdf_transport_10_60 :
    d2_realMass 10 60 ≤ ((d2_cdfHiFun 10 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 60 : ℚ) : ℝ) ≤ d2_realMass 10 60 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_60.2
  · rw [d2_cdfLoFun10_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 61)`: both transports at once. -/
theorem d2_cdf_transport_10_61 :
    d2_realMass 10 61 ≤ ((d2_cdfHiFun 10 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 61 : ℚ) : ℝ) ≤ d2_realMass 10 61 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_61.2
  · rw [d2_cdfLoFun10_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 62)`: both transports at once. -/
theorem d2_cdf_transport_10_62 :
    d2_realMass 10 62 ≤ ((d2_cdfHiFun 10 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 62 : ℚ) : ℝ) ≤ d2_realMass 10 62 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_62.2
  · rw [d2_cdfLoFun10_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(10, 63)`: both transports at once. -/
theorem d2_cdf_transport_10_63 :
    d2_realMass 10 63 ≤ ((d2_cdfHiFun 10 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 10 63 : ℚ) : ℝ) ≤ d2_realMass 10 63 := by
  have hset : {z : ℝ | d2_thetaFun 10 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta10 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 10 = d2_theta10 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun10_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell10_63.2
  · rw [d2_cdfLoFun10_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table10CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table10CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell10_63.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 0)`: both transports at once. -/
theorem d2_cdf_transport_11_0 :
    d2_realMass 11 0 ≤ ((d2_cdfHiFun 11 0 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 0 : ℚ) : ℝ) ≤ d2_realMass 11 0 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((0 : ℕ) : ℝ) * (3/4)) ((((0 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 0 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_0.2
  · rw [d2_cdfLoFun11_of_lt 0 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 0 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_0.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 1)`: both transports at once. -/
theorem d2_cdf_transport_11_1 :
    d2_realMass 11 1 ≤ ((d2_cdfHiFun 11 1 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 1 : ℚ) : ℝ) ≤ d2_realMass 11 1 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((1 : ℕ) : ℝ) * (3/4)) ((((1 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 1 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_1.2
  · rw [d2_cdfLoFun11_of_lt 1 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 1 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_1.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 2)`: both transports at once. -/
theorem d2_cdf_transport_11_2 :
    d2_realMass 11 2 ≤ ((d2_cdfHiFun 11 2 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 2 : ℚ) : ℝ) ≤ d2_realMass 11 2 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((2 : ℕ) : ℝ) * (3/4)) ((((2 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 2 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_2.2
  · rw [d2_cdfLoFun11_of_lt 2 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 2 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_2.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 3)`: both transports at once. -/
theorem d2_cdf_transport_11_3 :
    d2_realMass 11 3 ≤ ((d2_cdfHiFun 11 3 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 3 : ℚ) : ℝ) ≤ d2_realMass 11 3 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((3 : ℕ) : ℝ) * (3/4)) ((((3 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 3 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_3.2
  · rw [d2_cdfLoFun11_of_lt 3 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 3 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_3.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 4)`: both transports at once. -/
theorem d2_cdf_transport_11_4 :
    d2_realMass 11 4 ≤ ((d2_cdfHiFun 11 4 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 4 : ℚ) : ℝ) ≤ d2_realMass 11 4 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((4 : ℕ) : ℝ) * (3/4)) ((((4 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 4 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_4.2
  · rw [d2_cdfLoFun11_of_lt 4 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 4 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_4.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 5)`: both transports at once. -/
theorem d2_cdf_transport_11_5 :
    d2_realMass 11 5 ≤ ((d2_cdfHiFun 11 5 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 5 : ℚ) : ℝ) ≤ d2_realMass 11 5 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((5 : ℕ) : ℝ) * (3/4)) ((((5 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 5 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_5.2
  · rw [d2_cdfLoFun11_of_lt 5 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 5 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_5.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 6)`: both transports at once. -/
theorem d2_cdf_transport_11_6 :
    d2_realMass 11 6 ≤ ((d2_cdfHiFun 11 6 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 6 : ℚ) : ℝ) ≤ d2_realMass 11 6 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((6 : ℕ) : ℝ) * (3/4)) ((((6 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 6 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_6.2
  · rw [d2_cdfLoFun11_of_lt 6 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 6 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_6.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 7)`: both transports at once. -/
theorem d2_cdf_transport_11_7 :
    d2_realMass 11 7 ≤ ((d2_cdfHiFun 11 7 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 7 : ℚ) : ℝ) ≤ d2_realMass 11 7 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((7 : ℕ) : ℝ) * (3/4)) ((((7 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 7 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_7.2
  · rw [d2_cdfLoFun11_of_lt 7 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 7 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_7.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 8)`: both transports at once. -/
theorem d2_cdf_transport_11_8 :
    d2_realMass 11 8 ≤ ((d2_cdfHiFun 11 8 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 8 : ℚ) : ℝ) ≤ d2_realMass 11 8 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((8 : ℕ) : ℝ) * (3/4)) ((((8 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 8 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_8.2
  · rw [d2_cdfLoFun11_of_lt 8 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 8 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_8.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 9)`: both transports at once. -/
theorem d2_cdf_transport_11_9 :
    d2_realMass 11 9 ≤ ((d2_cdfHiFun 11 9 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 9 : ℚ) : ℝ) ≤ d2_realMass 11 9 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((9 : ℕ) : ℝ) * (3/4)) ((((9 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 9 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_9.2
  · rw [d2_cdfLoFun11_of_lt 9 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 9 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_9.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 10)`: both transports at once. -/
theorem d2_cdf_transport_11_10 :
    d2_realMass 11 10 ≤ ((d2_cdfHiFun 11 10 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 10 : ℚ) : ℝ) ≤ d2_realMass 11 10 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((10 : ℕ) : ℝ) * (3/4)) ((((10 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 10 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_10.2
  · rw [d2_cdfLoFun11_of_lt 10 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 10 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_10.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 11)`: both transports at once. -/
theorem d2_cdf_transport_11_11 :
    d2_realMass 11 11 ≤ ((d2_cdfHiFun 11 11 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 11 : ℚ) : ℝ) ≤ d2_realMass 11 11 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((11 : ℕ) : ℝ) * (3/4)) ((((11 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 11 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_11.2
  · rw [d2_cdfLoFun11_of_lt 11 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 11 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_11.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 12)`: both transports at once. -/
theorem d2_cdf_transport_11_12 :
    d2_realMass 11 12 ≤ ((d2_cdfHiFun 11 12 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 12 : ℚ) : ℝ) ≤ d2_realMass 11 12 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((12 : ℕ) : ℝ) * (3/4)) ((((12 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 12 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_12.2
  · rw [d2_cdfLoFun11_of_lt 12 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 12 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_12.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 13)`: both transports at once. -/
theorem d2_cdf_transport_11_13 :
    d2_realMass 11 13 ≤ ((d2_cdfHiFun 11 13 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 13 : ℚ) : ℝ) ≤ d2_realMass 11 13 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((13 : ℕ) : ℝ) * (3/4)) ((((13 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 13 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_13.2
  · rw [d2_cdfLoFun11_of_lt 13 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 13 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_13.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 14)`: both transports at once. -/
theorem d2_cdf_transport_11_14 :
    d2_realMass 11 14 ≤ ((d2_cdfHiFun 11 14 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 14 : ℚ) : ℝ) ≤ d2_realMass 11 14 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((14 : ℕ) : ℝ) * (3/4)) ((((14 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 14 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_14.2
  · rw [d2_cdfLoFun11_of_lt 14 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 14 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_14.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 15)`: both transports at once. -/
theorem d2_cdf_transport_11_15 :
    d2_realMass 11 15 ≤ ((d2_cdfHiFun 11 15 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 15 : ℚ) : ℝ) ≤ d2_realMass 11 15 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((15 : ℕ) : ℝ) * (3/4)) ((((15 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 15 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_15.2
  · rw [d2_cdfLoFun11_of_lt 15 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 15 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_15.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 16)`: both transports at once. -/
theorem d2_cdf_transport_11_16 :
    d2_realMass 11 16 ≤ ((d2_cdfHiFun 11 16 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 16 : ℚ) : ℝ) ≤ d2_realMass 11 16 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((16 : ℕ) : ℝ) * (3/4)) ((((16 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 16 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_16.2
  · rw [d2_cdfLoFun11_of_lt 16 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 16 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_16.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 17)`: both transports at once. -/
theorem d2_cdf_transport_11_17 :
    d2_realMass 11 17 ≤ ((d2_cdfHiFun 11 17 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 17 : ℚ) : ℝ) ≤ d2_realMass 11 17 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((17 : ℕ) : ℝ) * (3/4)) ((((17 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 17 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_17.2
  · rw [d2_cdfLoFun11_of_lt 17 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 17 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_17.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 18)`: both transports at once. -/
theorem d2_cdf_transport_11_18 :
    d2_realMass 11 18 ≤ ((d2_cdfHiFun 11 18 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 18 : ℚ) : ℝ) ≤ d2_realMass 11 18 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((18 : ℕ) : ℝ) * (3/4)) ((((18 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 18 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_18.2
  · rw [d2_cdfLoFun11_of_lt 18 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 18 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_18.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 19)`: both transports at once. -/
theorem d2_cdf_transport_11_19 :
    d2_realMass 11 19 ≤ ((d2_cdfHiFun 11 19 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 19 : ℚ) : ℝ) ≤ d2_realMass 11 19 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((19 : ℕ) : ℝ) * (3/4)) ((((19 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 19 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_19.2
  · rw [d2_cdfLoFun11_of_lt 19 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 19 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_19.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 20)`: both transports at once. -/
theorem d2_cdf_transport_11_20 :
    d2_realMass 11 20 ≤ ((d2_cdfHiFun 11 20 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 20 : ℚ) : ℝ) ≤ d2_realMass 11 20 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((20 : ℕ) : ℝ) * (3/4)) ((((20 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 20 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_20.2
  · rw [d2_cdfLoFun11_of_lt 20 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 20 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_20.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 21)`: both transports at once. -/
theorem d2_cdf_transport_11_21 :
    d2_realMass 11 21 ≤ ((d2_cdfHiFun 11 21 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 21 : ℚ) : ℝ) ≤ d2_realMass 11 21 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((21 : ℕ) : ℝ) * (3/4)) ((((21 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 21 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_21.2
  · rw [d2_cdfLoFun11_of_lt 21 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 21 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_21.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 22)`: both transports at once. -/
theorem d2_cdf_transport_11_22 :
    d2_realMass 11 22 ≤ ((d2_cdfHiFun 11 22 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 22 : ℚ) : ℝ) ≤ d2_realMass 11 22 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((22 : ℕ) : ℝ) * (3/4)) ((((22 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 22 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_22.2
  · rw [d2_cdfLoFun11_of_lt 22 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 22 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_22.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 23)`: both transports at once. -/
theorem d2_cdf_transport_11_23 :
    d2_realMass 11 23 ≤ ((d2_cdfHiFun 11 23 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 23 : ℚ) : ℝ) ≤ d2_realMass 11 23 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((23 : ℕ) : ℝ) * (3/4)) ((((23 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 23 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_23.2
  · rw [d2_cdfLoFun11_of_lt 23 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 23 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_23.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 24)`: both transports at once. -/
theorem d2_cdf_transport_11_24 :
    d2_realMass 11 24 ≤ ((d2_cdfHiFun 11 24 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 24 : ℚ) : ℝ) ≤ d2_realMass 11 24 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((24 : ℕ) : ℝ) * (3/4)) ((((24 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 24 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_24.2
  · rw [d2_cdfLoFun11_of_lt 24 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 24 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_24.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 25)`: both transports at once. -/
theorem d2_cdf_transport_11_25 :
    d2_realMass 11 25 ≤ ((d2_cdfHiFun 11 25 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 25 : ℚ) : ℝ) ≤ d2_realMass 11 25 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((25 : ℕ) : ℝ) * (3/4)) ((((25 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 25 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_25.2
  · rw [d2_cdfLoFun11_of_lt 25 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 25 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_25.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 26)`: both transports at once. -/
theorem d2_cdf_transport_11_26 :
    d2_realMass 11 26 ≤ ((d2_cdfHiFun 11 26 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 26 : ℚ) : ℝ) ≤ d2_realMass 11 26 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((26 : ℕ) : ℝ) * (3/4)) ((((26 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 26 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_26.2
  · rw [d2_cdfLoFun11_of_lt 26 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 26 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_26.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 27)`: both transports at once. -/
theorem d2_cdf_transport_11_27 :
    d2_realMass 11 27 ≤ ((d2_cdfHiFun 11 27 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 27 : ℚ) : ℝ) ≤ d2_realMass 11 27 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((27 : ℕ) : ℝ) * (3/4)) ((((27 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 27 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_27.2
  · rw [d2_cdfLoFun11_of_lt 27 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 27 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_27.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 28)`: both transports at once. -/
theorem d2_cdf_transport_11_28 :
    d2_realMass 11 28 ≤ ((d2_cdfHiFun 11 28 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 28 : ℚ) : ℝ) ≤ d2_realMass 11 28 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((28 : ℕ) : ℝ) * (3/4)) ((((28 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 28 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_28.2
  · rw [d2_cdfLoFun11_of_lt 28 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 28 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_28.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 29)`: both transports at once. -/
theorem d2_cdf_transport_11_29 :
    d2_realMass 11 29 ≤ ((d2_cdfHiFun 11 29 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 29 : ℚ) : ℝ) ≤ d2_realMass 11 29 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((29 : ℕ) : ℝ) * (3/4)) ((((29 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 29 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_29.2
  · rw [d2_cdfLoFun11_of_lt 29 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 29 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_29.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 30)`: both transports at once. -/
theorem d2_cdf_transport_11_30 :
    d2_realMass 11 30 ≤ ((d2_cdfHiFun 11 30 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 30 : ℚ) : ℝ) ≤ d2_realMass 11 30 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((30 : ℕ) : ℝ) * (3/4)) ((((30 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 30 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_30.2
  · rw [d2_cdfLoFun11_of_lt 30 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 30 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_30.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 31)`: both transports at once. -/
theorem d2_cdf_transport_11_31 :
    d2_realMass 11 31 ≤ ((d2_cdfHiFun 11 31 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 31 : ℚ) : ℝ) ≤ d2_realMass 11 31 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((31 : ℕ) : ℝ) * (3/4)) ((((31 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 31 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_31.2
  · rw [d2_cdfLoFun11_of_lt 31 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 31 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_31.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 32)`: both transports at once. -/
theorem d2_cdf_transport_11_32 :
    d2_realMass 11 32 ≤ ((d2_cdfHiFun 11 32 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 32 : ℚ) : ℝ) ≤ d2_realMass 11 32 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((32 : ℕ) : ℝ) * (3/4)) ((((32 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 32 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_32.2
  · rw [d2_cdfLoFun11_of_lt 32 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 32 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_32.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 33)`: both transports at once. -/
theorem d2_cdf_transport_11_33 :
    d2_realMass 11 33 ≤ ((d2_cdfHiFun 11 33 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 33 : ℚ) : ℝ) ≤ d2_realMass 11 33 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((33 : ℕ) : ℝ) * (3/4)) ((((33 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 33 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_33.2
  · rw [d2_cdfLoFun11_of_lt 33 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 33 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_33.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 34)`: both transports at once. -/
theorem d2_cdf_transport_11_34 :
    d2_realMass 11 34 ≤ ((d2_cdfHiFun 11 34 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 34 : ℚ) : ℝ) ≤ d2_realMass 11 34 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((34 : ℕ) : ℝ) * (3/4)) ((((34 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 34 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_34.2
  · rw [d2_cdfLoFun11_of_lt 34 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 34 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_34.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 35)`: both transports at once. -/
theorem d2_cdf_transport_11_35 :
    d2_realMass 11 35 ≤ ((d2_cdfHiFun 11 35 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 35 : ℚ) : ℝ) ≤ d2_realMass 11 35 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((35 : ℕ) : ℝ) * (3/4)) ((((35 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 35 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_35.2
  · rw [d2_cdfLoFun11_of_lt 35 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 35 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_35.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 36)`: both transports at once. -/
theorem d2_cdf_transport_11_36 :
    d2_realMass 11 36 ≤ ((d2_cdfHiFun 11 36 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 36 : ℚ) : ℝ) ≤ d2_realMass 11 36 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((36 : ℕ) : ℝ) * (3/4)) ((((36 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 36 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_36.2
  · rw [d2_cdfLoFun11_of_lt 36 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 36 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_36.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 37)`: both transports at once. -/
theorem d2_cdf_transport_11_37 :
    d2_realMass 11 37 ≤ ((d2_cdfHiFun 11 37 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 37 : ℚ) : ℝ) ≤ d2_realMass 11 37 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((37 : ℕ) : ℝ) * (3/4)) ((((37 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 37 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_37.2
  · rw [d2_cdfLoFun11_of_lt 37 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 37 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_37.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 38)`: both transports at once. -/
theorem d2_cdf_transport_11_38 :
    d2_realMass 11 38 ≤ ((d2_cdfHiFun 11 38 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 38 : ℚ) : ℝ) ≤ d2_realMass 11 38 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((38 : ℕ) : ℝ) * (3/4)) ((((38 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 38 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_38.2
  · rw [d2_cdfLoFun11_of_lt 38 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 38 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_38.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 39)`: both transports at once. -/
theorem d2_cdf_transport_11_39 :
    d2_realMass 11 39 ≤ ((d2_cdfHiFun 11 39 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 39 : ℚ) : ℝ) ≤ d2_realMass 11 39 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((39 : ℕ) : ℝ) * (3/4)) ((((39 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 39 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_39.2
  · rw [d2_cdfLoFun11_of_lt 39 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 39 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_39.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 40)`: both transports at once. -/
theorem d2_cdf_transport_11_40 :
    d2_realMass 11 40 ≤ ((d2_cdfHiFun 11 40 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 40 : ℚ) : ℝ) ≤ d2_realMass 11 40 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((40 : ℕ) : ℝ) * (3/4)) ((((40 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 40 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_40.2
  · rw [d2_cdfLoFun11_of_lt 40 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 40 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_40.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 41)`: both transports at once. -/
theorem d2_cdf_transport_11_41 :
    d2_realMass 11 41 ≤ ((d2_cdfHiFun 11 41 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 41 : ℚ) : ℝ) ≤ d2_realMass 11 41 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((41 : ℕ) : ℝ) * (3/4)) ((((41 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 41 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_41.2
  · rw [d2_cdfLoFun11_of_lt 41 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 41 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_41.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 42)`: both transports at once. -/
theorem d2_cdf_transport_11_42 :
    d2_realMass 11 42 ≤ ((d2_cdfHiFun 11 42 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 42 : ℚ) : ℝ) ≤ d2_realMass 11 42 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((42 : ℕ) : ℝ) * (3/4)) ((((42 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 42 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_42.2
  · rw [d2_cdfLoFun11_of_lt 42 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 42 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_42.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 43)`: both transports at once. -/
theorem d2_cdf_transport_11_43 :
    d2_realMass 11 43 ≤ ((d2_cdfHiFun 11 43 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 43 : ℚ) : ℝ) ≤ d2_realMass 11 43 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((43 : ℕ) : ℝ) * (3/4)) ((((43 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 43 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_43.2
  · rw [d2_cdfLoFun11_of_lt 43 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 43 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_43.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 44)`: both transports at once. -/
theorem d2_cdf_transport_11_44 :
    d2_realMass 11 44 ≤ ((d2_cdfHiFun 11 44 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 44 : ℚ) : ℝ) ≤ d2_realMass 11 44 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((44 : ℕ) : ℝ) * (3/4)) ((((44 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 44 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_44.2
  · rw [d2_cdfLoFun11_of_lt 44 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 44 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_44.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 45)`: both transports at once. -/
theorem d2_cdf_transport_11_45 :
    d2_realMass 11 45 ≤ ((d2_cdfHiFun 11 45 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 45 : ℚ) : ℝ) ≤ d2_realMass 11 45 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((45 : ℕ) : ℝ) * (3/4)) ((((45 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 45 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_45.2
  · rw [d2_cdfLoFun11_of_lt 45 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 45 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_45.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 46)`: both transports at once. -/
theorem d2_cdf_transport_11_46 :
    d2_realMass 11 46 ≤ ((d2_cdfHiFun 11 46 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 46 : ℚ) : ℝ) ≤ d2_realMass 11 46 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((46 : ℕ) : ℝ) * (3/4)) ((((46 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 46 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_46.2
  · rw [d2_cdfLoFun11_of_lt 46 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 46 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_46.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 47)`: both transports at once. -/
theorem d2_cdf_transport_11_47 :
    d2_realMass 11 47 ≤ ((d2_cdfHiFun 11 47 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 47 : ℚ) : ℝ) ≤ d2_realMass 11 47 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((47 : ℕ) : ℝ) * (3/4)) ((((47 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 47 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_47.2
  · rw [d2_cdfLoFun11_of_lt 47 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 47 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_47.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 48)`: both transports at once. -/
theorem d2_cdf_transport_11_48 :
    d2_realMass 11 48 ≤ ((d2_cdfHiFun 11 48 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 48 : ℚ) : ℝ) ≤ d2_realMass 11 48 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((48 : ℕ) : ℝ) * (3/4)) ((((48 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 48 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_48.2
  · rw [d2_cdfLoFun11_of_lt 48 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 48 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_48.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 49)`: both transports at once. -/
theorem d2_cdf_transport_11_49 :
    d2_realMass 11 49 ≤ ((d2_cdfHiFun 11 49 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 49 : ℚ) : ℝ) ≤ d2_realMass 11 49 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((49 : ℕ) : ℝ) * (3/4)) ((((49 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 49 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_49.2
  · rw [d2_cdfLoFun11_of_lt 49 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 49 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_49.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 50)`: both transports at once. -/
theorem d2_cdf_transport_11_50 :
    d2_realMass 11 50 ≤ ((d2_cdfHiFun 11 50 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 50 : ℚ) : ℝ) ≤ d2_realMass 11 50 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((50 : ℕ) : ℝ) * (3/4)) ((((50 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 50 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_50.2
  · rw [d2_cdfLoFun11_of_lt 50 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 50 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_50.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 51)`: both transports at once. -/
theorem d2_cdf_transport_11_51 :
    d2_realMass 11 51 ≤ ((d2_cdfHiFun 11 51 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 51 : ℚ) : ℝ) ≤ d2_realMass 11 51 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((51 : ℕ) : ℝ) * (3/4)) ((((51 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 51 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_51.2
  · rw [d2_cdfLoFun11_of_lt 51 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 51 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_51.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 52)`: both transports at once. -/
theorem d2_cdf_transport_11_52 :
    d2_realMass 11 52 ≤ ((d2_cdfHiFun 11 52 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 52 : ℚ) : ℝ) ≤ d2_realMass 11 52 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((52 : ℕ) : ℝ) * (3/4)) ((((52 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 52 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_52.2
  · rw [d2_cdfLoFun11_of_lt 52 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 52 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_52.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 53)`: both transports at once. -/
theorem d2_cdf_transport_11_53 :
    d2_realMass 11 53 ≤ ((d2_cdfHiFun 11 53 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 53 : ℚ) : ℝ) ≤ d2_realMass 11 53 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((53 : ℕ) : ℝ) * (3/4)) ((((53 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 53 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_53.2
  · rw [d2_cdfLoFun11_of_lt 53 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 53 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_53.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 54)`: both transports at once. -/
theorem d2_cdf_transport_11_54 :
    d2_realMass 11 54 ≤ ((d2_cdfHiFun 11 54 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 54 : ℚ) : ℝ) ≤ d2_realMass 11 54 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((54 : ℕ) : ℝ) * (3/4)) ((((54 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 54 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_54.2
  · rw [d2_cdfLoFun11_of_lt 54 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 54 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_54.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 55)`: both transports at once. -/
theorem d2_cdf_transport_11_55 :
    d2_realMass 11 55 ≤ ((d2_cdfHiFun 11 55 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 55 : ℚ) : ℝ) ≤ d2_realMass 11 55 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((55 : ℕ) : ℝ) * (3/4)) ((((55 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 55 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_55.2
  · rw [d2_cdfLoFun11_of_lt 55 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 55 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_55.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 56)`: both transports at once. -/
theorem d2_cdf_transport_11_56 :
    d2_realMass 11 56 ≤ ((d2_cdfHiFun 11 56 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 56 : ℚ) : ℝ) ≤ d2_realMass 11 56 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((56 : ℕ) : ℝ) * (3/4)) ((((56 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 56 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_56.2
  · rw [d2_cdfLoFun11_of_lt 56 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 56 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_56.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 57)`: both transports at once. -/
theorem d2_cdf_transport_11_57 :
    d2_realMass 11 57 ≤ ((d2_cdfHiFun 11 57 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 57 : ℚ) : ℝ) ≤ d2_realMass 11 57 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((57 : ℕ) : ℝ) * (3/4)) ((((57 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 57 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_57.2
  · rw [d2_cdfLoFun11_of_lt 57 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 57 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_57.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 58)`: both transports at once. -/
theorem d2_cdf_transport_11_58 :
    d2_realMass 11 58 ≤ ((d2_cdfHiFun 11 58 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 58 : ℚ) : ℝ) ≤ d2_realMass 11 58 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((58 : ℕ) : ℝ) * (3/4)) ((((58 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 58 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_58.2
  · rw [d2_cdfLoFun11_of_lt 58 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 58 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_58.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 59)`: both transports at once. -/
theorem d2_cdf_transport_11_59 :
    d2_realMass 11 59 ≤ ((d2_cdfHiFun 11 59 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 59 : ℚ) : ℝ) ≤ d2_realMass 11 59 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((59 : ℕ) : ℝ) * (3/4)) ((((59 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 59 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_59.2
  · rw [d2_cdfLoFun11_of_lt 59 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 59 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_59.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 60)`: both transports at once. -/
theorem d2_cdf_transport_11_60 :
    d2_realMass 11 60 ≤ ((d2_cdfHiFun 11 60 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 60 : ℚ) : ℝ) ≤ d2_realMass 11 60 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((60 : ℕ) : ℝ) * (3/4)) ((((60 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 60 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_60.2
  · rw [d2_cdfLoFun11_of_lt 60 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 60 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_60.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 61)`: both transports at once. -/
theorem d2_cdf_transport_11_61 :
    d2_realMass 11 61 ≤ ((d2_cdfHiFun 11 61 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 61 : ℚ) : ℝ) ≤ d2_realMass 11 61 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((61 : ℕ) : ℝ) * (3/4)) ((((61 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 61 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_61.2
  · rw [d2_cdfLoFun11_of_lt 61 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 61 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_61.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 62)`: both transports at once. -/
theorem d2_cdf_transport_11_62 :
    d2_realMass 11 62 ≤ ((d2_cdfHiFun 11 62 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 62 : ℚ) : ℝ) ≤ d2_realMass 11 62 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((62 : ℕ) : ℝ) * (3/4)) ((((62 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 62 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_62.2
  · rw [d2_cdfLoFun11_of_lt 62 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 62 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_62.1
    push_cast at hcell ⊢
    exact hcell

/-- Cell `(11, 63)`: both transports at once. -/
theorem d2_cdf_transport_11_63 :
    d2_realMass 11 63 ≤ ((d2_cdfHiFun 11 63 : ℚ) : ℝ)
      ∧ ((d2_cdfLoFun 11 63 : ℚ) : ℝ) ≤ d2_realMass 11 63 := by
  have hset : {z : ℝ | d2_thetaFun 11 * z^2 ∈
        Set.Ico (((63 : ℕ) : ℝ) * (3/4)) ((((63 : ℕ) : ℝ) + 1) * (3/4))}
      = {z : ℝ | d2_theta11 * z^2 ∈
        Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    rw [show d2_thetaFun 11 = d2_theta11 from rfl]
    norm_num
  constructor
  · rw [d2_cdfHiFun11_of_lt 63 (by norm_num), d2_realMass_eq, hset]
    exact d2_cdf_cell11_63.2
  · rw [d2_cdfLoFun11_of_lt 63 (by norm_num)]
    have hmax : (((max 0 (((table11CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ)) : ℚ) : ℝ))
        = max 0 (((table11CellLo.getD 63 0 : ℤ) : ℝ) / (fixD : ℝ)) := by
      push_cast
      ring
    rw [hmax, d2_realMass_eq, hset]
    have hcell := d2_cdf_cell11_63.1
    push_cast at hcell ⊢
    exact hcell


/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 0, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_0 (m : ℕ) :
    d2_realMass 0 m ≤ ((d2_cdfHiFun 0 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_0_0).1
    · exact (d2_cdf_transport_0_1).1
    · exact (d2_cdf_transport_0_2).1
    · exact (d2_cdf_transport_0_3).1
    · exact (d2_cdf_transport_0_4).1
    · exact (d2_cdf_transport_0_5).1
    · exact (d2_cdf_transport_0_6).1
    · exact (d2_cdf_transport_0_7).1
    · exact (d2_cdf_transport_0_8).1
    · exact (d2_cdf_transport_0_9).1
    · exact (d2_cdf_transport_0_10).1
    · exact (d2_cdf_transport_0_11).1
    · exact (d2_cdf_transport_0_12).1
    · exact (d2_cdf_transport_0_13).1
    · exact (d2_cdf_transport_0_14).1
    · exact (d2_cdf_transport_0_15).1
    · exact (d2_cdf_transport_0_16).1
    · exact (d2_cdf_transport_0_17).1
    · exact (d2_cdf_transport_0_18).1
    · exact (d2_cdf_transport_0_19).1
    · exact (d2_cdf_transport_0_20).1
    · exact (d2_cdf_transport_0_21).1
    · exact (d2_cdf_transport_0_22).1
    · exact (d2_cdf_transport_0_23).1
    · exact (d2_cdf_transport_0_24).1
    · exact (d2_cdf_transport_0_25).1
    · exact (d2_cdf_transport_0_26).1
    · exact (d2_cdf_transport_0_27).1
    · exact (d2_cdf_transport_0_28).1
    · exact (d2_cdf_transport_0_29).1
    · exact (d2_cdf_transport_0_30).1
    · exact (d2_cdf_transport_0_31).1
    · exact (d2_cdf_transport_0_32).1
    · exact (d2_cdf_transport_0_33).1
    · exact (d2_cdf_transport_0_34).1
    · exact (d2_cdf_transport_0_35).1
    · exact (d2_cdf_transport_0_36).1
    · exact (d2_cdf_transport_0_37).1
    · exact (d2_cdf_transport_0_38).1
    · exact (d2_cdf_transport_0_39).1
    · exact (d2_cdf_transport_0_40).1
    · exact (d2_cdf_transport_0_41).1
    · exact (d2_cdf_transport_0_42).1
    · exact (d2_cdf_transport_0_43).1
    · exact (d2_cdf_transport_0_44).1
    · exact (d2_cdf_transport_0_45).1
    · exact (d2_cdf_transport_0_46).1
    · exact (d2_cdf_transport_0_47).1
    · exact (d2_cdf_transport_0_48).1
    · exact (d2_cdf_transport_0_49).1
    · exact (d2_cdf_transport_0_50).1
    · exact (d2_cdf_transport_0_51).1
    · exact (d2_cdf_transport_0_52).1
    · exact (d2_cdf_transport_0_53).1
    · exact (d2_cdf_transport_0_54).1
    · exact (d2_cdf_transport_0_55).1
    · exact (d2_cdf_transport_0_56).1
    · exact (d2_cdf_transport_0_57).1
    · exact (d2_cdf_transport_0_58).1
    · exact (d2_cdf_transport_0_59).1
    · exact (d2_cdf_transport_0_60).1
    · exact (d2_cdf_transport_0_61).1
    · exact (d2_cdf_transport_0_62).1
    · exact (d2_cdf_transport_0_63).1
  · rw [d2_cdfHiFun0_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 0 m

/-- The lower transport for term 0, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_0 (m : ℕ) :
    ((d2_cdfLoFun 0 m : ℚ) : ℝ) ≤ d2_realMass 0 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_0_0).2
    · exact (d2_cdf_transport_0_1).2
    · exact (d2_cdf_transport_0_2).2
    · exact (d2_cdf_transport_0_3).2
    · exact (d2_cdf_transport_0_4).2
    · exact (d2_cdf_transport_0_5).2
    · exact (d2_cdf_transport_0_6).2
    · exact (d2_cdf_transport_0_7).2
    · exact (d2_cdf_transport_0_8).2
    · exact (d2_cdf_transport_0_9).2
    · exact (d2_cdf_transport_0_10).2
    · exact (d2_cdf_transport_0_11).2
    · exact (d2_cdf_transport_0_12).2
    · exact (d2_cdf_transport_0_13).2
    · exact (d2_cdf_transport_0_14).2
    · exact (d2_cdf_transport_0_15).2
    · exact (d2_cdf_transport_0_16).2
    · exact (d2_cdf_transport_0_17).2
    · exact (d2_cdf_transport_0_18).2
    · exact (d2_cdf_transport_0_19).2
    · exact (d2_cdf_transport_0_20).2
    · exact (d2_cdf_transport_0_21).2
    · exact (d2_cdf_transport_0_22).2
    · exact (d2_cdf_transport_0_23).2
    · exact (d2_cdf_transport_0_24).2
    · exact (d2_cdf_transport_0_25).2
    · exact (d2_cdf_transport_0_26).2
    · exact (d2_cdf_transport_0_27).2
    · exact (d2_cdf_transport_0_28).2
    · exact (d2_cdf_transport_0_29).2
    · exact (d2_cdf_transport_0_30).2
    · exact (d2_cdf_transport_0_31).2
    · exact (d2_cdf_transport_0_32).2
    · exact (d2_cdf_transport_0_33).2
    · exact (d2_cdf_transport_0_34).2
    · exact (d2_cdf_transport_0_35).2
    · exact (d2_cdf_transport_0_36).2
    · exact (d2_cdf_transport_0_37).2
    · exact (d2_cdf_transport_0_38).2
    · exact (d2_cdf_transport_0_39).2
    · exact (d2_cdf_transport_0_40).2
    · exact (d2_cdf_transport_0_41).2
    · exact (d2_cdf_transport_0_42).2
    · exact (d2_cdf_transport_0_43).2
    · exact (d2_cdf_transport_0_44).2
    · exact (d2_cdf_transport_0_45).2
    · exact (d2_cdf_transport_0_46).2
    · exact (d2_cdf_transport_0_47).2
    · exact (d2_cdf_transport_0_48).2
    · exact (d2_cdf_transport_0_49).2
    · exact (d2_cdf_transport_0_50).2
    · exact (d2_cdf_transport_0_51).2
    · exact (d2_cdf_transport_0_52).2
    · exact (d2_cdf_transport_0_53).2
    · exact (d2_cdf_transport_0_54).2
    · exact (d2_cdf_transport_0_55).2
    · exact (d2_cdf_transport_0_56).2
    · exact (d2_cdf_transport_0_57).2
    · exact (d2_cdf_transport_0_58).2
    · exact (d2_cdf_transport_0_59).2
    · exact (d2_cdf_transport_0_60).2
    · exact (d2_cdf_transport_0_61).2
    · exact (d2_cdf_transport_0_62).2
    · exact (d2_cdf_transport_0_63).2
  · rw [d2_cdfLoFun0_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 1, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_1 (m : ℕ) :
    d2_realMass 1 m ≤ ((d2_cdfHiFun 1 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_1_0).1
    · exact (d2_cdf_transport_1_1).1
    · exact (d2_cdf_transport_1_2).1
    · exact (d2_cdf_transport_1_3).1
    · exact (d2_cdf_transport_1_4).1
    · exact (d2_cdf_transport_1_5).1
    · exact (d2_cdf_transport_1_6).1
    · exact (d2_cdf_transport_1_7).1
    · exact (d2_cdf_transport_1_8).1
    · exact (d2_cdf_transport_1_9).1
    · exact (d2_cdf_transport_1_10).1
    · exact (d2_cdf_transport_1_11).1
    · exact (d2_cdf_transport_1_12).1
    · exact (d2_cdf_transport_1_13).1
    · exact (d2_cdf_transport_1_14).1
    · exact (d2_cdf_transport_1_15).1
    · exact (d2_cdf_transport_1_16).1
    · exact (d2_cdf_transport_1_17).1
    · exact (d2_cdf_transport_1_18).1
    · exact (d2_cdf_transport_1_19).1
    · exact (d2_cdf_transport_1_20).1
    · exact (d2_cdf_transport_1_21).1
    · exact (d2_cdf_transport_1_22).1
    · exact (d2_cdf_transport_1_23).1
    · exact (d2_cdf_transport_1_24).1
    · exact (d2_cdf_transport_1_25).1
    · exact (d2_cdf_transport_1_26).1
    · exact (d2_cdf_transport_1_27).1
    · exact (d2_cdf_transport_1_28).1
    · exact (d2_cdf_transport_1_29).1
    · exact (d2_cdf_transport_1_30).1
    · exact (d2_cdf_transport_1_31).1
    · exact (d2_cdf_transport_1_32).1
    · exact (d2_cdf_transport_1_33).1
    · exact (d2_cdf_transport_1_34).1
    · exact (d2_cdf_transport_1_35).1
    · exact (d2_cdf_transport_1_36).1
    · exact (d2_cdf_transport_1_37).1
    · exact (d2_cdf_transport_1_38).1
    · exact (d2_cdf_transport_1_39).1
    · exact (d2_cdf_transport_1_40).1
    · exact (d2_cdf_transport_1_41).1
    · exact (d2_cdf_transport_1_42).1
    · exact (d2_cdf_transport_1_43).1
    · exact (d2_cdf_transport_1_44).1
    · exact (d2_cdf_transport_1_45).1
    · exact (d2_cdf_transport_1_46).1
    · exact (d2_cdf_transport_1_47).1
    · exact (d2_cdf_transport_1_48).1
    · exact (d2_cdf_transport_1_49).1
    · exact (d2_cdf_transport_1_50).1
    · exact (d2_cdf_transport_1_51).1
    · exact (d2_cdf_transport_1_52).1
    · exact (d2_cdf_transport_1_53).1
    · exact (d2_cdf_transport_1_54).1
    · exact (d2_cdf_transport_1_55).1
    · exact (d2_cdf_transport_1_56).1
    · exact (d2_cdf_transport_1_57).1
    · exact (d2_cdf_transport_1_58).1
    · exact (d2_cdf_transport_1_59).1
    · exact (d2_cdf_transport_1_60).1
    · exact (d2_cdf_transport_1_61).1
    · exact (d2_cdf_transport_1_62).1
    · exact (d2_cdf_transport_1_63).1
  · rw [d2_cdfHiFun1_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 1 m

/-- The lower transport for term 1, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_1 (m : ℕ) :
    ((d2_cdfLoFun 1 m : ℚ) : ℝ) ≤ d2_realMass 1 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_1_0).2
    · exact (d2_cdf_transport_1_1).2
    · exact (d2_cdf_transport_1_2).2
    · exact (d2_cdf_transport_1_3).2
    · exact (d2_cdf_transport_1_4).2
    · exact (d2_cdf_transport_1_5).2
    · exact (d2_cdf_transport_1_6).2
    · exact (d2_cdf_transport_1_7).2
    · exact (d2_cdf_transport_1_8).2
    · exact (d2_cdf_transport_1_9).2
    · exact (d2_cdf_transport_1_10).2
    · exact (d2_cdf_transport_1_11).2
    · exact (d2_cdf_transport_1_12).2
    · exact (d2_cdf_transport_1_13).2
    · exact (d2_cdf_transport_1_14).2
    · exact (d2_cdf_transport_1_15).2
    · exact (d2_cdf_transport_1_16).2
    · exact (d2_cdf_transport_1_17).2
    · exact (d2_cdf_transport_1_18).2
    · exact (d2_cdf_transport_1_19).2
    · exact (d2_cdf_transport_1_20).2
    · exact (d2_cdf_transport_1_21).2
    · exact (d2_cdf_transport_1_22).2
    · exact (d2_cdf_transport_1_23).2
    · exact (d2_cdf_transport_1_24).2
    · exact (d2_cdf_transport_1_25).2
    · exact (d2_cdf_transport_1_26).2
    · exact (d2_cdf_transport_1_27).2
    · exact (d2_cdf_transport_1_28).2
    · exact (d2_cdf_transport_1_29).2
    · exact (d2_cdf_transport_1_30).2
    · exact (d2_cdf_transport_1_31).2
    · exact (d2_cdf_transport_1_32).2
    · exact (d2_cdf_transport_1_33).2
    · exact (d2_cdf_transport_1_34).2
    · exact (d2_cdf_transport_1_35).2
    · exact (d2_cdf_transport_1_36).2
    · exact (d2_cdf_transport_1_37).2
    · exact (d2_cdf_transport_1_38).2
    · exact (d2_cdf_transport_1_39).2
    · exact (d2_cdf_transport_1_40).2
    · exact (d2_cdf_transport_1_41).2
    · exact (d2_cdf_transport_1_42).2
    · exact (d2_cdf_transport_1_43).2
    · exact (d2_cdf_transport_1_44).2
    · exact (d2_cdf_transport_1_45).2
    · exact (d2_cdf_transport_1_46).2
    · exact (d2_cdf_transport_1_47).2
    · exact (d2_cdf_transport_1_48).2
    · exact (d2_cdf_transport_1_49).2
    · exact (d2_cdf_transport_1_50).2
    · exact (d2_cdf_transport_1_51).2
    · exact (d2_cdf_transport_1_52).2
    · exact (d2_cdf_transport_1_53).2
    · exact (d2_cdf_transport_1_54).2
    · exact (d2_cdf_transport_1_55).2
    · exact (d2_cdf_transport_1_56).2
    · exact (d2_cdf_transport_1_57).2
    · exact (d2_cdf_transport_1_58).2
    · exact (d2_cdf_transport_1_59).2
    · exact (d2_cdf_transport_1_60).2
    · exact (d2_cdf_transport_1_61).2
    · exact (d2_cdf_transport_1_62).2
    · exact (d2_cdf_transport_1_63).2
  · rw [d2_cdfLoFun1_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 2, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_2 (m : ℕ) :
    d2_realMass 2 m ≤ ((d2_cdfHiFun 2 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_2_0).1
    · exact (d2_cdf_transport_2_1).1
    · exact (d2_cdf_transport_2_2).1
    · exact (d2_cdf_transport_2_3).1
    · exact (d2_cdf_transport_2_4).1
    · exact (d2_cdf_transport_2_5).1
    · exact (d2_cdf_transport_2_6).1
    · exact (d2_cdf_transport_2_7).1
    · exact (d2_cdf_transport_2_8).1
    · exact (d2_cdf_transport_2_9).1
    · exact (d2_cdf_transport_2_10).1
    · exact (d2_cdf_transport_2_11).1
    · exact (d2_cdf_transport_2_12).1
    · exact (d2_cdf_transport_2_13).1
    · exact (d2_cdf_transport_2_14).1
    · exact (d2_cdf_transport_2_15).1
    · exact (d2_cdf_transport_2_16).1
    · exact (d2_cdf_transport_2_17).1
    · exact (d2_cdf_transport_2_18).1
    · exact (d2_cdf_transport_2_19).1
    · exact (d2_cdf_transport_2_20).1
    · exact (d2_cdf_transport_2_21).1
    · exact (d2_cdf_transport_2_22).1
    · exact (d2_cdf_transport_2_23).1
    · exact (d2_cdf_transport_2_24).1
    · exact (d2_cdf_transport_2_25).1
    · exact (d2_cdf_transport_2_26).1
    · exact (d2_cdf_transport_2_27).1
    · exact (d2_cdf_transport_2_28).1
    · exact (d2_cdf_transport_2_29).1
    · exact (d2_cdf_transport_2_30).1
    · exact (d2_cdf_transport_2_31).1
    · exact (d2_cdf_transport_2_32).1
    · exact (d2_cdf_transport_2_33).1
    · exact (d2_cdf_transport_2_34).1
    · exact (d2_cdf_transport_2_35).1
    · exact (d2_cdf_transport_2_36).1
    · exact (d2_cdf_transport_2_37).1
    · exact (d2_cdf_transport_2_38).1
    · exact (d2_cdf_transport_2_39).1
    · exact (d2_cdf_transport_2_40).1
    · exact (d2_cdf_transport_2_41).1
    · exact (d2_cdf_transport_2_42).1
    · exact (d2_cdf_transport_2_43).1
    · exact (d2_cdf_transport_2_44).1
    · exact (d2_cdf_transport_2_45).1
    · exact (d2_cdf_transport_2_46).1
    · exact (d2_cdf_transport_2_47).1
    · exact (d2_cdf_transport_2_48).1
    · exact (d2_cdf_transport_2_49).1
    · exact (d2_cdf_transport_2_50).1
    · exact (d2_cdf_transport_2_51).1
    · exact (d2_cdf_transport_2_52).1
    · exact (d2_cdf_transport_2_53).1
    · exact (d2_cdf_transport_2_54).1
    · exact (d2_cdf_transport_2_55).1
    · exact (d2_cdf_transport_2_56).1
    · exact (d2_cdf_transport_2_57).1
    · exact (d2_cdf_transport_2_58).1
    · exact (d2_cdf_transport_2_59).1
    · exact (d2_cdf_transport_2_60).1
    · exact (d2_cdf_transport_2_61).1
    · exact (d2_cdf_transport_2_62).1
    · exact (d2_cdf_transport_2_63).1
  · rw [d2_cdfHiFun2_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 2 m

/-- The lower transport for term 2, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_2 (m : ℕ) :
    ((d2_cdfLoFun 2 m : ℚ) : ℝ) ≤ d2_realMass 2 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_2_0).2
    · exact (d2_cdf_transport_2_1).2
    · exact (d2_cdf_transport_2_2).2
    · exact (d2_cdf_transport_2_3).2
    · exact (d2_cdf_transport_2_4).2
    · exact (d2_cdf_transport_2_5).2
    · exact (d2_cdf_transport_2_6).2
    · exact (d2_cdf_transport_2_7).2
    · exact (d2_cdf_transport_2_8).2
    · exact (d2_cdf_transport_2_9).2
    · exact (d2_cdf_transport_2_10).2
    · exact (d2_cdf_transport_2_11).2
    · exact (d2_cdf_transport_2_12).2
    · exact (d2_cdf_transport_2_13).2
    · exact (d2_cdf_transport_2_14).2
    · exact (d2_cdf_transport_2_15).2
    · exact (d2_cdf_transport_2_16).2
    · exact (d2_cdf_transport_2_17).2
    · exact (d2_cdf_transport_2_18).2
    · exact (d2_cdf_transport_2_19).2
    · exact (d2_cdf_transport_2_20).2
    · exact (d2_cdf_transport_2_21).2
    · exact (d2_cdf_transport_2_22).2
    · exact (d2_cdf_transport_2_23).2
    · exact (d2_cdf_transport_2_24).2
    · exact (d2_cdf_transport_2_25).2
    · exact (d2_cdf_transport_2_26).2
    · exact (d2_cdf_transport_2_27).2
    · exact (d2_cdf_transport_2_28).2
    · exact (d2_cdf_transport_2_29).2
    · exact (d2_cdf_transport_2_30).2
    · exact (d2_cdf_transport_2_31).2
    · exact (d2_cdf_transport_2_32).2
    · exact (d2_cdf_transport_2_33).2
    · exact (d2_cdf_transport_2_34).2
    · exact (d2_cdf_transport_2_35).2
    · exact (d2_cdf_transport_2_36).2
    · exact (d2_cdf_transport_2_37).2
    · exact (d2_cdf_transport_2_38).2
    · exact (d2_cdf_transport_2_39).2
    · exact (d2_cdf_transport_2_40).2
    · exact (d2_cdf_transport_2_41).2
    · exact (d2_cdf_transport_2_42).2
    · exact (d2_cdf_transport_2_43).2
    · exact (d2_cdf_transport_2_44).2
    · exact (d2_cdf_transport_2_45).2
    · exact (d2_cdf_transport_2_46).2
    · exact (d2_cdf_transport_2_47).2
    · exact (d2_cdf_transport_2_48).2
    · exact (d2_cdf_transport_2_49).2
    · exact (d2_cdf_transport_2_50).2
    · exact (d2_cdf_transport_2_51).2
    · exact (d2_cdf_transport_2_52).2
    · exact (d2_cdf_transport_2_53).2
    · exact (d2_cdf_transport_2_54).2
    · exact (d2_cdf_transport_2_55).2
    · exact (d2_cdf_transport_2_56).2
    · exact (d2_cdf_transport_2_57).2
    · exact (d2_cdf_transport_2_58).2
    · exact (d2_cdf_transport_2_59).2
    · exact (d2_cdf_transport_2_60).2
    · exact (d2_cdf_transport_2_61).2
    · exact (d2_cdf_transport_2_62).2
    · exact (d2_cdf_transport_2_63).2
  · rw [d2_cdfLoFun2_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 3, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_3 (m : ℕ) :
    d2_realMass 3 m ≤ ((d2_cdfHiFun 3 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_3_0).1
    · exact (d2_cdf_transport_3_1).1
    · exact (d2_cdf_transport_3_2).1
    · exact (d2_cdf_transport_3_3).1
    · exact (d2_cdf_transport_3_4).1
    · exact (d2_cdf_transport_3_5).1
    · exact (d2_cdf_transport_3_6).1
    · exact (d2_cdf_transport_3_7).1
    · exact (d2_cdf_transport_3_8).1
    · exact (d2_cdf_transport_3_9).1
    · exact (d2_cdf_transport_3_10).1
    · exact (d2_cdf_transport_3_11).1
    · exact (d2_cdf_transport_3_12).1
    · exact (d2_cdf_transport_3_13).1
    · exact (d2_cdf_transport_3_14).1
    · exact (d2_cdf_transport_3_15).1
    · exact (d2_cdf_transport_3_16).1
    · exact (d2_cdf_transport_3_17).1
    · exact (d2_cdf_transport_3_18).1
    · exact (d2_cdf_transport_3_19).1
    · exact (d2_cdf_transport_3_20).1
    · exact (d2_cdf_transport_3_21).1
    · exact (d2_cdf_transport_3_22).1
    · exact (d2_cdf_transport_3_23).1
    · exact (d2_cdf_transport_3_24).1
    · exact (d2_cdf_transport_3_25).1
    · exact (d2_cdf_transport_3_26).1
    · exact (d2_cdf_transport_3_27).1
    · exact (d2_cdf_transport_3_28).1
    · exact (d2_cdf_transport_3_29).1
    · exact (d2_cdf_transport_3_30).1
    · exact (d2_cdf_transport_3_31).1
    · exact (d2_cdf_transport_3_32).1
    · exact (d2_cdf_transport_3_33).1
    · exact (d2_cdf_transport_3_34).1
    · exact (d2_cdf_transport_3_35).1
    · exact (d2_cdf_transport_3_36).1
    · exact (d2_cdf_transport_3_37).1
    · exact (d2_cdf_transport_3_38).1
    · exact (d2_cdf_transport_3_39).1
    · exact (d2_cdf_transport_3_40).1
    · exact (d2_cdf_transport_3_41).1
    · exact (d2_cdf_transport_3_42).1
    · exact (d2_cdf_transport_3_43).1
    · exact (d2_cdf_transport_3_44).1
    · exact (d2_cdf_transport_3_45).1
    · exact (d2_cdf_transport_3_46).1
    · exact (d2_cdf_transport_3_47).1
    · exact (d2_cdf_transport_3_48).1
    · exact (d2_cdf_transport_3_49).1
    · exact (d2_cdf_transport_3_50).1
    · exact (d2_cdf_transport_3_51).1
    · exact (d2_cdf_transport_3_52).1
    · exact (d2_cdf_transport_3_53).1
    · exact (d2_cdf_transport_3_54).1
    · exact (d2_cdf_transport_3_55).1
    · exact (d2_cdf_transport_3_56).1
    · exact (d2_cdf_transport_3_57).1
    · exact (d2_cdf_transport_3_58).1
    · exact (d2_cdf_transport_3_59).1
    · exact (d2_cdf_transport_3_60).1
    · exact (d2_cdf_transport_3_61).1
    · exact (d2_cdf_transport_3_62).1
    · exact (d2_cdf_transport_3_63).1
  · rw [d2_cdfHiFun3_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 3 m

/-- The lower transport for term 3, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_3 (m : ℕ) :
    ((d2_cdfLoFun 3 m : ℚ) : ℝ) ≤ d2_realMass 3 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_3_0).2
    · exact (d2_cdf_transport_3_1).2
    · exact (d2_cdf_transport_3_2).2
    · exact (d2_cdf_transport_3_3).2
    · exact (d2_cdf_transport_3_4).2
    · exact (d2_cdf_transport_3_5).2
    · exact (d2_cdf_transport_3_6).2
    · exact (d2_cdf_transport_3_7).2
    · exact (d2_cdf_transport_3_8).2
    · exact (d2_cdf_transport_3_9).2
    · exact (d2_cdf_transport_3_10).2
    · exact (d2_cdf_transport_3_11).2
    · exact (d2_cdf_transport_3_12).2
    · exact (d2_cdf_transport_3_13).2
    · exact (d2_cdf_transport_3_14).2
    · exact (d2_cdf_transport_3_15).2
    · exact (d2_cdf_transport_3_16).2
    · exact (d2_cdf_transport_3_17).2
    · exact (d2_cdf_transport_3_18).2
    · exact (d2_cdf_transport_3_19).2
    · exact (d2_cdf_transport_3_20).2
    · exact (d2_cdf_transport_3_21).2
    · exact (d2_cdf_transport_3_22).2
    · exact (d2_cdf_transport_3_23).2
    · exact (d2_cdf_transport_3_24).2
    · exact (d2_cdf_transport_3_25).2
    · exact (d2_cdf_transport_3_26).2
    · exact (d2_cdf_transport_3_27).2
    · exact (d2_cdf_transport_3_28).2
    · exact (d2_cdf_transport_3_29).2
    · exact (d2_cdf_transport_3_30).2
    · exact (d2_cdf_transport_3_31).2
    · exact (d2_cdf_transport_3_32).2
    · exact (d2_cdf_transport_3_33).2
    · exact (d2_cdf_transport_3_34).2
    · exact (d2_cdf_transport_3_35).2
    · exact (d2_cdf_transport_3_36).2
    · exact (d2_cdf_transport_3_37).2
    · exact (d2_cdf_transport_3_38).2
    · exact (d2_cdf_transport_3_39).2
    · exact (d2_cdf_transport_3_40).2
    · exact (d2_cdf_transport_3_41).2
    · exact (d2_cdf_transport_3_42).2
    · exact (d2_cdf_transport_3_43).2
    · exact (d2_cdf_transport_3_44).2
    · exact (d2_cdf_transport_3_45).2
    · exact (d2_cdf_transport_3_46).2
    · exact (d2_cdf_transport_3_47).2
    · exact (d2_cdf_transport_3_48).2
    · exact (d2_cdf_transport_3_49).2
    · exact (d2_cdf_transport_3_50).2
    · exact (d2_cdf_transport_3_51).2
    · exact (d2_cdf_transport_3_52).2
    · exact (d2_cdf_transport_3_53).2
    · exact (d2_cdf_transport_3_54).2
    · exact (d2_cdf_transport_3_55).2
    · exact (d2_cdf_transport_3_56).2
    · exact (d2_cdf_transport_3_57).2
    · exact (d2_cdf_transport_3_58).2
    · exact (d2_cdf_transport_3_59).2
    · exact (d2_cdf_transport_3_60).2
    · exact (d2_cdf_transport_3_61).2
    · exact (d2_cdf_transport_3_62).2
    · exact (d2_cdf_transport_3_63).2
  · rw [d2_cdfLoFun3_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 4, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_4 (m : ℕ) :
    d2_realMass 4 m ≤ ((d2_cdfHiFun 4 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_4_0).1
    · exact (d2_cdf_transport_4_1).1
    · exact (d2_cdf_transport_4_2).1
    · exact (d2_cdf_transport_4_3).1
    · exact (d2_cdf_transport_4_4).1
    · exact (d2_cdf_transport_4_5).1
    · exact (d2_cdf_transport_4_6).1
    · exact (d2_cdf_transport_4_7).1
    · exact (d2_cdf_transport_4_8).1
    · exact (d2_cdf_transport_4_9).1
    · exact (d2_cdf_transport_4_10).1
    · exact (d2_cdf_transport_4_11).1
    · exact (d2_cdf_transport_4_12).1
    · exact (d2_cdf_transport_4_13).1
    · exact (d2_cdf_transport_4_14).1
    · exact (d2_cdf_transport_4_15).1
    · exact (d2_cdf_transport_4_16).1
    · exact (d2_cdf_transport_4_17).1
    · exact (d2_cdf_transport_4_18).1
    · exact (d2_cdf_transport_4_19).1
    · exact (d2_cdf_transport_4_20).1
    · exact (d2_cdf_transport_4_21).1
    · exact (d2_cdf_transport_4_22).1
    · exact (d2_cdf_transport_4_23).1
    · exact (d2_cdf_transport_4_24).1
    · exact (d2_cdf_transport_4_25).1
    · exact (d2_cdf_transport_4_26).1
    · exact (d2_cdf_transport_4_27).1
    · exact (d2_cdf_transport_4_28).1
    · exact (d2_cdf_transport_4_29).1
    · exact (d2_cdf_transport_4_30).1
    · exact (d2_cdf_transport_4_31).1
    · exact (d2_cdf_transport_4_32).1
    · exact (d2_cdf_transport_4_33).1
    · exact (d2_cdf_transport_4_34).1
    · exact (d2_cdf_transport_4_35).1
    · exact (d2_cdf_transport_4_36).1
    · exact (d2_cdf_transport_4_37).1
    · exact (d2_cdf_transport_4_38).1
    · exact (d2_cdf_transport_4_39).1
    · exact (d2_cdf_transport_4_40).1
    · exact (d2_cdf_transport_4_41).1
    · exact (d2_cdf_transport_4_42).1
    · exact (d2_cdf_transport_4_43).1
    · exact (d2_cdf_transport_4_44).1
    · exact (d2_cdf_transport_4_45).1
    · exact (d2_cdf_transport_4_46).1
    · exact (d2_cdf_transport_4_47).1
    · exact (d2_cdf_transport_4_48).1
    · exact (d2_cdf_transport_4_49).1
    · exact (d2_cdf_transport_4_50).1
    · exact (d2_cdf_transport_4_51).1
    · exact (d2_cdf_transport_4_52).1
    · exact (d2_cdf_transport_4_53).1
    · exact (d2_cdf_transport_4_54).1
    · exact (d2_cdf_transport_4_55).1
    · exact (d2_cdf_transport_4_56).1
    · exact (d2_cdf_transport_4_57).1
    · exact (d2_cdf_transport_4_58).1
    · exact (d2_cdf_transport_4_59).1
    · exact (d2_cdf_transport_4_60).1
    · exact (d2_cdf_transport_4_61).1
    · exact (d2_cdf_transport_4_62).1
    · exact (d2_cdf_transport_4_63).1
  · rw [d2_cdfHiFun4_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 4 m

/-- The lower transport for term 4, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_4 (m : ℕ) :
    ((d2_cdfLoFun 4 m : ℚ) : ℝ) ≤ d2_realMass 4 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_4_0).2
    · exact (d2_cdf_transport_4_1).2
    · exact (d2_cdf_transport_4_2).2
    · exact (d2_cdf_transport_4_3).2
    · exact (d2_cdf_transport_4_4).2
    · exact (d2_cdf_transport_4_5).2
    · exact (d2_cdf_transport_4_6).2
    · exact (d2_cdf_transport_4_7).2
    · exact (d2_cdf_transport_4_8).2
    · exact (d2_cdf_transport_4_9).2
    · exact (d2_cdf_transport_4_10).2
    · exact (d2_cdf_transport_4_11).2
    · exact (d2_cdf_transport_4_12).2
    · exact (d2_cdf_transport_4_13).2
    · exact (d2_cdf_transport_4_14).2
    · exact (d2_cdf_transport_4_15).2
    · exact (d2_cdf_transport_4_16).2
    · exact (d2_cdf_transport_4_17).2
    · exact (d2_cdf_transport_4_18).2
    · exact (d2_cdf_transport_4_19).2
    · exact (d2_cdf_transport_4_20).2
    · exact (d2_cdf_transport_4_21).2
    · exact (d2_cdf_transport_4_22).2
    · exact (d2_cdf_transport_4_23).2
    · exact (d2_cdf_transport_4_24).2
    · exact (d2_cdf_transport_4_25).2
    · exact (d2_cdf_transport_4_26).2
    · exact (d2_cdf_transport_4_27).2
    · exact (d2_cdf_transport_4_28).2
    · exact (d2_cdf_transport_4_29).2
    · exact (d2_cdf_transport_4_30).2
    · exact (d2_cdf_transport_4_31).2
    · exact (d2_cdf_transport_4_32).2
    · exact (d2_cdf_transport_4_33).2
    · exact (d2_cdf_transport_4_34).2
    · exact (d2_cdf_transport_4_35).2
    · exact (d2_cdf_transport_4_36).2
    · exact (d2_cdf_transport_4_37).2
    · exact (d2_cdf_transport_4_38).2
    · exact (d2_cdf_transport_4_39).2
    · exact (d2_cdf_transport_4_40).2
    · exact (d2_cdf_transport_4_41).2
    · exact (d2_cdf_transport_4_42).2
    · exact (d2_cdf_transport_4_43).2
    · exact (d2_cdf_transport_4_44).2
    · exact (d2_cdf_transport_4_45).2
    · exact (d2_cdf_transport_4_46).2
    · exact (d2_cdf_transport_4_47).2
    · exact (d2_cdf_transport_4_48).2
    · exact (d2_cdf_transport_4_49).2
    · exact (d2_cdf_transport_4_50).2
    · exact (d2_cdf_transport_4_51).2
    · exact (d2_cdf_transport_4_52).2
    · exact (d2_cdf_transport_4_53).2
    · exact (d2_cdf_transport_4_54).2
    · exact (d2_cdf_transport_4_55).2
    · exact (d2_cdf_transport_4_56).2
    · exact (d2_cdf_transport_4_57).2
    · exact (d2_cdf_transport_4_58).2
    · exact (d2_cdf_transport_4_59).2
    · exact (d2_cdf_transport_4_60).2
    · exact (d2_cdf_transport_4_61).2
    · exact (d2_cdf_transport_4_62).2
    · exact (d2_cdf_transport_4_63).2
  · rw [d2_cdfLoFun4_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 5, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_5 (m : ℕ) :
    d2_realMass 5 m ≤ ((d2_cdfHiFun 5 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_5_0).1
    · exact (d2_cdf_transport_5_1).1
    · exact (d2_cdf_transport_5_2).1
    · exact (d2_cdf_transport_5_3).1
    · exact (d2_cdf_transport_5_4).1
    · exact (d2_cdf_transport_5_5).1
    · exact (d2_cdf_transport_5_6).1
    · exact (d2_cdf_transport_5_7).1
    · exact (d2_cdf_transport_5_8).1
    · exact (d2_cdf_transport_5_9).1
    · exact (d2_cdf_transport_5_10).1
    · exact (d2_cdf_transport_5_11).1
    · exact (d2_cdf_transport_5_12).1
    · exact (d2_cdf_transport_5_13).1
    · exact (d2_cdf_transport_5_14).1
    · exact (d2_cdf_transport_5_15).1
    · exact (d2_cdf_transport_5_16).1
    · exact (d2_cdf_transport_5_17).1
    · exact (d2_cdf_transport_5_18).1
    · exact (d2_cdf_transport_5_19).1
    · exact (d2_cdf_transport_5_20).1
    · exact (d2_cdf_transport_5_21).1
    · exact (d2_cdf_transport_5_22).1
    · exact (d2_cdf_transport_5_23).1
    · exact (d2_cdf_transport_5_24).1
    · exact (d2_cdf_transport_5_25).1
    · exact (d2_cdf_transport_5_26).1
    · exact (d2_cdf_transport_5_27).1
    · exact (d2_cdf_transport_5_28).1
    · exact (d2_cdf_transport_5_29).1
    · exact (d2_cdf_transport_5_30).1
    · exact (d2_cdf_transport_5_31).1
    · exact (d2_cdf_transport_5_32).1
    · exact (d2_cdf_transport_5_33).1
    · exact (d2_cdf_transport_5_34).1
    · exact (d2_cdf_transport_5_35).1
    · exact (d2_cdf_transport_5_36).1
    · exact (d2_cdf_transport_5_37).1
    · exact (d2_cdf_transport_5_38).1
    · exact (d2_cdf_transport_5_39).1
    · exact (d2_cdf_transport_5_40).1
    · exact (d2_cdf_transport_5_41).1
    · exact (d2_cdf_transport_5_42).1
    · exact (d2_cdf_transport_5_43).1
    · exact (d2_cdf_transport_5_44).1
    · exact (d2_cdf_transport_5_45).1
    · exact (d2_cdf_transport_5_46).1
    · exact (d2_cdf_transport_5_47).1
    · exact (d2_cdf_transport_5_48).1
    · exact (d2_cdf_transport_5_49).1
    · exact (d2_cdf_transport_5_50).1
    · exact (d2_cdf_transport_5_51).1
    · exact (d2_cdf_transport_5_52).1
    · exact (d2_cdf_transport_5_53).1
    · exact (d2_cdf_transport_5_54).1
    · exact (d2_cdf_transport_5_55).1
    · exact (d2_cdf_transport_5_56).1
    · exact (d2_cdf_transport_5_57).1
    · exact (d2_cdf_transport_5_58).1
    · exact (d2_cdf_transport_5_59).1
    · exact (d2_cdf_transport_5_60).1
    · exact (d2_cdf_transport_5_61).1
    · exact (d2_cdf_transport_5_62).1
    · exact (d2_cdf_transport_5_63).1
  · rw [d2_cdfHiFun5_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 5 m

/-- The lower transport for term 5, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_5 (m : ℕ) :
    ((d2_cdfLoFun 5 m : ℚ) : ℝ) ≤ d2_realMass 5 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_5_0).2
    · exact (d2_cdf_transport_5_1).2
    · exact (d2_cdf_transport_5_2).2
    · exact (d2_cdf_transport_5_3).2
    · exact (d2_cdf_transport_5_4).2
    · exact (d2_cdf_transport_5_5).2
    · exact (d2_cdf_transport_5_6).2
    · exact (d2_cdf_transport_5_7).2
    · exact (d2_cdf_transport_5_8).2
    · exact (d2_cdf_transport_5_9).2
    · exact (d2_cdf_transport_5_10).2
    · exact (d2_cdf_transport_5_11).2
    · exact (d2_cdf_transport_5_12).2
    · exact (d2_cdf_transport_5_13).2
    · exact (d2_cdf_transport_5_14).2
    · exact (d2_cdf_transport_5_15).2
    · exact (d2_cdf_transport_5_16).2
    · exact (d2_cdf_transport_5_17).2
    · exact (d2_cdf_transport_5_18).2
    · exact (d2_cdf_transport_5_19).2
    · exact (d2_cdf_transport_5_20).2
    · exact (d2_cdf_transport_5_21).2
    · exact (d2_cdf_transport_5_22).2
    · exact (d2_cdf_transport_5_23).2
    · exact (d2_cdf_transport_5_24).2
    · exact (d2_cdf_transport_5_25).2
    · exact (d2_cdf_transport_5_26).2
    · exact (d2_cdf_transport_5_27).2
    · exact (d2_cdf_transport_5_28).2
    · exact (d2_cdf_transport_5_29).2
    · exact (d2_cdf_transport_5_30).2
    · exact (d2_cdf_transport_5_31).2
    · exact (d2_cdf_transport_5_32).2
    · exact (d2_cdf_transport_5_33).2
    · exact (d2_cdf_transport_5_34).2
    · exact (d2_cdf_transport_5_35).2
    · exact (d2_cdf_transport_5_36).2
    · exact (d2_cdf_transport_5_37).2
    · exact (d2_cdf_transport_5_38).2
    · exact (d2_cdf_transport_5_39).2
    · exact (d2_cdf_transport_5_40).2
    · exact (d2_cdf_transport_5_41).2
    · exact (d2_cdf_transport_5_42).2
    · exact (d2_cdf_transport_5_43).2
    · exact (d2_cdf_transport_5_44).2
    · exact (d2_cdf_transport_5_45).2
    · exact (d2_cdf_transport_5_46).2
    · exact (d2_cdf_transport_5_47).2
    · exact (d2_cdf_transport_5_48).2
    · exact (d2_cdf_transport_5_49).2
    · exact (d2_cdf_transport_5_50).2
    · exact (d2_cdf_transport_5_51).2
    · exact (d2_cdf_transport_5_52).2
    · exact (d2_cdf_transport_5_53).2
    · exact (d2_cdf_transport_5_54).2
    · exact (d2_cdf_transport_5_55).2
    · exact (d2_cdf_transport_5_56).2
    · exact (d2_cdf_transport_5_57).2
    · exact (d2_cdf_transport_5_58).2
    · exact (d2_cdf_transport_5_59).2
    · exact (d2_cdf_transport_5_60).2
    · exact (d2_cdf_transport_5_61).2
    · exact (d2_cdf_transport_5_62).2
    · exact (d2_cdf_transport_5_63).2
  · rw [d2_cdfLoFun5_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 6, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_6 (m : ℕ) :
    d2_realMass 6 m ≤ ((d2_cdfHiFun 6 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_6_0).1
    · exact (d2_cdf_transport_6_1).1
    · exact (d2_cdf_transport_6_2).1
    · exact (d2_cdf_transport_6_3).1
    · exact (d2_cdf_transport_6_4).1
    · exact (d2_cdf_transport_6_5).1
    · exact (d2_cdf_transport_6_6).1
    · exact (d2_cdf_transport_6_7).1
    · exact (d2_cdf_transport_6_8).1
    · exact (d2_cdf_transport_6_9).1
    · exact (d2_cdf_transport_6_10).1
    · exact (d2_cdf_transport_6_11).1
    · exact (d2_cdf_transport_6_12).1
    · exact (d2_cdf_transport_6_13).1
    · exact (d2_cdf_transport_6_14).1
    · exact (d2_cdf_transport_6_15).1
    · exact (d2_cdf_transport_6_16).1
    · exact (d2_cdf_transport_6_17).1
    · exact (d2_cdf_transport_6_18).1
    · exact (d2_cdf_transport_6_19).1
    · exact (d2_cdf_transport_6_20).1
    · exact (d2_cdf_transport_6_21).1
    · exact (d2_cdf_transport_6_22).1
    · exact (d2_cdf_transport_6_23).1
    · exact (d2_cdf_transport_6_24).1
    · exact (d2_cdf_transport_6_25).1
    · exact (d2_cdf_transport_6_26).1
    · exact (d2_cdf_transport_6_27).1
    · exact (d2_cdf_transport_6_28).1
    · exact (d2_cdf_transport_6_29).1
    · exact (d2_cdf_transport_6_30).1
    · exact (d2_cdf_transport_6_31).1
    · exact (d2_cdf_transport_6_32).1
    · exact (d2_cdf_transport_6_33).1
    · exact (d2_cdf_transport_6_34).1
    · exact (d2_cdf_transport_6_35).1
    · exact (d2_cdf_transport_6_36).1
    · exact (d2_cdf_transport_6_37).1
    · exact (d2_cdf_transport_6_38).1
    · exact (d2_cdf_transport_6_39).1
    · exact (d2_cdf_transport_6_40).1
    · exact (d2_cdf_transport_6_41).1
    · exact (d2_cdf_transport_6_42).1
    · exact (d2_cdf_transport_6_43).1
    · exact (d2_cdf_transport_6_44).1
    · exact (d2_cdf_transport_6_45).1
    · exact (d2_cdf_transport_6_46).1
    · exact (d2_cdf_transport_6_47).1
    · exact (d2_cdf_transport_6_48).1
    · exact (d2_cdf_transport_6_49).1
    · exact (d2_cdf_transport_6_50).1
    · exact (d2_cdf_transport_6_51).1
    · exact (d2_cdf_transport_6_52).1
    · exact (d2_cdf_transport_6_53).1
    · exact (d2_cdf_transport_6_54).1
    · exact (d2_cdf_transport_6_55).1
    · exact (d2_cdf_transport_6_56).1
    · exact (d2_cdf_transport_6_57).1
    · exact (d2_cdf_transport_6_58).1
    · exact (d2_cdf_transport_6_59).1
    · exact (d2_cdf_transport_6_60).1
    · exact (d2_cdf_transport_6_61).1
    · exact (d2_cdf_transport_6_62).1
    · exact (d2_cdf_transport_6_63).1
  · rw [d2_cdfHiFun6_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 6 m

/-- The lower transport for term 6, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_6 (m : ℕ) :
    ((d2_cdfLoFun 6 m : ℚ) : ℝ) ≤ d2_realMass 6 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_6_0).2
    · exact (d2_cdf_transport_6_1).2
    · exact (d2_cdf_transport_6_2).2
    · exact (d2_cdf_transport_6_3).2
    · exact (d2_cdf_transport_6_4).2
    · exact (d2_cdf_transport_6_5).2
    · exact (d2_cdf_transport_6_6).2
    · exact (d2_cdf_transport_6_7).2
    · exact (d2_cdf_transport_6_8).2
    · exact (d2_cdf_transport_6_9).2
    · exact (d2_cdf_transport_6_10).2
    · exact (d2_cdf_transport_6_11).2
    · exact (d2_cdf_transport_6_12).2
    · exact (d2_cdf_transport_6_13).2
    · exact (d2_cdf_transport_6_14).2
    · exact (d2_cdf_transport_6_15).2
    · exact (d2_cdf_transport_6_16).2
    · exact (d2_cdf_transport_6_17).2
    · exact (d2_cdf_transport_6_18).2
    · exact (d2_cdf_transport_6_19).2
    · exact (d2_cdf_transport_6_20).2
    · exact (d2_cdf_transport_6_21).2
    · exact (d2_cdf_transport_6_22).2
    · exact (d2_cdf_transport_6_23).2
    · exact (d2_cdf_transport_6_24).2
    · exact (d2_cdf_transport_6_25).2
    · exact (d2_cdf_transport_6_26).2
    · exact (d2_cdf_transport_6_27).2
    · exact (d2_cdf_transport_6_28).2
    · exact (d2_cdf_transport_6_29).2
    · exact (d2_cdf_transport_6_30).2
    · exact (d2_cdf_transport_6_31).2
    · exact (d2_cdf_transport_6_32).2
    · exact (d2_cdf_transport_6_33).2
    · exact (d2_cdf_transport_6_34).2
    · exact (d2_cdf_transport_6_35).2
    · exact (d2_cdf_transport_6_36).2
    · exact (d2_cdf_transport_6_37).2
    · exact (d2_cdf_transport_6_38).2
    · exact (d2_cdf_transport_6_39).2
    · exact (d2_cdf_transport_6_40).2
    · exact (d2_cdf_transport_6_41).2
    · exact (d2_cdf_transport_6_42).2
    · exact (d2_cdf_transport_6_43).2
    · exact (d2_cdf_transport_6_44).2
    · exact (d2_cdf_transport_6_45).2
    · exact (d2_cdf_transport_6_46).2
    · exact (d2_cdf_transport_6_47).2
    · exact (d2_cdf_transport_6_48).2
    · exact (d2_cdf_transport_6_49).2
    · exact (d2_cdf_transport_6_50).2
    · exact (d2_cdf_transport_6_51).2
    · exact (d2_cdf_transport_6_52).2
    · exact (d2_cdf_transport_6_53).2
    · exact (d2_cdf_transport_6_54).2
    · exact (d2_cdf_transport_6_55).2
    · exact (d2_cdf_transport_6_56).2
    · exact (d2_cdf_transport_6_57).2
    · exact (d2_cdf_transport_6_58).2
    · exact (d2_cdf_transport_6_59).2
    · exact (d2_cdf_transport_6_60).2
    · exact (d2_cdf_transport_6_61).2
    · exact (d2_cdf_transport_6_62).2
    · exact (d2_cdf_transport_6_63).2
  · rw [d2_cdfLoFun6_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 7, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_7 (m : ℕ) :
    d2_realMass 7 m ≤ ((d2_cdfHiFun 7 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_7_0).1
    · exact (d2_cdf_transport_7_1).1
    · exact (d2_cdf_transport_7_2).1
    · exact (d2_cdf_transport_7_3).1
    · exact (d2_cdf_transport_7_4).1
    · exact (d2_cdf_transport_7_5).1
    · exact (d2_cdf_transport_7_6).1
    · exact (d2_cdf_transport_7_7).1
    · exact (d2_cdf_transport_7_8).1
    · exact (d2_cdf_transport_7_9).1
    · exact (d2_cdf_transport_7_10).1
    · exact (d2_cdf_transport_7_11).1
    · exact (d2_cdf_transport_7_12).1
    · exact (d2_cdf_transport_7_13).1
    · exact (d2_cdf_transport_7_14).1
    · exact (d2_cdf_transport_7_15).1
    · exact (d2_cdf_transport_7_16).1
    · exact (d2_cdf_transport_7_17).1
    · exact (d2_cdf_transport_7_18).1
    · exact (d2_cdf_transport_7_19).1
    · exact (d2_cdf_transport_7_20).1
    · exact (d2_cdf_transport_7_21).1
    · exact (d2_cdf_transport_7_22).1
    · exact (d2_cdf_transport_7_23).1
    · exact (d2_cdf_transport_7_24).1
    · exact (d2_cdf_transport_7_25).1
    · exact (d2_cdf_transport_7_26).1
    · exact (d2_cdf_transport_7_27).1
    · exact (d2_cdf_transport_7_28).1
    · exact (d2_cdf_transport_7_29).1
    · exact (d2_cdf_transport_7_30).1
    · exact (d2_cdf_transport_7_31).1
    · exact (d2_cdf_transport_7_32).1
    · exact (d2_cdf_transport_7_33).1
    · exact (d2_cdf_transport_7_34).1
    · exact (d2_cdf_transport_7_35).1
    · exact (d2_cdf_transport_7_36).1
    · exact (d2_cdf_transport_7_37).1
    · exact (d2_cdf_transport_7_38).1
    · exact (d2_cdf_transport_7_39).1
    · exact (d2_cdf_transport_7_40).1
    · exact (d2_cdf_transport_7_41).1
    · exact (d2_cdf_transport_7_42).1
    · exact (d2_cdf_transport_7_43).1
    · exact (d2_cdf_transport_7_44).1
    · exact (d2_cdf_transport_7_45).1
    · exact (d2_cdf_transport_7_46).1
    · exact (d2_cdf_transport_7_47).1
    · exact (d2_cdf_transport_7_48).1
    · exact (d2_cdf_transport_7_49).1
    · exact (d2_cdf_transport_7_50).1
    · exact (d2_cdf_transport_7_51).1
    · exact (d2_cdf_transport_7_52).1
    · exact (d2_cdf_transport_7_53).1
    · exact (d2_cdf_transport_7_54).1
    · exact (d2_cdf_transport_7_55).1
    · exact (d2_cdf_transport_7_56).1
    · exact (d2_cdf_transport_7_57).1
    · exact (d2_cdf_transport_7_58).1
    · exact (d2_cdf_transport_7_59).1
    · exact (d2_cdf_transport_7_60).1
    · exact (d2_cdf_transport_7_61).1
    · exact (d2_cdf_transport_7_62).1
    · exact (d2_cdf_transport_7_63).1
  · rw [d2_cdfHiFun7_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 7 m

/-- The lower transport for term 7, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_7 (m : ℕ) :
    ((d2_cdfLoFun 7 m : ℚ) : ℝ) ≤ d2_realMass 7 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_7_0).2
    · exact (d2_cdf_transport_7_1).2
    · exact (d2_cdf_transport_7_2).2
    · exact (d2_cdf_transport_7_3).2
    · exact (d2_cdf_transport_7_4).2
    · exact (d2_cdf_transport_7_5).2
    · exact (d2_cdf_transport_7_6).2
    · exact (d2_cdf_transport_7_7).2
    · exact (d2_cdf_transport_7_8).2
    · exact (d2_cdf_transport_7_9).2
    · exact (d2_cdf_transport_7_10).2
    · exact (d2_cdf_transport_7_11).2
    · exact (d2_cdf_transport_7_12).2
    · exact (d2_cdf_transport_7_13).2
    · exact (d2_cdf_transport_7_14).2
    · exact (d2_cdf_transport_7_15).2
    · exact (d2_cdf_transport_7_16).2
    · exact (d2_cdf_transport_7_17).2
    · exact (d2_cdf_transport_7_18).2
    · exact (d2_cdf_transport_7_19).2
    · exact (d2_cdf_transport_7_20).2
    · exact (d2_cdf_transport_7_21).2
    · exact (d2_cdf_transport_7_22).2
    · exact (d2_cdf_transport_7_23).2
    · exact (d2_cdf_transport_7_24).2
    · exact (d2_cdf_transport_7_25).2
    · exact (d2_cdf_transport_7_26).2
    · exact (d2_cdf_transport_7_27).2
    · exact (d2_cdf_transport_7_28).2
    · exact (d2_cdf_transport_7_29).2
    · exact (d2_cdf_transport_7_30).2
    · exact (d2_cdf_transport_7_31).2
    · exact (d2_cdf_transport_7_32).2
    · exact (d2_cdf_transport_7_33).2
    · exact (d2_cdf_transport_7_34).2
    · exact (d2_cdf_transport_7_35).2
    · exact (d2_cdf_transport_7_36).2
    · exact (d2_cdf_transport_7_37).2
    · exact (d2_cdf_transport_7_38).2
    · exact (d2_cdf_transport_7_39).2
    · exact (d2_cdf_transport_7_40).2
    · exact (d2_cdf_transport_7_41).2
    · exact (d2_cdf_transport_7_42).2
    · exact (d2_cdf_transport_7_43).2
    · exact (d2_cdf_transport_7_44).2
    · exact (d2_cdf_transport_7_45).2
    · exact (d2_cdf_transport_7_46).2
    · exact (d2_cdf_transport_7_47).2
    · exact (d2_cdf_transport_7_48).2
    · exact (d2_cdf_transport_7_49).2
    · exact (d2_cdf_transport_7_50).2
    · exact (d2_cdf_transport_7_51).2
    · exact (d2_cdf_transport_7_52).2
    · exact (d2_cdf_transport_7_53).2
    · exact (d2_cdf_transport_7_54).2
    · exact (d2_cdf_transport_7_55).2
    · exact (d2_cdf_transport_7_56).2
    · exact (d2_cdf_transport_7_57).2
    · exact (d2_cdf_transport_7_58).2
    · exact (d2_cdf_transport_7_59).2
    · exact (d2_cdf_transport_7_60).2
    · exact (d2_cdf_transport_7_61).2
    · exact (d2_cdf_transport_7_62).2
    · exact (d2_cdf_transport_7_63).2
  · rw [d2_cdfLoFun7_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 8, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_8 (m : ℕ) :
    d2_realMass 8 m ≤ ((d2_cdfHiFun 8 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_8_0).1
    · exact (d2_cdf_transport_8_1).1
    · exact (d2_cdf_transport_8_2).1
    · exact (d2_cdf_transport_8_3).1
    · exact (d2_cdf_transport_8_4).1
    · exact (d2_cdf_transport_8_5).1
    · exact (d2_cdf_transport_8_6).1
    · exact (d2_cdf_transport_8_7).1
    · exact (d2_cdf_transport_8_8).1
    · exact (d2_cdf_transport_8_9).1
    · exact (d2_cdf_transport_8_10).1
    · exact (d2_cdf_transport_8_11).1
    · exact (d2_cdf_transport_8_12).1
    · exact (d2_cdf_transport_8_13).1
    · exact (d2_cdf_transport_8_14).1
    · exact (d2_cdf_transport_8_15).1
    · exact (d2_cdf_transport_8_16).1
    · exact (d2_cdf_transport_8_17).1
    · exact (d2_cdf_transport_8_18).1
    · exact (d2_cdf_transport_8_19).1
    · exact (d2_cdf_transport_8_20).1
    · exact (d2_cdf_transport_8_21).1
    · exact (d2_cdf_transport_8_22).1
    · exact (d2_cdf_transport_8_23).1
    · exact (d2_cdf_transport_8_24).1
    · exact (d2_cdf_transport_8_25).1
    · exact (d2_cdf_transport_8_26).1
    · exact (d2_cdf_transport_8_27).1
    · exact (d2_cdf_transport_8_28).1
    · exact (d2_cdf_transport_8_29).1
    · exact (d2_cdf_transport_8_30).1
    · exact (d2_cdf_transport_8_31).1
    · exact (d2_cdf_transport_8_32).1
    · exact (d2_cdf_transport_8_33).1
    · exact (d2_cdf_transport_8_34).1
    · exact (d2_cdf_transport_8_35).1
    · exact (d2_cdf_transport_8_36).1
    · exact (d2_cdf_transport_8_37).1
    · exact (d2_cdf_transport_8_38).1
    · exact (d2_cdf_transport_8_39).1
    · exact (d2_cdf_transport_8_40).1
    · exact (d2_cdf_transport_8_41).1
    · exact (d2_cdf_transport_8_42).1
    · exact (d2_cdf_transport_8_43).1
    · exact (d2_cdf_transport_8_44).1
    · exact (d2_cdf_transport_8_45).1
    · exact (d2_cdf_transport_8_46).1
    · exact (d2_cdf_transport_8_47).1
    · exact (d2_cdf_transport_8_48).1
    · exact (d2_cdf_transport_8_49).1
    · exact (d2_cdf_transport_8_50).1
    · exact (d2_cdf_transport_8_51).1
    · exact (d2_cdf_transport_8_52).1
    · exact (d2_cdf_transport_8_53).1
    · exact (d2_cdf_transport_8_54).1
    · exact (d2_cdf_transport_8_55).1
    · exact (d2_cdf_transport_8_56).1
    · exact (d2_cdf_transport_8_57).1
    · exact (d2_cdf_transport_8_58).1
    · exact (d2_cdf_transport_8_59).1
    · exact (d2_cdf_transport_8_60).1
    · exact (d2_cdf_transport_8_61).1
    · exact (d2_cdf_transport_8_62).1
    · exact (d2_cdf_transport_8_63).1
  · rw [d2_cdfHiFun8_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 8 m

/-- The lower transport for term 8, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_8 (m : ℕ) :
    ((d2_cdfLoFun 8 m : ℚ) : ℝ) ≤ d2_realMass 8 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_8_0).2
    · exact (d2_cdf_transport_8_1).2
    · exact (d2_cdf_transport_8_2).2
    · exact (d2_cdf_transport_8_3).2
    · exact (d2_cdf_transport_8_4).2
    · exact (d2_cdf_transport_8_5).2
    · exact (d2_cdf_transport_8_6).2
    · exact (d2_cdf_transport_8_7).2
    · exact (d2_cdf_transport_8_8).2
    · exact (d2_cdf_transport_8_9).2
    · exact (d2_cdf_transport_8_10).2
    · exact (d2_cdf_transport_8_11).2
    · exact (d2_cdf_transport_8_12).2
    · exact (d2_cdf_transport_8_13).2
    · exact (d2_cdf_transport_8_14).2
    · exact (d2_cdf_transport_8_15).2
    · exact (d2_cdf_transport_8_16).2
    · exact (d2_cdf_transport_8_17).2
    · exact (d2_cdf_transport_8_18).2
    · exact (d2_cdf_transport_8_19).2
    · exact (d2_cdf_transport_8_20).2
    · exact (d2_cdf_transport_8_21).2
    · exact (d2_cdf_transport_8_22).2
    · exact (d2_cdf_transport_8_23).2
    · exact (d2_cdf_transport_8_24).2
    · exact (d2_cdf_transport_8_25).2
    · exact (d2_cdf_transport_8_26).2
    · exact (d2_cdf_transport_8_27).2
    · exact (d2_cdf_transport_8_28).2
    · exact (d2_cdf_transport_8_29).2
    · exact (d2_cdf_transport_8_30).2
    · exact (d2_cdf_transport_8_31).2
    · exact (d2_cdf_transport_8_32).2
    · exact (d2_cdf_transport_8_33).2
    · exact (d2_cdf_transport_8_34).2
    · exact (d2_cdf_transport_8_35).2
    · exact (d2_cdf_transport_8_36).2
    · exact (d2_cdf_transport_8_37).2
    · exact (d2_cdf_transport_8_38).2
    · exact (d2_cdf_transport_8_39).2
    · exact (d2_cdf_transport_8_40).2
    · exact (d2_cdf_transport_8_41).2
    · exact (d2_cdf_transport_8_42).2
    · exact (d2_cdf_transport_8_43).2
    · exact (d2_cdf_transport_8_44).2
    · exact (d2_cdf_transport_8_45).2
    · exact (d2_cdf_transport_8_46).2
    · exact (d2_cdf_transport_8_47).2
    · exact (d2_cdf_transport_8_48).2
    · exact (d2_cdf_transport_8_49).2
    · exact (d2_cdf_transport_8_50).2
    · exact (d2_cdf_transport_8_51).2
    · exact (d2_cdf_transport_8_52).2
    · exact (d2_cdf_transport_8_53).2
    · exact (d2_cdf_transport_8_54).2
    · exact (d2_cdf_transport_8_55).2
    · exact (d2_cdf_transport_8_56).2
    · exact (d2_cdf_transport_8_57).2
    · exact (d2_cdf_transport_8_58).2
    · exact (d2_cdf_transport_8_59).2
    · exact (d2_cdf_transport_8_60).2
    · exact (d2_cdf_transport_8_61).2
    · exact (d2_cdf_transport_8_62).2
    · exact (d2_cdf_transport_8_63).2
  · rw [d2_cdfLoFun8_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 9, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_9 (m : ℕ) :
    d2_realMass 9 m ≤ ((d2_cdfHiFun 9 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_9_0).1
    · exact (d2_cdf_transport_9_1).1
    · exact (d2_cdf_transport_9_2).1
    · exact (d2_cdf_transport_9_3).1
    · exact (d2_cdf_transport_9_4).1
    · exact (d2_cdf_transport_9_5).1
    · exact (d2_cdf_transport_9_6).1
    · exact (d2_cdf_transport_9_7).1
    · exact (d2_cdf_transport_9_8).1
    · exact (d2_cdf_transport_9_9).1
    · exact (d2_cdf_transport_9_10).1
    · exact (d2_cdf_transport_9_11).1
    · exact (d2_cdf_transport_9_12).1
    · exact (d2_cdf_transport_9_13).1
    · exact (d2_cdf_transport_9_14).1
    · exact (d2_cdf_transport_9_15).1
    · exact (d2_cdf_transport_9_16).1
    · exact (d2_cdf_transport_9_17).1
    · exact (d2_cdf_transport_9_18).1
    · exact (d2_cdf_transport_9_19).1
    · exact (d2_cdf_transport_9_20).1
    · exact (d2_cdf_transport_9_21).1
    · exact (d2_cdf_transport_9_22).1
    · exact (d2_cdf_transport_9_23).1
    · exact (d2_cdf_transport_9_24).1
    · exact (d2_cdf_transport_9_25).1
    · exact (d2_cdf_transport_9_26).1
    · exact (d2_cdf_transport_9_27).1
    · exact (d2_cdf_transport_9_28).1
    · exact (d2_cdf_transport_9_29).1
    · exact (d2_cdf_transport_9_30).1
    · exact (d2_cdf_transport_9_31).1
    · exact (d2_cdf_transport_9_32).1
    · exact (d2_cdf_transport_9_33).1
    · exact (d2_cdf_transport_9_34).1
    · exact (d2_cdf_transport_9_35).1
    · exact (d2_cdf_transport_9_36).1
    · exact (d2_cdf_transport_9_37).1
    · exact (d2_cdf_transport_9_38).1
    · exact (d2_cdf_transport_9_39).1
    · exact (d2_cdf_transport_9_40).1
    · exact (d2_cdf_transport_9_41).1
    · exact (d2_cdf_transport_9_42).1
    · exact (d2_cdf_transport_9_43).1
    · exact (d2_cdf_transport_9_44).1
    · exact (d2_cdf_transport_9_45).1
    · exact (d2_cdf_transport_9_46).1
    · exact (d2_cdf_transport_9_47).1
    · exact (d2_cdf_transport_9_48).1
    · exact (d2_cdf_transport_9_49).1
    · exact (d2_cdf_transport_9_50).1
    · exact (d2_cdf_transport_9_51).1
    · exact (d2_cdf_transport_9_52).1
    · exact (d2_cdf_transport_9_53).1
    · exact (d2_cdf_transport_9_54).1
    · exact (d2_cdf_transport_9_55).1
    · exact (d2_cdf_transport_9_56).1
    · exact (d2_cdf_transport_9_57).1
    · exact (d2_cdf_transport_9_58).1
    · exact (d2_cdf_transport_9_59).1
    · exact (d2_cdf_transport_9_60).1
    · exact (d2_cdf_transport_9_61).1
    · exact (d2_cdf_transport_9_62).1
    · exact (d2_cdf_transport_9_63).1
  · rw [d2_cdfHiFun9_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 9 m

/-- The lower transport for term 9, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_9 (m : ℕ) :
    ((d2_cdfLoFun 9 m : ℚ) : ℝ) ≤ d2_realMass 9 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_9_0).2
    · exact (d2_cdf_transport_9_1).2
    · exact (d2_cdf_transport_9_2).2
    · exact (d2_cdf_transport_9_3).2
    · exact (d2_cdf_transport_9_4).2
    · exact (d2_cdf_transport_9_5).2
    · exact (d2_cdf_transport_9_6).2
    · exact (d2_cdf_transport_9_7).2
    · exact (d2_cdf_transport_9_8).2
    · exact (d2_cdf_transport_9_9).2
    · exact (d2_cdf_transport_9_10).2
    · exact (d2_cdf_transport_9_11).2
    · exact (d2_cdf_transport_9_12).2
    · exact (d2_cdf_transport_9_13).2
    · exact (d2_cdf_transport_9_14).2
    · exact (d2_cdf_transport_9_15).2
    · exact (d2_cdf_transport_9_16).2
    · exact (d2_cdf_transport_9_17).2
    · exact (d2_cdf_transport_9_18).2
    · exact (d2_cdf_transport_9_19).2
    · exact (d2_cdf_transport_9_20).2
    · exact (d2_cdf_transport_9_21).2
    · exact (d2_cdf_transport_9_22).2
    · exact (d2_cdf_transport_9_23).2
    · exact (d2_cdf_transport_9_24).2
    · exact (d2_cdf_transport_9_25).2
    · exact (d2_cdf_transport_9_26).2
    · exact (d2_cdf_transport_9_27).2
    · exact (d2_cdf_transport_9_28).2
    · exact (d2_cdf_transport_9_29).2
    · exact (d2_cdf_transport_9_30).2
    · exact (d2_cdf_transport_9_31).2
    · exact (d2_cdf_transport_9_32).2
    · exact (d2_cdf_transport_9_33).2
    · exact (d2_cdf_transport_9_34).2
    · exact (d2_cdf_transport_9_35).2
    · exact (d2_cdf_transport_9_36).2
    · exact (d2_cdf_transport_9_37).2
    · exact (d2_cdf_transport_9_38).2
    · exact (d2_cdf_transport_9_39).2
    · exact (d2_cdf_transport_9_40).2
    · exact (d2_cdf_transport_9_41).2
    · exact (d2_cdf_transport_9_42).2
    · exact (d2_cdf_transport_9_43).2
    · exact (d2_cdf_transport_9_44).2
    · exact (d2_cdf_transport_9_45).2
    · exact (d2_cdf_transport_9_46).2
    · exact (d2_cdf_transport_9_47).2
    · exact (d2_cdf_transport_9_48).2
    · exact (d2_cdf_transport_9_49).2
    · exact (d2_cdf_transport_9_50).2
    · exact (d2_cdf_transport_9_51).2
    · exact (d2_cdf_transport_9_52).2
    · exact (d2_cdf_transport_9_53).2
    · exact (d2_cdf_transport_9_54).2
    · exact (d2_cdf_transport_9_55).2
    · exact (d2_cdf_transport_9_56).2
    · exact (d2_cdf_transport_9_57).2
    · exact (d2_cdf_transport_9_58).2
    · exact (d2_cdf_transport_9_59).2
    · exact (d2_cdf_transport_9_60).2
    · exact (d2_cdf_transport_9_61).2
    · exact (d2_cdf_transport_9_62).2
    · exact (d2_cdf_transport_9_63).2
  · rw [d2_cdfLoFun9_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 10, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_10 (m : ℕ) :
    d2_realMass 10 m ≤ ((d2_cdfHiFun 10 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_10_0).1
    · exact (d2_cdf_transport_10_1).1
    · exact (d2_cdf_transport_10_2).1
    · exact (d2_cdf_transport_10_3).1
    · exact (d2_cdf_transport_10_4).1
    · exact (d2_cdf_transport_10_5).1
    · exact (d2_cdf_transport_10_6).1
    · exact (d2_cdf_transport_10_7).1
    · exact (d2_cdf_transport_10_8).1
    · exact (d2_cdf_transport_10_9).1
    · exact (d2_cdf_transport_10_10).1
    · exact (d2_cdf_transport_10_11).1
    · exact (d2_cdf_transport_10_12).1
    · exact (d2_cdf_transport_10_13).1
    · exact (d2_cdf_transport_10_14).1
    · exact (d2_cdf_transport_10_15).1
    · exact (d2_cdf_transport_10_16).1
    · exact (d2_cdf_transport_10_17).1
    · exact (d2_cdf_transport_10_18).1
    · exact (d2_cdf_transport_10_19).1
    · exact (d2_cdf_transport_10_20).1
    · exact (d2_cdf_transport_10_21).1
    · exact (d2_cdf_transport_10_22).1
    · exact (d2_cdf_transport_10_23).1
    · exact (d2_cdf_transport_10_24).1
    · exact (d2_cdf_transport_10_25).1
    · exact (d2_cdf_transport_10_26).1
    · exact (d2_cdf_transport_10_27).1
    · exact (d2_cdf_transport_10_28).1
    · exact (d2_cdf_transport_10_29).1
    · exact (d2_cdf_transport_10_30).1
    · exact (d2_cdf_transport_10_31).1
    · exact (d2_cdf_transport_10_32).1
    · exact (d2_cdf_transport_10_33).1
    · exact (d2_cdf_transport_10_34).1
    · exact (d2_cdf_transport_10_35).1
    · exact (d2_cdf_transport_10_36).1
    · exact (d2_cdf_transport_10_37).1
    · exact (d2_cdf_transport_10_38).1
    · exact (d2_cdf_transport_10_39).1
    · exact (d2_cdf_transport_10_40).1
    · exact (d2_cdf_transport_10_41).1
    · exact (d2_cdf_transport_10_42).1
    · exact (d2_cdf_transport_10_43).1
    · exact (d2_cdf_transport_10_44).1
    · exact (d2_cdf_transport_10_45).1
    · exact (d2_cdf_transport_10_46).1
    · exact (d2_cdf_transport_10_47).1
    · exact (d2_cdf_transport_10_48).1
    · exact (d2_cdf_transport_10_49).1
    · exact (d2_cdf_transport_10_50).1
    · exact (d2_cdf_transport_10_51).1
    · exact (d2_cdf_transport_10_52).1
    · exact (d2_cdf_transport_10_53).1
    · exact (d2_cdf_transport_10_54).1
    · exact (d2_cdf_transport_10_55).1
    · exact (d2_cdf_transport_10_56).1
    · exact (d2_cdf_transport_10_57).1
    · exact (d2_cdf_transport_10_58).1
    · exact (d2_cdf_transport_10_59).1
    · exact (d2_cdf_transport_10_60).1
    · exact (d2_cdf_transport_10_61).1
    · exact (d2_cdf_transport_10_62).1
    · exact (d2_cdf_transport_10_63).1
  · rw [d2_cdfHiFun10_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 10 m

/-- The lower transport for term 10, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_10 (m : ℕ) :
    ((d2_cdfLoFun 10 m : ℚ) : ℝ) ≤ d2_realMass 10 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_10_0).2
    · exact (d2_cdf_transport_10_1).2
    · exact (d2_cdf_transport_10_2).2
    · exact (d2_cdf_transport_10_3).2
    · exact (d2_cdf_transport_10_4).2
    · exact (d2_cdf_transport_10_5).2
    · exact (d2_cdf_transport_10_6).2
    · exact (d2_cdf_transport_10_7).2
    · exact (d2_cdf_transport_10_8).2
    · exact (d2_cdf_transport_10_9).2
    · exact (d2_cdf_transport_10_10).2
    · exact (d2_cdf_transport_10_11).2
    · exact (d2_cdf_transport_10_12).2
    · exact (d2_cdf_transport_10_13).2
    · exact (d2_cdf_transport_10_14).2
    · exact (d2_cdf_transport_10_15).2
    · exact (d2_cdf_transport_10_16).2
    · exact (d2_cdf_transport_10_17).2
    · exact (d2_cdf_transport_10_18).2
    · exact (d2_cdf_transport_10_19).2
    · exact (d2_cdf_transport_10_20).2
    · exact (d2_cdf_transport_10_21).2
    · exact (d2_cdf_transport_10_22).2
    · exact (d2_cdf_transport_10_23).2
    · exact (d2_cdf_transport_10_24).2
    · exact (d2_cdf_transport_10_25).2
    · exact (d2_cdf_transport_10_26).2
    · exact (d2_cdf_transport_10_27).2
    · exact (d2_cdf_transport_10_28).2
    · exact (d2_cdf_transport_10_29).2
    · exact (d2_cdf_transport_10_30).2
    · exact (d2_cdf_transport_10_31).2
    · exact (d2_cdf_transport_10_32).2
    · exact (d2_cdf_transport_10_33).2
    · exact (d2_cdf_transport_10_34).2
    · exact (d2_cdf_transport_10_35).2
    · exact (d2_cdf_transport_10_36).2
    · exact (d2_cdf_transport_10_37).2
    · exact (d2_cdf_transport_10_38).2
    · exact (d2_cdf_transport_10_39).2
    · exact (d2_cdf_transport_10_40).2
    · exact (d2_cdf_transport_10_41).2
    · exact (d2_cdf_transport_10_42).2
    · exact (d2_cdf_transport_10_43).2
    · exact (d2_cdf_transport_10_44).2
    · exact (d2_cdf_transport_10_45).2
    · exact (d2_cdf_transport_10_46).2
    · exact (d2_cdf_transport_10_47).2
    · exact (d2_cdf_transport_10_48).2
    · exact (d2_cdf_transport_10_49).2
    · exact (d2_cdf_transport_10_50).2
    · exact (d2_cdf_transport_10_51).2
    · exact (d2_cdf_transport_10_52).2
    · exact (d2_cdf_transport_10_53).2
    · exact (d2_cdf_transport_10_54).2
    · exact (d2_cdf_transport_10_55).2
    · exact (d2_cdf_transport_10_56).2
    · exact (d2_cdf_transport_10_57).2
    · exact (d2_cdf_transport_10_58).2
    · exact (d2_cdf_transport_10_59).2
    · exact (d2_cdf_transport_10_60).2
    · exact (d2_cdf_transport_10_61).2
    · exact (d2_cdf_transport_10_62).2
    · exact (d2_cdf_transport_10_63).2
  · rw [d2_cdfLoFun10_of_ge m hm]
    norm_num
    exact measureReal_nonneg

/-! ## §2 The `∀ m` transports -/

/-- The upper transport for term 11, for every `m : ℕ`. -/
theorem d2_cdf_transport_hi_11 (m : ℕ) :
    d2_realMass 11 m ≤ ((d2_cdfHiFun 11 m : ℚ) : ℝ) := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_11_0).1
    · exact (d2_cdf_transport_11_1).1
    · exact (d2_cdf_transport_11_2).1
    · exact (d2_cdf_transport_11_3).1
    · exact (d2_cdf_transport_11_4).1
    · exact (d2_cdf_transport_11_5).1
    · exact (d2_cdf_transport_11_6).1
    · exact (d2_cdf_transport_11_7).1
    · exact (d2_cdf_transport_11_8).1
    · exact (d2_cdf_transport_11_9).1
    · exact (d2_cdf_transport_11_10).1
    · exact (d2_cdf_transport_11_11).1
    · exact (d2_cdf_transport_11_12).1
    · exact (d2_cdf_transport_11_13).1
    · exact (d2_cdf_transport_11_14).1
    · exact (d2_cdf_transport_11_15).1
    · exact (d2_cdf_transport_11_16).1
    · exact (d2_cdf_transport_11_17).1
    · exact (d2_cdf_transport_11_18).1
    · exact (d2_cdf_transport_11_19).1
    · exact (d2_cdf_transport_11_20).1
    · exact (d2_cdf_transport_11_21).1
    · exact (d2_cdf_transport_11_22).1
    · exact (d2_cdf_transport_11_23).1
    · exact (d2_cdf_transport_11_24).1
    · exact (d2_cdf_transport_11_25).1
    · exact (d2_cdf_transport_11_26).1
    · exact (d2_cdf_transport_11_27).1
    · exact (d2_cdf_transport_11_28).1
    · exact (d2_cdf_transport_11_29).1
    · exact (d2_cdf_transport_11_30).1
    · exact (d2_cdf_transport_11_31).1
    · exact (d2_cdf_transport_11_32).1
    · exact (d2_cdf_transport_11_33).1
    · exact (d2_cdf_transport_11_34).1
    · exact (d2_cdf_transport_11_35).1
    · exact (d2_cdf_transport_11_36).1
    · exact (d2_cdf_transport_11_37).1
    · exact (d2_cdf_transport_11_38).1
    · exact (d2_cdf_transport_11_39).1
    · exact (d2_cdf_transport_11_40).1
    · exact (d2_cdf_transport_11_41).1
    · exact (d2_cdf_transport_11_42).1
    · exact (d2_cdf_transport_11_43).1
    · exact (d2_cdf_transport_11_44).1
    · exact (d2_cdf_transport_11_45).1
    · exact (d2_cdf_transport_11_46).1
    · exact (d2_cdf_transport_11_47).1
    · exact (d2_cdf_transport_11_48).1
    · exact (d2_cdf_transport_11_49).1
    · exact (d2_cdf_transport_11_50).1
    · exact (d2_cdf_transport_11_51).1
    · exact (d2_cdf_transport_11_52).1
    · exact (d2_cdf_transport_11_53).1
    · exact (d2_cdf_transport_11_54).1
    · exact (d2_cdf_transport_11_55).1
    · exact (d2_cdf_transport_11_56).1
    · exact (d2_cdf_transport_11_57).1
    · exact (d2_cdf_transport_11_58).1
    · exact (d2_cdf_transport_11_59).1
    · exact (d2_cdf_transport_11_60).1
    · exact (d2_cdf_transport_11_61).1
    · exact (d2_cdf_transport_11_62).1
    · exact (d2_cdf_transport_11_63).1
  · rw [d2_cdfHiFun11_of_ge m hm]
    norm_num
    exact d2_realMass_le_one 11 m

/-- The lower transport for term 11, for every `m : ℕ`. -/
theorem d2_cdf_transport_lo_11 (m : ℕ) :
    ((d2_cdfLoFun 11 m : ℚ) : ℝ) ≤ d2_realMass 11 m := by
  by_cases hm : m < 64
  · interval_cases m
    · exact (d2_cdf_transport_11_0).2
    · exact (d2_cdf_transport_11_1).2
    · exact (d2_cdf_transport_11_2).2
    · exact (d2_cdf_transport_11_3).2
    · exact (d2_cdf_transport_11_4).2
    · exact (d2_cdf_transport_11_5).2
    · exact (d2_cdf_transport_11_6).2
    · exact (d2_cdf_transport_11_7).2
    · exact (d2_cdf_transport_11_8).2
    · exact (d2_cdf_transport_11_9).2
    · exact (d2_cdf_transport_11_10).2
    · exact (d2_cdf_transport_11_11).2
    · exact (d2_cdf_transport_11_12).2
    · exact (d2_cdf_transport_11_13).2
    · exact (d2_cdf_transport_11_14).2
    · exact (d2_cdf_transport_11_15).2
    · exact (d2_cdf_transport_11_16).2
    · exact (d2_cdf_transport_11_17).2
    · exact (d2_cdf_transport_11_18).2
    · exact (d2_cdf_transport_11_19).2
    · exact (d2_cdf_transport_11_20).2
    · exact (d2_cdf_transport_11_21).2
    · exact (d2_cdf_transport_11_22).2
    · exact (d2_cdf_transport_11_23).2
    · exact (d2_cdf_transport_11_24).2
    · exact (d2_cdf_transport_11_25).2
    · exact (d2_cdf_transport_11_26).2
    · exact (d2_cdf_transport_11_27).2
    · exact (d2_cdf_transport_11_28).2
    · exact (d2_cdf_transport_11_29).2
    · exact (d2_cdf_transport_11_30).2
    · exact (d2_cdf_transport_11_31).2
    · exact (d2_cdf_transport_11_32).2
    · exact (d2_cdf_transport_11_33).2
    · exact (d2_cdf_transport_11_34).2
    · exact (d2_cdf_transport_11_35).2
    · exact (d2_cdf_transport_11_36).2
    · exact (d2_cdf_transport_11_37).2
    · exact (d2_cdf_transport_11_38).2
    · exact (d2_cdf_transport_11_39).2
    · exact (d2_cdf_transport_11_40).2
    · exact (d2_cdf_transport_11_41).2
    · exact (d2_cdf_transport_11_42).2
    · exact (d2_cdf_transport_11_43).2
    · exact (d2_cdf_transport_11_44).2
    · exact (d2_cdf_transport_11_45).2
    · exact (d2_cdf_transport_11_46).2
    · exact (d2_cdf_transport_11_47).2
    · exact (d2_cdf_transport_11_48).2
    · exact (d2_cdf_transport_11_49).2
    · exact (d2_cdf_transport_11_50).2
    · exact (d2_cdf_transport_11_51).2
    · exact (d2_cdf_transport_11_52).2
    · exact (d2_cdf_transport_11_53).2
    · exact (d2_cdf_transport_11_54).2
    · exact (d2_cdf_transport_11_55).2
    · exact (d2_cdf_transport_11_56).2
    · exact (d2_cdf_transport_11_57).2
    · exact (d2_cdf_transport_11_58).2
    · exact (d2_cdf_transport_11_59).2
    · exact (d2_cdf_transport_11_60).2
    · exact (d2_cdf_transport_11_61).2
    · exact (d2_cdf_transport_11_62).2
    · exact (d2_cdf_transport_11_63).2
  · rw [d2_cdfLoFun11_of_ge m hm]
    norm_num
    exact measureReal_nonneg

end SteinGate
