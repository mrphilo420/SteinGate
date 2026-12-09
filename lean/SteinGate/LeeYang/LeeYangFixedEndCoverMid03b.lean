/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 03b (kernel-checked, subtree-wise)
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverSplit
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS00
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS01
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS02
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS03
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS04
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS05
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS06
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS07
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS08
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS09
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS10
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS11
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS12
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS13
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS14
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS15
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS16
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS17
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS18
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS19
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS20
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS21
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS22
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS23
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS24
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS25
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS26
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS27
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS28
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS29
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS30
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS31
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03bS32

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots03b : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (1000001 / 1000000 : ℚ), (11000007 / 8000000 : ℚ)⟩,
  .splitP (3800003 / 3200000 : ℚ) (.splitP (35000031 / 32000000 : ℚ) (.splitP (67000063 / 64000000 : ℚ) (.splitP (131000127 / 128000000 : ℚ) (.splitP (51800051 / 51200000 : ℚ) (.splitA (1395679 / 1600000 : ℚ) (.splitP (515000511 / 512000000 : ℚ) (.splitA (13888683 / 16000000 : ℚ) (.splitP (1027001023 / 1024000000 : ℚ) (.splitA (27709259 / 32000000 : ℚ) (.splitP (2051002047 / 2048000000 : ℚ) (.splitA (55350411 / 64000000 : ℚ) (.splitP (819800819 / 819200000 : ℚ) (.splitA (22126543 / 25600000 : ℚ) (.splitP (8195008191 / 8192000000 : ℚ) (.splitA (221197323 / 256000000 : ℚ) (.splitP (16387016383 / 16384000000 : ℚ) (sub03b_00) (sub03b_01)) (sub03b_02)) (sub03b_03)) (sub03b_04)) (sub03b_05)) (sub03b_06)) (sub03b_07)) (sub03b_08)) (sub03b_09)) (sub03b_10)) (sub03b_11)) (sub03b_12)) (sub03b_13)) (sub03b_14)) (.splitP (1096001 / 1024000 : ℚ) (sub03b_15) (sub03b_16))) (.splitP (73000061 / 64000000 : ℚ) (.splitP (143000123 / 128000000 : ℚ) (sub03b_17) (sub03b_18)) (.splitP (149000121 / 128000000 : ℚ) (sub03b_19) (sub03b_20)))) (.splitP (41000029 / 32000000 : ℚ) (.splitP (79000059 / 64000000 : ℚ) (.splitP (155000119 / 128000000 : ℚ) (sub03b_21) (sub03b_22)) (.splitP (161000117 / 128000000 : ℚ) (sub03b_23) (sub03b_24))) (.splitP (85000057 / 64000000 : ℚ) (.splitP (33400023 / 25600000 : ℚ) (.splitP (331000231 / 256000000 : ℚ) (sub03b_25) (sub03b_26)) (.splitP (337000229 / 256000000 : ℚ) (sub03b_27) (sub03b_28))) (.splitP (173000113 / 128000000 : ℚ) (.splitP (343000227 / 256000000 : ℚ) (sub03b_29) (sub03b_30)) (.splitP (13960009 / 10240000 : ℚ) (sub03b_31) (sub03b_32)))))⟩
]

theorem midRoots03b_ok : midRoots03b.all (Root.check m2Iface) = true := by
  simp only [midRoots03b, List.all_cons, List.all_nil, Bool.and_true, Root.check]
  exact (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03b_00_ok sub03b_01_ok) sub03b_02_ok) sub03b_03_ok) sub03b_04_ok) sub03b_05_ok) sub03b_06_ok) sub03b_07_ok) sub03b_08_ok) sub03b_09_ok) sub03b_10_ok) sub03b_11_ok) sub03b_12_ok) sub03b_13_ok) sub03b_14_ok) (Tree.check_splitP (by decide +kernel) sub03b_15_ok sub03b_16_ok)) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03b_17_ok sub03b_18_ok) (Tree.check_splitP (by decide +kernel) sub03b_19_ok sub03b_20_ok))) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03b_21_ok sub03b_22_ok) (Tree.check_splitP (by decide +kernel) sub03b_23_ok sub03b_24_ok)) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03b_25_ok sub03b_26_ok) (Tree.check_splitP (by decide +kernel) sub03b_27_ok sub03b_28_ok)) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03b_29_ok sub03b_30_ok) (Tree.check_splitP (by decide +kernel) sub03b_31_ok sub03b_32_ok)))))

end FixedEndCylinder
end SteinGate
