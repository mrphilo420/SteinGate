/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 02h (kernel-checked, subtree-wise)
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverSplit
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS00
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS01
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS02
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS03
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS04
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS05
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS06
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS07
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS08
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS09
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS10
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS11
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS12
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS13
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS14
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02hS15

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots02h : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (6999993 / 8000000 : ℚ), (999999 / 1000000 : ℚ)⟩,
  .splitP (2999997 / 3200000 : ℚ) (sub02h_00) (.splitP (30999969 / 32000000 : ℚ) (sub02h_01) (.splitP (62999937 / 64000000 : ℚ) (sub02h_02) (.splitA (1395679 / 1600000 : ℚ) (.splitP (126999873 / 128000000 : ℚ) (sub02h_03) (.splitA (13888683 / 16000000 : ℚ) (.splitP (50999949 / 51200000 : ℚ) (sub02h_04) (.splitA (27709259 / 32000000 : ℚ) (.splitP (510999489 / 512000000 : ℚ) (sub02h_05) (.splitA (55350411 / 64000000 : ℚ) (.splitP (1022998977 / 1024000000 : ℚ) (sub02h_06) (.splitA (22126543 / 25600000 : ℚ) (.splitP (2046997953 / 2048000000 : ℚ) (sub02h_07) (.splitA (221197323 / 256000000 : ℚ) (.splitP (818999181 / 819200000 : ℚ) (sub02h_08) (sub02h_09)) (sub02h_10))) (sub02h_11))) (sub02h_12))) (sub02h_13))) (sub02h_14))) (sub02h_15))))⟩
]

theorem midRoots02h_ok : midRoots02h.all (Root.check m2Iface) = true := by
  simp only [midRoots02h, List.all_cons, List.all_nil, Bool.and_true, Root.check]
  exact (Tree.check_splitP (by decide +kernel) sub02h_00_ok (Tree.check_splitP (by decide +kernel) sub02h_01_ok (Tree.check_splitP (by decide +kernel) sub02h_02_ok (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub02h_03_ok (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub02h_04_ok (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub02h_05_ok (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub02h_06_ok (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub02h_07_ok (Tree.check_splitA (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub02h_08_ok sub02h_09_ok) sub02h_10_ok)) sub02h_11_ok)) sub02h_12_ok)) sub02h_13_ok)) sub02h_14_ok)) sub02h_15_ok))))

end FixedEndCylinder
end SteinGate
