/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 05c (kernel-checked, subtree-wise)
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverSplit
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05cS00
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05cS01
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05cS02
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05cS03
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05cS04
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05cS05
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05cS06
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05cS07

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots05c : List (Root M2Data) := [
⟨false, ⟨(3523251 / 4000000 : ℚ), (1795679 / 2000000 : ℚ), (1000001 / 1000000 : ℚ), (11000007 / 8000000 : ℚ)⟩,
  .splitP (3800003 / 3200000 : ℚ) (.splitP (35000031 / 32000000 : ℚ) (.splitP (67000063 / 64000000 : ℚ) (sub05c_00) (sub05c_01)) (.splitP (73000061 / 64000000 : ℚ) (sub05c_02) (sub05c_03))) (.splitP (41000029 / 32000000 : ℚ) (.splitP (79000059 / 64000000 : ℚ) (sub05c_04) (sub05c_05)) (.splitP (85000057 / 64000000 : ℚ) (sub05c_06) (sub05c_07)))⟩
]

theorem midRoots05c_ok : midRoots05c.all (Root.check m2Iface) = true := by
  simp only [midRoots05c, List.all_cons, List.all_nil, Bool.and_true, Root.check]
  exact (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub05c_00_ok sub05c_01_ok) (Tree.check_splitP (by decide +kernel) sub05c_02_ok sub05c_03_ok)) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub05c_04_ok sub05c_05_ok) (Tree.check_splitP (by decide +kernel) sub05c_06_ok sub05c_07_ok)))

end FixedEndCylinder
end SteinGate
