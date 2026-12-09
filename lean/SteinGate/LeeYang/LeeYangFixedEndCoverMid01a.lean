/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 01a (kernel-checked, subtree-wise)
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverSplit
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01aS00
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01aS01
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01aS02
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01aS03
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01aS04
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01aS05
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01aS06
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01aS07

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots01a : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (1000001 / 1000000 : ℚ), (11000007 / 8000000 : ℚ)⟩,
  .splitP (3800003 / 3200000 : ℚ) (.splitP (35000031 / 32000000 : ℚ) (.splitP (67000063 / 64000000 : ℚ) (.splitP (131000127 / 128000000 : ℚ) (.splitP (51800051 / 51200000 : ℚ) (.splitP (515000511 / 512000000 : ℚ) (.splitP (1027001023 / 1024000000 : ℚ) (sub01a_00) (sub01a_01)) (sub01a_02)) (sub01a_03)) (sub01a_04)) (sub01a_05)) (sub01a_06)) (sub01a_07)⟩
]

theorem midRoots01a_ok : midRoots01a.all (Root.check m2Iface) = true := by
  simp only [midRoots01a, List.all_cons, List.all_nil, Bool.and_true, Root.check]
  exact (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub01a_00_ok sub01a_01_ok) sub01a_02_ok) sub01a_03_ok) sub01a_04_ok) sub01a_05_ok) sub01a_06_ok) sub01a_07_ok)

end FixedEndCylinder
end SteinGate
