/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 03c (kernel-checked, subtree-wise)
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverSplit
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS00
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS01
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS02
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS03
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS04
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS05
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS06
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS07
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS08
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS09
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS10
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS11
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS12
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS13
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS14
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS15
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS16
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS17
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03cS18

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots03c : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (11000007 / 8000000 : ℚ), (7000003 / 4000000 : ℚ)⟩,
  .splitP (25000013 / 16000000 : ℚ) (.splitP (47000027 / 32000000 : ℚ) (.splitP (18200011 / 12800000 : ℚ) (.splitP (179000111 / 128000000 : ℚ) (.splitP (355000223 / 256000000 : ℚ) (sub03c_00) (sub03c_01)) (.splitP (361000221 / 256000000 : ℚ) (sub03c_02) (sub03c_03))) (.splitP (185000109 / 128000000 : ℚ) (.splitP (367000219 / 256000000 : ℚ) (sub03c_04) (sub03c_05)) (.splitP (373000217 / 256000000 : ℚ) (sub03c_06) (sub03c_07)))) (.splitP (97000053 / 64000000 : ℚ) (.splitP (191000107 / 128000000 : ℚ) (.splitP (75800043 / 51200000 : ℚ) (sub03c_08) (sub03c_09)) (.splitP (385000213 / 256000000 : ℚ) (sub03c_10) (sub03c_11))) (.splitP (39400021 / 25600000 : ℚ) (.splitP (391000211 / 256000000 : ℚ) (sub03c_12) (sub03c_13)) (sub03c_14)))) (.splitP (2120001 / 1280000 : ℚ) (.splitP (103000051 / 64000000 : ℚ) (.splitP (203000103 / 128000000 : ℚ) (sub03c_15) (sub03c_16)) (sub03c_17)) (sub03c_18))⟩
]

theorem midRoots03c_ok : midRoots03c.all (Root.check m2Iface) = true := by
  simp only [midRoots03c, List.all_cons, List.all_nil, Bool.and_true, Root.check]
  exact (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03c_00_ok sub03c_01_ok) (Tree.check_splitP (by decide +kernel) sub03c_02_ok sub03c_03_ok)) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03c_04_ok sub03c_05_ok) (Tree.check_splitP (by decide +kernel) sub03c_06_ok sub03c_07_ok))) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03c_08_ok sub03c_09_ok) (Tree.check_splitP (by decide +kernel) sub03c_10_ok sub03c_11_ok)) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03c_12_ok sub03c_13_ok) sub03c_14_ok))) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) (Tree.check_splitP (by decide +kernel) sub03c_15_ok sub03c_16_ok) sub03c_17_ok) sub03c_18_ok))

end FixedEndCylinder
end SteinGate
