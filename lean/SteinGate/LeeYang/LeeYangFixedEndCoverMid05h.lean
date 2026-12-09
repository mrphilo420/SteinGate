/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 05h (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots05h : List (Root M2Data) := [
⟨false, ⟨(3523251 / 4000000 : ℚ), (1795679 / 2000000 : ℚ), (23000003 / 8000000 : ℚ), (13000001 / 4000000 : ℚ)⟩, .splitP (9800001 / 3200000 : ℚ) (.leaf (.m1 ⟨(3523251 / 4000000 : ℚ), (1795679 / 2000000 : ℚ), (23000003 / 8000000 : ℚ), (9800001 / 3200000 : ℚ), (-560966019144323 / 70368744177664 : ℚ), (8216525980930615 / 2251799813685248 : ℚ), (995855394717 / 250000000000 : ℚ), (2587623420086721544047 / 295147905179352825856 : ℚ), (1498354733521 / 250000000000 : ℚ), (130413311991 / 500000000000 : ℚ), (739227699109 / 1000000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(3523251 / 4000000 : ℚ), (1795679 / 2000000 : ℚ), (9800001 / 3200000 : ℚ), (13000001 / 4000000 : ℚ), (-5134886345298541 / 562949953421312 : ℚ), (8753802242684937 / 2251799813685248 : ℚ), (524177815351 / 125000000000 : ℚ), (11705860940864623325281 / 1180591620717411303424 : ℚ), (7058890262013 / 1000000000000 : ℚ), (155863233777 / 500000000000 : ℚ), (386615389063 / 500000000000 : ℚ)⟩))⟩
]

theorem midRoots05h_ok : midRoots05h.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
