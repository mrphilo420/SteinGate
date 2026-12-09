/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 01g (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots01g : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (13000001 / 4000000 : ℚ), (29000001 / 8000000 : ℚ)⟩, .splitP (55000003 / 16000000 : ℚ) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (13000001 / 4000000 : ℚ), (55000003 / 16000000 : ℚ), (-1464893937485503 / 140737488355328 : ℚ), (2056482650886873 / 562949953421312 : ℚ), (3926439758141 / 1000000000000 : ℚ), (6511627314671813602745 / 590295810358705651712 : ℚ), (8777404117027 / 1000000000000 : ℚ), (123977468031 / 250000000000 : ℚ), (700867102593 / 1000000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (55000003 / 16000000 : ℚ), (29000001 / 8000000 : ℚ), (-1646381363137215 / 140737488355328 : ℚ), (8704842766824149 / 2251799813685248 : ℚ), (4297034311657 / 1000000000000 : ℚ), (14545384029627028324469 / 1180591620717411303424 : ℚ), (10170050675703 / 1000000000000 : ℚ), (581565506513 / 1000000000000 : ℚ), (146550542603 / 200000000000 : ℚ)⟩))⟩
]

theorem midRoots01g_ok : midRoots01g.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
