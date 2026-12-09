/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 03h (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots03h : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (13000001 / 4000000 : ℚ), (29000001 / 8000000 : ℚ)⟩, .splitP (55000003 / 16000000 : ℚ) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (13000001 / 4000000 : ℚ), (55000003 / 16000000 : ℚ), (-365409547833835 / 35184372088832 : ℚ), (8569581004288035 / 2251799813685248 : ℚ), (92263606593 / 20000000000 : ℚ), (6529188703732081419689 / 590295810358705651712 : ℚ), (9056021424897 / 1000000000000 : ℚ), (51564255471 / 100000000000 : ℚ), (402888165357 / 500000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (55000003 / 16000000 : ℚ), (29000001 / 8000000 : ℚ), (-3286284893945907 / 281474976710656 : ℚ), (283337455599473 / 70368744177664 : ℚ), (966449605041 / 200000000000 : ℚ), (14580350439243598413673 / 1180591620717411303424 : ℚ), (2099871966383 / 200000000000 : ℚ), (604706500851 / 1000000000000 : ℚ), (419873718643 / 500000000000 : ℚ)⟩))⟩
]

theorem midRoots03h_ok : midRoots03h.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
