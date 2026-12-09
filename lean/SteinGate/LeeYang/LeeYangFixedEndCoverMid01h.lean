/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 01h (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots01h : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (29000001 / 8000000 : ℚ), (4 : ℚ)⟩, .splitP (61000001 / 16000000 : ℚ) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (29000001 / 8000000 : ℚ), (61000001 / 16000000 : ℚ), (-7351013985024595 / 562949953421312 : ℚ), (2295699784343295 / 562949953421312 : ℚ), (468560463129 / 100000000000 : ℚ), (4037618243240499017655 / 295147905179352825856 : ℚ), (2926853909307 / 250000000000 : ℚ), (84569576109 / 125000000000 : ℚ), (382471566239 / 500000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (61000001 / 16000000 : ℚ), (4 : ℚ), (-254876571070857 / 17592186044416 : ℚ), (603746856359989 / 140737488355328 : ℚ), (5092130837721 / 1000000000000 : ℚ), (17838533238311158073211 / 1180591620717411303424 : ℚ), (3349249696101 / 250000000000 : ℚ), (97670756007 / 125000000000 : ℚ), (797398733167 / 1000000000000 : ℚ)⟩))⟩
]

theorem midRoots01h_ok : midRoots01h.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
