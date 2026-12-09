/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 00d (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots00d : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (2999997 / 8000000 : ℚ), (999999 / 2000000 : ℚ)⟩, .splitP (6999993 / 16000000 : ℚ) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (2999997 / 8000000 : ℚ), (6999993 / 16000000 : ℚ), (3926658303001717 / 4503599627370496 : ℚ), (245581715131149 / 562949953421312 : ℚ), (229509409581 / 1000000000000 : ℚ), (575501758668267935479 / 590295810358705651712 : ℚ), (27694321633 / 250000000000 : ℚ), (1022368433 / 1000000000000 : ℚ), (65876293277 / 1000000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (6999993 / 16000000 : ℚ), (999999 / 2000000 : ℚ), (3732086176938129 / 4503599627370496 : ℚ), (2237064444679941 / 4503599627370496 : ℚ), (12572780563 / 50000000000 : ℚ), (1140640464373063648001 / 1180591620717411303424 : ℚ), (67355464529 / 500000000000 : ℚ), (305220197 / 200000000000 : ℚ), (71013137701 / 1000000000000 : ℚ)⟩))⟩
]

theorem midRoots00d_ok : midRoots00d.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
