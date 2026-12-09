/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 00c (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots00c : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (999999 / 4000000 : ℚ), (2999997 / 8000000 : ℚ)⟩, .leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (999999 / 4000000 : ℚ), (2999997 / 8000000 : ℚ), (1040973324559645 / 1125899906842624 : ℚ), (1534764047545871 / 4503599627370496 : ℚ), (206692628841 / 500000000000 : ℚ), (1163326080858547873025 / 1180591620717411303424 : ℚ), (91218872673 / 1000000000000 : ℚ), (643823853 / 1000000000000 : ℚ), (2968235821 / 25000000000 : ℚ)⟩)⟩
]

theorem midRoots00c_ok : midRoots00c.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
