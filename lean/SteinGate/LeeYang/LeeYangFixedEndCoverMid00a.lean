/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 00a (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots00a : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (0 : ℚ), (999999 / 8000000 : ℚ)⟩, .leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (0 : ℚ), (999999 / 8000000 : ℚ), (140315395999947 / 140737488355328 : ℚ), (313145832328005 / 4503599627370496 : ℚ), (67631110151 / 250000000000 : ℚ), (589954948462039233723 / 590295810358705651712 : ℚ), (12335095737 / 500000000000 : ℚ), (1490333 / 62500000000 : ℚ), (47377064567 / 500000000000 : ℚ)⟩)⟩
]

theorem midRoots00a_ok : midRoots00a.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
