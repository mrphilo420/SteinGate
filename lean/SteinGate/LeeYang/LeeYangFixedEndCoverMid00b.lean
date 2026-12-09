/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 00b (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots00b : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (999999 / 8000000 : ℚ), (999999 / 4000000 : ℚ)⟩, .leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (999999 / 8000000 : ℚ), (999999 / 4000000 : ℚ), (1095451667126039 / 1125899906842624 : ℚ), (466685917789537 / 2251799813685248 : ℚ), (328881464319 / 1000000000000 : ℚ), (1174434747269893303249 / 1180591620717411303424 : ℚ), (27113936399 / 500000000000 : ℚ), (1490333 / 7812500000 : ℚ), (51810184067 / 500000000000 : ℚ)⟩)⟩
]

theorem midRoots00b_ok : midRoots00b.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
