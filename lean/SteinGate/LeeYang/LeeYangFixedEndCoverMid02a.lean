/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 02a (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots02a : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (0 : ℚ), (999999 / 8000000 : ℚ)⟩, .leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (0 : ℚ), (999999 / 8000000 : ℚ), (4489704215844157 / 4503599627370496 : ℚ), (1302791977635357 / 18014398509481984 : ℚ), (143588527311 / 500000000000 : ℚ), (1180041823951779049785 / 1180591620717411303424 : ℚ), (1600518593 / 62500000000 : ℚ), (4958831 / 200000000000 : ℚ), (20184072629 / 200000000000 : ℚ)⟩)⟩
]

theorem midRoots02a_ok : midRoots02a.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
