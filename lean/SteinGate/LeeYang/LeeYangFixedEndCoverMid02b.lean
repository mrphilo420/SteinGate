/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 02b (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots02b : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (999999 / 8000000 : ℚ), (999999 / 4000000 : ℚ)⟩, .leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (999999 / 8000000 : ℚ), (999999 / 4000000 : ℚ), (4378251826365899 / 4503599627370496 : ℚ), (7770681189537749 / 36028797018963968 : ℚ), (36504355399 / 100000000000 : ℚ), (1175638568578031993691 / 1180591620717411303424 : ℚ), (28033147471 / 500000000000 : ℚ), (198353233 / 1000000000000 : ℚ), (28777713113 / 250000000000 : ℚ)⟩)⟩
]

theorem midRoots02b_ok : midRoots02b.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
