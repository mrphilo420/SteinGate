/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 00e (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots00e : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (999999 / 2000000 : ℚ), (999999 / 1600000 : ℚ)⟩, .splitP (8999991 / 16000000 : ℚ) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (999999 / 2000000 : ℚ), (8999991 / 16000000 : ℚ), (3507134109327093 / 4503599627370496 : ℚ), (4989978435944081 / 9007199254740992 : ℚ), (1091462957 / 4000000000 : ℚ), (1128284368746651431021 / 1180591620717411303424 : ℚ), (161429689213 / 1000000000000 : ℚ), (67903297 / 31250000000 : ℚ), (76423216133 / 1000000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (8999991 / 16000000 : ℚ), (999999 / 1600000 : ℚ), (1625113743800873 / 2251799813685248 : ℚ), (341886345577995 / 562949953421312 : ℚ), (36671823919 / 125000000000 : ℚ), (556781455424678164053 / 590295810358705651712 : ℚ), (191141832973 / 1000000000000 : ℚ), (596133197 / 200000000000 : ℚ), (10253240601 / 125000000000 : ℚ)⟩))⟩
]

theorem midRoots00e_ok : midRoots00e.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
