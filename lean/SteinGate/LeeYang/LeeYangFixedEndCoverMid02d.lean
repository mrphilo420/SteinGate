/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 02d (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots02d : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (2999997 / 8000000 : ℚ), (999999 / 2000000 : ℚ)⟩, .splitP (6999993 / 16000000 : ℚ) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (2999997 / 8000000 : ℚ), (6999993 / 16000000 : ℚ), (3908691198729853 / 4503599627370496 : ℚ), (8200516876214805 / 18014398509481984 : ℚ), (18553939063 / 62500000000 : ℚ), (72314337371291142513 / 73786976294838206464 : ℚ), (28427945607 / 250000000000 : ℚ), (1063049357 / 1000000000000 : ℚ), (44037469483 / 500000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (6999993 / 16000000 : ℚ), (999999 / 2000000 : ℚ), (1853671641707199 / 2251799813685248 : ℚ), (4675131333296529 / 9007199254740992 : ℚ), (329693899197 / 1000000000000 : ℚ), (1148914902835471824885 / 1180591620717411303424 : ℚ), (69000907491 / 500000000000 : ℚ), (793412931 / 500000000000 : ℚ), (3022751799 / 31250000000 : ℚ)⟩))⟩
]

theorem midRoots02d_ok : midRoots02d.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
