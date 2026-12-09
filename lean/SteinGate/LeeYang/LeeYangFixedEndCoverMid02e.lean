/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 02e (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots02e : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (999999 / 2000000 : ℚ), (999999 / 1600000 : ℚ)⟩, .splitP (8999991 / 16000000 : ℚ) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (999999 / 2000000 : ℚ), (8999991 / 16000000 : ℚ), (868505359457723 / 1125899906842624 : ℚ), (5223292740181317 / 9007199254740992 : ℚ), (361615409723 / 1000000000000 : ℚ), (1139332281603975565363 / 1180591620717411303424 : ℚ), (165084339637 / 1000000000000 : ℚ), (564841823 / 250000000000 : ℚ), (105987924221 / 1000000000000 : ℚ)⟩)) (.splitP (18999981 / 32000000 : ℚ) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (8999991 / 16000000 : ℚ), (18999981 / 32000000 : ℚ), (3276889662945791 / 4503599627370496 : ℚ), (2806743835312715 / 4503599627370496 : ℚ), (48231451157 / 200000000000 : ℚ), (565523914369779718029 / 590295810358705651712 : ℚ), (88955228499 / 500000000000 : ℚ), (166077249 / 62500000000 : ℚ), (73456492247 / 1000000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (18999981 / 32000000 : ℚ), (999999 / 1600000 : ℚ), (3134316404866567 / 4503599627370496 : ℚ), (5862116124149961 / 9007199254740992 : ℚ), (12649545421 / 50000000000 : ℚ), (1124931980265948461733 / 1180591620717411303424 : ℚ), (12081533549 / 62500000000 : ℚ), (1549634631 / 500000000000 : ℚ), (19223560613 / 250000000000 : ℚ)⟩)))⟩
]

theorem midRoots02e_ok : midRoots02e.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
