/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Both-fixed local punctured box: the numerical data layer

The both-fixed analogue of the coefficient expressions of `LeeYangFixedEndLocalIndependent`.
The cubic (hence `l₃`, `G = P'(l₃)`, `δ`, `μ`) is the *same* as in the left-fixed case, because
`E₁, E₂, E₃` do not depend on the boundary condition.  What changes is the three-term
decomposition, which is taken for the *shifted* sequence

  `m ↦ v_{n₀+m} / v_{n₀}`,  `n₀ = 3`,  `v_n = Qboth (n+1)`,

so that `S = U₁ - E₁` and `T = U₂ - E₁U₁ + E₂` with `U₁ = v₄/v₃`, `U₂ = v₅/v₃`
(cf. `local_both.py` in `docs/notes_agent_fixed_end_proof/both_fixed_cert/`).

This file contains only the expression trees, their evaluation lemmas, and the two
kernel-checked rational-ball enclosures for `c₃` and `e`.  The certificate and its reduction
are in `LeeYangFixedEndBothLocalLemma`.

No `sorry`, no `native_decide`, no new axiom.
-/
import SteinGate.LeeYang.LeeYangFixedEndBothSeq
import SteinGate.LeeYang.LeeYangFixedEndLocalIndependent

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SteinGate
namespace FixedEndCylinder
namespace LocalB

open Complex
open LocalBall
open LocalIndep

/-! ### The shifted sequence and its complex three-term data -/

/-- `S = U₁ - E₁` with `U₁ = v₄/v₃`. -/
noncomputable def Sfun (a y : ℝ) : ℂ :=
  vB (a : ℂ) (I * y) 4 / vB (a : ℂ) (I * y) 3 - E1 (a : ℂ) (I * y)

/-- `T = U₂ - E₁U₁ + E₂` with `U₂ = v₅/v₃`. -/
noncomputable def Tfun (a y : ℝ) : ℂ :=
  vB (a : ℂ) (I * y) 5 / vB (a : ℂ) (I * y) 3
    - E1 (a : ℂ) (I * y) * (vB (a : ℂ) (I * y) 4 / vB (a : ℂ) (I * y) 3)
    + E2 (a : ℂ) (I * y)

/-- `c₃ = (l₃² + S l₃ + T)/P'(l₃)` for the shifted sequence. -/
noncomputable def c3funB (a y : ℝ) (l : ℂ) : ℂ :=
  (l ^ 2 + Sfun a y * l + Tfun a y) / LocalIndep.Gfun a y l

/-- `e = m - μ` for the shifted sequence. -/
noncomputable def efunB (a y : ℝ) (l : ℂ) : ℂ :=
  ((E1 (a : ℂ) (I * y) + Sfun a y) - c3funB a y l * l) / (1 - c3funB a y l)
    - LocalIndep.mufun a y l

/-! ### The expression trees -/

/-- `v₂ = 1 + 2a⁴(iy) + a⁴(iy)²` as an expression. -/
def p2x : Ex := k 1 0 + k 2 0 * (pw (v0 * v0) 2) * (Ic * v1) + (pw (v0 * v0) 2) * (pw (Ic * v1) 2)

/-- `v₃ = E₁v₂ - E₂v₁ + E₃v₀` as an expression (`v₀ = v₁ = 1`). -/
def p3x : Ex := (E1x * p2x + -(E2x)) + E3x

/-- `v₄ = E₁v₃ - E₂v₂ + E₃v₁`. -/
def p4x : Ex := (E1x * p3x + -(E2x * p2x)) + E3x

/-- `v₅ = E₁v₄ - E₂v₃ + E₃v₂`. -/
def p5x : Ex := (E1x * p4x + -(E2x * p3x)) + E3x * p2x

/-- `U₁ = v₄/v₃`. -/
def U1x : Ex := p4x * p3x⁻¹

/-- `U₂ = v₅/v₃`. -/
def U2x : Ex := p5x * p3x⁻¹

/-- `S = U₁ - E₁`. -/
def Sb : Ex := U1x + -(E1x)

/-- `T = U₂ - E₁U₁ + E₂`. -/
def Tb : Ex := (U2x + -(E1x * U1x)) + E2x

/-- `c₃ = (l₃² + S l₃ + T)/P'(l₃)`. -/
def c3b : Ex := (v2 * v2 + Sb * v2 + Tb) * Gx⁻¹

/-- `e = ((E₁ + S) - c₃l₃)/(1 - c₃) - (E₁ - l₃)/2`. -/
def eb : Ex := ((E1x + Sb) + -(c3b * v2)) * (k 1 0 + -(c3b))⁻¹ + -(mux)

/-! ### Evaluation lemmas (in the three-variable environment `(a,y,l)`) -/

lemma E1x_eval3 (a y : ℝ) (l : ℂ) :
    E1x.eval (env3 (a : ℂ) (y : ℂ) l) = E1 (a : ℂ) (I * y) := by
  simp only [E1x, k, v0, v1, Ic, Ex.eval, env3_0, env3_1, E1, gc_rat, gc_rat_i]
  push_cast
  ring

lemma E2x_eval3 (a y : ℝ) (l : ℂ) :
    E2x.eval (env3 (a : ℂ) (y : ℂ) l) = E2 (a : ℂ) (I * y) := by
  simp only [E2x, k, v0, v1, Ic, Ex.eval, env3_0, env3_1, E2, gc_rat, gc_rat_i]
  push_cast
  ring

lemma E3x_eval3 (a y : ℝ) (l : ℂ) :
    E3x.eval (env3 (a : ℂ) (y : ℂ) l) = E3 (a : ℂ) (I * y) := by
  simp only [E3x, k, v0, v1, Ic, Ex.eval, env3_0, env3_1, E3, gc_rat, gc_rat_i]
  push_cast
  ring

lemma p2x_eval3 (a y : ℝ) (l : ℂ) :
    p2x.eval (env3 (a : ℂ) (y : ℂ) l) = vB (a : ℂ) (I * y) 2 := by
  rw [vB_two]
  simp only [p2x, k, v0, v1, Ic, Ex.eval, env3_0, env3_1, pw_eval, gc_rat, gc_rat_i]
  push_cast
  ring

lemma p3x_eval3 (a y : ℝ) (l : ℂ) :
    p3x.eval (env3 (a : ℂ) (y : ℂ) l) = vB (a : ℂ) (I * y) 3 := by
  have h := vB_rec (a : ℂ) (I * y) 0
  simp only [p3x, Ex.eval, E1x_eval3, E2x_eval3, E3x_eval3, p2x_eval3, vB_zero, vB_one,
    Nat.zero_add] at h ⊢
  rw [h]
  ring

lemma p4x_eval3 (a y : ℝ) (l : ℂ) :
    p4x.eval (env3 (a : ℂ) (y : ℂ) l) = vB (a : ℂ) (I * y) 4 := by
  have h := vB_rec (a : ℂ) (I * y) 1
  simp only [p4x, Ex.eval, E1x_eval3, E2x_eval3, E3x_eval3, p2x_eval3, p3x_eval3, vB_one,
    Nat.one_add] at h ⊢
  rw [h]
  ring

lemma p5x_eval3 (a y : ℝ) (l : ℂ) :
    p5x.eval (env3 (a : ℂ) (y : ℂ) l) = vB (a : ℂ) (I * y) 5 := by
  have h := vB_rec (a : ℂ) (I * y) 2
  simp only [p5x, Ex.eval, E1x_eval3, E2x_eval3, E3x_eval3, p2x_eval3, p3x_eval3, p4x_eval3,
    Nat.one_add] at h ⊢
  rw [h]
  ring

lemma U1x_eval3 (a y : ℝ) (l : ℂ) :
    U1x.eval (env3 (a : ℂ) (y : ℂ) l) = vB (a : ℂ) (I * y) 4 / vB (a : ℂ) (I * y) 3 := by
  simp only [U1x, Ex.eval, p3x_eval3, p4x_eval3, div_eq_mul_inv]

lemma U2x_eval3 (a y : ℝ) (l : ℂ) :
    U2x.eval (env3 (a : ℂ) (y : ℂ) l) = vB (a : ℂ) (I * y) 5 / vB (a : ℂ) (I * y) 3 := by
  simp only [U2x, Ex.eval, p3x_eval3, p5x_eval3, div_eq_mul_inv]

lemma Sb_eval3 (a y : ℝ) (l : ℂ) : Sb.eval (env3 (a : ℂ) (y : ℂ) l) = Sfun a y := by
  simp only [Sb, Sfun, Ex.eval, U1x_eval3, E1x_eval3, sub_eq_add_neg]

lemma Tb_eval3 (a y : ℝ) (l : ℂ) : Tb.eval (env3 (a : ℂ) (y : ℂ) l) = Tfun a y := by
  simp only [Tb, Tfun, Ex.eval, U1x_eval3, U2x_eval3, E1x_eval3, E2x_eval3, sub_eq_add_neg]

lemma Gx_eval3 (a y : ℝ) (l : ℂ) :
    Gx.eval (env3 (a : ℂ) (y : ℂ) l) = LocalIndep.Gfun a y l := by
  simp only [Gx, k, v2, Ex.eval, E1x_eval3, E2x_eval3, env3_2, LocalIndep.Gfun, gc_rat]
  ring

lemma mux_eval3 (a y : ℝ) (l : ℂ) :
    mux.eval (env3 (a : ℂ) (y : ℂ) l) = LocalIndep.mufun a y l := by
  simp only [mux, k, v2, Ex.eval, E1x_eval3, env3_2, LocalIndep.mufun, gc_rat, div_eq_mul_inv]
  ring

lemma c3b_eval3 (a y : ℝ) (l : ℂ) : c3b.eval (env3 (a : ℂ) (y : ℂ) l) = c3funB a y l := by
  simp only [c3b, c3funB, Sfun, Tfun, k, v2, Ex.eval, Sb, Tb, U1x_eval3, U2x_eval3, E1x_eval3,
    E2x_eval3, Gx_eval3, env3_2, gc_rat, div_eq_mul_inv]
  ring

lemma eb_eval3 (a y : ℝ) (l : ℂ) : eb.eval (env3 (a : ℂ) (y : ℂ) l) = efunB a y l := by
  simp only [eb, efunB, k, v2, Ex.eval, Sb_eval3, Tb_eval3, E1x_eval3, mux_eval3,
    env3_2, gc_rat, div_eq_mul_inv]
  rw [c3b_eval3 a y l]
  ring

/-! ### The kernel-checked enclosures -/

/-- `c₃` lies within `10⁻³` of `-7.756·10⁻⁶ - 7.195·10⁻⁶ i`. -/
lemma chk_c3b : c3b.chk benv3 (((-7756 : ℚ) / 1000000000), ((-7195 : ℚ) / 1000000000))
    (1 / 1000) = true := by
  decide +kernel

/-- `e` lies within `2·10⁻³` of `0.0556 + 0.2198 i`. -/
lemma chk_eb : eb.chk benv3 (((556 : ℚ) / 10000), ((2198 : ℚ) / 10000)) (1 / 500) = true := by
  decide +kernel

end LocalB
end FixedEndCylinder
end SteinGate
