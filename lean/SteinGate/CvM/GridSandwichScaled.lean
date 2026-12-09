/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The grid-sandwich, generalized to an arbitrary shared upper bound

`GridSandwich2D.lean`'s `abs_sub_lt_of_grid_2d` was built anticipating an application to the
bivariate independence CvM discrepancy `D_n(x,y) = Ĥ_n(x,y) − F̂_n(x)Ĝ_n(y)`
(`BivariateIndependenceCvM.lean`'s `jointEdf`/`margEdfX`/`margEdfY`) — but its edge
hypothesis (`1 − H(q_m,y) ≤ δx`, requiring `H` to approach the *constant* `1` as `x → ∞`,
uniformly in `y`) does not actually hold for that pair: `jointEdf X Y s x y ω → margEdfY Y s
y ω` as `x → ∞` (for fixed `y`), not `1`, since `jointEdf`'s "row total" is the `Y`-marginal,
not `1` — genuinely `1` only when `y` is *also* large. `DKWGridding.lean`'s underlying 1-D
lemma `abs_sub_lt_of_grid` has exactly the same hardcoded-`1` shape.

**The fix is a rescaling, not a re-derivation.** `abs_sub_lt_of_grid`'s proof never actually
uses `1` as anything other than "the shared upper bound both `F` and `G` are valued below" —
replacing it by an arbitrary `M ≥ 0` and rescaling `F, G ↦ F/M, G/M` (valued in `[0,1]` when
`M > 0`) recovers the original lemma's exact hypotheses, and multiplying its conclusion back
through by `M` gives the `M`-generalized statement — no need to re-derive
`abs_sub_lt_of_grid`'s own case-work (left tail / right tail / interior cell) at all. The
degenerate case `M = 0` (which the rescaling can't handle, division by zero) is handled
directly: `0 ≤ F, G ≤ M = 0` forces `F ≡ G ≡ 0`, and the conclusion holds trivially.

This is exactly what the bivariate-CvM application needs: applying the 2-D wrapper's inner
(row-wise, fixed `y = r_l`) 1-D comparison with `M := margEdfY Y s (r l) ω` (the row's own
total, not `1`) makes the edge condition achievable by extending the `x`-grid far enough that
`margEdfX` saturates to `1` there — `jointEdf`'s row total *is* exactly `margEdfY`'s value at
that row once every sample point is included, matching `margEdfX(x)·margEdfY(r_l) → 1 ·
margEdfY(r_l)` on the other side of the comparison. Symmetrically for the outer (`y`)
application with `M := margEdfX X s x ω`.
-/
import Mathlib
import SteinGate.EmpiricalProcess.DKWGridding

namespace SteinGate

open Real

/-- **The `M`-generalized deterministic grid sandwich.** The exact analogue of
`DKWGridding.lean`'s `abs_sub_lt_of_grid`, with the hardcoded upper bound `1` replaced by an
arbitrary `M ≥ 0` shared by both `F` and `G`. Recovers `abs_sub_lt_of_grid` exactly at
`M = 1`. -/
theorem abs_sub_lt_of_grid_scaled {F G : ℝ → ℝ} (hFmono : Monotone F) (hGmono : Monotone G)
    {M : ℝ} (hM : 0 ≤ M)
    (hF0 : ∀ x, 0 ≤ F x) (hFM : ∀ x, F x ≤ M)
    (hG0 : ∀ x, 0 ≤ G x) (hGM : ∀ x, G x ≤ M)
    {m : ℕ} (hm : 1 ≤ m) (q : ℕ → ℝ) {δ D : ℝ}
    (h_first : F (q 1) ≤ δ) (h_last : M - F (q m) ≤ δ)
    (h_mesh : ∀ k, 1 ≤ k → k < m → F (q (k + 1)) - F (q k) ≤ δ)
    (hD : ∀ k, 1 ≤ k → k ≤ m → |G (q k) - F (q k)| < D) (x : ℝ) :
    |G x - F x| < D + δ := by
  have hδ0 : 0 ≤ δ := (hF0 (q 1)).trans h_first
  have hD0 : 0 < D := lt_of_le_of_lt (abs_nonneg _) (hD 1 le_rfl hm)
  rcases eq_or_lt_of_le hM with hM0 | hM0
  · have hFx0 : F x = 0 := le_antisymm (hM0 ▸ hFM x) (hF0 x)
    have hGx0 : G x = 0 := le_antisymm (hM0 ▸ hGM x) (hG0 x)
    rw [hFx0, hGx0, sub_self, abs_zero]
    linarith
  · set δ' := δ / M with hδ'def
    set D' := D / M with hD'def
    have hF'mono : Monotone (fun x => F x / M) := fun a b hab => by
      show F a / M ≤ F b / M
      gcongr
      exact hFmono hab
    have hG'mono : Monotone (fun x => G x / M) := fun a b hab => by
      show G a / M ≤ G b / M
      gcongr
      exact hGmono hab
    have key := abs_sub_lt_of_grid hF'mono hG'mono
      (fun x => div_nonneg (hF0 x) hM0.le)
      (fun x => (div_le_one hM0).mpr (hFM x))
      (fun x => div_nonneg (hG0 x) hM0.le)
      (fun x => (div_le_one hM0).mpr (hGM x))
      hm q (δ := δ') (D := D')
      (show F (q 1) / M ≤ δ' by rw [hδ'def]; gcongr)
      (show 1 - F (q m) / M ≤ δ' by
        rw [hδ'def, show (1:ℝ) - F (q m) / M = (M - F (q m)) / M by field_simp]
        gcongr)
      (by
        intro k hk1 hkm
        show F (q (k+1)) / M - F (q k) / M ≤ δ'
        rw [hδ'def, div_sub_div_same]
        gcongr
        exact h_mesh k hk1 hkm)
      (by
        intro k hk1 hkm
        show |G (q k) / M - F (q k) / M| < D'
        rw [hD'def, div_sub_div_same, abs_div, abs_of_pos hM0]
        rw [div_lt_div_iff_of_pos_right hM0]
        exact hD k hk1 hkm)
      x
    have hkey : |G x / M - F x / M| < D' + δ' := key
    have heq : G x / M - F x / M = (G x - F x) / M := by ring
    rw [heq, abs_div, abs_of_pos hM0] at hkey
    have hmul : |G x - F x| < (D' + δ') * M := by
      have := mul_lt_mul_of_pos_right hkey hM0
      rwa [div_mul_cancel₀ _ hM0.ne'] at this
    have heq2 : (D' + δ') * M = D + δ := by
      rw [hD'def, hδ'def]; field_simp
    rwa [heq2] at hmul

/-! ## The 2-D grid-sandwich, generalized to row/column-dependent bounds -/

/-- **The `M`-generalized 2-D grid-sandwich.** The exact analogue of `GridSandwich2D.lean`'s
`abs_sub_lt_of_grid_2d`, with the hardcoded `1` replaced by two bound functions: `MX y` (the
shared bound for `H, K` along the row at height `y`, consumed by the inner, `x`-direction
application at each grid row) and `MY x` (the shared bound along the column at `x`, consumed
by the outer, `y`-direction application at the arbitrary final `x`). Recovers
`abs_sub_lt_of_grid_2d` exactly at `MX = MY = 1`.

**Why two bound functions, not one shared constant.** For the actual application
(`H = jointEdf`, `K = margEdfX·margEdfY`), `H`'s "row total" as `x → ∞` is `margEdfY y` (not
`1`), and its "column total" as `y → ∞` is `margEdfX x` (not `1`) — genuinely different
functions, since `jointEdf` is not itself a product. Both `H` and `K` share the *same* bound
in each direction (`K`'s row/column total is the same marginal, since the other factor
saturates to `1`), which is what lets a single `MX`/`MY` serve both. -/
theorem abs_sub_lt_of_grid_2d_scaled
    {H K : ℝ → ℝ → ℝ}
    (hHmono_x : ∀ y, Monotone (fun x => H x y)) (hKmono_x : ∀ y, Monotone (fun x => K x y))
    (hHmono_y : ∀ x, Monotone (fun y => H x y)) (hKmono_y : ∀ x, Monotone (fun y => K x y))
    (hH0 : ∀ x y, 0 ≤ H x y) (hK0 : ∀ x y, 0 ≤ K x y)
    {MX : ℝ → ℝ} (hMX : ∀ y, 0 ≤ MX y)
    (hH_le_MX : ∀ x y, H x y ≤ MX y) (hK_le_MX : ∀ x y, K x y ≤ MX y)
    {MY : ℝ → ℝ} (hMY : ∀ x, 0 ≤ MY x)
    (hH_le_MY : ∀ x y, H x y ≤ MY x) (hK_le_MY : ∀ x y, K x y ≤ MY x)
    {m : ℕ} (hm : 1 ≤ m) (q : ℕ → ℝ) {δx : ℝ}
    (h_first_x : ∀ y, H (q 1) y ≤ δx) (h_last_x : ∀ y, MX y - H (q m) y ≤ δx)
    (h_mesh_x : ∀ y, ∀ k, 1 ≤ k → k < m → H (q (k + 1)) y - H (q k) y ≤ δx)
    {m' : ℕ} (hm' : 1 ≤ m') (r : ℕ → ℝ) {δy : ℝ}
    (h_first_y : ∀ x, H x (r 1) ≤ δy) (h_last_y : ∀ x, MY x - H x (r m') ≤ δy)
    (h_mesh_y : ∀ x, ∀ l, 1 ≤ l → l < m' → H x (r (l + 1)) - H x (r l) ≤ δy)
    {D : ℝ}
    (hD : ∀ k l, 1 ≤ k → k ≤ m → 1 ≤ l → l ≤ m' → |K (q k) (r l) - H (q k) (r l)| < D)
    (x y : ℝ) :
    |K x y - H x y| < D + δx + δy := by
  have step1 : ∀ l, 1 ≤ l → l ≤ m' → ∀ x, |K x (r l) - H x (r l)| < D + δx := by
    intro l hl1 hlm x
    exact abs_sub_lt_of_grid_scaled (F := fun x => H x (r l)) (G := fun x => K x (r l))
      (hHmono_x (r l)) (hKmono_x (r l)) (hMX (r l))
      (fun x => hH0 x (r l)) (fun x => hH_le_MX x (r l))
      (fun x => hK0 x (r l)) (fun x => hK_le_MX x (r l))
      hm q (h_first_x (r l)) (h_last_x (r l))
      (fun k hk1 hkm => h_mesh_x (r l) k hk1 hkm)
      (fun k hk1 hkm => hD k l hk1 hkm hl1 hlm) x
  exact abs_sub_lt_of_grid_scaled (F := fun y => H x y) (G := fun y => K x y)
    (hHmono_y x) (hKmono_y x) (hMY x)
    (fun y => hH0 x y) (fun y => hH_le_MY x y)
    (fun y => hK0 x y) (fun y => hK_le_MY x y)
    hm' r (h_first_y x) (h_last_y x)
    (fun l hl1 hlm => h_mesh_y x l hl1 hlm)
    (fun l hl1 hlm => step1 l hl1 hlm x) y

end SteinGate
