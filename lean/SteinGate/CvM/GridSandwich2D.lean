/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The 2-D (jointly monotone) deterministic grid-sandwich

`DKWGridding.lean`'s `abs_sub_lt_of_grid` localizes the sup of `|G-F|` over all of `ℝ` to a
finite grid, for `F, G` both monotone in one real variable. The spatial CvM discrepancy
`D_n(x,y) = Ĥ_n(x,y) − F̂_n(x)Ĝ_n(y)` needs the analogous statement in two variables, but
`abs_sub_lt_of_grid` does not transfer as-is: `D_n` is a *difference* of two functions each
monotone in the *product order* `(x,y) ≤ (x',y')`, not itself monotone.

**The route taken here is a reduction, not a re-derivation.** Rather than redo
`abs_sub_lt_of_grid`'s trichotomy case-work (left tail / right tail / interior cell) in two
dimensions at once — genuinely new casework, since a jointly-monotone function's oscillation
between grid corners must be split via a telescoping identity before the 1-D argument
applies at all — this file observes that **the existing 1-D lemma can simply be invoked
twice**: first in `x`, at each of the finitely many grid rows `y = r_1,…,r_{m'}`, giving
control of `|K(x,r_l) − H(x,r_l)|` for *every real* `x` (not just grid columns); then, for
that fixed (now arbitrary) `x`, in `y`, using the row-wise bound just obtained as the new
"grid-point control" input `D` for a second application of `abs_sub_lt_of_grid`. This needs
`H`'s oscillation in `y` to be controlled *uniformly in `x`* (a mesh hypothesis stated over
all `x`, not just grid `x`) — the one genuinely new-shaped hypothesis relative to the 1-D
case, but a routine one for the actual CvM application (an EDF-type function's oscillation in
one coordinate does not depend on the other coordinate's value).

* `abs_sub_lt_of_grid_2d` — **the 2-D grid-sandwich**: for `H, K : ℝ → ℝ → ℝ` each monotone
  in `x` (for every fixed `y`) and in `y` (for every fixed `x`), valued in `[0,1]`, with
  `x`-grid `q` (mesh/edge bound `δx`, uniform in `y`), `y`-grid `r` (mesh/edge bound `δy`,
  uniform in `x`), and grid-point control `|K(q_k,r_l) − H(q_k,r_l)| < D`,
  $$|K(x,y) - H(x,y)| < D + \delta_x + \delta_y \quad \text{for every } (x,y) \in \mathbb{R}^2.$$
-/
import Mathlib
import SteinGate.EmpiricalProcess.DKWGridding

namespace SteinGate

open Real

/-- **The 2-D (jointly monotone) grid-sandwich.** *For `H, K : ℝ → ℝ → ℝ`, each monotone in
`x` for every fixed `y` and monotone in `y` for every fixed `x`, valued in `[0,1]`; an
`x`-grid `q` (`1 ≤ m` points) with edge bounds `H(q_1,y) ≤ δx`, `1 - H(q_m,y) ≤ δx` and mesh
bound `H(q_{k+1},y) - H(q_k,y) ≤ δx`, all uniform in `y`; a `y`-grid `r` (`1 ≤ m'` points)
with the analogous edge/mesh bounds in `y`, uniform in `x`; and grid-point control
`|K(q_k,r_l) - H(q_k,r_l)| < D` at every grid corner — then*
$$|K(x,y) - H(x,y)| < D + \delta_x + \delta_y \quad \text{for every real } x, y.$$
Proved by invoking `abs_sub_lt_of_grid` twice: once in `x` at each grid row `r_l` (giving
control for every real `x`, not just grid columns), then in `y` at the now-arbitrary `x`,
using the row-wise bound as the grid-point input for the second application. -/
theorem abs_sub_lt_of_grid_2d
    {H K : ℝ → ℝ → ℝ}
    (hHmono_x : ∀ y, Monotone (fun x => H x y)) (hKmono_x : ∀ y, Monotone (fun x => K x y))
    (hHmono_y : ∀ x, Monotone (fun y => H x y)) (hKmono_y : ∀ x, Monotone (fun y => K x y))
    (hH0 : ∀ x y, 0 ≤ H x y) (hH1 : ∀ x y, H x y ≤ 1)
    (hK0 : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x y, K x y ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (q : ℕ → ℝ) {δx : ℝ}
    (h_first_x : ∀ y, H (q 1) y ≤ δx) (h_last_x : ∀ y, 1 - H (q m) y ≤ δx)
    (h_mesh_x : ∀ y, ∀ k, 1 ≤ k → k < m → H (q (k + 1)) y - H (q k) y ≤ δx)
    {m' : ℕ} (hm' : 1 ≤ m') (r : ℕ → ℝ) {δy : ℝ}
    (h_first_y : ∀ x, H x (r 1) ≤ δy) (h_last_y : ∀ x, 1 - H x (r m') ≤ δy)
    (h_mesh_y : ∀ x, ∀ l, 1 ≤ l → l < m' → H x (r (l + 1)) - H x (r l) ≤ δy)
    {D : ℝ}
    (hD : ∀ k l, 1 ≤ k → k ≤ m → 1 ≤ l → l ≤ m' → |K (q k) (r l) - H (q k) (r l)| < D)
    (x y : ℝ) :
    |K x y - H x y| < D + δx + δy := by
  have step1 : ∀ l, 1 ≤ l → l ≤ m' → ∀ x, |K x (r l) - H x (r l)| < D + δx := by
    intro l hl1 hlm x
    exact abs_sub_lt_of_grid (F := fun x => H x (r l)) (G := fun x => K x (r l))
      (hHmono_x (r l)) (hKmono_x (r l))
      (fun x => hH0 x (r l)) (fun x => hH1 x (r l))
      (fun x => hK0 x (r l)) (fun x => hK1 x (r l))
      hm q (h_first_x (r l)) (h_last_x (r l))
      (fun k hk1 hkm => h_mesh_x (r l) k hk1 hkm)
      (fun k hk1 hkm => hD k l hk1 hkm hl1 hlm) x
  exact abs_sub_lt_of_grid (F := fun y => H x y) (G := fun y => K x y)
    (hHmono_y x) (hKmono_y x)
    (fun y => hH0 x y) (fun y => hH1 x y)
    (fun y => hK0 x y) (fun y => hK1 x y)
    hm' r (h_first_y x) (h_last_y x)
    (fun l hl1 hlm => h_mesh_y x l hl1 hlm)
    (fun l hl1 hlm => step1 l hl1 hlm x) y

end SteinGate
