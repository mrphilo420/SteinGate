/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# #3: the abstract `FoellmerKernelPair` does not force the base estimate

The countable Theorem 2.4 iteration starts from the base estimate
`IsEstimateE E1 E2 (fun _ => 1)` (the abstract counterpart of `FoellmerEstimate.isEstimate_one`).
This module shows that base is **not derivable** from the `FoellmerKernelPair` fields: they
contain the kernels' probability axioms, the DLR towers and the `E2`-Lipschitz property, but no
normalization of `E1`/`E2`.

Witness: one site (`Unit`), two states (`Bool`), point-mass kernels at `false`/`true`, and the
functionals `E1 f = 2·f(false)` and `E2 f = f(true)`. The tower and Lipschitz fields hold, yet
`E1 1 = 2 ≠ 1 = E2 1`, so with `f ≡ 1` (bounded by `1`) the estimate would read `1 ≤ 0`.

Consequence for the plan: the countable Theorem 2.4 must carry `IsEstimateE E1 E2 (fun _ => 1)`
(or normalization/positivity assumptions on `E1`/`E2`) as an explicit hypothesis. The finite
case obtains it from the explicit probability densities (`isEstimate_one`).

## Roadmap

- ✔ `foilKernelPair` — a `FoellmerKernelPair` with non-normalized `E1`.
- ✔ `foil_not_isEstimateE_one` — the base estimate fails for it.
- ⏳ the conditional clipped iteration (base as a hypothesis) and the covariance corollary.
-/
import SteinGate.Coupling.FoellmerCountable

namespace SteinGate
open scoped BigOperators ENNReal

/-- A one-site configuration, all `false`. -/
def foilFalse : Config Unit Bool := fun _ => false

/-- A one-site configuration, all `true`. -/
def foilTrue : Config Unit Bool := fun _ => true

/-- The first kernel: the point mass at `false`, independent of the configuration. -/
def foilK1 : Unit → Config Unit Bool → Bool → ℝ := fun _ _ s => if s = false then 1 else 0

/-- The second kernel: the point mass at `true`, independent of the configuration. -/
def foilK2 : Unit → Config Unit Bool → Bool → ℝ := fun _ _ s => if s = true then 1 else 0

/-- A *non-normalized* first expectation functional: twice the evaluation at `foilFalse`. -/
def foilE1 : (Config Unit Bool → ℝ) → ℝ := fun f => 2 * f foilFalse

/-- The second expectation functional: evaluation at `foilTrue`. -/
def foilE2 : (Config Unit Bool → ℝ) → ℝ := fun f => f foilTrue

/-- **The abstract `FoellmerKernelPair` does not force normalization.** The kernels are point
masses, the functionals are evaluations with different normalizations, and all the tower and
Lipschitz fields hold. -/
theorem foilKernelPair : FoellmerKernelPair foilE1 foilE2 foilK1 foilK2 where
  κ₁_nonneg := by intro i x s; simp only [foilK1]; split_ifs <;> norm_num
  κ₁_sum := by intro i x; simp [foilK1]
  κ₂_nonneg := by intro i x s; simp only [foilK2]; split_ifs <;> norm_num
  κ₂_sum := by intro i x; simp [foilK2]
  κ₁_indep := by intro i x y _ s; rfl
  tower₁ := by
    intro k f M _
    have hupd : Function.update foilFalse k false = foilFalse := by
      funext j; simp [foilFalse]
    have hres : resample foilK1 k foilFalse f = f foilFalse := by
      unfold resample foilK1
      rw [Fintype.sum_bool]
      simp [hupd]
    simp only [foilE1, hres]
  tower₂ := by
    intro k f M _
    have hupd : Function.update foilTrue k true = foilTrue := by
      funext j; simp [foilTrue]
    have hres : resample foilK2 k foilTrue f = f foilTrue := by
      unfold resample foilK2
      rw [Fintype.sum_bool]
      simp [hupd]
    simp only [foilE2, hres]
  lip₂ := by
    intro g h M hM
    simpa [foilE2] using hM foilTrue

/-- **The base estimate `IsEstimateE E1 E2 (fun _ => 1)` is not a consequence of the
`FoellmerKernelPair` fields.** With the non-normalized functional `foilE1` and the constant
function `1`, the left side is `1` while the right side is `0`. -/
theorem foil_not_isEstimateE_one : ¬ IsEstimateE foilE1 foilE2 (fun _ => 1) := by
  intro h
  have h1 := h (fun _ => (1 : ℝ)) 1 (by intro x; norm_num)
  simp only [foilE1, foilE2, osc] at h1
  norm_num at h1

end SteinGate
