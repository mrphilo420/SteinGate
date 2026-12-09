/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Two-mode family, part 4: from a `ThreeModeFamily` to a `TwoModeWitness`

Given a `ThreeModeFamily e1 e2 e3 q zs`, a prefactor relation `Q n z = P n z * q n z`
(`P n z ≠ 0` on the disc), `0 < zs.re`, and the log branches `ℓ, k` of `lam1/lam2` and `c1/c2`
(differentiable on the disc, `Re ℓ(zs) = 0`, `ℓ'(zs) ≠ 0`; supplied by the other agent), this
produces `TwoModeData Q zs`, the hypothesis of `step4_zero_in_right_half_plane`.
For paper 19: `Q n z = Qleft a z (n+1)`, `P n z = z^(n+1)`, `q n z = qrot a z n`.

No `sorry`, no `native_decide`.
-/
import SteinGate.LeeYang.LeeYangFixedEndTwoModeFamily
import SteinGate.LeeYang.LeeYangFixedEndLimitStep4

namespace SteinGate
namespace FixedEndCylinder
namespace TwoModeFamily

open Complex Filter Topology Metric

theorem twoModeData_of_family {e1 e2 e3 : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {zs : ℂ}
    (F : ThreeModeFamily e1 e2 e3 q zs) (hzs : 0 < zs.re)
    {Q P : ℕ → ℂ → ℂ} (hP : ∀ n, ∀ z ∈ ball zs F.r, P n z ≠ 0)
    (hQ : ∀ n, ∀ z ∈ ball zs F.r, Q n z = P n z * q n z)
    {l k : ℂ → ℂ} (hl : DifferentiableOn ℂ l (ball zs F.r))
    (hk : DifferentiableOn ℂ k (ball zs F.r))
    (hlexp : ∀ z ∈ ball zs F.r, Complex.exp (l z) = F.lam1 z / F.lam2 z)
    (hkexp : ∀ z ∈ ball zs F.r, Complex.exp (k z) = F.c1 z / F.c2 z)
    (hlre : (l zs).re = 0) (hlder : deriv l zs ≠ 0) :
    TwoModeData Q zs := by
  have hr : 0 < min F.r zs.re := lt_min F.r_pos hzs
  have hsub : ball zs (min F.r zs.re) ⊆ ball zs F.r := ball_subset_ball (min_le_left _ _)
  refine ⟨
    { r0 := min F.r zs.re
      r0_pos := hr
      right := ?_
      l := l
      k := k
      P := fun n z => P n z * (F.c2 z * F.lam2 z ^ n)
      R := fun n z => F.c3 z / F.c2 z * (F.lam3 z / F.lam2 z) ^ n
      C := F.C
      q := F.ratio
      l_diff := hl.mono hsub
      k_diff := hk.mono hsub
      l_re := hlre
      l_deriv := hlder
      q_nonneg := F.ratio_nonneg
      q_lt := F.ratio_lt_one
      R_diff := ?_
      R_bound := fun n z hz => F.R_bound n z (hsub hz)
      P_ne := ?_
      decomp := ?_ }⟩
  · intro z hz
    have h := mem_ball_iff_norm.1 hz
    have h1 : |z.re - zs.re| ≤ ‖z - zs‖ := by
      simpa using Complex.abs_re_le_norm (z - zs)
    have h2 : ‖z - zs‖ < zs.re := lt_of_lt_of_le h (min_le_right _ _)
    have := (abs_le.1 h1).1
    linarith
  · intro n
    exact (((F.c3_diff.div F.c2_diff F.c2_ne).mul
      ((F.lam3_diff.div F.lam2_diff F.lam2_ne).pow n))).mono hsub
  · intro n z hz
    exact mul_ne_zero (hP n z (hsub hz))
      (mul_ne_zero (F.c2_ne z (hsub hz)) (pow_ne_zero _ (F.lam2_ne z (hsub hz))))
  · intro n z hz
    have hz' := hsub hz
    have hd := F.decomp n hz'
    have he := F.exp_form (ℓ := l z) (k := k z) (hlexp z hz') (hkexp z hz') n
    rw [hQ n z hz', hd, ← he]
    ring

end TwoModeFamily
end FixedEndCylinder
end SteinGate
