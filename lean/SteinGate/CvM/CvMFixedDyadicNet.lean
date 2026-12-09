/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Fixed, sample-independent dyadic coordinate nets on `CvMIndex d`

The design-pass outcome for `OPEN_OBLIGATIONS.md` Obligation #11 steps 2–3
(see the "steps 2–3 design pass" ledger entry): because the underlying measure `cvmP d`
is the *concrete* Uniform on `[0,1]^d`, the chaining nets can be **fixed, sample-independent
coordinate grids** — the empirical quantile grids (with their sample-dependent
discontinuity locus, the crossing problem, and the ω-dependent-event Fubini wiring
problem) are a general-`P` device this concrete-`P` problem does not need. The price —
that the per-link Rademacher sub-Gaussian parameter is now the *random* empirical second
moment with only its mean controlled — is paid downstream by a Chebyshev + union bound
under `cvmSampleMeasure` (`CvMEmpiricalVariance.lean`), which is exactly the "genuinely
new probabilistic content w.r.t. the sample measure" the ledger predicted steps 2–3
would need.

This file has no probability at all: the net `fixedNet d m` (all `2^d·(m+1)^d`
corner × `(1/m)`-grid points), the rounding `fixedRound m` (coordinatewise floor,
corner-preserving), and the deterministic facts the assembly needs:

- `fixedRound_mem_fixedNet` — the rounding lands in the net;
- `fixedRound_cvmDistSq_le` / `fixedRound_cvmDist_le` — mesh: `cvmDistSq j (π_m j) ≤ d/m`
  (via `cvmDistSq_le_sum_of_same_corner`, same corner by construction);
- `fixedRound_fixedRound` — nesting: for divisor grids, `π_m ∘ π_{m·s} = π_m` (floor-of-
  floor), the fact that makes the level-`k` telescope links `(a, π_{m_k} a)` for `a` in
  the level-`(k+1)` net;
- `fixedNet_card_le` — `|fixedNet d m| ≤ 2^d·(m+1)^d`, the `ω`-independent cardinality
  that feeds every union bound downstream;
- `fixedRound_eq_self_of_mem` — net points are fixed by their own level's rounding.
-/
import Mathlib
import SteinGate.CvM.CvMIndexLipschitz

namespace SteinGate

open Set Finset SteinGate

/-! ## The grid point embedding and the net -/

/-- The grid point with coordinates `a k / m`, as a point of the unit cube. -/
noncomputable def fixedGridPoint {d : ℕ} (m : ℕ) (a : Fin d → Fin (m + 1)) :
    Fin d → Set.Icc (0 : ℝ) 1 := fun k =>
  ⟨(a k : ℝ) / m, by
    constructor
    · positivity
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · rw [div_le_one (by exact_mod_cast hm)]
        exact_mod_cast Nat.lt_succ_iff.mp (a k).isLt⟩

/-- **The fixed dyadic net**: all `2^d · (m+1)^d` pairs (corner, `(1/m)`-grid point).
Entirely sample-independent. -/
noncomputable def fixedNet (d m : ℕ) : Finset (CvMIndex d) :=
  Finset.univ.image
    (fun p : Corner d × (Fin d → Fin (m + 1)) => (p.1, fixedGridPoint m p.2))

/-- **The `ω`-independent cardinality bound** feeding every union bound downstream. -/
theorem fixedNet_card_le (d m : ℕ) :
    (fixedNet d m).card ≤ 2 ^ d * (m + 1) ^ d := by
  calc (fixedNet d m).card
      ≤ (Finset.univ : Finset (Corner d × (Fin d → Fin (m + 1)))).card :=
        Finset.card_image_le
    _ = 2 ^ d * (m + 1) ^ d := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]

/-! ## The rounding map -/

/-- **The coordinatewise floor rounding at grid scale `1/m`**, corner-preserving. -/
noncomputable def fixedRound {d : ℕ} (m : ℕ) (j : CvMIndex d) : CvMIndex d :=
  (j.1, fun k =>
    ⟨(⌊j.pt k * m⌋₊ : ℝ) / m, by
      constructor
      · positivity
      · rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm; simp
        · rw [div_le_one (by exact_mod_cast hm)]
          calc (⌊j.pt k * m⌋₊ : ℝ) ≤ j.pt k * m :=
                Nat.floor_le (by
                  have := (j.pt_mem k).1
                  positivity)
            _ ≤ 1 * m := by
                have := (j.pt_mem k).2
                have hm' : (0 : ℝ) ≤ m := by positivity
                nlinarith
            _ = m := one_mul _⟩)

theorem fixedRound_corner {d : ℕ} (m : ℕ) (j : CvMIndex d) :
    (fixedRound m j).1 = j.1 := rfl

theorem fixedRound_pt {d : ℕ} (m : ℕ) (j : CvMIndex d) (k : Fin d) :
    (fixedRound m j).pt k = (⌊j.pt k * m⌋₊ : ℝ) / m := rfl

/-- **The rounding lands in the net.** -/
theorem fixedRound_mem_fixedNet {d : ℕ} (m : ℕ) (j : CvMIndex d) :
    fixedRound m j ∈ fixedNet d m := by
  unfold fixedNet
  apply Finset.mem_image.mpr
  refine ⟨(j.1, fun k => ⟨⌊j.pt k * m⌋₊, ?_⟩), Finset.mem_univ _, ?_⟩
  · rw [Nat.lt_succ_iff]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have h0 : (0 : ℝ) ≤ j.pt k := (j.pt_mem k).1
      have h1 : j.pt k ≤ 1 := (j.pt_mem k).2
      have hle : (⌊j.pt k * m⌋₊ : ℝ) ≤ m := by
        calc (⌊j.pt k * m⌋₊ : ℝ) ≤ j.pt k * m := Nat.floor_le (by positivity)
          _ ≤ 1 * m := by
              have hm' : (0 : ℝ) ≤ m := by positivity
              nlinarith
          _ = m := one_mul _
      exact_mod_cast hle
  · rfl

/-! ## The mesh bound -/

/-- **Per-coordinate gap**: `|j.pt k − (π_m j).pt k| ≤ 1/m`. -/
theorem fixedRound_gap {d : ℕ} {m : ℕ} (hm : 0 < m) (j : CvMIndex d) (k : Fin d) :
    |j.pt k - (fixedRound m j).pt k| ≤ 1 / m := by
  rw [fixedRound_pt]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ j.pt k := (j.pt_mem k).1
  have hfl : (⌊j.pt k * m⌋₊ : ℝ) ≤ j.pt k * m := Nat.floor_le (by positivity)
  have hfu : j.pt k * m < ⌊j.pt k * m⌋₊ + 1 := Nat.lt_floor_add_one _
  have hle : (⌊j.pt k * m⌋₊ : ℝ) / m ≤ j.pt k := by
    rw [div_le_iff₀ hm']; exact hfl
  have hlt : j.pt k < ((⌊j.pt k * m⌋₊ : ℝ) + 1) / m := by
    rw [lt_div_iff₀ hm']; exact hfu
  have hsplit : ((⌊j.pt k * m⌋₊ : ℝ) + 1) / m = (⌊j.pt k * m⌋₊ : ℝ) / m + 1 / m :=
    add_div _ _ _
  rw [abs_of_nonneg (by linarith)]
  linarith [hsplit ▸ hlt]

/-- **The mesh bound**: `cvmDistSq j (π_m j) ≤ d/m`. -/
theorem fixedRound_cvmDistSq_le {d : ℕ} {m : ℕ} (hm : 0 < m) (j : CvMIndex d) :
    cvmDistSq j (fixedRound m j) ≤ d / m := by
  calc cvmDistSq j (fixedRound m j)
      ≤ ∑ k : Fin d, |j.pt k - (fixedRound m j).pt k| :=
        cvmDistSq_le_sum_of_same_corner j (fixedRound m j) rfl
    _ ≤ ∑ _k : Fin d, (1 : ℝ) / m :=
        Finset.sum_le_sum (fun k _ => fixedRound_gap hm j k)
    _ = d / m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The mesh bound for `cvmDist`**: `cvmDist j (π_m j) ≤ √(d/m)`. -/
theorem fixedRound_cvmDist_le {d : ℕ} {m : ℕ} (hm : 0 < m) (j : CvMIndex d) :
    cvmDist j (fixedRound m j) ≤ Real.sqrt (d / m) := by
  unfold cvmDist
  exact Real.sqrt_le_sqrt (fixedRound_cvmDistSq_le hm j)

/-! ## Nesting -/

/-- **Nesting**: for divisor grids (`m' = m·s`), rounding a rounded point to the coarser
grid equals rounding the original — `π_m (π_{m·s} j) = π_m j`. The fact that makes the
level-`k` telescope links range over `(a, π_{m_k} a)` for `a` in the level-`(k+1)` net
alone. -/
theorem fixedRound_fixedRound {d : ℕ} {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (j : CvMIndex d) :
    fixedRound m (fixedRound (m * s) j) = fixedRound m j := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsnd : (fixedRound m (fixedRound (m * s) j)).2 = (fixedRound m j).2 := by
    funext k
    apply Subtype.ext
    show (⌊(fixedRound (m * s) j).pt k * m⌋₊ : ℝ) / m = (⌊j.pt k * m⌋₊ : ℝ) / m
    suffices h : ⌊(fixedRound (m * s) j).pt k * m⌋₊ = ⌊j.pt k * m⌋₊ by rw [h]
    rw [fixedRound_pt]
    have hcast : ((m * s : ℕ) : ℝ) = (m : ℝ) * s := by push_cast; ring
    rw [hcast]
    have harg : (⌊j.pt k * ((m : ℝ) * s)⌋₊ : ℝ) / ((m : ℝ) * s) * m
        = (⌊j.pt k * ((m : ℝ) * s)⌋₊ : ℝ) / s := by
      field_simp
    rw [harg]
    have h1 : ⌊(⌊j.pt k * ((m : ℝ) * s)⌋₊ : ℝ) / (s : ℝ)⌋₊
        = ⌊j.pt k * ((m : ℝ) * s)⌋₊ / s := by
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    rw [h1]
    have hring : j.pt k * ((m : ℝ) * s) = j.pt k * m * s := by ring
    rw [hring, ← Nat.floor_div_natCast (j.pt k * (m : ℝ) * s) s]
    congr 1
    field_simp
  exact Prod.ext rfl hsnd

/-! ## Net points are fixed by their own rounding -/

/-- **Net points are fixed points of their own level's rounding**: `π_m a = a` for
`a ∈ fixedNet d m`. -/
theorem fixedRound_eq_self_of_mem {d : ℕ} {m : ℕ} (hm : 0 < m) {a : CvMIndex d}
    (ha : a ∈ fixedNet d m) : fixedRound m a = a := by
  unfold fixedNet at ha
  obtain ⟨⟨c, v⟩, _, rfl⟩ := Finset.mem_image.mp ha
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set j₀ : CvMIndex d := (c, fixedGridPoint m v) with hj₀
  have hsnd : (fixedRound m j₀).2 = fixedGridPoint m v := by
    funext k
    apply Subtype.ext
    have h1 : ((fixedRound m j₀).2 k : ℝ) = (⌊j₀.pt k * m⌋₊ : ℝ) / m := rfl
    have h2 : j₀.pt k = (v k : ℝ) / m := rfl
    rw [h1, h2, div_mul_cancel₀ _ hm'.ne', Nat.floor_natCast]
    rfl
  exact Prod.ext rfl hsnd

end SteinGate
