/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Total boundedness of `CvMIndex d` and a `DyadicNets` instance (component (b))

`CvMIndexLipschitz.lean`'s closing scope note names the remaining gap toward a
`DyadicNets (CvMIndex d) cvmDist` instance (`evidence_map.md`'s component (b) of the
three-part tightness gap): "an explicit finite `ε`-grid argument on `Fin d → Set.Icc 0 1`
... choosing grid spacing `1/N` with `N` large enough that `d/N ≤ ε²`; ... the finite
union, over corners, of same-corner grids is a finite `ε`-net for the whole of `CvMIndex
d`." This file supplies exactly that grid construction and assembles it into a proof of
`TotallyBounded (Set.univ : Set (CvMIndex d))`, then invokes
`SltChaining.lean`'s `exists_dyadicNets` (ported from `external/lean-stat-learning-theory`)
to produce the `DyadicNets` instance itself.

**The grid.** For `N : ℕ` with `N > 0`, `gridPointOfIdx N i` (for `i : Fin (N+1)`) is the
point `i/N ∈ [0,1]`; `nearestIdx N x` (for `x ∈ [0,1]`) is `⌊x·N⌋₊`, the index of the
nearest grid point at or below `x`. `abs_sub_gridPointOfIdx_nearestIdx_le` bounds the
per-coordinate rounding error by `1/N`. Composing coordinatewise and taking the finite
product over `Fin d`, then the finite union over the `2^d` corners of `Corner d`, gives a
finite `ε`-net for all of `CvMIndex d` at every scale `ε > 0` — the `TotallyBounded`
witness `totallyBounded_univ_cvmIndex`.

**What this does NOT do.** This closes component (b) of the tightness gap (a genuine
covering-number/total-boundedness construction), not component (c) (the
transitive-projection/telescoping-sum machinery stitching chaining levels together,
`SltDudley.lean`'s `dudley_chaining_bound_core`). Nor does it revisit whether the
classical (sub-Gaussian) Dudley route is even the right one to assemble against: this
project's own `BernsteinMaximal.lean`/`ChebyshevMaximal.lean` diagnose that the CvM
process's increments do not admit a global sub-Gaussian cgf bound, so any eventual
telescoping assembly built on top of this file's `DyadicNets` instance will need the
project's own local-cgf/Chebyshev machinery, not `SltDudley.lean`'s `dudley` theorem
verbatim. That assembly is left for a follow-up.
-/
import Mathlib
import SteinGate.CvM.CvMIndexLipschitz
import SteinGate.Chaining.SltChaining

open SteinGate

namespace SteinGate

open MeasureTheory Metric

/-! ## The one-dimensional grid on `[0,1]` -/

/-- The grid point at index `i` for spacing `1/N`: `i/N ∈ [0,1]`, using that
`i : Fin (N+1)` means `i ≤ N`. -/
noncomputable def gridPointOfIdx (N : ℕ) (hN : 0 < N) (i : Fin (N + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(i : ℝ) / N, by
    have hNR : (0:ℝ) < N := by exact_mod_cast hN
    have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.isLt
    constructor
    · positivity
    · rw [div_le_one hNR]
      exact_mod_cast hiN⟩

/-- The index of the grid point nearest to (and at or below) `x`, for spacing `1/N`:
`⌊x·N⌋₊`, valid as an element of `Fin (N+1)` since `x ≤ 1` forces `⌊x·N⌋₊ ≤ N`. -/
noncomputable def nearestIdx (N : ℕ) (x : Set.Icc (0 : ℝ) 1) : Fin (N + 1) :=
  ⟨⌊(x : ℝ) * N⌋₊, by
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hxN : (x : ℝ) * N ≤ (N : ℝ) := by nlinarith
    have hfloor : ⌊(x : ℝ) * N⌋₊ ≤ N := by
      have := Nat.floor_le_floor hxN
      rwa [Nat.floor_natCast] at this
    omega⟩

/-- **The one-dimensional rounding-error bound.** The grid point nearest to `x` (spacing
`1/N`) is within `1/N` of `x`, for any `x ∈ [0,1]`. -/
theorem abs_sub_gridPointOfIdx_nearestIdx_le (N : ℕ) (hN : 0 < N) (x : Set.Icc (0 : ℝ) 1) :
    |(x : ℝ) - (gridPointOfIdx N hN (nearestIdx N x) : ℝ)| ≤ 1 / N := by
  unfold gridPointOfIdx nearestIdx
  simp only
  have hx0 : (0:ℝ) ≤ x := x.2.1
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hnn : (0:ℝ) ≤ (x:ℝ) * N := by positivity
  have h1 : (⌊(x:ℝ) * N⌋₊ : ℝ) ≤ (x:ℝ) * N := Nat.floor_le hnn
  have h2 : (x:ℝ) * N < (⌊(x:ℝ) * N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor
  · have hle : (⌊(x:ℝ)*N⌋₊ : ℝ) / N ≤ (x:ℝ) := by
      rw [div_le_iff₀ hNR]; linarith
    have hNpos : (0:ℝ) ≤ 1 / N := by positivity
    linarith
  · have hlt : (x:ℝ) < ((⌊(x:ℝ)*N⌋₊ : ℝ) + 1) / N := by
      rw [lt_div_iff₀ hNR]; linarith
    have heq : ((⌊(x:ℝ)*N⌋₊ : ℝ) + 1) / N = (⌊(x:ℝ)*N⌋₊ : ℝ) / N + 1 / N := by ring
    linarith [heq ▸ hlt]

/-! ## The `Fin d`-indexed grid, one corner at a time -/

/-- The full grid point (all `d` coordinates rounded), for a fixed corner `c` and index
tuple `idx : Fin d → Fin (N+1)`. -/
noncomputable def cvmGridPoint {d : ℕ} (N : ℕ) (hN : 0 < N) (c : Corner d)
    (idx : Fin d → Fin (N + 1)) : CvMIndex d :=
  (c, fun k => gridPointOfIdx N hN (idx k))

/-- The finite net of grid points sharing a fixed corner `c`, spacing `1/N`. -/
noncomputable def cvmCornerNet {d : ℕ} (N : ℕ) (hN : 0 < N) (c : Corner d) :
    Finset (CvMIndex d) :=
  (Finset.univ : Finset (Fin d → Fin (N + 1))).image (cvmGridPoint N hN c)

/-- The full finite `ε`-net candidate: the union, over all `2^d` corners, of the
same-corner grids. -/
noncomputable def cvmNet {d : ℕ} (N : ℕ) (hN : 0 < N) : Finset (CvMIndex d) :=
  (Finset.univ : Finset (Corner d)).biUnion (cvmCornerNet N hN)

/-- **Every index has a same-corner grid point within `cvmDist`-distance
`√(d/N)`.** Assembles `cvmDist_le_sqrt_sum_of_same_corner` (Part U) with the
per-coordinate rounding bound. -/
theorem exists_cvmNet_mem_dist_le {d : ℕ} (N : ℕ) (hN : 0 < N) (j : CvMIndex d) :
    ∃ y ∈ cvmNet N hN, cvmDist j y ≤ Real.sqrt (d / N) := by
  set y : CvMIndex d := cvmGridPoint N hN j.1 (fun k => nearestIdx N (j.2 k)) with hydef
  have hymem : y ∈ cvmNet N hN := by
    unfold cvmNet
    rw [Finset.mem_biUnion]
    refine ⟨j.1, Finset.mem_univ _, ?_⟩
    unfold cvmCornerNet
    rw [Finset.mem_image]
    exact ⟨fun k => nearestIdx N (j.2 k), Finset.mem_univ _, rfl⟩
  refine ⟨y, hymem, ?_⟩
  have hsc : j.1 = y.1 := rfl
  have hbound := cvmDist_le_sqrt_sum_of_same_corner j y hsc
  refine hbound.trans (Real.sqrt_le_sqrt ?_)
  have hptk : ∀ k, |j.pt k - y.pt k| ≤ 1 / N := by
    intro k
    have := abs_sub_gridPointOfIdx_nearestIdx_le N hN (j.2 k)
    simpa [CvMIndex.pt, y, cvmGridPoint] using this
  calc ∑ k : Fin d, |j.pt k - y.pt k| ≤ ∑ _k : Fin d, (1 / N : ℝ) :=
        Finset.sum_le_sum (fun k _ => hptk k)
    _ = (d : ℝ) / N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-! ## Total boundedness -/

/-- **`CvMIndex d` is totally bounded under `cvmDist`.** For any `ε > 0`, choosing grid
spacing `1/N` with `N` large enough that `d/N ≤ (ε/2)²` produces a finite `(ε/2)`-net in
the `cvmDist` sense, hence an `ε`-ball cover (`closedBall (ε/2) ⊆ ball ε`). -/
theorem totallyBounded_univ_cvmIndex (d : ℕ) :
    TotallyBounded (Set.univ : Set (CvMIndex d)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set N : ℕ := ⌈(d : ℝ) / (ε / 2) ^ 2⌉₊ + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hεhalf : (0:ℝ) < ε / 2 := by linarith
  have hNbound : (d : ℝ) / (ε / 2) ^ 2 ≤ (N : ℝ) := by
    have : (d : ℝ) / (ε / 2) ^ 2 ≤ (⌈(d : ℝ) / (ε / 2) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    rw [hNdef]; push_cast; linarith
  have hdN : (d : ℝ) / N ≤ (ε / 2) ^ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    rw [div_le_iff₀ (by positivity)] at hNbound
    nlinarith
  refine ⟨(↑(cvmNet (d := d) N hN) : Set (CvMIndex d)), ?_, ?_⟩
  · exact Finset.finite_toSet (cvmNet N hN)
  intro j _
  obtain ⟨y, hymem, hydist⟩ := exists_cvmNet_mem_dist_le N hN j
  have hsqrt : Real.sqrt (d / N) ≤ ε / 2 := by
    rw [show (ε/2 : ℝ) = Real.sqrt ((ε/2)^2) by rw [Real.sqrt_sq (le_of_lt hεhalf)]]
    exact Real.sqrt_le_sqrt hdN
  rw [Set.mem_iUnion₂]
  refine ⟨y, hymem, ?_⟩
  show cvmDist j y < ε
  calc cvmDist j y ≤ Real.sqrt (d / N) := hydist
    _ ≤ ε / 2 := hsqrt
    _ < ε := by linarith

/-! ## The `DyadicNets` instance -/

/-- **`CvMIndex d` admits `DyadicNets` at any base scale `D`.** The tightness-gap
component (b) `evidence_map.md`/`CvMIndexLipschitz.lean` flag as needed before a genuine
chaining assembly can be attempted: an explicit, sorry-free `DyadicNets` instance for the
whole index set, obtained by feeding `totallyBounded_univ_cvmIndex` into
`SltChaining.lean`'s `exists_dyadicNets`. -/
theorem nonempty_dyadicNets_cvmIndex (d : ℕ) {D : ℝ} (hD : 0 < D) :
    Nonempty (DyadicNets (Set.univ : Set (CvMIndex d)) D) :=
  exists_dyadicNets (totallyBounded_univ_cvmIndex d) hD

end SteinGate
