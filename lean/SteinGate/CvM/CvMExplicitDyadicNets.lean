/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# An explicit, cardinality-bounded `DyadicNets` instance

`CvMIndexDyadicNets.lean`'s `nonempty_dyadicNets_cvmIndex` establishes `DyadicNets
(CvMIndex d) cvmDist` only as an *existence* fact (via classical choice from
`TotallyBounded`), giving no control over `(dn.nets k).card` — needed to instantiate the
`log|T|` term in `CvMChainingLinkBound.lean`'s per-level bound. This file supplies an
*explicit* alternative, built directly from `CvMIndexDyadicNets.lean`'s own grid
construction (`cvmNet`) rather than from abstract choice, with a genuine, computable
cardinality bound.

**The construction.** At level `k`, choosing grid spacing `1/N` with `N := ⌈d/(dyadicScale
D k)²⌉₊ + 1` makes `cvmNet N _` itself an `IsENet` at radius exactly `dyadicScale D k` (no
extra `ε/2` slack needed here, unlike the `TotallyBounded`/`ball`-topology argument in
`CvMIndexDyadicNets.lean`, since `IsENet` is stated with a closed ball, matching
`exists_cvmNet_mem_dist_le`'s `≤` directly). `cvmNet_card_le` bounds `|cvmNet N _| ≤ 2ᵈ ·
(N+1)ᵈ` (the `2ᵈ` corners times an `(N+1)ᵈ`-point grid per corner), giving
`cvmExplicitDyadicNets_card_le` an explicit, polynomial-in-`N` cardinality bound at every
level.

**What this does NOT do.** This does not itself assemble the multi-level entropy sum or
connect back to `CvMChainingLinkBound.lean`'s per-level maximal bound (which needs an
actual finite index set `T` — e.g. `dn.nets (k+1)` with `base := cvmProj dn k`, `target :=
id` — and would need the cardinality bound here as the `log|T|` input); that assembly
remains open.
-/
import Mathlib
import SteinGate.CvM.CvMIndexDyadicNets
import SteinGate.Chaining.SltChaining

open SteinGate

namespace SteinGate

open MeasureTheory Metric

/-! ## Explicit cardinality bounds for the grid construction -/

/-- **`cvmCornerNet`'s cardinality is at most `(N+1)^d`** — the image of a `Fintype` of
that cardinality. -/
theorem cvmCornerNet_card_le {d : ℕ} (N : ℕ) (hN : 0 < N) (c : Corner d) :
    (cvmCornerNet N hN c).card ≤ (N + 1) ^ d := by
  unfold cvmCornerNet
  calc (Finset.univ.image (cvmGridPoint N hN c)).card
      ≤ (Finset.univ : Finset (Fin d → Fin (N + 1))).card := Finset.card_image_le
    _ = (N + 1) ^ d := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **`cvmNet`'s cardinality is at most `2ᵈ · (N+1)ᵈ`** — the `2ᵈ`-corner union of
`(N+1)ᵈ`-point grids. -/
theorem cvmNet_card_le {d : ℕ} (N : ℕ) (hN : 0 < N) :
    (cvmNet N hN : Finset (CvMIndex d)).card ≤ 2 ^ d * (N + 1) ^ d := by
  unfold cvmNet
  calc (Finset.univ.biUnion (cvmCornerNet N hN)).card
      ≤ ∑ c : Corner d, (cvmCornerNet N hN c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : Corner d, (N + 1) ^ d := Finset.sum_le_sum (fun c _ => cvmCornerNet_card_le N hN c)
    _ = (Finset.univ : Finset (Corner d)).card * (N + 1) ^ d := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ d * (N + 1) ^ d := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-! ## The explicit per-level grid size -/

/-- **The grid size at dyadic level `k`**: chosen so `cvmNet` at this spacing is an
`IsENet` at radius exactly `dyadicScale D k`. -/
noncomputable def cvmDyadicNetSize (D : ℝ) (k d : ℕ) : ℕ :=
  ⌈(d : ℝ) / (dyadicScale D k) ^ 2⌉₊ + 1

theorem cvmDyadicNetSize_pos (D : ℝ) (k d : ℕ) : 0 < cvmDyadicNetSize D k d :=
  Nat.succ_pos _

/-- **`cvmNet` at the level-`k` grid size covers `Set.univ` at radius `dyadicScale D k`
exactly** — no extra slack needed, since `exists_cvmNet_mem_dist_le` already gives a `≤`
bound and `IsENet` uses a closed ball. -/
theorem cvmDyadicNetSize_isENet {D : ℝ} (hD : 0 < D) (k d : ℕ) :
    IsENet (cvmNet (cvmDyadicNetSize D k d) (cvmDyadicNetSize_pos D k d))
      (dyadicScale D k) (Set.univ : Set (CvMIndex d)) := by
  intro j _
  set N := cvmDyadicNetSize D k d with hNdef
  have hN : 0 < N := cvmDyadicNetSize_pos D k d
  have hDk : (0:ℝ) < dyadicScale D k := dyadicScale_pos hD k
  have hNbound : (d : ℝ) / (dyadicScale D k) ^ 2 ≤ (N : ℝ) := by
    have hstep : (d : ℝ) / (dyadicScale D k) ^ 2
        ≤ (⌈(d : ℝ) / (dyadicScale D k) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    rw [hNdef, cvmDyadicNetSize]
    push_cast
    linarith
  have hdN : (d : ℝ) / N ≤ (dyadicScale D k) ^ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    rw [div_le_iff₀ (by positivity)] at hNbound
    nlinarith
  obtain ⟨y, hymem, hydist⟩ := exists_cvmNet_mem_dist_le N hN j
  have hsqrt : Real.sqrt ((d : ℝ) / N) ≤ dyadicScale D k := by
    rw [show dyadicScale D k = Real.sqrt ((dyadicScale D k) ^ 2) from
      (Real.sqrt_sq (le_of_lt hDk)).symm]
    exact Real.sqrt_le_sqrt hdN
  have hdist : cvmDist j y ≤ dyadicScale D k := hydist.trans hsqrt
  rw [Set.mem_iUnion₂]
  exact ⟨y, hymem, hdist⟩

/-! ## The explicit `DyadicNets` instance -/

/-- **`cvmNet`'s image lies in `Set.univ`** — trivially, since `Set.univ` is everything. -/
theorem cvmDyadicNetSize_subset (D : ℝ) (k d : ℕ) :
    (↑(cvmNet (d := d) (cvmDyadicNetSize D k d) (cvmDyadicNetSize_pos D k d))
      : Set (CvMIndex d)) ⊆ (Set.univ : Set (CvMIndex d)) :=
  Set.subset_univ _

/-- **The explicit `DyadicNets` instance**, built directly from `CvMIndexDyadicNets.lean`'s
own grid construction rather than from abstract choice, so its cardinality is genuinely
computable (`cvmExplicitDyadicNets_card_le`). -/
noncomputable def cvmExplicitDyadicNets {D : ℝ} (hD : 0 < D) (d : ℕ) :
    DyadicNets (Set.univ : Set (CvMIndex d)) D where
  nets := fun k => cvmNet (cvmDyadicNetSize D k d) (cvmDyadicNetSize_pos D k d)
  isNet := fun k => cvmDyadicNetSize_isENet hD k d
  nets_subset := fun k => cvmDyadicNetSize_subset D k d

/-- **The explicit cardinality bound**: at every level `k`, `(cvmExplicitDyadicNets
hD d).nets k` has at most `2ᵈ · (cvmDyadicNetSize D k d + 1)ᵈ` points — a genuine,
polynomial-in-`N` bound, not merely an existence fact. -/
theorem cvmExplicitDyadicNets_card_le {D : ℝ} (hD : 0 < D) (d k : ℕ) :
    ((cvmExplicitDyadicNets hD d).nets k).card
      ≤ 2 ^ d * (cvmDyadicNetSize D k d + 1) ^ d :=
  cvmNet_card_le (cvmDyadicNetSize D k d) (cvmDyadicNetSize_pos D k d)

end SteinGate
