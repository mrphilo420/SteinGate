/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Per-corner exhaustion of `CvMIndex d`, for the chaining's single-corner `T0`

`cvmChainingMultiLevelAbs`'s multi-level chaining construction requires its level-0
index set `T0` to be **single-corner**: `∀ j ∈ T0, j.1 = c` for a fixed `c : Corner d`
(the per-level Bernstein step `cvmChainingLevelStepAbs` is itself per-corner — it
constructs `target` preserving the corner, and the grid covering is per-corner via
`cornerLe_and_cornerCdf_grid`). An all-corner-at-once `CvMIndex d`-valued exhaustion
(spanning all `2^d` corners simultaneously) was tried first but cannot serve as `T0`
directly — it was removed as dead code once this per-corner version made it
redundant (see `OPEN_OBLIGATIONS.md`).

This file supplies the **per-corner** exhaustion the chaining needs: for each fixed
`c : Corner d`, the subtype `{r : RatCvMIndex d // r.1 = c}` is countable (a subtype
of a countable type), so `exists_surjective_nat` gives a surjection `ℕ → {r // r.1 = c}`,
and taking the image of `Finset.range N` gives an increasing exhausting sequence of
finite subsets. Pushing this through `cvmRatPoint` (which preserves the corner:
`(cvmRatPoint r).1 = r.1`) gives a `CvMIndex d`-valued exhaustion where every element
has corner `c` — exactly the shape `cvmChainingMultiLevelAbs`'s `T0` requires.

**What this closes.** `exists_cvmIndexExhaustion_perCorner`: for each `c : Corner d`,
an increasing `T : ℕ → Finset (CvMIndex d)` with `∀ j ∈ T N, j.1 = c`, exhausting the
rational-image subset of corner `c`, with `(T N).card ≤ N`. This is the level-0
index set `T0` (take `T0 := T N0` for any `N0 ≥ 2`) the per-corner chaining consumes.

**Honest scope.** This exhausts the countable
rational-image subset of corner `c`, *not* all `CvMIndex d` points with corner `c`.
The continuum lift (via `CvMRationalApprox.lean`'s `cvmProcessRel_le_of_ratPoint_le`,
applied per-corner) is a later step. This file does not itself instantiate the
chaining's `target`/`hbound` (those come from `cvmChainingLevelStepAbs`'s dyadic-net
construction); it supplies only the per-corner `T0` building block.
-/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.CvMOscillationModulus

namespace SteinGate

open Set SteinGate

/-- **`cvmRatPoint` preserves the corner**: `(cvmRatPoint r).1 = r.1`. -/
theorem cvmRatPoint_corner {d : ℕ} (r : RatCvMIndex d) : (cvmRatPoint r).1 = r.1 := by
  rfl

/-- **The per-corner rational subtype is nonempty**: the all-`0` rational point at
corner `c` is a witness. -/
instance ratCvMIndex_perCorner_nonempty {d : ℕ} (c : Corner d) :
    Nonempty {r : RatCvMIndex d // r.1 = c} :=
  ⟨⟨(c, ⟨fun _ => 0, fun _ => by norm_num⟩), rfl⟩⟩

/-- **A per-corner `CvMIndex d` exhaustion**: for each `c : Corner d`, an increasing
sequence `T : ℕ → Finset (CvMIndex d)` with `∀ j ∈ T N, j.1 = c`, exhausting the
rational-image subset of corner `c`, with `(T N).card ≤ N`. -/
theorem exists_cvmIndexExhaustion_perCorner {d : ℕ} (c : Corner d) :
    ∃ T : ℕ → Finset (CvMIndex d),
      (∀ N, T N ⊆ T (N + 1)) ∧
      (∀ N, ∀ j ∈ T N, j.1 = c) ∧
      (∀ r : RatCvMIndex d, r.1 = c → ∃ N, cvmRatPoint r ∈ T N) ∧
      (∀ N, (T N).card ≤ N) := by
  -- The per-corner subtype {r : RatCvMIndex d // r.1 = c} is countable and nonempty.
  have hCount : Countable {r : RatCvMIndex d // r.1 = c} := inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat {r : RatCvMIndex d // r.1 = c}
  -- Build the exhaustion from the surjection, then push forward through cvmRatPoint.
  -- f : ℕ → {r : RatCvMIndex d // r.1 = c}; coerce to RatCvMIndex d via Subtype.val.
  let g : ℕ → RatCvMIndex d := fun m => (f m : RatCvMIndex d)
  let T : ℕ → Finset (CvMIndex d) := fun N => ((Finset.range N).image g).image cvmRatPoint
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · -- Monotonicity: range N ⊆ range (N+1), so images are nested.
    intro N
    apply Finset.image_subset_image (f := cvmRatPoint)
    apply Finset.image_subset_image (f := g)
    exact Finset.range_subset_range.mpr (Nat.le_succ N)
  · -- Every element of T N has corner c: cvmRatPoint preserves the corner, and
    -- every g m comes from f m which has corner c.
    intro N j hj
    obtain ⟨j', hj'mem, hj'eq⟩ := Finset.mem_image.mp hj
    obtain ⟨m, hmmem, hmeq⟩ := Finset.mem_image.mp hj'mem
    subst hj'eq hmeq
    exact (cvmRatPoint_corner (g m)).trans (f m).property
  · -- Exhaustion: for every r with r.1 = c, cvmRatPoint r is eventually in T N.
    intro r hr
    obtain ⟨m, hm⟩ := hf ⟨r, hr⟩
    refine ⟨m + 1, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨g m, ?_, ?_⟩
    · -- g m ∈ (Finset.range N).image g
      apply Finset.mem_image.mpr
      refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), rfl⟩
    · -- cvmRatPoint (g m) = cvmRatPoint r, since g m = (f m : RatCvMIndex d) = r
      have hgm : g m = r := by
        show ((f m : RatCvMIndex d)) = r
        rw [hm]
      rw [hgm]
  · -- Cardinality: (T N).card ≤ ((Finset.range N).image g).card ≤ (Finset.range N).card = N.
    intro N
    calc (T N).card
        ≤ ((Finset.range N).image g).card := Finset.card_image_le
      _ ≤ (Finset.range N).card := Finset.card_image_le
      _ = N := Finset.card_range N

end SteinGate