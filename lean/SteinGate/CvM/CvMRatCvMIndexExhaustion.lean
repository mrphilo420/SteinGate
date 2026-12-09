/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A countable exhaustion of `RatCvMIndex d`

`OPEN_OBLIGATIONS.md` Obligation #11's multi-level chaining construction needs a valid
**level-0 index set** — a finite set of indices covering, in the limit, every point the
construction has to handle. `CvMChainingLevelStep.lean`'s research finding identified the right
candidate: not a continuum-covering lift of a fresh grid, but an exhaustion of
`CvMOscillationModulus.lean`'s existing countable `RatCvMIndex d` reduction (`Corner d ×
{q : Fin d → ℚ // ...}`), which the file already uses to reduce the continuum oscillation
modulus to a countable one (`cvmOscillationModulus_eq_cvmRatPairSup`).

This file supplies exactly that: `RatCvMIndex d` is countable and nonempty (`Countable` derives
automatically from its product/subtype structure; `Nonempty` needs one explicit witness, the
all-`false` corner with the all-`0` rational point), so mathlib's `exists_surjective_nat` gives a
surjection `ℕ → RatCvMIndex d`, and taking the image of `Finset.range N` under it gives an
increasing sequence of finite sets whose union is everything.

**What this closes.** `exists_ratCvMIndex_exhaustion`: an increasing (`T N ⊆ T (N+1)`)
sequence of finite subsets of `RatCvMIndex d` with `∀ r, ∃ N, r ∈ T N` (every point eventually
included). `ratCvMIndex_exhaustion_card_le`: the trivial `(T N).card ≤ N` bound, useful for
downstream chaining-depth bookkeeping. Both zero `sorry`.

**Honest scope.** This is pure countability infrastructure — it does not itself route the
chaining construction through `RatCvMIndex d`, nor connect `cvmRatPairSup`'s "any pair within
`δ`" formulation to the single-anchor telescoping chain the maximal-inequality machinery
produces (a genuine remaining structural gap, not yet resolved).
-/
import SteinGate.CvM.CvMOscillationModulus

open SteinGate

namespace SteinGate

/-- `RatCvMIndex d` is nonempty: the all-`false` corner and all-`0` rational point both work. -/
instance ratCvMIndex_nonempty (d : ℕ) : Nonempty (RatCvMIndex d) :=
  ⟨(fun _ => false, ⟨fun _ => 0, fun _ => by norm_num⟩)⟩

/-- **An exhausting sequence of finite subsets of `RatCvMIndex d`.** Since `RatCvMIndex d` is
countable and nonempty, there is a surjection `ℕ → RatCvMIndex d`; taking the image of
`Finset.range N` gives an increasing sequence of finite sets whose union is everything — the
"level-0 index set" building block a countable-routed multi-level chaining construction needs. -/
theorem exists_ratCvMIndex_exhaustion (d : ℕ) :
    ∃ T : ℕ → Finset (RatCvMIndex d), (∀ N, T N ⊆ T (N + 1)) ∧
      (∀ r : RatCvMIndex d, ∃ N, r ∈ T N) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (RatCvMIndex d)
  refine ⟨fun N => (Finset.range N).image f, ?_, ?_⟩
  · intro N
    apply Finset.image_subset_image
    exact Finset.range_subset_range.mpr (Nat.le_succ N)
  · intro r
    obtain ⟨m, hm⟩ := hf r
    exact ⟨m + 1, Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hm⟩⟩

/-- **The exhausting sequence has cardinality `≤ N`** — a trivial but useful bound for
downstream chaining-depth bookkeeping. -/
theorem ratCvMIndex_exhaustion_card_le {d : ℕ} (T : ℕ → Finset (RatCvMIndex d))
    (f : ℕ → RatCvMIndex d) (hT : ∀ N, T N = (Finset.range N).image f) (N : ℕ) :
    (T N).card ≤ N := by
  rw [hT N]
  calc ((Finset.range N).image f).card ≤ (Finset.range N).card := Finset.card_image_le
    _ = N := Finset.card_range N

end SteinGate
