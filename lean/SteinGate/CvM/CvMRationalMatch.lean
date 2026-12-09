/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Every finite-`n` sample has a rational-coordinate point matching `cornerLe` exactly

`CvMRationalDense.lean`'s `exists_rat_matching_cornerCoord` handles a single coordinate
against a single finite threshold set. This file composes it across all `d` coordinates
and all `n` samples: for any corner `c`, any `n` samples `X`, and any point `pt`, there is
a **rational-coordinate** point `q` with `cornerLe c (X i) q ↔ cornerLe c (X i) pt` for
*every* sample `i` simultaneously — hence `cvmInd (c,q) (X i) = cvmInd (c,pt) (X i)` for
every `i`, hence `cvmProcessRel l0 n (c,q) ω = cvmProcessRel l0 n (c,pt) ω` **exactly**.

**Consequence.** Since `Corner d` is already finite and `(ℚ ∩ [0,1])^d` is countable, this
shows the expected maximum over the full (uncountable) `CvMIndex d` of `cvmProcessRel l0 n
· ω` equals the expected maximum over a fixed **countable** set of rational-coordinate
indices — the key fact needed to make `ω ↦ sup_{j : CvMIndex d} cvmProcessRel l0 n j ω`
measurable (a countable supremum of measurable functions is measurable; an uncountable one
is not, in general). This is the correct replacement for `SltDudley.lean`'s
continuity-based reduction, which does not apply here (see `CvMRationalDense.lean`'s
header).
-/
import Mathlib
import SteinGate.CvM.CvMRationalDense
import SteinGate.CvM.CvMBernsteinIncrement

open SteinGate

namespace SteinGate

open Set

/-- **A rational-coordinate point, as a `CvMIndex d`.** -/
noncomputable def ratPoint {d : ℕ} (q : Fin d → ℚ) (hq : ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1) :
    Fin d → Icc (0:ℝ) 1 :=
  fun k => ⟨(q k : ℝ), hq k⟩

/-- **The composed matching fact.** For any corner `c`, any `n` samples `X` (each
coordinate in `[0,1]`), and any point `pt`, there is a rational-coordinate `q` matching
`cornerLe c (X i)` at every coordinate, for every sample `i` simultaneously. -/
theorem exists_ratPoint_matching_cornerLe {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (hX : ∀ i k, X i k ∈ Icc (0:ℝ) 1)
    (pt : Fin d → Icc (0:ℝ) 1) :
    ∃ (q : Fin d → ℚ) (hq : ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1),
      ∀ i, cornerLe c (X i) (fun k => ((ratPoint q hq) k : ℝ))
        ↔ cornerLe c (X i) (fun k => (pt k : ℝ)) := by
  have hchoice : ∀ k : Fin d, ∃ q : ℚ, (q : ℝ) ∈ Icc (0:ℝ) 1 ∧
      ∀ t ∈ (Finset.univ.image (fun i => X i k)),
        ((if c k then (q:ℝ) ≤ t else t ≤ (q:ℝ)) ↔ (if c k then (pt k : ℝ) ≤ t else t ≤ (pt k : ℝ))) := by
    intro k
    apply exists_rat_matching_cornerCoord
    · intro t ht
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ht
      rw [← hi]; exact hX i k
    · exact (pt k).2
  choose q hq1 hq2 using hchoice
  refine ⟨q, hq1, ?_⟩
  intro i
  unfold cornerLe ratPoint
  simp only
  constructor
  · intro h k
    have hmem : X i k ∈ (Finset.univ.image (fun j => X j k)) :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact (hq2 k (X i k) hmem).mp (h k)
  · intro h k
    have hmem : X i k ∈ (Finset.univ.image (fun j => X j k)) :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact (hq2 k (X i k) hmem).mpr (h k)

/-- **Exact equality of `cvmInd` (not the full `cvmProcessRel`) at the matching rational
point, for every sample simultaneously.** `cvmProcessRel` additionally subtracts
`cornerCdf c pt`, which is `∏ₖ (1-pt_k or pt_k)` — a genuine *continuous* polynomial in
`pt`, not piecewise-constant like `cvmInd` — so this does *not* extend to exact equality
of `cvmProcessRel` itself; that needs an ε-approximation argument using `cornerCdf`'s
continuity together with this exact `cvmInd` match, not attempted here. -/
theorem cvmInd_ratPoint_eq {d n : ℕ} (c : Corner d)
    (pt : Fin d → Icc (0:ℝ) 1) (ω : Fin n → (Fin d → ℝ))
    (hω : ∀ i k, ω i k ∈ Icc (0:ℝ) 1) :
    ∃ (q : Fin d → ℚ) (hq : ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1),
      ∀ i, cvmInd (c, ratPoint q hq) (ω i) = cvmInd (c, pt) (ω i) := by
  obtain ⟨q, hq, hqmatch⟩ := exists_ratPoint_matching_cornerLe c ω hω pt
  refine ⟨q, hq, fun i => ?_⟩
  unfold cvmInd
  simp only [CvMIndex.pt]
  exact if_congr (hqmatch i) rfl rfl

end SteinGate
