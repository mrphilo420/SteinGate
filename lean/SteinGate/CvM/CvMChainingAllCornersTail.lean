/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The `2^d`-corner combination of the per-corner wired tail bound

`cvmChainingWiredAbsTail_perCorner` (`CvMChainingWiredTail.lean`) gives, for each fixed
corner `c : Corner d`, a per-corner tail bound on the anchored abs-value sup over a
single-corner `T0`. The full CvM process, however, ranges over *all* `2^d` corners
(`Corner d := Fin d → Bool`, so `Fintype.card (Corner d) = 2^d`). This file combines
the per-corner bounds into a single tail bound over all corners simultaneously, via a
finite union bound:

```
P(∃ c : Corner d, sup_{j ∈ T0_c} |radCvmProcessRel p0_c (cvmChainIterate target_c j K)| > t)
  ≤ Σ_{c : Corner d} P(sup_{j ∈ T0_c} … > t)
  ≤ 2^d · (4√(2 log|T0_max|) + Σ_{k<K} …) / t,
```

where `T0_c`/`p0_c`/`target_c` are the per-corner witnesses from
`cvmChainingWiredAbsTail_perCorner`, chosen simultaneously via classical choice over the
finite `Fintype (Corner d)`.

**Honest scope.** As with the per-corner wired bound, this is still on the *rational-image
subset* of each corner (the exhaustion covers `cvmRatPoint '' {r : RatCvMIndex d // r.1 = c}`,
not all `CvMIndex d` points with corner `c`). The continuum lift (via
`CvMRationalApprox.lean`'s `cvmProcessRel_le_of_ratPoint_le`) and final wiring through
`cvmProcessRel_finiteSup_le_radCvmProcessRel` are later steps. This file produces the
all-corner finite-`T0` tail bound that the continuum lift then extends.
-/
import Mathlib
import SteinGate.CvM.CvMChainingWiredTail

namespace SteinGate

open Set Real MeasureTheory

/-- **The `2^d`-corner combined wired tail bound.** For sample `ω` satisfying the regularity
hypotheses, chaining depth `K` satisfying the grid-resolution condition, and threshold
`t > 0`: there exist, for each corner `c`, a per-corner `T_c`/`target_c`/`T0_c`/`p0_c`, such
that the probability that the anchored abs-value sup exceeds `t` at *any* corner is at most
the sum over all `2^d` corners of the per-corner tail bounds.

This is a finite union bound over all `2^d = Fintype.card (Corner d)` corners, each
contributing its per-corner tail bound from `cvmChainingWiredAbsTail_perCorner`. The
per-corner witnesses are chosen simultaneously via classical choice over the finite
`Fintype (Corner d)`. The bound is stated as a sum over corners of the per-corner
`(4√(2 log|T0_c|) + Σ_{k<K} …) / t` terms — honest to the per-corner cardinalities
(which vary with the per-corner exhaustion level), not collapsed to a single `2^d` factor. -/
theorem cvmChainingWiredAbsTail_allCorners {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (K : ℕ) (hK : (1 : ℝ) / n ≤ (1 / 2 : ℝ) ^ K / (4 * d))
    (t : ℝ) (ht : 0 < t) :
    ∃ (T : Corner d → ℕ → Finset (CvMIndex d))
      (target : Corner d → ℕ → CvMIndex d → CvMIndex d)
      (T0 : Corner d → Finset (CvMIndex d))
      (p0 : Corner d → CvMIndex d)
      (hT0ne : ∀ c : Corner d, (T0 c).Nonempty),
      (radSampleMeasure n)
          {r | ∃ c : Corner d,
            t < (T0 c).sup' (hT0ne c)
              (fun j => abs (radCvmProcessRel (p0 c) (cvmChainIterate (target c) j K) ω r))}
        ≤ ENNReal.ofReal
          ((∑ c : Corner d,
              (4 * Real.sqrt (2 * Real.log (T0 c).card) +
                ∑ k ∈ Finset.range K,
                  Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                  Real.sqrt (2 * Real.log (2 * (T c k).card)))) / t) := by
  classical
  -- For each corner c, obtain the per-corner witnesses from cvmChainingWiredAbsTail_perCorner.
  have hwired : ∀ c : Corner d,
    ∃ (Tc : ℕ → Finset (CvMIndex d)) (targetc : ℕ → CvMIndex d → CvMIndex d)
      (T0c : Finset (CvMIndex d)) (p0c : CvMIndex d) (hT0ne : T0c.Nonempty),
      Tc 0 = T0c ∧
      p0c ∈ T0c ∧
      2 ≤ T0c.card ∧
      (∀ j ∈ T0c, j.1 = c) ∧
      (radSampleMeasure n)
          {r | t < T0c.sup' hT0ne
            (fun j => abs (radCvmProcessRel p0c (cvmChainIterate targetc j K) ω r))}
        ≤ ENNReal.ofReal
          ((4 * Real.sqrt (2 * Real.log T0c.card) +
              ∑ k ∈ Finset.range K,
                Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * (Tc k).card))) / t) :=
    fun c => cvmChainingWiredAbsTail_perCorner hd hn c ω hω hωinj K hK t ht
  -- Choose the per-corner witnesses simultaneously.
  choose Tc targetc T0c p0c hT0nec hT0eqc hp0c_memc hT0cardc hT0cc htailc using hwired
  -- The per-corner Nonempty proofs.
  have hT0ne : ∀ c : Corner d, (T0c c).Nonempty := fun c => hT0nec c
  refine ⟨Tc, targetc, T0c, p0c, hT0ne, ?_⟩
  -- The event is a finite union over all corners.
  have hevent_eq : {r | ∃ c : Corner d,
        t < (T0c c).sup' (hT0ne c)
          (fun j => abs (radCvmProcessRel (p0c c) (cvmChainIterate (targetc c) j K) ω r))}
      = ⋃ c : Corner d,
        {r | t < (T0c c).sup' (hT0ne c)
          (fun j => abs (radCvmProcessRel (p0c c) (cvmChainIterate (targetc c) j K) ω r))} := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hevent_eq]
  -- Each per-corner term is non-negative (it's a sum of square roots divided by t > 0).
  have hnn : ∀ c : Corner d, 0 ≤
      (4 * Real.sqrt (2 * Real.log (T0c c).card) +
        ∑ k ∈ Finset.range K,
          Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (2 * (Tc c k).card))) / t := by
    intro c
    apply div_nonneg
    · -- The numerator is a sum of non-negative terms (square roots).
      apply add_nonneg
      · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      · apply Finset.sum_nonneg
        intro k _
        apply mul_nonneg
        · exact Real.sqrt_nonneg _
        · exact Real.sqrt_nonneg _
    · exact le_of_lt ht
  -- Union bound: P(∪_c E_c) ≤ Σ_c P(E_c) ≤ Σ_c (bound_c / t) = (Σ_c bound_c) / t.
  set E : Corner d → Set (Fin n → Bool) :=
    fun c => {r | t < (T0c c).sup' (hT0ne c)
      (fun j => abs (radCvmProcessRel (p0c c) (cvmChainIterate (targetc c) j K) ω r))}
  have hdecomp : (⋃ c : Corner d, E c) = ⋃ c ∈ (Finset.univ : Finset (Corner d)), E c := by
    ext r; simp
  rw [hdecomp]
  calc (radSampleMeasure n) (⋃ c ∈ (Finset.univ : Finset (Corner d)), E c)
    ≤ ∑ c ∈ (Finset.univ : Finset (Corner d)), (radSampleMeasure n) (E c) :=
        measure_biUnion_finset_le _ _
  _ ≤ ∑ c ∈ (Finset.univ : Finset (Corner d)), ENNReal.ofReal
        ((4 * Real.sqrt (2 * Real.log (T0c c).card) +
            ∑ k ∈ Finset.range K,
              Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (2 * (Tc c k).card))) / t) :=
        Finset.sum_le_sum (fun c _ => htailc c)
  _ = ENNReal.ofReal
        ((∑ c : Corner d,
            (4 * Real.sqrt (2 * Real.log (T0c c).card) +
              ∑ k ∈ Finset.range K,
                Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * (Tc c k).card)))) / t) := by
        -- ∑ c, ofReal(bound_c / t) = ofReal(∑ c, bound_c / t) = ofReal((∑ c, bound_c) / t)
        -- The Fintype sum ∑ c, f c is defeq to ∑ c ∈ Finset.univ, f c; use
        -- ofReal_sum_of_nonneg on the Finset form, then Finset.sum_div.
        have h1 : (∑ c : Corner d, ENNReal.ofReal
            ((4 * Real.sqrt (2 * Real.log (T0c c).card) +
              ∑ k ∈ Finset.range K,
                Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                Real.sqrt (2 * Real.log (2 * (Tc c k).card))) / t))
          = ENNReal.ofReal
              (∑ c : Corner d,
                (4 * Real.sqrt (2 * Real.log (T0c c).card) +
                  ∑ k ∈ Finset.range K,
                    Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
                    Real.sqrt (2 * Real.log (2 * (Tc c k).card))) / t) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hnn c)]
        rw [h1, ← Finset.sum_div]

end SteinGate
