/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Assembling multiple resolutions into a chaining-style union bound

`ChebyshevWindowSumGrid.lean`'s `measureReal_exists_windowSumDiff_ge_le` bounds the
probability of a deviation at *one fixed grid resolution*. `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`
named "assembling finitely many resolutions into a genuine chaining argument" as the next
step. This file supplies the probabilistic half of that: a **union bound over levels**,
combining one per-level `measureReal_exists_windowSumDiff_ge_le` application per resolution
via Boole's inequality — the same Boole-based recipe `ChebyshevMaximal.lean` used *within* a
single level, now applied *across* levels, with a level-dependent threshold `ε ℓ` (so a
genuinely dyadic/geometric chaining schedule, e.g. `ε ℓ ~ 2^{-ℓ/2}`, can be fed in later
without needing a single global threshold across all resolutions).

* `measureReal_exists_multiResolution_windowSumDiff_ge_le` — for finitely many resolution
  levels `ℓ ∈ Finset.range (K+1)`, each with its own finite grid `edges ℓ : Finset (ℝ × ℝ)`,
  own threshold `ε ℓ > 0`, and own per-edge `ΔF`, satisfying `normalizedWindowSum_variance_le`'s
  hypotheses at every level,
  $$\mu\Bigl(\bigl\{\omega : \exists \ell \le K,\ \exists (x,x')\in\mathrm{edges}(\ell),\
    \varepsilon(\ell) \le |T_s(x,x',y)(\omega)|\bigr\}\Bigr)
    \le \sum_{\ell=0}^{K} \frac{\sum_{(x,x')\in\mathrm{edges}(\ell)}
      \bigl(\Delta F_{\ell,(x,x')} + 32\sqrt{\Delta F_{\ell,(x,x')}}\cdot
        {\textstyle\sum_{k\ge1}}k\sqrt{\alpha(k)}\bigr)}{\varepsilon(\ell)^2}.$$
  Proof: `{∃ℓ≤K, event_ℓ} = ⋃_{ℓ∈range(K+1)} event_ℓ`, Boole
  (`MeasureTheory.measureReal_biUnion_finset_le`) reduces this to a sum over levels of
  `μ.real (event_ℓ)`, each bounded by `measureReal_exists_windowSumDiff_ge_le` applied at
  that level's own `(edges ℓ, ε ℓ, ΔF-data)`.

## What this still does not do

This is the probabilistic "sum the per-level tail bounds" half of chaining only. Still not
done: (1) choosing an actual geometric/dyadic schedule (`edges ℓ`, `ε ℓ`) so the resulting
sum is genuinely finite/small as `K → ∞` (the classical chaining calculation — this file's
`ε` and `edges` are free parameters, not yet instantiated to a concrete dyadic-net schedule);
(2) the deterministic half connecting "no deviation at any finite resolution" to actual
control of `sup` over the whole continuum `(x,x')` — this is where a covering/telescoping
argument (in the spirit of `external/lean-stat-learning-theory/SLT/Chaining.lean`'s
`DyadicNets`/`transitiveProj`, or the simpler fact that `normalizedWindowSumDiff` is *exactly*
additive along any finite chain of points, `T_s(x,x'',y) = T_s(x,x',y) + T_s(x',x'',y)`, so
telescoping needs no approximation here — unlike the sub-Gaussian case, no Lipschitz-modulus
argument is needed for the *telescoping identity* itself, only for turning finite-grid
control into continuum control) is still needed; (3) the final Billingsley-style
tightness/Prokhorov statement. Not attempted here.
-/
import Mathlib
import SteinGate.CvM.ChebyshevWindowSumGrid

namespace SteinGate

open MeasureTheory Set Finset ProbabilityTheory Real

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Union bound over resolution levels.** *For finitely many levels `ℓ ≤ K`, each with its
own finite grid of `(x,x')` pairs, own threshold `ε ℓ > 0`, and own per-edge `ΔF`, all at a
fixed `y` and lag `t`, satisfying `normalizedWindowSum_variance_le`'s hypotheses at every
level,*
$$\mu\Bigl(\bigl\{\omega:\exists\ell\le K,\ \exists(x,x')\in\mathrm{edges}(\ell),\
  \varepsilon(\ell)\le|T_s(x,x',y)(\omega)|\bigr\}\Bigr)
  \le \sum_{\ell=0}^{K}\frac{\sum_{(x,x')\in\mathrm{edges}(\ell)}
    \bigl(\Delta F+32\sqrt{\Delta F}\cdot{\textstyle\sum_{k\ge1}}k\sqrt{\alpha(k)}\bigr)}
    {\varepsilon(\ell)^2}.$$ -/
theorem measureReal_exists_multiResolution_windowSumDiff_ge_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (y : ℝ) (K : ℕ)
    (edges : ℕ → Finset (ℝ × ℝ)) (ε : ℕ → ℝ) (hε : ∀ ℓ ∈ Finset.range (K + 1), 0 < ε ℓ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (ΔF : ℕ → ℝ × ℝ → ℝ)
    (hΔF0 : ∀ ℓ ∈ Finset.range (K + 1), ∀ i ∈ edges ℓ, 0 ≤ ΔF ℓ i)
    (hmix : ∀ ℓ ∈ Finset.range (K + 1), ∀ i ∈ edges ℓ, ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ ℓ ∈ Finset.range (K + 1), ∀ i ∈ edges ℓ, ∀ a ∈ s,
        indicatorCov μ {ω | X a ω ≤ i.1} {ω | X (a + t) ω ≤ y} = 0)
    (hindep2 : ∀ ℓ ∈ Finset.range (K + 1), ∀ i ∈ edges ℓ, ∀ a ∈ s,
        indicatorCov μ {ω | X a ω ≤ i.2} {ω | X (a + t) ω ≤ y} = 0)
    (hΔFbound : ∀ ℓ ∈ Finset.range (K + 1), ∀ i ∈ edges ℓ, ∀ a ∈ s,
        |μ.real {ω | X a ω ≤ i.1} - μ.real {ω | X a ω ≤ i.2}| ≤ ΔF ℓ i)
    (hWWint : ∀ ℓ ∈ Finset.range (K + 1), ∀ i ∈ edges ℓ, ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t i.1 y ω - linearizedTerm μ X a t i.2 y ω)
          * (linearizedTerm μ X b t i.1 y ω - linearizedTerm μ X b t i.2 y ω)) μ)
    (hW2int : ∀ ℓ ∈ Finset.range (K + 1), ∀ i ∈ edges ℓ, ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t i.1 y ω - linearizedTerm μ X a t i.2 y ω) ^ 2) μ) :
    μ.real {ω | ∃ ℓ ≤ K, ∃ i ∈ edges ℓ, ε ℓ ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω|}
      ≤ ∑ ℓ ∈ Finset.range (K + 1), (∑ i ∈ edges ℓ, (ΔF ℓ i + 32 * Real.sqrt (ΔF ℓ i)
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0))) / (ε ℓ) ^ 2 := by
  have hset_eq : {ω | ∃ ℓ ≤ K, ∃ i ∈ edges ℓ, ε ℓ ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω|}
      = ⋃ ℓ ∈ Finset.range (K + 1),
          {ω | ∃ i ∈ edges ℓ, ε ℓ ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨ℓ, hℓ, hrest⟩
      exact ⟨ℓ, Nat.lt_succ_of_le hℓ, hrest⟩
    · rintro ⟨ℓ, hℓ, hrest⟩
      exact ⟨ℓ, Nat.lt_succ_iff.mp hℓ, hrest⟩
  rw [hset_eq]
  calc μ.real (⋃ ℓ ∈ Finset.range (K + 1),
        {ω | ∃ i ∈ edges ℓ, ε ℓ ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω|})
      ≤ ∑ ℓ ∈ Finset.range (K + 1),
          μ.real {ω | ∃ i ∈ edges ℓ, ε ℓ ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ ℓ ∈ Finset.range (K + 1), (∑ i ∈ edges ℓ, (ΔF ℓ i + 32 * Real.sqrt (ΔF ℓ i)
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0))) / (ε ℓ) ^ 2 := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        exact measureReal_exists_windowSumDiff_ge_le X hXm s hs t y (edges ℓ) α hα0 hαsum
          (ΔF ℓ) (hΔF0 ℓ hℓ) (hmix ℓ hℓ) (hindep1 ℓ hℓ) (hindep2 ℓ hℓ) (hΔFbound ℓ hℓ)
          (hWWint ℓ hℓ) (hW2int ℓ hℓ) (hε ℓ hℓ)

end SteinGate
