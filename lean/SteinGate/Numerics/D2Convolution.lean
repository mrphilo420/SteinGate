/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-CONVOLUTION: the convolution law of the d=2 weighted sum

Ledger item 12.21c, final assembly.  Instantiates
`foldl_cdf_bracket_sound` (`WeightedChiSquareConvolutionTail.lean:403`) at the
twelve laws `μ_j = law of θ_j Z²` and their exact cell masses on the grid
`m·3/4`:

```lean
theorem d2_fold_bracket (k : ℕ) (hk : k < 64) :
    foldFlo 64 d2_realMass k ≤ P(S ≤ k·3/4) ≤ foldFhi 64 d2_realMass k
```

with `S = Σ_j θ_j Z_j²` the d=2 weighted sum.  This is the probabilistic half of
the final bracket; the remaining step connects the **exact** cell masses to the
certificate's rational surrogates (`d2_cert12`), which is monotonicity of the
fold (`FoldMonotoneReal`) plus 768 per-cell transports (`d2_pHiFun`/`d2_pLoFun`).

## Roadmap

- ✔ `d2_thetaFun`, `d2_thetaFun_pos` — the twelve eigenvalues.
- ✔ `d2_mu`, `d2_mu_prob`, `d2_mu_supp` — the laws of `θ_j Z²`.
- ✔ `d2_realMass`, `d2_terms`, `d2_fold_bracket` — the convolution bracket.
- ⏳ transports `d2_realMass j m ≤ d2_pHiFun{j} m` (768) and the final chain.
-/
import SteinGate.Numerics.FoldMonotoneReal
import SteinGate.Numerics.D2CellMassCertificate12

open Matrix Polynomial MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open SteinGate

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace SteinGate

/-- The twelve eigenvalues `θ_j`, as a function of the term index. -/
noncomputable def d2_thetaFun (j : Fin 12) : ℝ :=
  d2_headCovRaw_herm.eigenvalues₀ (⟨11 - j.val, by omega⟩ : Fin 32)

theorem d2_thetaFun_pos (j : Fin 12) : (0 : ℝ) < d2_thetaFun j := by
  have hb := d2_eigenvalues₀_bracket j
  have hlo : (0 : ℝ) < (d2_bracketLo j : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < d2_bracketLo j from by
      fin_cases j <;> norm_num [d2_bracketLo, d2_bracketLoN])
  exact lt_of_lt_of_le hlo hb.1

/-- The law of `θ_j Z²`. -/
noncomputable def d2_mu (j : Fin 12) : Measure ℝ :=
  (gaussianReal 0 1).map (fun z => d2_thetaFun j * z ^ 2)

theorem d2_mu_prob (j : Fin 12) : IsProbabilityMeasure (d2_mu j) := by
  unfold d2_mu; infer_instance

theorem d2_mu_supp (j : Fin 12) : d2_mu j (Set.Iio (0 : ℝ)) = 0 := by
  unfold d2_mu
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
  apply measure_mono_null _ (measure_empty)
  intro z hz
  simp only [Set.mem_preimage, Set.mem_Iio] at hz
  have h2 : (0 : ℝ) ≤ z ^ 2 := sq_nonneg z
  have hp := d2_thetaFun_pos j
  have : (0 : ℝ) ≤ d2_thetaFun j * z ^ 2 := mul_nonneg hp.le h2
  linarith

/-- The exact cell masses of `θ_j Z²` on the grid `m·3/4`. -/
noncomputable def d2_realMass (j : Fin 12) (m : ℕ) : ℝ :=
  (d2_mu j).real (Set.Ico ((m : ℝ) * (3/4)) (((m : ℕ) + 1 : ℝ) * (3/4)))

/-- The term list: the twelve laws paired with their exact cell masses. -/
noncomputable def d2_terms : List (Measure ℝ × (ℕ → ℝ)) :=
  List.ofFn (fun j : Fin 12 => (d2_mu j, d2_realMass j))

/-- **The convolution bracket for the d=2 weighted sum.**  `P(S ≤ k·3/4)` is
bracketed by the real folds of the exact cell masses. -/
theorem d2_fold_bracket (k : ℕ) (hk : k < 64) :
    (d2_terms.foldl (fun Flo t k' => ∑ j ∈ Finset.range 64, t.2 j *
        (if j + 1 ≤ k' then Flo (k' - j - 1) else 0)) (fun _ => 1) k)
      ≤ ((d2_terms.map Prod.fst).foldl sumLaw (Measure.dirac 0)).real
          (Set.Iic ((k : ℝ) * (3/4)))
    ∧ ((d2_terms.map Prod.fst).foldl sumLaw (Measure.dirac 0)).real
          (Set.Iic ((k : ℝ) * (3/4)))
      ≤ (d2_terms.foldl (fun Fhi t k' => ∑ j ∈ Finset.range 64, t.2 j *
          (if j ≤ k' then Fhi (k' - j) else 0)) (fun _ => 1) k) := by
  unfold d2_terms
  refine foldl_cdf_bracket_sound 64 (3/4) (by norm_num) _ ?_ ?_ ?_
    (Measure.dirac 0) inferInstance (by simp) (fun _ => 1) (fun _ => 1)
    (fun m _ => by
      have h : (0:ℝ) ≤ (m:ℝ) * (3/4) := by positivity
      simp [Measure.real, Measure.dirac_apply, Set.indicator_of_mem, h])
    (fun m _ => by
      have h : (0:ℝ) ≤ (m:ℝ) * (3/4) := by positivity
      simp [Measure.real, Measure.dirac_apply, Set.indicator_of_mem, h])
    (fun _ => zero_le_one) (fun _ => zero_le_one) k hk
  · intro t ht
    simp only [List.mem_ofFn] at ht
    obtain ⟨j, rfl⟩ := ht
    exact d2_mu_prob j
  · intro t ht
    simp only [List.mem_ofFn] at ht
    obtain ⟨j, rfl⟩ := ht
    exact d2_mu_supp j
  · intro t ht
    simp only [List.mem_ofFn] at ht
    obtain ⟨j, rfl⟩ := ht
    intro m
    rfl

end SteinGate
