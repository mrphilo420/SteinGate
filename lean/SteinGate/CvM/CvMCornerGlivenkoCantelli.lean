/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Glivenko–Cantelli for the corner-oriented empirical CDF

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, unconditional consistency
(`CvMConsistencyFull.lean` prerequisite). Instantiates the Blum–DeHardt bracketing
Glivenko–Cantelli theorem (`glivenkoCantelli_of_bracketing`,
`lean/SteinGate/EmpiricalProcess/Entropy.lean`) at the class `F := {cvmInd j : j ∈ CvMIndex d}`,
using the finite bracket cover built in `CvMCornerBracketing.lean`, then bridges the
resulting `Finset.range n`-indexed empirical mean back to `edf` (`GeneralDCvM.lean`'s
corner-oriented empirical CDF). This gives the headline `cornerEdf_uniform_tendsto_ae`: for
an arbitrary iid sequence with law `P` on `Fin d → ℝ`, the corner-oriented empirical CDF
converges a.s., **uniformly over every corner and every evaluation point simultaneously**,
to its population value `∫ x, cvmInd j x ∂P`.
-/
import Mathlib
import SteinGate.CvM.CvMCornerBracketing
import SteinGate.EmpiricalProcess.Entropy

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter SteinGate

variable {d : ℕ}

/-- `edf j.1 X j.pt` as a normalized sum of `cvmInd j` over the sample — the finite-`n`
bridge between `edf` (`GeneralDCvM.lean`) and the empirical-mean form
`glivenkoCantelli_of_bracketing` produces. -/
theorem edf_eq_sum_cvmInd {n : ℕ} (j : CvMIndex d) (X : Fin n → Fin d → ℝ) :
    edf j.1 X j.pt = (∑ i : Fin n, cvmInd j (X i)) / (n : ℝ) := by
  unfold edf cvmInd
  rw [Finset.card_filter]
  push_cast
  rfl

/-- **Finite `ε`-bracket cover certificate for `F := {cvmInd j : j ∈ CvMIndex d}`,** built by
choosing the tensor grid resolution `M := max 2 ⌈d/ε⌉` (so `d/M ≤ ε` and `2 ≤ M`) and
transporting `CvMCornerBracketing.lean`'s `Corner d × (Fin d → Fin M)`-indexed family to a
single `Fin m` via `Fintype.equivFin`. -/
theorem cvmInd_hbrack (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] :
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ f g : Fin m → (Fin d → ℝ) → ℝ,
      (∀ i, Measurable (f i)) ∧ (∀ i, Measurable (g i)) ∧
      (∀ i, Integrable (f i) P) ∧ (∀ i, Integrable (g i) P) ∧
      (∀ i, ∫ x, (g i x - f i x) ∂P ≤ ε) ∧
      (∀ h ∈ {h : (Fin d → ℝ) → ℝ | ∃ j : CvMIndex d, cvmInd j = h}, ∃ i, ∀ x, f i x ≤ h x ∧ h x ≤ g i x) := by
  intro ε hε
  set M : ℕ := max 2 ⌈(d : ℝ) / ε⌉₊ with hMdef
  have hM : 2 ≤ M := le_max_left _ _
  have hMpos : 0 < M := by omega
  have hMε : (d : ℝ) / (M : ℝ) ≤ ε := by
    have hMge : ((⌈(d : ℝ) / ε⌉₊ : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_max_right 2 ⌈(d : ℝ) / ε⌉₊
    have hceil : (d : ℝ) / ε ≤ (⌈(d : ℝ) / ε⌉₊ : ℕ) := Nat.le_ceil _
    have hMpos' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    rw [div_le_iff₀ hMpos']
    calc (d : ℝ) ≤ ((⌈(d : ℝ) / ε⌉₊ : ℕ) : ℝ) * ε := by
          rw [← div_le_iff₀ hε]; exact hceil
      _ ≤ (M : ℝ) * ε := by
          apply mul_le_mul_of_nonneg_right hMge hε.le
      _ = ε * (M : ℝ) := by ring
  set ι := Corner d × (Fin d → Fin M)
  set e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,
    fun i => tensorLow P M hM (e.symm i).1 (e.symm i).2,
    fun i => tensorUp P M hM (e.symm i).1 (e.symm i).2,
    fun i => measurable_tensorLow P M hM (e.symm i).1 (e.symm i).2,
    fun i => measurable_tensorUp P M hM (e.symm i).1 (e.symm i).2,
    fun i => integrable_tensorLow P M hM (e.symm i).1 (e.symm i).2,
    fun i => integrable_tensorUp P M hM (e.symm i).1 (e.symm i).2,
    fun i => (tensor_integral_width P M hM (e.symm i).1 (e.symm i).2).trans hMε,
    ?_⟩
  intro h hh
  obtain ⟨j, hj⟩ := hh
  obtain ⟨κ, hκ⟩ := exists_tensor_bracket P M hM j
  refine ⟨e (j.1, κ), fun x => ?_⟩
  simp only [Equiv.symm_apply_apply]
  rw [← hj]
  exact hκ x

/-- **Uniform Glivenko–Cantelli for the corner-oriented empirical CDF, a.s.** For an iid
sequence `X : ℕ → Ω' → Fin d → ℝ` with common law `P`, the (normalized) empirical mean of
`cvmInd j` converges, almost surely and *uniformly over every `j : CvMIndex d`
simultaneously*, to its population value. -/
theorem cvmInd_uniform_tendsto_ae {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (X : ℕ → Ω' → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : CvMIndex d,
      |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, cvmInd j (X i ω)) - ∫ x, cvmInd j x ∂P| ≤ ε := by
  have hFm : ∀ h ∈ {h : (Fin d → ℝ) → ℝ | ∃ j : CvMIndex d, cvmInd j = h}, Measurable h := by
    rintro h ⟨j, rfl⟩; exact cvmInd_meas j
  have hgc := glivenkoCantelli_of_bracketing X hXm hindep hident hlaw
    {h : (Fin d → ℝ) → ℝ | ∃ j : CvMIndex d, cvmInd j = h} hFm (cvmInd_hbrack P)
  filter_upwards [hgc] with ω hω ε hε
  filter_upwards [hω ε hε] with n hn j
  exact hn (cvmInd j) ⟨j, rfl⟩

/-- **Headline: uniform a.s. convergence of the corner-oriented empirical CDF.** Restated in
terms of `edf` (`GeneralDCvM.lean`), for the finite sample `fun i : Fin n => X i ω` — the
form `CvMConsistencyFull.lean` consumes directly. -/
theorem cornerEdf_uniform_tendsto_ae {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (X : ℕ → Ω' → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : CvMIndex d,
      |edf j.1 (fun i : Fin n => X i ω) j.pt - ∫ x, cvmInd j x ∂P| ≤ ε := by
  filter_upwards [cvmInd_uniform_tendsto_ae X hXm hindep hident hlaw] with ω hω ε hε
  filter_upwards [hω ε hε] with n hn j
  have heq : edf j.1 (fun i : Fin n => X i ω) j.pt
      = (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, cvmInd j (X i ω)) := by
    rw [edf_eq_sum_cvmInd, Fin.sum_univ_eq_sum_range (fun i => cvmInd j (X i ω)) n]
    ring
  rw [heq]
  exact hn j

end SteinGate
