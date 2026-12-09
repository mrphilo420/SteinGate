/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Instantiating the apparatus: sub-Gaussianity of the normalized empirical process

**Continues the M4 bracket-residual chaining thread** (`GineNicklIIDSample.lean`,
`GineNicklEmpiricalProcess.lean`, `GineNicklMaximalTail.lean`,
`GineNicklMaximalTailCountingBound.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). This is the step that
finally uses `IsIIDSample.indep` — every prior file in this instantiation thread only needed
identical distribution. Composing Hoeffding's lemma (already in Mathlib,
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) with Hoeffding's inequality for sums of
independent sub-Gaussian variables (`ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun`) shows
that for a **bounded** population function `f`, the normalized empirical process
`empiricalProcess n X ν f` is sub-Gaussian with a parameter **independent of `n`** — the classical
fact underlying every explicit numerical constant in Giné–Nickl's `(3.207)`–`(3.211)`, and exactly
the hypothesis `outerProb_finset_sup'_gt_le_of_hasSubgaussianMGF_of_card_le`
(`GineNicklMaximalTailCountingBound.lean`, closed all the way back in this thread) needs to turn
into a genuine, numerical tail bound.

**What this closes.** `hasSubgaussianMGF_empiricalProcess`: given a genuine i.i.d. sample
(`IsIIDSample`) and a measurable `f : S → ℝ` bounded in `[a,b]`,
`HasSubgaussianMGF (empiricalProcess n X ν f) ((‖b-a‖₊/2)^2) μ` — with the sub-Gaussian parameter
`((b-a)/2)^2` the *same* for every sample size `n`. The proof: (1) Hoeffding's lemma gives each
centered coordinate `f(Xᵢ·) − ∫f dν` sub-Gaussian parameter `((b-a)/2)^2`; (2) independence
(`h.indep`, composed with `f` via `iIndepFun.comp`) lets Hoeffding's-inequality-for-sums add these
to get the *sum* `Σᵢ(f(Xᵢ·)−∫f dν)` sub-Gaussian with parameter `n·((b-a)/2)^2`; (3) scaling by
`1/√n` (`HasSubgaussianMGF.const_mul`) — noting `empiricalProcess` is *exactly* `(1/√n)` times
this sum — divides the parameter by `n`, cancelling the factor introduced by the sum and landing
back on `((b-a)/2)^2`, independent of `n`. This `n`-cancellation is the whole reason the `√n`
normalization exists in the definition of an empirical process.

**Honest scope note.** This closes sub-Gaussianity for a single, fixed, bounded `f` — composing
it with the concrete dyadic cover (each cell's *pair* of endpoint functions, or a genuine function
class `F` living inside the cover) to get the source's literal `4√n`-shaped constants in
`(3.207)`–`(3.211)` is the next concrete step, alongside a genuine L²-bracketing function class
built against `GineNicklDyadicIntervalCover.lean`. -/
import Mathlib
import SteinGate.GineNickl.GineNicklIIDSample

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Sub-Gaussianity of the normalized empirical process**, with a parameter independent of the
sample size `n` — the classical Hoeffding-based fact underlying every explicit constant in
Giné–Nickl's term-wise estimates. -/
theorem hasSubgaussianMGF_empiricalProcess
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → S} {ν : Measure S} [IsProbabilityMeasure ν]
    (h : IsIIDSample μ n X ν) {f : S → ℝ} (hfmeas : Measurable f)
    {a b : ℝ} (hab : ∀ s, f s ∈ Set.Icc a b) :
    HasSubgaussianMGF (empiricalProcess n X ν f) ((‖b - a‖₊ / 2) ^ 2) μ := by
  set c := (‖b - a‖₊ / 2) ^ 2 with hc_def
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfint : Integrable f ν := Integrable.of_mem_Icc a b hfmeas.aemeasurable (ae_of_all _ hab)
  set C := ∫ s, f s ∂ν with hC
  have hindep : iIndepFun (fun i ω => f (X i ω) - C) μ :=
    h.indep.comp (fun _ : Fin n => fun s => f s - C) (fun _ => hfmeas.sub_const C)
  have hsubG : ∀ i : Fin n, HasSubgaussianMGF (fun ω => f (X i ω) - C) (c) μ := by
    intro i
    have hmeasi : AEMeasurable (fun ω => f (X i ω)) μ :=
      (hfmeas.comp (h.measurable i)).aemeasurable
    have hbase := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := a) (b := b) hmeasi
      (ae_of_all _ fun ω => hab (X i ω))
    have hmu : μ[fun ω => f (X i ω)] = C := h.integral_comp hfint i
    rwa [hmu] at hbase
  have hsum : HasSubgaussianMGF (fun ω => ∑ i, (f (X i ω) - C))
      (∑ _i : Fin n, c) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep (fun i _ => hsubG i)
  have hscaled := hsum.const_mul (1 / Real.sqrt n)
  have heq : ∀ ω, empiricalProcess n X ν f ω
      = (1 / Real.sqrt n) * ∑ i, (f (X i ω) - C) := by
    intro ω
    have hsqn : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    have hsn : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hnR
    have hrecip : (1 : ℝ) / Real.sqrt n = Real.sqrt n / (n : ℝ) := by
      rw [eq_div_iff hnR.ne', div_mul_eq_mul_div, one_mul, div_eq_iff hsn]
      exact hsqn.symm
    unfold empiricalProcess
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hC, hrecip]
    field_simp
  have hcongr : empiricalProcess n X ν f = fun ω => (1 / Real.sqrt n) * ∑ i, (f (X i ω) - C) :=
    funext heq
  have hsqrtn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hone : (1 / Real.sqrt n) ^ 2 * (n : ℝ) = 1 := by
    rw [div_pow, one_pow, hsqrtn_sq]
    field_simp
  have hcoeff : Real.toNNReal ((1 / Real.sqrt n) ^ 2) * (∑ _i : Fin n, c) = c := by
    apply NNReal.coe_injective
    push_cast [Real.coe_toNNReal _ (sq_nonneg _)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hone,
      one_mul]
  rw [show ((⟨(1 / Real.sqrt n) ^ 2, sq_nonneg (1 / Real.sqrt n)⟩ : ℝ≥0))
      = Real.toNNReal ((1 / Real.sqrt n) ^ 2) from
    NNReal.coe_injective (by rw [Real.coe_toNNReal _ (sq_nonneg _)]; rfl)] at hscaled
  rw [hcoeff] at hscaled
  rwa [hcongr]

end SteinGate
