/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# A complete, concrete instance of Ossiander's single-scale maximal inequality

**Continues the whole M4 bracket-residual chaining thread** (`Ossiander.lean`,
`GineNicklEmpiricalProcessSubGaussian.lean`, `GineNicklIIDSample.lean`, `BRACKET_RESIDUAL_ANDERSON.md`).
Every piece needed to run `ossiander_single_scale_maximal` end-to-end for a genuine, concrete
example is now sitting in the codebase: `bracketResidualHypothesis_finiteChain_general`
(`Ossiander.lean`) discharges `BracketResidualHypothesis` outright for *any* sub-bracket of a
partial-sum chain of independent symmetric summands, and Hoeffding's lemma + Hoeffding's
inequality for sums (already used in `GineNicklEmpiricalProcessSubGaussian.lean`) supply exactly
the sub-Gaussian tail bounds the maximal inequality's `hedge`/`hnet` hypotheses need. This file
wires all of it together: a finite, genuinely multi-bracket dyadic-style cover of a partial-sum
chain, with every hypothesis of `ossiander_single_scale_maximal` discharged from first principles.

**Honest framing.** This is *not* a closure of `BracketResidualHypothesis` in its full generality
(an arbitrary bracket inside a genuinely uncountable function class `F`) — that residual is
still open, and stays open (see `BRACKET_RESIDUAL_ANDERSON.md`'s honest diagnosis: the atomic
single-edge case needs a second-Rademacher-copy symmetrization argument not built in this
project). What *is* closed here is a complete, sorry-free run of Ossiander's Theorem 3.3 at a
single chaining scale for the concrete case the project's own `BracketResidualHypothesis`
discharge already covers — a finite chain of partial sums, covered by consecutive unit brackets
`[j, j+1]` (a genuine, non-trivial, multi-bracket dyadic-style net, not a single whole-chain
bracket). This is the natural, honest "finish line" for this session: every named hypothesis in
`ossiander_single_scale_maximal` is discharged by an actual theorem, not left as an assumption.

**What this closes.**
- `mean_zero_of_symmetric` — a symmetric integrable random variable has mean `0`.
- `hasSubgaussianMGF_of_bounded_symmetric` — a bounded, symmetric random variable is sub-Gaussian
  with parameter `‖M‖₊^2` (`M` the uniform bound), via `mean_zero_of_symmetric` composed with
  `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`. Deliberately phrased via `‖M‖₊` rather than
  an anonymous `NNReal` literal `⟨M^2,_⟩` — a genuine Lean elaboration pitfall surfaced this
  session: constructing `ℝ≥0` values via `⟨v, h⟩` in a position without an immediately-obvious
  expected type can elaborate the value against the *unfolded* subtype `{r // 0 ≤ r}` instead of
  the `ℝ≥0` alias, causing instance-mismatch errors far from the actual construction site. Working
  entirely through Mathlib's own `‖·‖₊` (nnnorm) avoids the pitfall outright.
- `abs_tail_le_of_hasSubgaussianMGF` — the two-sided tail bound
  `μ{t<|X|} ≤ ENNReal.ofReal(2·exp(-t²/(2c)))` every `hedge`/`hnet`/`subGaussian_maximal_net`
  hypothesis in `Ossiander.lean` is shaped for, from Mathlib's one-sided Chernoff bound
  (`HasSubgaussianMGF.measure_ge_le`) applied to `X` and `-X`.
- `ossiander_single_scale_maximal_partialSumInstance` — the full assembly: for `X : ℕ → Ω → ℝ`
  mutually independent, individually symmetric, and uniformly bounded in `[-M,M]`, covering the
  partial-sum chain `Z ω k := Σᵢ<k Xᵢω` up to `N` by `N` unit brackets `[j,j+1]`, every hypothesis
  of `ossiander_single_scale_maximal` is discharged, giving a genuine closed-form outer-probability
  bound on the sup of the partial-sum process over the *whole* chain `{0,…,N}` — not merely at
  the net points. -/
import Mathlib
import SteinGate.GineNickl.Ossiander

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **A symmetric integrable random variable has mean `0`.** `μ.map X = μ.map (-X)` gives
`∫X dμ = ∫(-X) dμ = -∫X dμ` via `integral_map`, forcing `∫X dμ = 0`. -/
theorem mean_zero_of_symmetric {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_int : Integrable X μ) (hX_sym : μ.map X = μ.map (fun ω => -X ω)) :
    μ[X] = 0 := by
  have e1 : ∫ ω, X ω ∂μ = ∫ x, x ∂(μ.map X) :=
    (integral_map hX_meas.aemeasurable aestronglyMeasurable_id).symm
  have e2 : ∫ ω, -X ω ∂μ = ∫ x, x ∂(μ.map (fun ω => -X ω)) :=
    (integral_map hX_meas.neg.aemeasurable aestronglyMeasurable_id).symm
  have h1 : ∫ ω, X ω ∂μ = ∫ ω, -X ω ∂μ := by rw [e1, e2, hX_sym]
  have h2 : ∫ ω, (-X ω) ∂μ = -∫ ω, X ω ∂μ := integral_neg X
  rw [h2] at h1
  linarith

/-- `‖M - -M‖₊ / 2 = ‖M‖₊`, a real analytic fact avoiding anonymous-`NNReal`-literal
elaboration pitfalls entirely (see the file docstring). -/
theorem nnnorm_sub_neg_self_div_two (M : ℝ) : (‖M - -M‖₊ / 2 : ℝ≥0) = ‖M‖₊ := by
  have hMM : M - -M = M * 2 := by ring
  rw [hMM, nnnorm_mul]
  rw [div_eq_iff (two_ne_zero)]
  have h2 : (‖(2:ℝ)‖₊ : ℝ≥0) = 2 := by
    apply NNReal.coe_injective; simp
  rw [h2]

/-- **A bounded, symmetric random variable is sub-Gaussian** with parameter `‖M‖₊^2` (`M` the
uniform bound). -/
theorem hasSubgaussianMGF_of_bounded_symmetric {X : Ω → ℝ} (hX_meas : Measurable X)
    {M : ℝ} (hM : 0 ≤ M) (hX_bdd : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-M) M)
    (hX_sym : μ.map X = μ.map (fun ω => -X ω)) :
    HasSubgaussianMGF X ((‖M‖₊ : ℝ≥0) ^ 2) μ := by
  have hX_int : Integrable X μ := Integrable.of_mem_Icc (-M) M hX_meas.aemeasurable hX_bdd
  have hmean : μ[X] = 0 := mean_zero_of_symmetric hX_meas hX_int hX_sym
  have hbase := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -M) (b := M)
    hX_meas.aemeasurable hX_bdd hmean
  rwa [nnnorm_sub_neg_self_div_two] at hbase

/-- **Numeric value**: for `M ≥ 0`, `(‖M‖₊ : ℝ) = M`. -/
theorem coe_nnnorm_of_nonneg {M : ℝ} (hM : 0 ≤ M) : ((‖M‖₊ : ℝ≥0) : ℝ) = M := by
  rw [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hM]

/-- **The two-sided tail bound** every `hedge`/`hnet`/`subGaussian_maximal_net` hypothesis in
`Ossiander.lean` is shaped for, from a one-sided sub-Gaussian tail applied to `X` and `-X`. -/
theorem abs_tail_le_of_hasSubgaussianMGF {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * c))) := by
  have hsub : {ω | t < |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases lt_abs.mp hω with h' | h'
    · left; linarith
    · right; linarith
  have hge : μ.real {ω | t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (c:ℝ))) := h.measure_ge_le ht.le
  have hge_neg : μ.real {ω | t ≤ -X ω} ≤ Real.exp (-t ^ 2 / (2 * (c:ℝ))) :=
    h.neg.measure_ge_le ht.le
  have hfin1 : μ {ω | t ≤ X ω} ≠ ⊤ := measure_ne_top μ _
  have hfin2 : μ {ω | t ≤ -X ω} ≠ ⊤ := measure_ne_top μ _
  calc μ {ω | t < |X ω|}
      ≤ μ ({ω | t ≤ X ω} ∪ {ω | t ≤ -X ω}) := measure_mono hsub
    _ ≤ μ {ω | t ≤ X ω} + μ {ω | t ≤ -X ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-t^2/(2*(c:ℝ)))) + ENNReal.ofReal (Real.exp (-t^2/(2*(c:ℝ)))) := by
        gcongr
        · rw [← ENNReal.ofReal_toReal hfin1]; exact ENNReal.ofReal_le_ofReal hge
        · rw [← ENNReal.ofReal_toReal hfin2]; exact ENNReal.ofReal_le_ofReal hge_neg
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * c))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Widening the sub-Gaussian parameter**: if `X` is sub-Gaussian with parameter `c`, it is also
sub-Gaussian with any larger parameter `c'`. -/
theorem HasSubgaussianMGF.of_le {X : Ω → ℝ} {c c' : ℝ≥0} (h : HasSubgaussianMGF X c μ)
    (hc : c ≤ c') : HasSubgaussianMGF X c' μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans (by
    apply Real.exp_le_exp.mpr
    have : (c:ℝ) ≤ (c':ℝ) := by exact_mod_cast hc
    gcongr)

/-- **Bridge**: an `ℕ`-indexed `BracketResidualHypothesis` instance (with endpoints `≤ N`)
transports directly to the corresponding `Fin (N+1)`-indexed instance — the exceedance sets are
literally the same set, since every witness `f` satisfying `l ≤ f ≤ u ≤ N` is automatically a
valid element of `Fin (N+1)`. -/
theorem bracketResidualHypothesis_finRestrict {Z : Ω → ℕ → ℝ} {l u : ℕ} {C : ℝ}
    (h : BracketResidualHypothesis μ Z l u C) {N : ℕ} (hlu : l ≤ u) (hu : u ≤ N) :
    BracketResidualHypothesis μ (fun ω (k : Fin (N + 1)) => Z ω (k : ℕ))
      (⟨l, by omega⟩ : Fin (N + 1)) (⟨u, by omega⟩ : Fin (N + 1)) C where
  hC_nonneg := h.hC_nonneg
  bound η hη := by
    have hset_eq : {ω | ∃ f : Fin (N + 1), (⟨l, by omega⟩ : Fin (N + 1)) ≤ f ∧
          f ≤ (⟨u, by omega⟩ : Fin (N + 1)) ∧ η < |Z ω (f : ℕ) - Z ω ((⟨l, by omega⟩ : Fin (N+1)):ℕ)|}
        = {ω | ∃ f : ℕ, l ≤ f ∧ f ≤ u ∧ η < |Z ω f - Z ω l|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Fin.le_def]
      constructor
      · rintro ⟨f, hf1, hf2, hf3⟩
        exact ⟨(f : ℕ), hf1, hf2, hf3⟩
      · rintro ⟨f, hf1, hf2, hf3⟩
        exact ⟨⟨f, by omega⟩, hf1, hf2, hf3⟩
    have houter : outerProb μ {ω | ∃ f : Fin (N + 1), (⟨l, by omega⟩ : Fin (N + 1)) ≤ f ∧
          f ≤ (⟨u, by omega⟩ : Fin (N + 1)) ∧
          η < |Z ω (f : ℕ) - Z ω ((⟨l, by omega⟩ : Fin (N+1)):ℕ)|}
        = outerProb μ {ω | ∃ f : ℕ, l ≤ f ∧ f ≤ u ∧ η < |Z ω f - Z ω l|} := by
      rw [outerProb, outerProb, hset_eq]
    rw [houter]
    exact h.bound η hη

set_option maxHeartbeats 1000000 in
/-- **The full assembly**: for `X : ℕ → Ω → ℝ` mutually independent, individually symmetric, and
uniformly bounded in `[-M,M]`, Ossiander's single-scale maximal inequality holds for the
partial-sum chain `Z ω k := Σᵢ<k Xᵢω` restricted to `{0,…,N}` (the range the `N` consecutive unit
brackets `[j,j+1]` (`j < N`) actually cover) — every hypothesis discharged from first principles,
no assumptions left unproved. -/
theorem ossiander_single_scale_maximal_partialSumInstance
    (X : ℕ → Ω → ℝ) (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_sym : ∀ i, μ.map (X i) = μ.map (fun ω => -X i ω))
    {M : ℝ} (hM : 0 < M) (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-M) M)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 < η) :
    outerProb μ {ω | ∃ f : ℕ, f ≤ N ∧ η <
        |(∑ i ∈ Finset.range f, X i ω) - ∑ i ∈ Finset.range 0, X i ω|}
      ≤ ENNReal.ofReal (2 * (N : ℝ) * (1 + 2) *
          Real.exp (-(η / 2) ^ 2 / (2 * ((N:ℝ) * M ^ 2)))) := by
  set Z : Ω → ℕ → ℝ := fun ω k => ∑ i ∈ Finset.range k, X i ω with hZ
  set Z' : Ω → Fin (N + 1) → ℝ := fun ω k => Z ω (k : ℕ) with hZ'
  have hbracket : ∀ j : Fin N, BracketResidualHypothesis μ Z' (⟨(j:ℕ), by omega⟩ : Fin (N+1))
      (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1)) 2 := by
    intro j
    have hbase := bracketResidualHypothesis_finiteChain_general hX_indep hX_meas hX_sym
      (j : ℕ) ((j : ℕ) + 1) (by omega)
    exact bracketResidualHypothesis_finRestrict hbase (by omega) (by omega)
  have hcover : ∀ f : Fin (N+1), ∃ j : Fin N,
      (⟨(j:ℕ), by omega⟩ : Fin (N+1)) ≤ f ∧ f ≤ (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1)) := by
    intro f
    rcases lt_or_ge (f:ℕ) N with hlt | hge
    · refine ⟨⟨(f:ℕ), hlt⟩, ?_, ?_⟩ <;> simp [Fin.le_def]
    · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩ <;> · simp only [Fin.le_def]; omega
  have hsubG_single : ∀ i, HasSubgaussianMGF (X i) ((‖M‖₊ : ℝ≥0) ^ 2) μ := fun i =>
    hasSubgaussianMGF_of_bounded_symmetric (hX_meas i) hM.le (hX_bdd i) (hX_sym i)
  have hMnn : ((‖M‖₊ : ℝ≥0) : ℝ) = M := coe_nnnorm_of_nonneg hM.le
  have hedge : ∀ j : Fin N, ∀ t, 0 < t →
      μ {ω | t < |Z' ω (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1)) - Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1))|} ≤
        ENNReal.ofReal (2 * Real.exp (-t^2/(2*((N:ℝ)*M^2)))) := by
    intro j t ht
    have hdiff : ∀ ω, Z' ω (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1))
        - Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1)) = X (j:ℕ) ω := by
      intro ω
      simp only [hZ', hZ, Finset.sum_range_succ]
      ring
    have hsubG_j := hsubG_single (j : ℕ)
    have hle0 := abs_tail_le_of_hasSubgaussianMGF hsubG_j ht
    rw [NNReal.coe_pow] at hle0
    have hsetEq : {ω | t < |Z' ω (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1))
        - Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1))|} = {ω | t < |X (j:ℕ) ω|} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdiff]
    have hle : μ {ω | t < |Z' ω (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1))
        - Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1))|} ≤
        ENNReal.ofReal (2 * Real.exp (-t^2/(2*((‖M‖₊:ℝ≥0):ℝ)^2))) := by
      rw [hsetEq]; exact hle0
    rw [hMnn] at hle
    refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
    have hM2pos : (0:ℝ) < M^2 := by positivity
    have hNge1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have hexp_le : Real.exp (-t ^ 2 / (2 * M ^ 2)) ≤ Real.exp (-t ^ 2 / (2 * ((N:ℝ) * M ^ 2))) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]
      apply neg_le_neg
      apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      nlinarith
    linarith
  have hnet : ∀ j : Fin N, ∀ t, 0 < t →
      μ {ω | t < |Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1)) - Z' ω (0 : Fin (N+1))|} ≤
        ENNReal.ofReal (2 * Real.exp (-t^2/(2*((N:ℝ)*M^2)))) := by
    intro j t ht
    have hZ0 : ∀ ω, Z' ω (0 : Fin (N+1)) = 0 := by intro ω; simp [hZ', hZ]
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun (μ := μ)
      (c := fun _ : ℕ => (‖M‖₊ : ℝ≥0) ^ 2) hX_indep
      (s := Finset.range (j : ℕ)) (fun i _ => hsubG_single i)
    have hcard_eq : (∑ _i ∈ Finset.range (j : ℕ), (‖M‖₊ : ℝ≥0) ^ 2)
        = ((j : ℕ) : ℝ≥0) * (‖M‖₊ : ℝ≥0) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hcard_eq] at hsum
    have hjN : ((j:ℕ) : ℝ≥0) ≤ (N : ℝ≥0) := by exact_mod_cast (le_of_lt j.isLt)
    have hle : ((j:ℕ) : ℝ≥0) * (‖M‖₊ : ℝ≥0) ^ 2 ≤ (N : ℝ≥0) * (‖M‖₊ : ℝ≥0) ^ 2 :=
      mul_le_mul_left hjN _
    have hwiden := SteinGate.HasSubgaussianMGF.of_le hsum hle
    have htail0 := abs_tail_le_of_hasSubgaussianMGF hwiden ht
    have hcoe : (((N : ℝ≥0) * (‖M‖₊ : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = (N:ℝ) * M^2 := by
      push_cast [hMnn]
      ring
    rw [hcoe] at htail0
    have htail := htail0
    have heq : ∀ ω, Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1)) - Z' ω (0 : Fin (N+1))
        = ∑ i ∈ Finset.range (j:ℕ), X i ω := by
      intro ω; rw [hZ0]; simp [hZ', hZ]
    simpa only [heq] using htail
  have hCmax : ∀ j : Fin N, (2:ℝ) ≤ (2:ℝ) := fun _ => le_refl 2
  set σ : ℝ := Real.sqrt ((N:ℝ) * M ^ 2) with hσ
  have hσsq : σ ^ 2 = (N:ℝ) * M ^ 2 := Real.sq_sqrt (by positivity)
  have hedge' : ∀ j : Fin N, ∀ t, 0 < t →
      μ {ω | t < |Z' ω (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1)) - Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1))|} ≤
        ENNReal.ofReal (2 * Real.exp (-t^2/(2*σ^2))) := by
    intro j t ht; rw [hσsq]; exact hedge j t ht
  have hnet' : ∀ j : Fin N, ∀ t, 0 < t →
      μ {ω | t < |Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1)) - Z' ω (0 : Fin (N+1))|} ≤
        ENNReal.ofReal (2 * Real.exp (-t^2/(2*σ^2))) := by
    intro j t ht; rw [hσsq]; exact hnet j t ht
  have hkey := ossiander_single_scale_maximal μ Z' (0 : Fin (N+1))
    (fun j : Fin N => (⟨(j:ℕ), by omega⟩ : Fin (N+1)))
    (fun j : Fin N => (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1))) hcover
    (fun _ => 2) hbracket 2 (by norm_num) hCmax σ hedge' hnet' η hη
  rw [hσsq] at hkey
  have hset_eq : {ω | ∃ f : Fin (N+1), η < |Z' ω f - Z' ω (0 : Fin (N+1))|}
      = {ω | ∃ f : ℕ, f ≤ N ∧ η <
          |(∑ i ∈ Finset.range f, X i ω) - ∑ i ∈ Finset.range 0, X i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hZ', hZ]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨(f:ℕ), by omega, by simpa using hf⟩
    · rintro ⟨f, hfN, hf⟩
      exact ⟨⟨f, by omega⟩, by simpa using hf⟩
  unfold outerProb at hkey ⊢
  rwa [hset_eq] at hkey

end SteinGate
