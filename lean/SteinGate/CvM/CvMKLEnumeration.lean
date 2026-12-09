/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP6 part III: countable orthonormal eigenbasis for `cvmCovOperator`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (CLT for
the CvM test statistic; the `prop:hilbert-clt` gap in
`preprints/13_dependence_robust_cvm/lean_support_index.md`). This file closes the
eigenbasis-enumeration item left open by Part I (`CvMKLExpansion.lean`) and Part II
(`CvMKLSummability.lean`): it produces a countable, index-flattened orthonormal family of
eigenvectors `eigVec : CvMKLIndex μ → Lp ℝ 2 μ` of `cvmCovOperator μ`, with eigenvalues
`eigVal`, whose algebraic span is exactly the supremum of the nonzero eigenspaces.

## Design notes (revision of the first attempt)

An earlier version of this file assembled the countable orthonormal family via mathlib's
`OrthogonalFamily.orthonormal_sigma_orthonormal`, applied to an independently-stated family
of type `ι → Lp ℝ 2 μ`. That triggered a severe, reproducible `lake env lean` elaboration
slowdown (deterministic timeout at `whnf`) whenever the *inferred* type of
`orthonormal_sigma_orthonormal`'s output was compared against the *independently-elaborated*
type of the target family — a defeq-search pathology, not a mathematical obstruction.

The fix used here avoids that lemma entirely: `eigVec_orthonormal` proves orthonormality
directly from the family's Gram matrix, splitting on whether two indices share an
eigenvalue —
* **equal eigenvalues** (same `a`, different basis index): orthonormality within
  `eigenBasis μ a`, mathlib's `stdOrthonormalBasis` of the (finite-dimensional) eigenspace;
* **distinct eigenvalues**: `cvmCovOperator_orthogonalFamily_eigenspaces`, i.e. eigenspaces
  of a symmetric operator for distinct eigenvalues are automatically orthogonal.

Every declaration in this file is proved by direct manipulation of `eigVec`'s own
definition rather than by matching against a separately-inferred term, and every one
elaborates promptly (no `maxHeartbeats` bump was needed beyond the default outside of
`IsCompactOperator.finite_large_eigenvalues`'s own compactness argument).

## Scope cautions

* **Countability of the nonzero spectrum does not, by itself, give summability** — but
  `Summable (eigVal μ)` is now established anyway, in `CvMKLSummabilityFull.lean` (WP6 Part
  IV), via a direct Bessel's-inequality argument against WP5's `A*A` factorization of
  `cvmCovOperator μ` — no Mercer's theorem and no explicit spectrum needed. See that file's
  header for the full argument.
* **`tensorEigenval_summable` (`CvMKLSummability.lean`) is still not a summability
  statement about this file's complete spectrum with multiplicities** — it covers only the
  candidate tensor family on the odd-multi-index sector; the even/mixed-index completeness
  and multiplicity connection to `eigVal` remains separate, open WP7 territory (unaffected
  by `eigVal`'s summability, which required neither that connection nor the explicit
  spectrum).
* **KL-sum convention for future work.** Any downstream KL-expansion sum over `CvMKLIndex μ`
  should be written as a `tsum`, `∑' i : CvMKLIndex μ, ...` (the index carries no natural
  order — countability, not a canonical enumeration), and converted to an `ℕ`-indexed
  sequence (via `Countable.exists_injective_nat` / `Denumerable`, if the index turns out to
  be infinite, or padded if finite) only in the final user-facing presentation theorem, not
  internally.

## Roadmap
* `IsCompactOperator.finite_large_eigenvalues` — ✔ **generic** version, for an arbitrary
  compact symmetric operator `T` on a real inner product space: for every radius `1/(n+1)`,
  only finitely many eigenvalues of `T` exceed it in absolute value. This is the ingredient
  mathlib's `Spectrum.lean` does not package for infinite-dimensional spaces (it has
  `finite_dimensional_eigenspace` and `orthogonalComplement_iSup_eigenspaces_eq_bot`, but
  nothing bounding the *count* of nonzero eigenvalues); stated generically here so it is
  reusable outside this project's `cvmCovOperator`.
* `cvmCovOperator_finite_large_eigenvalues` — ✔ specialization of the above to
  `cvmCovOperator μ`
* `cvmCovOperator_countable_nonzero_eigenvalues` — ✔ the full nonzero spectrum is countable
  (countable union of the above over `n : ℕ`, via `Set.countable_iUnion` and
  `exists_nat_one_div_lt`)
* `eigenBasis`, `CvMKLIndex`, `eigVec`, `eigVal` — ✔ the flattened index type
  `Σ a : {nonzero eigenvalue}, Fin (finrank (eigenspace a))`, one unit eigenvector per
  index via `stdOrthonormalBasis`, and its eigenvalue
* `eigVec_orthonormal` — ✔ `Orthonormal ℝ (eigVec μ)`, proved directly (see design notes)
* `eigVal_ne_zero`, `eigVec_eigenvector_eq` — ✔ each `eigVec μ i` is a genuine unit
  eigenvector of `cvmCovOperator μ` with nonzero eigenvalue `eigVal μ i`
* `eigVec_span_eq` — ✔ `Submodule.span ℝ (Set.range (eigVec μ))` equals the algebraic
  supremum of the nonzero eigenspaces `⨆ a ∈ {a ≠ 0}, eigenspace a` (both inclusions: `≤`
  from each `eigVec` lying in its own eigenspace, `≥` from `Basis.span_eq` on each
  eigenspace's `stdOrthonormalBasis` pushed forward along the submodule inclusion)
* `eigVal_summable`, `eigVal_tsum_le_one` (`CvMKLSummabilityFull.lean`, WP6 Part IV) — ✔
  `cvmCovOperator μ` is trace class
* Gaussian KL coordinates `Z_m := ⟨G, eigVec μ m⟩` — ✗ separate WP6 item
* `cvm_limitQuadratic_eq_weighted_chiSquare` (`‖G‖₂² = Σ_m λ_m Z_m²`) — ✗ capstone,
  now unblocked on the summability side
-/
import Mathlib
import SteinGate.CvM.CvMKLExpansion

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

set_option maxHeartbeats 400000 in
/-- **Generic finiteness-outside-radius bound for compact self-adjoint operators.**
For a compact, symmetric operator `T` on a real inner product space, and any radius
`1/(n+1) > 0`, only finitely many eigenvalues of `T` have absolute value at least
`1/(n+1)`. Proved by a Rellich-type compactness argument: infinitely many orthonormal
eigenvectors (automatically pairwise orthogonal, since eigenspaces of distinct eigenvalues
of a symmetric operator are orthogonal) with `|eigenvalue| ≥ 1/(n+1)` would map under `T`
to a sequence with pairwise distance `≥ √2/(n+1)`, so no subsequence could converge —
contradicting compactness. -/
theorem IsCompactOperator.finite_large_eigenvalues
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hTcpt : IsCompactOperator T)
    (hTsymm : (T : E →ₗ[ℝ] E).IsSymmetric) (n : ℕ) :
    {a : ℝ | (1 : ℝ) / (n + 1) ≤ |a| ∧
        Module.End.HasEigenvalue (T : Module.End ℝ E) a}.Finite := by
  classical
  set S : Set ℝ := {a : ℝ | (1 : ℝ) / (n + 1) ≤ |a| ∧
      Module.End.HasEigenvalue (T : Module.End ℝ E) a} with hS
  by_contra hfin
  rw [Set.not_finite] at hfin
  let emb : ℕ ↪ ↥S := hfin.natEmbedding
  set g : ℕ → ↥S := fun k => emb k with hg
  have hg_inj : Function.Injective g := emb.injective
  have hvex : ∀ k : ℕ, ∃ v : E, ‖v‖ = 1 ∧ T v = ((g k : ℝ)) • v := by
    intro k
    obtain ⟨v0, hv0eig⟩ := (g k).2.2.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff] at hv0eig
    obtain ⟨hv0mem, hv0ne⟩ := hv0eig
    have hv0eq : (T : Module.End ℝ E) v0 = (g k : ℝ) • v0 := Module.End.mem_eigenspace_iff.mp hv0mem
    refine ⟨‖v0‖⁻¹ • v0, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0ne)]
    · show T (‖v0‖⁻¹ • v0) = (g k : ℝ) • ‖v0‖⁻¹ • v0
      rw [map_smul]
      show ‖v0‖⁻¹ • (T : Module.End ℝ E) v0 = _
      rw [hv0eq, smul_smul, smul_smul, mul_comm]
  choose v hv_norm hv_eig using hvex
  have hv_orth : ∀ j k : ℕ, j ≠ k → ⟪v j, v k⟫_ℝ = 0 := by
    intro j k hjk
    have hgjk : (g j : ℝ) ≠ (g k : ℝ) :=
      fun h => hjk (hg_inj (Subtype.coe_injective h))
    have hmemj : v j ∈ Module.End.eigenspace (T : Module.End ℝ E) (g j : ℝ) :=
      Module.End.mem_eigenspace_iff.mpr (hv_eig j)
    have hmemk : v k ∈ Module.End.eigenspace (T : Module.End ℝ E) (g k : ℝ) :=
      Module.End.mem_eigenspace_iff.mpr (hv_eig k)
    simpa using hTsymm.orthogonalFamily_eigenspaces hgjk ⟨v j, hmemj⟩ ⟨v k, hmemk⟩
  have hK : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    hTcpt.isCompact_closure_image_closedBall 1
  have hTv_mem : ∀ k, T (v k) ∈ closure (T '' Metric.closedBall 0 1) := by
    intro k
    apply subset_closure
    exact ⟨v k, by simp [Metric.mem_closedBall, hv_norm k], rfl⟩
  obtain ⟨y, _hy, φ, hφ_mono, hφ_tendsto⟩ := hK.tendsto_subseq hTv_mem
  have hφ_inj : Function.Injective φ := hφ_mono.injective
  have hdist_lb : ∀ j k : ℕ, j ≠ k →
      Real.sqrt 2 / (n + 1) ≤ ‖T (v j) - T (v k)‖ := by
    intro j k hjk
    have heq1 : T (v j) - T (v k) = (g j : ℝ) • v j - (g k : ℝ) • v k := by
      rw [hv_eig j, hv_eig k]
    have hnormsq : ‖(g j : ℝ) • v j - (g k : ℝ) • v k‖ ^ 2
        = (g j : ℝ) ^ 2 + (g k : ℝ) ^ 2 := by
      rw [@norm_sub_sq_real]
      simp [inner_smul_left, inner_smul_right, hv_orth j k hjk, norm_smul,
        hv_norm j, hv_norm k, sq_abs]
    have hgj_lb : (1 : ℝ) / (n + 1) ≤ |(g j : ℝ)| := (g j).2.1
    have hgk_lb : (1 : ℝ) / (n + 1) ≤ |(g k : ℝ)| := (g k).2.1
    have hgj_sq : ((1 : ℝ) / (n + 1)) ^ 2 ≤ (g j : ℝ) ^ 2 := by
      rw [← sq_abs (g j : ℝ)]; exact pow_le_pow_left₀ (by positivity) hgj_lb 2
    have hgk_sq : ((1 : ℝ) / (n + 1)) ^ 2 ≤ (g k : ℝ) ^ 2 := by
      rw [← sq_abs (g k : ℝ)]; exact pow_le_pow_left₀ (by positivity) hgk_lb 2
    have hsq_lb : 2 * ((1 : ℝ) / (n + 1)) ^ 2 ≤ (g j : ℝ) ^ 2 + (g k : ℝ) ^ 2 := by
      linarith
    rw [heq1]
    have hstep : Real.sqrt (2 * ((1:ℝ)/(n+1))^2) ≤ ‖(g j : ℝ) • v j - (g k : ℝ) • v k‖ := by
      rw [← hnormsq] at hsq_lb
      calc Real.sqrt (2 * ((1:ℝ)/(n+1))^2) ≤ Real.sqrt (‖(g j:ℝ) • v j - (g k:ℝ) • v k‖^2) :=
            Real.sqrt_le_sqrt hsq_lb
        _ = ‖(g j:ℝ) • v j - (g k:ℝ) • v k‖ := Real.sqrt_sq (norm_nonneg _)
    calc Real.sqrt 2 / (n + 1) = Real.sqrt (2 * ((1:ℝ)/(n+1))^2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
          ring
      _ ≤ ‖(g j:ℝ) • v j - (g k:ℝ) • v k‖ := hstep
  have hδpos : (0:ℝ) < Real.sqrt 2 / (n + 1) := by positivity
  have hmp := Metric.tendsto_atTop.mp hφ_tendsto (Real.sqrt 2 / (n + 1) / 2) (by positivity)
  obtain ⟨N, hN⟩ := hmp
  have h1 : dist ((T ∘ v ∘ φ) N) y < Real.sqrt 2 / (n + 1) / 2 := hN N le_rfl
  have h2 : dist ((T ∘ v ∘ φ) (N+1)) y < Real.sqrt 2 / (n + 1) / 2 :=
    hN (N+1) (Nat.le_succ N)
  have hdist_close : ‖T (v (φ N)) - T (v (φ (N+1)))‖ < Real.sqrt 2 / (n + 1) := by
    have htri := dist_triangle ((T ∘ v ∘ φ) N) y ((T ∘ v ∘ φ) (N+1))
    rw [dist_comm y ((T ∘ v ∘ φ) (N+1))] at htri
    simp only [Function.comp_apply, dist_eq_norm] at htri h1 h2 ⊢
    linarith
  have hφNe : φ N ≠ φ (N+1) := hφ_inj.ne (by omega)
  exact absurd (hdist_lb (φ N) (φ (N+1)) hφNe) (not_le.mpr hdist_close)


variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- Specialization of `IsCompactOperator.finite_large_eigenvalues` to `cvmCovOperator μ`:
for every radius `1/(n+1)`, only finitely many eigenvalues of `cvmCovOperator μ` have
absolute value at least `1/(n+1)`. -/
theorem cvmCovOperator_finite_large_eigenvalues (n : ℕ) :
    {a : ℝ | (1 : ℝ) / (n + 1) ≤ |a| ∧
        Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a}.Finite :=
  IsCompactOperator.finite_large_eigenvalues
    (cvmCovOperator_isCompactOperator μ) (cvmCovOperator_isSymmetric μ) n

/-- The full set of nonzero eigenvalues of `cvmCovOperator μ` is countable: it is the
countable union, over `n : ℕ`, of the finite sets from
`cvmCovOperator_finite_large_eigenvalues`. -/
theorem cvmCovOperator_countable_nonzero_eigenvalues :
    {a : ℝ | a ≠ 0 ∧
        Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a}.Countable := by
  have hcov : {a : ℝ | a ≠ 0 ∧
        Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a}
      ⊆ ⋃ n : ℕ, {a : ℝ | (1 : ℝ) / (n + 1) ≤ |a| ∧
        Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a} := by
    rintro a ⟨hane, haeig⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hane)
    exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn, haeig⟩
  exact (Set.countable_iUnion
    (fun n => (cvmCovOperator_finite_large_eigenvalues μ n).countable)).mono hcov

/-- A chosen finite orthonormal basis of the (finite-dimensional, by
`cvmCovOperator_finiteDimensional_eigenspace`) eigenspace of a nonzero eigenvalue `a` of
`cvmCovOperator μ`. -/
noncomputable def eigenBasis (a : ↥{a : ℝ | a ≠ 0 ∧
    Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a}) :
    OrthonormalBasis
      (Fin (Module.finrank ℝ
        ↥(Module.End.eigenspace (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) (a : ℝ))))
      ℝ ↥(Module.End.eigenspace (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) (a : ℝ)) :=
  haveI := cvmCovOperator_finiteDimensional_eigenspace μ (a : ℝ) a.2.1
  stdOrthonormalBasis ℝ _

/-- The countable index type for the flattened eigenbasis: one component per nonzero
eigenvalue (countable, by `cvmCovOperator_countable_nonzero_eigenvalues`), and within each
component, one index per vector of that eigenspace's finite `eigenBasis`. -/
abbrev CvMKLIndex : Type :=
  Σ a : ↥{a : ℝ | a ≠ 0 ∧
      Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a},
    Fin (Module.finrank ℝ
      ↥(Module.End.eigenspace (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) (a : ℝ)))

instance : Countable (CvMKLIndex μ) := by
  have : Countable ↥{a : ℝ | a ≠ 0 ∧
      Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a} :=
    (cvmCovOperator_countable_nonzero_eigenvalues μ).to_subtype
  infer_instance

/-- The flattened family of unit eigenvectors of `cvmCovOperator μ`, one per `CvMKLIndex`. -/
noncomputable def eigVec (p : CvMKLIndex μ) : Lp ℝ (2 : ENNReal) μ :=
  (eigenBasis μ p.1 p.2 : Lp ℝ (2 : ENNReal) μ)

/-- The eigenvalue attached to a `CvMKLIndex` component. -/
noncomputable def eigVal (p : CvMKLIndex μ) : ℝ := (p.1 : ℝ)

theorem eigVal_ne_zero (p : CvMKLIndex μ) : eigVal μ p ≠ 0 := p.1.2.1

theorem eigVec_eigenvector_eq (p : CvMKLIndex μ) :
    cvmCovOperator μ (eigVec μ p) = eigVal μ p • eigVec μ p := by
  have hmem : eigVec μ p ∈ Module.End.eigenspace
      (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) (p.1 : ℝ) :=
    (eigenBasis μ p.1 p.2).2
  exact Module.End.mem_eigenspace_iff.mp hmem

/-- **The flattened eigenvector family is orthonormal.** Proved directly from the Gram
matrix rather than via `OrthogonalFamily.orthonormal_sigma_orthonormal` (see the file's
design notes): same-eigenvalue pairs are handled by `eigenBasis`'s own orthonormality,
distinct-eigenvalue pairs by orthogonality of eigenspaces of a symmetric operator. -/
theorem eigVec_orthonormal : Orthonormal ℝ (eigVec μ) := by
  constructor
  · intro p
    exact (eigenBasis μ p.1).orthonormal.1 p.2
  · rintro ⟨a1, i1⟩ ⟨a2, i2⟩ hpq
    by_cases h : a1 = a2
    · subst h
      have hne : i1 ≠ i2 := fun he => hpq (by rw [he])
      exact (eigenBasis μ a1).orthonormal.2 hne
    · have hmem_p : eigVec μ ⟨a1, i1⟩ ∈ Module.End.eigenspace
          (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) (a1 : ℝ) :=
        (eigenBasis μ a1 i1).2
      have hmem_q : eigVec μ ⟨a2, i2⟩ ∈ Module.End.eigenspace
          (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) (a2 : ℝ) :=
        (eigenBasis μ a2 i2).2
      have hne : (a1 : ℝ) ≠ (a2 : ℝ) := fun he => h (Subtype.coe_injective he)
      simpa using (cvmCovOperator_orthogonalFamily_eigenspaces μ) hne
        ⟨eigVec μ ⟨a1, i1⟩, hmem_p⟩ ⟨eigVec μ ⟨a2, i2⟩, hmem_q⟩

set_option maxHeartbeats 400000 in
/-- **The flattened eigenvector family spans exactly the nonzero eigenspaces**, as
submodules (algebraic span, no closure needed): `≤` because each `eigVec μ p` lies in its
own eigenspace, `≥` because each eigenspace's `eigenBasis` spans it (`Basis.span_eq`),
pushed forward along the submodule inclusion into `Lp ℝ 2 μ`. -/
theorem eigVec_span_eq :
    Submodule.span ℝ (Set.range (eigVec μ)) =
      ⨆ a ∈ {a : ℝ | a ≠ 0}, Module.End.eigenspace
        (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨p, rfl⟩
    have hmem : eigVec μ p ∈ Module.End.eigenspace
        (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) (p.1 : ℝ) :=
      (eigenBasis μ p.1 p.2).2
    exact Submodule.mem_iSup_of_mem (p.1 : ℝ) (Submodule.mem_iSup_of_mem p.1.2.1 hmem)
  · refine iSup_le fun a => iSup_le fun hane => ?_
    by_cases haeig : Module.End.HasEigenvalue
        (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a
    · set aS : ↥{a : ℝ | a ≠ 0 ∧
          Module.End.HasEigenvalue (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a} :=
        ⟨a, hane, haeig⟩ with haS
      intro x hx
      have hspan : (⊤ : Submodule ℝ ↥(Module.End.eigenspace
          (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a)) =
          Submodule.span ℝ (Set.range (eigenBasis μ aS)) := by
        have heq := (eigenBasis μ aS).toBasis.span_eq
        rw [OrthonormalBasis.coe_toBasis] at heq
        exact heq.symm
      obtain ⟨x0, hx0⟩ : ∃ x0 : ↥(Module.End.eigenspace
          (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a),
          (x0 : Lp ℝ (2 : ENNReal) μ) = x := ⟨⟨x, hx⟩, rfl⟩
      have hx0mem : x0 ∈ Submodule.span ℝ (Set.range (eigenBasis μ aS)) := by
        rw [← hspan]; trivial
      have hximg : (x0 : Lp ℝ (2 : ENNReal) μ) ∈
          Submodule.map (Module.End.eigenspace
            (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a).subtype
            (Submodule.span ℝ (Set.range (eigenBasis μ aS))) :=
        ⟨x0, hx0mem, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hximg
      rw [hx0] at hximg
      refine Submodule.span_mono ?_ hximg
      rintro y ⟨i, rfl⟩
      exact ⟨⟨aS, i⟩, rfl⟩
    · have hzero : Module.End.eigenspace
          (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a = ⊥ := by
        by_contra hne
        apply haeig
        obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hxne⟩
      simp [hzero]

end SteinGate
