/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Kernel support: `Ĝ` lies a.s. in the closed span of the KL eigenvectors

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the
principal remaining risk before the weighted-chi-square Parseval identity
(`CvMKLNormalizedCoordinates.lean`'s "what remains open"). The eigenvectors `eigVec μ`
only span `(ker cvmCovOperator μ)ᗮ`, not all of `Lp ℝ 2 μ`, so `Ĝ`'s Parseval expansion
`‖Ĝ‖² = Σ_p Y_p²` needs `Ĝ ∈ (ker T_d)ᗮ` (equivalently, `Ĝ` a.s. in the closed span of the
eigenvectors) as a genuine extra fact, not a bookkeeping formality.

## Route

**Pure operator theory** (no measure theory): `eigVec_span_eq` (`CvMKLEnumeration.lean`)
already gives `span{e_p} = ⨆_{a≠0} eigenspace T a` algebraically. Splitting the full sup
`⨆_{a:ℝ} eigenspace T a` at `a = 0` (`iSup_split_single`) and identifying `eigenspace T 0`
with `ker T` (`Module.End.eigenspace_zero`) turns `cvmCovOperator_eigenspaces_span`
(`CvMKLExpansion.lean`, the compact self-adjoint spectral theorem's "eigenspaces span"
conclusion) into `(ker T ⊔ span{e_p})ᗮ = ⊥`, i.e. `kerTᗮ ⊓ span{e_p}ᗮ = ⊥`
(`Submodule.inf_orthogonal`). Combined with `ker T ≤ span{e_p}ᗮ` (direct orthogonality,
`eigenspace T 0 ⟂ eigenspace T a` for `a ≠ 0`, `isOrtho_span`) and the modular law for the
complementary pair `(ker T, ker Tᗮ)` (`Submodule.isCompl_orthogonal`, available since
`ker T` is automatically complete — closed kernel of a continuous linear map,
`completeSpace_ker`), this collapses to the exact identity `span{e_p}ᗮ = ker T`. Taking
orthogonal complements again (`Submodule.orthogonal_orthogonal_eq_closure`) gives
`closure(span{e_p}) = (ker T)ᗮ`.

**The stochastic half**: for a *fixed* `h ∈ ker T_d`, `cvmLimitHatCoord_map_eq_gaussianReal`
gives `⟪Ĝ,h⟫ ~ gaussianReal 0 ⟪T_d h,h⟫ = gaussianReal 0 0 = Measure.dirac 0`
(`gaussianReal_zero_var`, since `T_d h = 0`), so `⟪Ĝ,h⟫ = 0` a.s. A countable dense subset
of `ker T_d` (via `Lp ℝ 2 μ`'s separability — automatic for any probability measure on the
countably generated `CvMIndex d`, `Mathlib.MeasureTheory.Measure.SeparableMeasure`) lets a
single countable intersection of a.s. events extend this to the whole (uncountable) kernel:
the closed set `{v ∈ ker T | ⟪Ĝ(ω),v⟫ = 0}` contains a dense subset of `ker T`, hence
equals `ker T`, for a.e. `ω`.

## What this closes

* **`cvmKLSpan_orthogonal_eq_ker`** — the pure operator-theory identity
  `span{e_p}ᗮ = ker(cvmCovOperator μ)`.
* **`ae_eq_zero_of_map_eq_dirac_zero`** — a small reusable bridge from
  "pushforward is `dirac 0`" to "a.e. equal to `0`".
* **`cvmLimitHatLp_inner_eq_zero_ae_of_mem_ker`** — the fixed-`h` variance-zero fact.
* **`cvmLimitHatLp_mem_ker_orthogonal_ae`** — the countable-dense-subset extension:
  `Ĝ ∈ (ker T_d)ᗮ` a.s.
* **`cvmLimitHatLp_mem_span_closure_ae`** — **the headline result**: `Ĝ` lies a.s. in the
  closed span of the KL eigenvectors.

## What remains open

The Parseval identity itself (`‖Ĝ‖² = Σ_p Y_p²`, `CvMKLParseval.lean`) and the
weighted-chi-square substitution (`CvMKLWeightedChiSquare.lean`) are separate,
not-yet-started files.
-/
import Mathlib
import SteinGate.CvM.CvMKLExpansion
import SteinGate.CvM.CvMLimitApproxProjectionGaussian

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Classical InnerProductSpace

/-- **`CvMIndex d` is countably generated.** `CvMIndex d := Corner d × (Fin d → Set.Icc 0
1)` is a plain `def` (not `abbrev`), so typeclass search never unfolds it far enough to
find the `Prod`/`Pi`-level `CountablyGenerated` instances automatically — a one-line
`unfold` fixes this. This is the key link (together with `factNeTop2` below) making
`Lp ℝ 2 μ` separable for *every* `[IsProbabilityMeasure μ]`, with no need to specialize to
a concrete measure. -/
instance countablyGenerated_cvmIndex (d : ℕ) :
    MeasurableSpace.CountablyGenerated (CvMIndex d) := by
  unfold CvMIndex; infer_instance

/-- **A `Fact` instance mathlib does not register automatically.** `Lp.SecondCountableTopology`
needs `Fact (p ≠ ⊤)`, and unlike `Fact (1 ≤ p)`, this one is not found by instance search
for the concrete exponent `p = 2` without explicit help. -/
instance factNeTop2 : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-! ## Part A: pure operator theory -/

/-- **The kernel-support identity.** The orthogonal complement of the algebraic span of
the flattened eigenvector family is exactly the kernel of `cvmCovOperator`. -/
theorem cvmKLSpan_orthogonal_eq_ker :
    (Submodule.span ℝ (Set.range (eigVec μ)))ᗮ = (cvmCovOperator μ).ker := by
  have hVeq : Submodule.span ℝ (Set.range (eigVec μ)) =
      ⨆ a ∈ {a : ℝ | a ≠ 0}, Module.End.eigenspace
        (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a := eigVec_span_eq μ
  have hUeq : (cvmCovOperator μ).ker =
      Module.End.eigenspace (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) 0 :=
    (Module.End.eigenspace_zero _).symm
  have hsplit : (⨆ a : ℝ, Module.End.eigenspace
        (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) a) =
      (cvmCovOperator μ).ker ⊔ Submodule.span ℝ (Set.range (eigVec μ)) := by
    rw [hVeq, hUeq]; exact iSup_split_single _ 0
  have hUV_ortho : (cvmCovOperator μ).ker ⟂ Submodule.span ℝ (Set.range (eigVec μ)) := by
    rw [hUeq, ← Submodule.span_eq (Module.End.eigenspace
      (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) 0), Submodule.isOrtho_span]
    rintro u hu v ⟨p, rfl⟩
    have hmem_v : eigVec μ p ∈ Module.End.eigenspace
        (cvmCovOperator μ : Module.End ℝ (Lp ℝ (2 : ENNReal) μ)) (p.1 : ℝ) :=
      (eigenBasis μ p.1 p.2).2
    have hne : (0 : ℝ) ≠ (p.1 : ℝ) := Ne.symm (eigVal_ne_zero μ p)
    simpa using (cvmCovOperator_orthogonalFamily_eigenspaces μ) hne ⟨u, hu⟩ ⟨eigVec μ p, hmem_v⟩
  have hUV_le : (cvmCovOperator μ).ker ≤ (Submodule.span ℝ (Set.range (eigVec μ)))ᗮ :=
    (Submodule.isOrtho_iff_le).mp hUV_ortho
  have hdense : ((cvmCovOperator μ).ker ⊔ Submodule.span ℝ (Set.range (eigVec μ)))ᗮ = ⊥ :=
    hsplit ▸ cvmCovOperator_eigenspaces_span μ
  have hUVinf : (cvmCovOperator μ).kerᗮ ⊓ (Submodule.span ℝ (Set.range (eigVec μ)))ᗮ = ⊥ := by
    rw [Submodule.inf_orthogonal]; exact hdense
  have hcompl : IsCompl (cvmCovOperator μ).ker (cvmCovOperator μ).kerᗮ :=
    (cvmCovOperator μ).ker.isCompl_orthogonal
  have hmod := sup_inf_assoc_of_le
    (x := (cvmCovOperator μ).ker) (y := (cvmCovOperator μ).kerᗮ)
    (z := (Submodule.span ℝ (Set.range (eigVec μ)))ᗮ) hUV_le
  rw [hcompl.sup_eq_top, top_inf_eq, hUVinf, sup_bot_eq] at hmod
  exact hmod

/-- **The closed-span version.** -/
theorem cvmKLSpan_closure_eq_ker_orthogonal :
    (Submodule.span ℝ (Set.range (eigVec μ))).topologicalClosure = (cvmCovOperator μ).kerᗮ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, cvmKLSpan_orthogonal_eq_ker]

/-! ## Part B: the stochastic extension -/

/-- **A generic bridge**: if the pushforward law of `g` is `Measure.dirac 0`, then `g = 0`
almost surely. -/
theorem ae_eq_zero_of_map_eq_dirac_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : AEMeasurable g P) (h : P.map g = Measure.dirac (0 : ℝ)) :
    ∀ᵐ ω ∂P, g ω = 0 := by
  have hset : P {a | ¬ g a = 0} = 0 := by
    have hset_eq : {a | ¬ g a = 0} = g ⁻¹' {(0 : ℝ)}ᶜ := by ext a; simp
    rw [hset_eq, ← Measure.map_apply_of_aemeasurable hg (measurableSet_singleton (0 : ℝ)).compl, h]
    simp
  rw [ae_iff]
  exact hset

/-- **The fixed-`h` variance-zero fact.** For `h ∈ ker(cvmCovOperator μ)`, `⟪Ĝ,h⟫ = 0`
almost surely. -/
theorem cvmLimitHatLp_inner_eq_zero_ae_of_mem_ker {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (h : Lp ℝ 2 μ) (hh : h ∈ (cvmCovOperator μ).ker) :
    ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d), ⟪cvmLimitHatLp μ ω, h⟫_ℝ = 0 := by
  have hTh : cvmCovOperator μ h = 0 := hh
  have hvar0 : ⟪cvmCovOperator μ h, h⟫_ℝ = 0 := by rw [hTh]; simp
  have hmap := cvmLimitHatCoord_map_eq_gaussianReal μ (hd := hd) h
  rw [hvar0, Real.toNNReal_zero, gaussianReal_zero_var] at hmap
  have hmeas : AEMeasurable (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatLp μ ω, h⟫_ℝ)
      (cvmLimitProcess d) :=
    ((continuous_id.inner (continuous_const : Continuous fun _ : Lp ℝ 2 μ => h)).comp_aestronglyMeasurable
      (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd))).aemeasurable
  exact ae_eq_zero_of_map_eq_dirac_zero hmeas hmap

/-- **The countable-dense-subset extension.** `Ĝ ∈ (ker T_d)ᗮ` almost surely — every
`ω` (outside a null set) satisfies `⟪Ĝ(ω), v⟫ = 0` for *every* `v ∈ ker(cvmCovOperator μ)`,
not just a countable family. -/
theorem cvmLimitHatLp_mem_ker_orthogonal_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d),
      cvmLimitHatLp μ ω ∈ (cvmCovOperator μ).kerᗮ := by
  classical
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (cvmCovOperator μ).ker
  have hall : ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d),
      ∀ h ∈ S, ⟪cvmLimitHatLp μ ω, (h : Lp ℝ 2 μ)⟫_ℝ = 0 := by
    rw [ae_ball_iff hSc]
    exact fun h _ => cvmLimitHatLp_inner_eq_zero_ae_of_mem_ker μ (hd := hd)
      (h : Lp ℝ 2 μ) h.2
  filter_upwards [hall] with ω hω
  rw [Submodule.mem_orthogonal']
  intro u hu
  have hcont : Continuous (fun v : (cvmCovOperator μ).ker =>
      ⟪cvmLimitHatLp μ ω, (v : Lp ℝ 2 μ)⟫_ℝ) :=
    (continuous_const.inner continuous_subtype_val)
  have hclosed : IsClosed {v : (cvmCovOperator μ).ker |
      ⟪cvmLimitHatLp μ ω, (v : Lp ℝ 2 μ)⟫_ℝ = 0} :=
    isClosed_eq hcont continuous_const
  have hSsub : S ⊆ {v : (cvmCovOperator μ).ker |
      ⟪cvmLimitHatLp μ ω, (v : Lp ℝ 2 μ)⟫_ℝ = 0} := fun h hh => hω h hh
  have hclosureS : closure S ⊆ {v : (cvmCovOperator μ).ker |
      ⟪cvmLimitHatLp μ ω, (v : Lp ℝ 2 μ)⟫_ℝ = 0} := hclosed.closure_subset_iff.mpr hSsub
  rw [hSd.closure_eq] at hclosureS
  exact hclosureS (Set.mem_univ (⟨u, hu⟩ : (cvmCovOperator μ).ker))

/-- **The headline result: `Ĝ` lies a.s. in the closed span of the KL eigenvectors.** -/
theorem cvmLimitHatLp_mem_span_closure_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d),
      cvmLimitHatLp μ ω ∈ (Submodule.span ℝ (Set.range (eigVec μ))).topologicalClosure := by
  rw [cvmKLSpan_closure_eq_ker_orthogonal]
  exact cvmLimitHatLp_mem_ker_orthogonal_ae μ (hd := hd)

end SteinGate
