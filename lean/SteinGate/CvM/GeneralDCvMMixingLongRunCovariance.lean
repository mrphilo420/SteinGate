/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Long-run covariance summability for the mixing vector/all-corners generalization

**Purpose.** `GeneralDCvMMixingEmbedding.lean` (Part N) closes the mixing generalization
of the finite-dimensional Gaussian limit only in the *scalar, base-corner, single-point*
case, and its own closing note flags the vector/all-corners generalization (mirroring
Parts J→K→L in the iid case) as "a further, not-yet-attempted step." Investigating
whether that step is now tractable (`evidence_map.md`'s "Part N addendum") found that the
Cramér–Wold device (`LatticeCLT/CramerWold.lean`) and the degenerate line-embedding
(Part N) are both fully reusable with no new ideas, but that no file anywhere in this
project proves the one genuinely new piece of mathematics a vector mixing CLT needs: that
the long-run covariance of a linear combination of corner-indicators is a well-defined,
finite quadratic form — which requires the pairwise covariance between two centered
corner-indicators, at different sample indices, to decay fast enough (as a function of
index distance) to be *summable* over all lags.

**What this file closes.** The summability step itself (not yet the full long-run-
variance limit theorem, and not yet the Cramér–Wold assembly into a joint CLT — those
remain open, see the closing remarks below). Building block: `CovarianceBound.lean`'s
`abs_cov_le_four_mul_alphaMixCoef` (a Fréchet–Hoeffding-flavored bound, `|Cov(X,Y)| ≤
4·C₁·C₂·α(𝔐,𝔑)` for bounded, sub-σ-algebra-measurable `X,Y`), instantiated at the bounded
centered corner-indicator `indicatorCentered c p y := 𝟙{y ⪯_c p} - F_c(p) ∈ [-1,1]`, gives
a pairwise covariance bound `4·φ(k)` at index distance `k`, for any mixing sequence whose
per-sample mixing coefficient is bounded by a rate `φ`. Since this project's existing
mixing-CLT machinery already assumes `Summable (fun k => k·φ k)` (a hypothesis of
`tendsto_gaussian_of_lattice_mixing`/`tendsto_gaussian_edf_c0_mixing`), the same hypothesis
gives `Summable (fun k => φ(k+1))` (`summable_phi_shift`) by comparison (`φ(k+1) ≤
(k+1)·φ(k+1)`), and hence — the headline result — the pairwise covariance sequence itself,
at any fixed base sample index and any pair of (corner, point) directions, is summable
over increasing lag (`summable_abs_cov_indicatorCentered`).

**What remains open.** (a) Summability of the pairwise-covariance sequence is the
prerequisite for, but is not itself, a proof that `Var(Σ_{i<n} t-weighted combination)/n`
*converges* to a fixed quadratic form `Γ(t) = tᵀΓt` — that needs a further Cesàro-mean /
dominated-convergence argument, not attempted here. (b) Wiring the resulting per-direction
scalar CLT (via Part N's line-embedding, generalized from a single indicator to a
`t`-weighted combination — mechanical, no new ideas) through the Cramér–Wold device
(`CramerWold.lean`) into a genuine joint vector/all-corners mixing CLT is also not
attempted here. This file closes exactly the "long-run covariance matrix is well-defined"
prerequisite flagged as missing in `evidence_map.md`'s Part N addendum, nothing more.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM
import SteinGate.Lattice.CovarianceBound

namespace SteinGate

open MeasureTheory ProbabilityTheory SteinGate

/-- `cornerCdf` is nonnegative for points in the unit cube. -/
theorem cornerCdf_nonneg {d : ℕ} (c : Corner d) (p : Fin d → ℝ)
    (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) : 0 ≤ cornerCdf c p := by
  unfold cornerCdf
  apply Finset.prod_nonneg
  intro k _
  split_ifs with h
  · linarith [(hp k).2]
  · linarith [(hp k).1]

/-- `cornerCdf` is at most `1` for points in the unit cube. -/
theorem cornerCdf_le_one {d : ℕ} (c : Corner d) (p : Fin d → ℝ)
    (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) : cornerCdf c p ≤ 1 := by
  unfold cornerCdf
  apply Finset.prod_le_one₀
  · intro k _
    split_ifs with h
    · linarith [(hp k).2]
    · linarith [(hp k).1]
  · intro k _
    split_ifs with h
    · linarith [(hp k).1]
    · linarith [(hp k).2]

/-- The centered corner-`c` indicator at point `p`: `𝟙{y ⪯_c p} - F_c(p)`, the building
block of the empirical process. Bounded, mean-zero (under the CSR law), and the object
whose pairwise covariance under mixing this file bounds. -/
noncomputable def indicatorCentered {d : ℕ} (c : Corner d) (p : Fin d → ℝ) (y : Fin d → ℝ) : ℝ :=
  (if cornerLe c y p then (1:ℝ) else 0) - cornerCdf c p

theorem abs_indicatorCentered_le_one {d : ℕ} (c : Corner d) (p : Fin d → ℝ)
    (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) (y : Fin d → ℝ) :
    |indicatorCentered c p y| ≤ 1 := by
  unfold indicatorCentered
  rw [abs_le]
  constructor
  · have h1 := cornerCdf_le_one c p hp
    split_ifs <;> linarith
  · have h0 := cornerCdf_nonneg c p hp
    split_ifs <;> linarith

theorem measurable_indicatorCentered {d : ℕ} (c : Corner d) (p : Fin d → ℝ) :
    Measurable (indicatorCentered c p) := by
  unfold indicatorCentered
  have hset_eq : {a : Fin d → ℝ | cornerLe c a p}
      = Set.pi Set.univ (fun k => if c k then Set.Ici (p k) else Set.Iic (p k)) := by
    ext a
    unfold cornerLe
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h k
      have hk := h k
      by_cases hck : c k
      · simpa [hck, Set.mem_Ici] using hk
      · simpa [hck, Set.mem_Iic] using hk
    · intro h k
      have hk := h k
      by_cases hck : c k
      · simpa [hck, Set.mem_Ici] using hk
      · simpa [hck, Set.mem_Iic] using hk
  have hsetmeas : MeasurableSet {a : Fin d → ℝ | cornerLe c a p} := by
    rw [hset_eq]
    refine MeasurableSet.pi Set.countable_univ (fun k _ => ?_)
    split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic]
  have hindeq : (fun a : Fin d → ℝ => if cornerLe c a p then (1:ℝ) else 0)
      = Set.indicator {a | cornerLe c a p} (fun _ => (1:ℝ)) := by
    funext a; simp [Set.indicator_apply]
  have hindmeas : Measurable (fun a : Fin d → ℝ => if cornerLe c a p then (1:ℝ) else 0) := by
    rw [hindeq]; exact measurable_const.indicator hsetmeas
  exact hindmeas.sub measurable_const

/-- **Pairwise covariance bound under mixing.** For two (possibly different) sample
points `Y1 Y2 : Ω → Fin d → ℝ` measurable w.r.t. sub-σ-algebras of `Ω`, the covariance
of their centered corner-indicators is bounded by `4·α` where `α` is the mixing
coefficient between the two generating σ-algebras. This is `abs_cov_le_four_mul_alphaMixCoef`
(`CovarianceBound.lean`) instantiated at `C₁ = C₂ = 1` via `abs_indicatorCentered_le_one`. -/
theorem abs_cov_indicatorCentered_le_alphaMixCoef {d : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {mM mN : MeasurableSpace Ω} (hmM : mM ≤ m0) (hmN : mN ≤ m0)
    {Y1 Y2 : Ω → Fin d → ℝ}
    (hY1 : @Measurable Ω (Fin d → ℝ) mM _ Y1) (hY2 : @Measurable Ω (Fin d → ℝ) mN _ Y2)
    (c1 c2 : Corner d) (p1 p2 : Fin d → ℝ)
    (hp1 : ∀ k, p1 k ∈ Set.Icc (0:ℝ) 1) (hp2 : ∀ k, p2 k ∈ Set.Icc (0:ℝ) 1) :
    |(∫ ω, indicatorCentered c1 p1 (Y1 ω) * indicatorCentered c2 p2 (Y2 ω) ∂P)
        - (∫ ω, indicatorCentered c1 p1 (Y1 ω) ∂P) * (∫ ω, indicatorCentered c2 p2 (Y2 ω) ∂P)|
      ≤ 4 * @alphaMixCoef Ω m0 P mM mN := by
  have hbound : |(∫ ω, indicatorCentered c1 p1 (Y1 ω) * indicatorCentered c2 p2 (Y2 ω) ∂P)
        - (∫ ω, indicatorCentered c1 p1 (Y1 ω) ∂P) * (∫ ω, indicatorCentered c2 p2 (Y2 ω) ∂P)|
      ≤ 4 * (1:ℝ) * 1 * @alphaMixCoef Ω m0 P mM mN :=
    @abs_cov_le_four_mul_alphaMixCoef Ω m0 P _ mM mN hmM hmN
      _ _
      ((measurable_indicatorCentered c1 p1).comp hY1)
      ((measurable_indicatorCentered c2 p2).comp hY2)
      1 1
      (fun ω => abs_indicatorCentered_le_one c1 p1 hp1 (Y1 ω))
      (fun ω => abs_indicatorCentered_le_one c2 p2 hp2 (Y2 ω))
      (by norm_num) (by norm_num)
  linarith [hbound]

/-- The σ-algebra generated by a single sample `Y i` alone. -/
@[reducible] noncomputable def sampleSigma {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℕ → Ω → Fin d → ℝ) (i : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (Y i) inferInstance

theorem measurable_sampleSigma {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℕ → Ω → Fin d → ℝ) (i : ℕ) :
    Measurable[sampleSigma Y i] (Y i) :=
  measurable_iff_comap_le.mpr le_rfl

theorem sampleSigma_le {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    (Y : ℕ → Ω → Fin d → ℝ) (i : ℕ) (hYm : Measurable (Y i)) :
    sampleSigma Y i ≤ m0 :=
  measurable_iff_comap_le.mp hYm

/-- **Pairwise covariance bound for a mixing sample sequence.** For an α-mixing sequence
`Y : ℕ → Ω → Fin d → ℝ` (mixing coefficient between single-sample σ-algebras bounded by
`φ` of the index distance), the covariance of two centered corner-indicators at different
sample indices is bounded by `4·φ(|i-j|)`. -/
theorem abs_cov_indicatorCentered_le_phi {d : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    {φ : ℕ → ℝ}
    (hmix : ∀ i j : ℕ, i ≠ j →
      @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
        ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    (c1 c2 : Corner d) (p1 p2 : Fin d → ℝ)
    (hp1 : ∀ k, p1 k ∈ Set.Icc (0:ℝ) 1) (hp2 : ∀ k, p2 k ∈ Set.Icc (0:ℝ) 1)
    (i j : ℕ) (hij : i ≠ j) :
    |(∫ ω, indicatorCentered c1 p1 (Y i ω) * indicatorCentered c2 p2 (Y j ω) ∂P)
        - (∫ ω, indicatorCentered c1 p1 (Y i ω) ∂P) * (∫ ω, indicatorCentered c2 p2 (Y j ω) ∂P)|
      ≤ 4 * φ (((i:ℤ) - (j:ℤ)).natAbs) := by
  refine (abs_cov_indicatorCentered_le_alphaMixCoef
    (sampleSigma_le Y i (hYm i)) (sampleSigma_le Y j (hYm j))
    (measurable_sampleSigma Y i) (measurable_sampleSigma Y j) c1 c2 p1 p2 hp1 hp2).trans ?_
  gcongr
  exact hmix i j hij

/-- **The tail bound is summable**, given the standard `k·φ(k)` summability hypothesis this
project's mixing-CLT machinery already assumes (`tendsto_gaussian_of_lattice_mixing`,
`tendsto_gaussian_edf_c0_mixing`). -/
theorem summable_phi_shift {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k)) :
    Summable (fun k : ℕ => φ (k + 1)) := by
  have hshift : Summable (fun k : ℕ => ((k:ℝ) + 1) * φ (k + 1)) := by
    have heq : (fun k : ℕ => ((k:ℝ) + 1) * φ (k + 1))
        = (fun k : ℕ => (((k + 1 : ℕ):ℝ)) * φ (k + 1)) := by
      funext k; push_cast; ring
    rw [heq]
    exact (summable_nat_add_iff (f := fun k : ℕ => (k:ℝ) * φ k) 1).mpr hφsum
  apply Summable.of_nonneg_of_le (fun k => hφ0 (k+1)) (fun k => ?_) hshift
  have h1 : (1:ℝ) ≤ (k:ℝ) + 1 := by
    have := (Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ)); linarith
  nlinarith [hφ0 (k+1)]

/-- **The pairwise covariance sequence (fixed base index `i`, forward direction) is
summable.** The key summability fact for the long-run covariance matrix `Γ` a vector
mixing CLT would need — see the file docstring for what this does and does not close. -/
theorem summable_abs_cov_indicatorCentered {d : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (hmix : ∀ i j : ℕ, i ≠ j →
      @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
        ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    (c1 c2 : Corner d) (p1 p2 : Fin d → ℝ)
    (hp1 : ∀ k, p1 k ∈ Set.Icc (0:ℝ) 1) (hp2 : ∀ k, p2 k ∈ Set.Icc (0:ℝ) 1)
    (i : ℕ) :
    Summable (fun k : ℕ =>
      |(∫ ω, indicatorCentered c1 p1 (Y i ω) * indicatorCentered c2 p2 (Y (i + k + 1) ω) ∂P)
          - (∫ ω, indicatorCentered c1 p1 (Y i ω) ∂P)
            * (∫ ω, indicatorCentered c2 p2 (Y (i + k + 1) ω) ∂P)|) := by
  apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_)
    ((summable_phi_shift hφ0 hφsum).mul_left 4)
  have hne : i ≠ i + k + 1 := by omega
  have hdist : (((i:ℤ) - ((i + k + 1 : ℕ):ℤ)).natAbs) = k + 1 := by
    push_cast; omega
  have := abs_cov_indicatorCentered_le_phi Y hYm hmix c1 c2 p1 p2 hp1 hp2 i (i+k+1) hne
  rwa [hdist] at this

end SteinGate
