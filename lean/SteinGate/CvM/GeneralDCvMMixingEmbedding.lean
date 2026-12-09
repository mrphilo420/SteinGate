/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Mixing generalization, base corner, single point, via the lattice embedding (paper #11, Part N — candidate)

**Status: DRAFT / candidate for `/mathematical-prover`, not yet proved.** This file is the
concrete first Lean target for the "finite-range-mixing generalization to `ℤ^d`" hypothesis
(`evidence_map.md`'s remaining-open list), scoped down from the full generalization to
exactly Part J's shape (scalar, base corner, single evaluation point) but with the iid
sample sequence `X` replaced by an α-mixing one.

**Route (found via `/deep-research`, 2026-07-17).** Rather than re-deriving Bolthausen's
(1982) Stein-defect bound from scratch, this reuses `lean/SteinGate/LatticeCLT.lean`'s
`tendsto_gaussian_of_lattice_mixing` — the exact spatial-mixing CLT already proved (part of
this project's own paper #1–#7 chain) — via a **degenerate embedding**: a 1-D sequence
`Y : ℕ → Ω → (Fin d → ℝ)` of (possibly mixing) samples is embedded as a field
`X : ℤ × ℤ → Ω → ℝ` supported on the single line `{(k,0) : k ∈ ℕ}`, `X (k,0) := ind(Y k) −
F(pt)`, `X` elsewhere `:= 0`. Since `SteinGate.fieldSigma X P` for `P` restricted to the
line collapses definitionally to `fieldSigma Y P'` (`P'` the first-coordinate image of `P`),
and `distInf (p,0) (q,0) = |p − q|` (the ℓ∞ lattice distance degenerates to ordinary
distance on the horizontal axis), the general theorem's α-mixing hypothesis restricted to
subsets of the line is *exactly* the standard 1-D α-mixing condition on `Y` — no new mixing
theory needs to be built, only the embedding's bookkeeping (measurability/boundedness/
centering transfer, and confirming the σ-algebra identification).

**What remains genuinely open even after this file closes.** (a) The variance normalizer
`σ n` and block sequence `m n` are still taken as *hypotheses* here (matching how this
project's own `BoundedFunctoriality.lean` treats them for its own corollaries) — a
follow-up would need to supply concrete `σ`/`m` sequences and verify the rate conditions
`hr1a`–`hr3` for a specific mixing-rate assumption on `Y`, not just accept them abstractly.
(b) This is the *scalar* base-corner case only; generalizing to Part K/L's vector/
all-corners shape under mixing is a further step, likely via the same embedding trick
applied per-direction (mirroring how Part J → Part K generalized in the iid case). -/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.GeneralDCvMGaussianLimit
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.Mixing

open MeasureTheory ProbabilityTheory Filter Topology SteinGate

namespace SteinGate

/-- Measurability of the corner-`c` sample-side indicator (local copy of the fact proved
    in `GeneralDCvMGaussianLimitVector.lean`, `private` there so duplicated here). -/
private lemma cornerLe_indicator_measurable {d : ℕ} (c : Corner d) (pt : Fin d → ℝ) :
    Measurable (fun a : Fin d → ℝ => if cornerLe c a pt then (1:ℝ) else 0) := by
  have hset_eq : {a : Fin d → ℝ | cornerLe c a pt}
      = Set.pi Set.univ (fun k => if c k then Set.Ici (pt k) else Set.Iic (pt k)) := by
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
  have hsetmeas : MeasurableSet {a : Fin d → ℝ | cornerLe c a pt} := by
    rw [hset_eq]
    refine MeasurableSet.pi Set.countable_univ (fun k _ => ?_)
    split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic]
  have hindeq : (fun a : Fin d → ℝ => if cornerLe c a pt then (1:ℝ) else 0)
      = Set.indicator {a | cornerLe c a pt} (fun _ => (1:ℝ)) := by
    funext a; simp [Set.indicator_apply]
  rw [hindeq]
  exact measurable_const.indicator hsetmeas

private lemma unitCube_restrict_eq_pi_embed (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- `E[𝟙{cornerLe (c0 d) s pt}] = cornerCdf (c0 d) pt` (local copy of Part J's
    `mean_indicator_c0`, `private` there so duplicated here). -/
private lemma mean_indicator_c0_embed {d : ℕ} (pt : Fin d → ℝ)
    (hpt : ∀ k, pt k ∈ Set.Icc (0:ℝ) 1) :
    ∫ s in unitCube d, (if cornerLe (c0 d) s pt then (1:ℝ) else 0) = cornerCdf (c0 d) pt := by
  have hrw : ∀ s : Fin d → ℝ, (if cornerLe (c0 d) s pt then (1:ℝ) else 0)
      = ∏ k : Fin d, (if s k ≤ pt k then (1:ℝ) else 0) := by
    intro s
    by_cases h : cornerLe (c0 d) s pt
    · rw [ite_eq_left h]
      have h' : ∀ k, s k ≤ pt k := by
        intro k; have := h k; unfold c0 at this; simpa using this
      symm
      exact Finset.prod_eq_one (fun k _ => ite_eq_left (h' k))
    · rw [ite_eq_right h]
      have h' : ¬ ∀ k, s k ≤ pt k := fun hc => h (fun k => by unfold c0; simpa using hc k)
      obtain ⟨k0, hk0⟩ := not_forall.mp h'
      exact (Finset.prod_eq_zero (Finset.mem_univ k0) (ite_eq_right hk0)).symm
  simp_rw [hrw]
  show ∫ s, (∏ k : Fin d, (if s k ≤ pt k then (1:ℝ) else 0))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi_embed]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ => if t ≤ pt k then (1:ℝ) else 0)]
  unfold cornerCdf c0
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨hk0, hk1⟩ := hpt k
  simp only [Bool.false_eq_true, ite_false]
  have hind : (fun t => (if t ≤ pt k then (1:ℝ) else 0))
      = (Set.Iic (pt k)).indicator (fun _ => (1:ℝ)) := by
    funext t; simp [Set.indicator_apply, Set.mem_Iic]
  rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iic]
  have hset : Set.Icc (0:ℝ) 1 ∩ Set.Iic (pt k) = Set.Icc 0 (pt k) := by
    ext t
    constructor
    · rintro ⟨⟨h0, _⟩, hta⟩; exact ⟨h0, hta⟩
    · rintro ⟨h0, hta⟩; exact ⟨⟨h0, hta.trans hk1⟩, hta⟩
  rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hk0]
  ring

/-- The degenerate lattice embedding of a 1-D sample sequence `Y` (centered base-corner
    indicator at `pt`) onto the line `{(k,0) : k ∈ ℕ} ⊆ ℤ × ℤ`. -/
noncomputable def lineEmbed {d : ℕ} (Y : ℕ → Ω → Fin d → ℝ) (pt : Fin d → ℝ)
    (a : ℤ × ℤ) (ω : Ω) : ℝ :=
  if _h : a.2 = 0 ∧ 0 ≤ a.1 then
    (if cornerLe (c0 d) (Y a.1.toNat ω) pt then (1:ℝ) else 0) - cornerCdf (c0 d) pt
  else 0

/-- **Mixing generalization, base corner, single point (candidate target for
    `/mathematical-prover`).** For a (possibly α-mixing, not necessarily iid)
    `Uniform([0,1]^d)`-marginal sample sequence `Y`, the normalized base-corner empirical
    process at a fixed point `pt` converges in distribution to `N(0,1)`, given a summable
    mixing-rate bound `φ` on `Y`'s own 1-D α-mixing coefficients and the same variance/block
    rate hypotheses `tendsto_gaussian_of_lattice_mixing` already requires. Reduces to Part
    J's `tendstoInDistribution_edf_c0` in the degenerate case `φ ≡ 0` (independence). -/
theorem tendsto_gaussian_edf_c0_mixing
    {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    (hYlaw : ∀ k, HasLaw (Y k) ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) P)
    (pt : Fin d → ℝ) (hpt : ∀ k, pt k ∈ Set.Icc (0:ℝ) 1)
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    (hmix : ∀ (k : ℕ) (S T : Set ℕ),
      (∀ s ∈ S, ∀ t ∈ T, k ≤ (s : ℤ) - t ∨ k ≤ (t : ℤ) - s) →
      @alphaMixCoef Ω m0 P (fieldSigma (fun (j : ℕ) ω => lineEmbed Y pt ((j : ℤ), 0) ω) S)
        (fieldSigma (fun (j : ℕ) ω => lineEmbed Y pt ((j : ℤ), 0) ω) T) ≤ φ k)
    (F : ℕ → Finset (ℤ × ℤ))
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, lineEmbed Y pt a ω) ^ 2 ∂P = σ n ^ 2)
    (m : ℕ → ℕ)
    (hr3 : Tendsto (fun n => ((F n).card : ℝ) * φ (m n + 1) / σ n) atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 3) atTop (𝓝 0))
    (hr1a : Tendsto (fun n => ((F n).card : ℝ) * tailT φ (m n) / σ n ^ 2) atTop (𝓝 0))
    (hr1b : Tendsto (fun n => ((F n).card : ℝ)
        * ((2 * m n + 1) ^ 2 / σ n ^ 2) ^ 2
        * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n))) atTop (𝓝 0))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ)
      = P.map (fun ω => ∑ a ∈ F n, lineEmbed Y pt a ω / σ n)) :
    Tendsto ν atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  set line : Set (ℤ × ℤ) := {a | a.2 = 0 ∧ 0 ≤ a.1} with hlinedef
  have hindmeas : ∀ k, Measurable (fun ω => if cornerLe (c0 d) (Y k ω) pt then (1:ℝ) else 0) :=
    fun k => (cornerLe_indicator_measurable (c0 d) pt).comp (hYm k)
  have hmeanind : ∀ k, ∫ ω, (if cornerLe (c0 d) (Y k ω) pt then (1:ℝ) else 0) ∂P
      = cornerCdf (c0 d) pt := by
    intro k
    have h : ∫ ω, (if cornerLe (c0 d) (Y k ω) pt then (1:ℝ) else 0) ∂P
        = ∫ a in unitCube d, (if cornerLe (c0 d) a pt then (1:ℝ) else 0) :=
      (hYlaw k).integral_comp (f := fun a => if cornerLe (c0 d) a pt then (1:ℝ) else 0)
        (cornerLe_indicator_measurable (c0 d) pt).aestronglyMeasurable
    rw [h]
    exact mean_indicator_c0_embed pt hpt
  have hcdfmem : cornerCdf (c0 d) pt ∈ Set.Icc (0:ℝ) 1 := by
    unfold cornerCdf c0
    constructor
    · apply Finset.prod_nonneg
      intro k _
      simp only [Bool.false_eq_true, ite_false]
      exact (hpt k).1
    · apply Finset.prod_le_one₀
      · intro k _
        simp only [Bool.false_eq_true, ite_false]
        exact (hpt k).1
      · intro k _
        simp only [Bool.false_eq_true, ite_false]
        exact (hpt k).2
  have hXm : ∀ a, Measurable (lineEmbed Y pt a) := by
    intro a
    unfold lineEmbed
    split_ifs with h
    · exact (hindmeas a.1.toNat).sub measurable_const
    · exact measurable_const
  have hindbdd : ∀ k ω, (if cornerLe (c0 d) (Y k ω) pt then (1:ℝ) else 0) = 0
      ∨ (if cornerLe (c0 d) (Y k ω) pt then (1:ℝ) else 0) = 1 := by
    intro k ω; split_ifs <;> simp
  have hXb : ∀ a ω, |lineEmbed Y pt a ω| ≤ 1 := by
    intro a ω
    unfold lineEmbed
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hcdfmem.1, hcdfmem.2]
  have hindint : ∀ k, Integrable (fun ω => if cornerLe (c0 d) (Y k ω) pt then (1:ℝ) else 0) P :=
    fun k => (MemLp.of_bound (hindmeas k).aestronglyMeasurable 1
      (by filter_upwards with ω; rcases hindbdd k ω with h1 | h1 <;> simp [h1])).integrable one_le_two
  have hXc : ∀ a, ∫ ω, lineEmbed Y pt a ω ∂P = 0 := by
    intro a
    unfold lineEmbed
    split_ifs with h
    · rw [integral_sub (hindint a.1.toNat) (integrable_const _)]
      rw [hmeanind a.1.toNat, integral_const]
      simp
    · simp
  have hfs_eq : ∀ (A : Set (ℤ × ℤ)), fieldSigma (lineEmbed Y pt) A
      = fieldSigma (fun (j : ℕ) ω => lineEmbed Y pt ((j : ℤ), 0) ω)
          {j : ℕ | ((j : ℤ), (0:ℤ)) ∈ A} := by
    intro A
    unfold fieldSigma
    apply le_antisymm
    · apply iSup₂_le
      intro a haA
      by_cases hline : a.2 = 0 ∧ 0 ≤ a.1
      · have ha_eq : a = ((a.1.toNat : ℤ), 0) := by
          obtain ⟨h2, h1⟩ := hline
          exact Prod.ext (by simp [Int.toNat_of_nonneg h1]) (by simp [h2])
        have hmem : a.1.toNat ∈ {j : ℕ | ((j : ℤ), (0:ℤ)) ∈ A} := by
          simp only [Set.mem_ofPred_eq]; rw [← ha_eq]; exact haA
        calc MeasurableSpace.comap (lineEmbed Y pt a) inferInstance
            = MeasurableSpace.comap
                (fun ω => lineEmbed Y pt ((a.1.toNat : ℤ), 0) ω) inferInstance := by rw [← ha_eq]
          _ ≤ _ := le_iSup₂ (f := fun (j : ℕ) (_ : j ∈ {j : ℕ | ((j:ℤ),(0:ℤ)) ∈ A}) =>
                MeasurableSpace.comap (fun ω => lineEmbed Y pt ((j : ℤ), 0) ω) inferInstance)
              a.1.toNat hmem
      · have hz : lineEmbed Y pt a = fun _ => (0:ℝ) := by
          funext ω; unfold lineEmbed; rw [dite_eq_right hline]
        rw [hz, MeasurableSpace.comap_const]
        exact bot_le
    · apply iSup₂_le
      intro j hj
      exact le_iSup₂ (f := fun (a : ℤ × ℤ) (_ : a ∈ A) =>
          MeasurableSpace.comap (lineEmbed Y pt a) inferInstance) ((j : ℤ), 0) hj
  have hmix' : ∀ (k : ℕ) (A B : Set (ℤ × ℤ)),
      (∀ p ∈ A, ∀ q ∈ B, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 P (fieldSigma (lineEmbed Y pt) A) (fieldSigma (lineEmbed Y pt) B)
        ≤ φ k := by
    intro k A B hsep
    rw [hfs_eq A, hfs_eq B]
    apply hmix k {j : ℕ | ((j : ℤ), (0:ℤ)) ∈ A} {j : ℕ | ((j : ℤ), (0:ℤ)) ∈ B}
    intro s hs t ht
    have hd := hsep ((s : ℤ), 0) hs ((t : ℤ), 0) ht
    unfold distInf at hd
    simp only [sub_self, Int.natAbs_zero, max_eq_left (Nat.zero_le _)] at hd
    omega
  exact tendsto_gaussian_of_lattice_mixing (X := lineEmbed Y pt) (C := 1)
    (by norm_num) hXm hXb hXc hφ0 hφsum hmix' F σ hσ hvar m hr3 hr2 hr1a hr1b ν hν

end SteinGate
