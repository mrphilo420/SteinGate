/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# TB-L2: The independent / i.i.d. instance on `ℤ²` for the localised blocking CLT

**Main result.** *A bounded, centred, independent field on `ℤ²` with one-site second moments
`≥ c > 0` satisfies the central limit theorem along any windows `F n` with `|F n| → ∞`; the
hypotheses of `LocalisedBlocking.lean` hold with `m n = 0`, `γ = ψ = ε₁ = 0`, and all five rate
conditions reduce to `|F n| → ∞`. The product field `g (ω a)` on `(ℤ² → ℝ, ρ^{⊗ℤ²})`
(`Measure.infinitePi`) is an instance, and a hypothesis-free statement for Rademacher
marginals on the boxes `[-n,n]²` is proved.*

This is a satisfiability check of the hypothesis package (the library previously had only the
finite-grid i.i.d. instance `ExpDecayIID`). The conclusion is the classical CLT for i.i.d.
variables, which Mathlib also contains in dimension one (`Mathlib/Probability/CentralLimitTheorem.lean`).

**Roadmap.**
- ✔ `alphaMixCoef_eq_zero_of_disjoint` — independence gives `α = 0` for disjoint site sets.
- ✔ `integral_mul_eq_zero_of_indep`, `mem_nearSet_zero`, `not_mem_farSet_self`,
  `distInf_le_of_mem_nearSet` — bookkeeping.
- ✔ `block_mixing_zero_of_independent`, `pair_mixing_zero_of_independent` — the block and the
  two-site mixing hypotheses hold with `ψ = 0` at every radius `m`.
- ✔ `tendsto_gaussian_of_independent` — the CLT for independent bounded fields.
- ✔ `tendsto_gaussian_iid_Z2` — the product-measure instance.
- ✔ `tendsto_gaussian_iid_boxes_rademacher`, `radBoxLaw`, `iid_rademacher_boxes_clt` — the
  explicit hypothesis-free instance.
- ✗ Dependent instances (Gaussian fields with spectral gap, finite-range factors): by hand in
  the Track B note only.
-/
import Mathlib
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.LocalisedBlocking
import SteinGate.RioMixingCovariance.ExpDecayIID

open MeasureTheory ProbabilityTheory Filter Topology

namespace SteinGate

section Independent

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Independence of the coordinates gives `α = 0` between the σ-algebras of disjoint site sets. -/
lemma alphaMixCoef_eq_zero_of_disjoint {X : ℤ × ℤ → Ω → ℝ} (hXm : ∀ a, Measurable (X a))
    (hind : iIndepFun X μ) {P Q : Set (ℤ × ℤ)} (hPQ : Disjoint P Q) :
    @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) = 0 := by
  have h_le : ∀ i, MeasurableSpace.comap (X i) inferInstance ≤ m0 :=
    fun i => (hXm i).comap_le
  have h_indep : iIndep (fun i => MeasurableSpace.comap (X i) inferInstance) μ :=
    (iIndepFun_iff_iIndep (fun _ => inferInstance) X μ).mp hind
  exact SteinGate.alphaMixCoef_eq_zero_of_indep (indep_iSup_of_disjoint h_le h_indep hPQ)

omit [IsProbabilityMeasure μ] in
/-- Distinct sites of a centred independent field are uncorrelated. -/
lemma integral_mul_eq_zero_of_indep {X : ℤ × ℤ → Ω → ℝ} (hXm : ∀ a, Measurable (X a))
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0) (hind : iIndepFun X μ) {a b : ℤ × ℤ} (hab : a ≠ b) :
    ∫ ω, X a ω * X b ω ∂μ = 0 := by
  have h := (hind.indepFun hab).integral_mul_eq_mul_integral
    (hXm a).aestronglyMeasurable (hXm b).aestronglyMeasurable
  have h' : ∫ ω, X a ω * X b ω ∂μ = (∫ ω, X a ω ∂μ) * ∫ ω, X b ω ∂μ := h
  rw [h', hXc a, zero_mul]

/-- With `m = 0`, a site belongs to its own near set only through itself. -/
lemma mem_nearSet_zero {F : Finset (ℤ × ℤ)} {a x : ℤ × ℤ} (h : x ∈ nearSet F 0 a) :
    x = a := by
  unfold nearSet at h
  rw [Finset.mem_filter] at h
  by_contra hne
  exact h.2 (by simpa using one_le_distInf_of_ne (Ne.symm hne))

lemma not_mem_farSet_self (F : Finset (ℤ × ℤ)) (mrad : ℕ) (a : ℤ × ℤ) :
    a ∉ farSet F mrad a := by
  unfold farSet
  rw [Finset.mem_filter, distInf_self]
  omega

lemma distInf_le_of_mem_nearSet {F : Finset (ℤ × ℤ)} {mrad : ℕ} {c d : ℤ × ℤ}
    (hd : d ∈ nearSet F mrad c) : distInf c d ≤ mrad := by
  unfold nearSet at hd
  rw [Finset.mem_filter] at hd
  omega

/-- For an independent field the block-versus-block hypothesis of Lemma 3.4 holds with `ψ = 0`,
at every radius. -/
lemma block_mixing_zero_of_independent {X : ℤ × ℤ → Ω → ℝ} (hXm : ∀ a, Measurable (X a))
    (hind : iIndepFun X μ) (F : Finset (ℤ × ℤ)) (mrad : ℕ) :
    ∀ a ∈ F, ∀ b ∈ F, 3 * mrad + 1 + 1 ≤ distInf a b →
      @alphaMixCoef Ω m0 μ (fieldSigma X ↑(nearSet F mrad a))
        (fieldSigma X ↑(nearSet F mrad b)) ≤ 0 := by
  intro a _ b _ hd
  have hdisj : Disjoint (↑(nearSet F mrad a) : Set (ℤ × ℤ)) ↑(nearSet F mrad b) := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    have h1 := distInf_le_of_mem_nearSet (Finset.mem_coe.mp hxa)
    have h2 := distInf_le_of_mem_nearSet (Finset.mem_coe.mp hxb)
    have h3 := distInf_triangle a x b
    have h4 := distInf_symm b x
    omega
  rw [alphaMixCoef_eq_zero_of_disjoint hXm hind hdisj]

/-- For an independent field the two-site hypothesis of Lemma 3.5 holds with `ψ = 0`,
at every radius. -/
lemma pair_mixing_zero_of_independent {X : ℤ × ℤ → Ω → ℝ} (hXm : ∀ a, Measurable (X a))
    (hind : iIndepFun X μ) (F : Finset (ℤ × ℤ)) (mrad : ℕ) :
    ∀ a ∈ F, ∀ b ∈ nearSet F mrad a, ∀ a' ∈ F, ∀ b' ∈ nearSet F mrad a',
      3 * mrad + 1 + 1 ≤ distInf a a' →
      @alphaMixCoef Ω m0 μ (fieldSigma X {a, b}) (fieldSigma X {a', b'}) ≤ 0 := by
  intro a _ b hb a' _ b' hb' hd
  have key : ∀ (c d : ℤ × ℤ), d ∈ nearSet F mrad c →
      ∀ x ∈ ({c, d} : Set (ℤ × ℤ)), distInf c x ≤ mrad := by
    intro c d hcd x hx
    rcases hx with rfl | hx
    · rw [distInf_self]; exact Nat.zero_le _
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact distInf_le_of_mem_nearSet hcd
  have hdisj : Disjoint ({a, b} : Set (ℤ × ℤ)) {a', b'} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 := key a b hb x hx
    have h2 := key a' b' hb' x hx'
    have h3 := distInf_triangle a x a'
    have h4 := distInf_symm a' x
    omega
  rw [alphaMixCoef_eq_zero_of_disjoint hXm hind hdisj]

/-- **The independent instance.** Bounded, centred, independent field on ℤ² with
`E X_a² ≥ c > 0`, windows `F n` with `|F n| → ∞`: normalised block sums are asymptotically
`N(0,1)`. -/
theorem tendsto_gaussian_of_independent
    (X : ℤ × ℤ → Ω → ℝ) {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0) (hind : iIndepFun X μ)
    (hnd : ∀ a, c ≤ ∫ ω, X a ω ^ 2 ∂μ)
    (F : ℕ → Finset (ℤ × ℤ)) (hFne : ∀ n, (F n).Nonempty)
    (hF : Tendsto (fun n => ((F n).card : ℝ)) atTop atTop)
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) = μ.map (fun ω => ∑ a ∈ F n, X a ω /
      Real.sqrt (∑ a ∈ F n, ∫ ω', X a ω' ^ 2 ∂μ))) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  set s : ℕ → ℝ := fun n => ∑ a ∈ F n, ∫ ω', X a ω' ^ 2 ∂μ with hs
  have hcard_pos : ∀ n, (0 : ℝ) < (F n).card := fun n => by
    exact_mod_cast Finset.card_pos.mpr (hFne n)
  have hs_ge : ∀ n, c * (F n).card ≤ s n := fun n => by
    simp only [hs]
    calc c * ((F n).card : ℝ) = ∑ _a ∈ F n, c := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun a _ => hnd a
  have hs_pos : ∀ n, 0 < s n := fun n =>
    lt_of_lt_of_le (mul_pos hc (hcard_pos n)) (hs_ge n)
  have hσ : ∀ n, 0 < Real.sqrt (s n) := fun n => Real.sqrt_pos.mpr (hs_pos n)
  have hσsq : ∀ n, Real.sqrt (s n) ^ 2 = s n := fun n => Real.sq_sqrt (hs_pos n).le
  -- variance of the window sum
  have hvar : ∀ n, ∫ ω, (∑ a ∈ F n, X a ω) ^ 2 ∂μ = Real.sqrt (s n) ^ 2 := by
    intro n
    rw [hσsq n, integral_sq_sum_eq (μ := μ) (F n) X hXm (Cb := fun _ => C) hXb]
    simp only [hs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · congr 1; ext ω; ring
    · intro b _ hba
      exact integral_mul_eq_zero_of_indep hXm hXc hind (Ne.symm hba)
    · intro ha; exact absurd ‹a ∈ F n› ha
  -- growth of `s n` and of `σ n`
  have hs_top : Tendsto s atTop atTop :=
    tendsto_atTop_mono hs_ge (hF.const_mul_atTop hc)
  have hσ_top : Tendsto (fun n => Real.sqrt (s n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hs_top
  have hdiv : ∀ n, ((F n).card : ℝ) / s n ≤ 1 / c := fun n => by
    rw [div_le_iff₀ (hs_pos n)]
    calc ((F n).card : ℝ) = (1 / c) * (c * (F n).card) := by field_simp
      _ ≤ (1 / c) * s n := mul_le_mul_of_nonneg_left (hs_ge n) (by positivity)
  have hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) ^ 2
      / Real.sqrt (s n) ^ 3) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => (1 / c) * (Real.sqrt (s n))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hσ_top).const_mul (1 / c)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
    · have := hσ n; positivity
    · have h1 : ((F n).card : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) ^ 2 / Real.sqrt (s n) ^ 3
          = (((F n).card : ℝ) / Real.sqrt (s n) ^ 2) * (Real.sqrt (s n))⁻¹ := by
        have := (hσ n).ne'
        simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one]
        field_simp
      rw [h1, hσsq n]
      exact mul_le_mul_of_nonneg_right (hdiv n) (inv_nonneg.mpr (hσ n).le)
  have hr3 : Tendsto (fun n => ((F n).card : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) ^ 4
      / Real.sqrt (s n) ^ 4) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => (1 / c) * (s n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hs_top).const_mul (1 / c)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
    · have := hσ n; positivity
    · have h1 : ((F n).card : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) ^ 4 / Real.sqrt (s n) ^ 4
          = (((F n).card : ℝ) / s n) * (s n)⁻¹ := by
        have h4 : Real.sqrt (s n) ^ 4 = s n ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hσsq n]
        have := (hs_pos n).ne'
        simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one]
        rw [h4]
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hdiv n) (inv_nonneg.mpr (hs_pos n).le)
  refine tendsto_gaussian_of_lattice_localised (X := X) (μ := μ) (C := C) hC0 hXm hXb hXc
    (γ := fun _ => 0) (fun _ => le_refl 0) (by simp)
    (fun a b hab => by
      rw [integral_mul_eq_zero_of_indep hXm hXc hind hab]; simp)
    F (fun n => Real.sqrt (s n)) hσ hvar (fun _ => 0)
    (ψ := fun _ _ => 0) (fun _ _ => le_refl 0) (fun _ => by simp)
    (ε₁ := fun _ => 0) ?_ ?_ ?_ hr2 hr3 ?_ ?_ ν hν
  · -- far sets
    intro n a _
    rw [alphaMixCoef_eq_zero_of_disjoint hXm hind
      (Set.disjoint_singleton_left.mpr (by simpa using not_mem_farSet_self (F n) 0 a))]
  · -- near sets of far-apart sites are disjoint
    intro n a _ b _ hab
    have hd : Disjoint (↑(nearSet (F n) 0 a) : Set (ℤ × ℤ)) ↑(nearSet (F n) 0 b) := by
      rw [Set.disjoint_left]
      intro x hxa hxb
      have h1 := mem_nearSet_zero (Finset.mem_coe.mp hxa)
      have h2 := mem_nearSet_zero (Finset.mem_coe.mp hxb)
      subst h1; subst h2
      rw [distInf_self] at hab
      omega
    show @alphaMixCoef Ω m0 μ _ _ ≤ 0
    rw [alphaMixCoef_eq_zero_of_disjoint hXm hind hd]
  · -- r1
    simp
  · simp [tailT]
  · simp [tailT]

end Independent

section IidConcrete

/-- **The concrete i.i.d. instance.** On `(ℤ × ℤ → ℝ, ⊗_{a ∈ ℤ²} ρ)` the field `X_a(ω) = g (ω a)`
with `g` bounded measurable, `∫ g dρ = 0 < ∫ g² dρ` satisfies the CLT along any windows with
`|F n| → ∞`; the normalisation is the exact `√(|F n| · Var g)`. -/
theorem tendsto_gaussian_iid_Z2 (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hgb : ∀ x, |g x| ≤ C)
    (hg0 : ∫ x, g x ∂ρ = 0) (hgv : 0 < ∫ x, g x ^ 2 ∂ρ)
    (F : ℕ → Finset (ℤ × ℤ)) (hFne : ∀ n, (F n).Nonempty)
    (hF : Tendsto (fun n => ((F n).card : ℝ)) atTop atTop)
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ)
      = (Measure.infinitePi (fun _ : ℤ × ℤ => ρ)).map
          (fun ω => ∑ a ∈ F n, g (ω a) / Real.sqrt ((F n).card * ∫ x, g x ^ 2 ∂ρ))) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have hmap : ∀ (a : ℤ × ℤ) (f : ℝ → ℝ), Measurable f →
      ∫ ω, f (ω a) ∂(Measure.infinitePi (fun _ : ℤ × ℤ => ρ)) = ∫ x, f x ∂ρ := by
    intro a f hf
    have h1 := integral_map (μ := Measure.infinitePi (fun _ : ℤ × ℤ => ρ))
      (measurable_pi_apply a).aemeasurable (f := f) hf.aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at h1
    exact h1.symm
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgb 0)
  have hsum : ∀ n, (∑ a ∈ F n, ∫ ω', g (ω' a) ^ 2
      ∂(Measure.infinitePi (fun _ : ℤ × ℤ => ρ))) = (F n).card * ∫ x, g x ^ 2 ∂ρ := by
    intro n
    rw [Finset.sum_congr rfl (fun a _ => hmap a (fun x => g x ^ 2) (hg.pow_const 2)),
      Finset.sum_const, nsmul_eq_mul]
  refine tendsto_gaussian_of_independent
    (μ := Measure.infinitePi (fun _ : ℤ × ℤ => ρ)) (X := fun a ω => g (ω a))
    hC0 hgv (fun a => hg.comp (measurable_pi_apply a)) (fun a ω => hgb _)
    (fun a => ?_) ?_ (fun a => ?_) F hFne hF ν (fun n => ?_)
  · rw [hmap a g hg, hg0]
  · exact iIndepFun_infinitePi (P := fun _ : ℤ × ℤ => ρ) (X := fun _ x => g x) (fun _ => hg)
  · exact (hmap a (fun x => g x ^ 2) (hg.pow_const 2)).ge
  · rw [hν n, hsum n]

/-- The Rademacher law `½ δ₁ + ½ δ₋₁` on `ℝ`. -/
noncomputable def rademacher : Measure ℝ := (2⁻¹ : ENNReal) • (Measure.dirac 1 + Measure.dirac (-1))

instance : IsProbabilityMeasure rademacher := ⟨by
  simp only [rademacher, Measure.smul_apply, Measure.add_apply, MeasureTheory.measure_univ,
    smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- Clamp to `[-1, 1]`. -/
noncomputable def clampUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

@[fun_prop]
lemma measurable_clampUnit : Measurable clampUnit :=
  measurable_const.max (measurable_const.min measurable_id)

lemma clampUnit_abs_le (x : ℝ) : |clampUnit x| ≤ 1 := by
  unfold clampUnit
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma integral_rademacher (f : ℝ → ℝ) : ∫ x, f x ∂rademacher = (f 1 + f (-1)) / 2 := by
  unfold rademacher
  rw [integral_smul_measure,
    integral_add_measure (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top),
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

lemma integral_clampUnit_rademacher : ∫ x, clampUnit x ∂rademacher = 0 := by
  rw [integral_rademacher]; norm_num [clampUnit]

lemma integral_clampUnit_sq_rademacher : ∫ x, clampUnit x ^ 2 ∂rademacher = 1 := by
  rw [integral_rademacher]; norm_num [clampUnit]

lemma card_box_tendsto_atTop :
    Tendsto (fun n : ℕ => (((box (0, 0) n).card : ℕ) : ℝ)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (2 * n + 1) ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; nlinarith) tendsto_id
  refine (tendsto_natCast_atTop_atTop.comp h).congr fun n => ?_
  simp [card_box]

/-- **Explicit instance.** Rademacher marginals (clamped), windows `[-n, n]²`,
normalisation `2n + 1 = √|F_n|`. -/
theorem tendsto_gaussian_iid_boxes_rademacher (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ)
      = (Measure.infinitePi (fun _ : ℤ × ℤ => rademacher)).map
          (fun ω => ∑ a ∈ box (0, 0) n, clampUnit (ω a) / (2 * (n : ℝ) + 1))) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have hsqrt : ∀ n : ℕ, Real.sqrt (((box (0, 0) n).card : ℝ) * ∫ x, clampUnit x ^ 2 ∂rademacher)
      = 2 * (n : ℝ) + 1 := by
    intro n
    rw [integral_clampUnit_sq_rademacher, card_box, mul_one]
    push_cast
    exact Real.sqrt_sq (by positivity)
  refine tendsto_gaussian_iid_Z2 rademacher measurable_clampUnit clampUnit_abs_le
    integral_clampUnit_rademacher (by rw [integral_clampUnit_sq_rademacher]; norm_num)
    (fun n => box (0, 0) n)
    (fun n => ⟨(0, 0), mem_box.mpr (by rw [distInf_self]; exact Nat.zero_le _)⟩)
    card_box_tendsto_atTop ν (fun n => ?_)
  rw [hν n, hsqrt n]

/-- The law of `S_n = (2n+1)⁻¹ Σ_{a ∈ [-n,n]²} clampUnit(ω a)` under `⊗_{ℤ²} Rademacher`,
as a probability measure on `ℝ`. -/
noncomputable def radBoxLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(Measure.infinitePi (fun _ : ℤ × ℤ => rademacher)).map
    (fun ω => ∑ a ∈ box (0, 0) n, clampUnit (ω a) / (2 * (n : ℝ) + 1)),
    (Measure.isProbabilityMeasure_map_iff (by
      have h : Measurable (fun ω : ℤ × ℤ → ℝ =>
          ∑ a ∈ box (0, 0) n, clampUnit (ω a) / (2 * (n : ℝ) + 1)) := by
        refine Finset.induction_on (box (0, 0) n)
          (motive := fun s => Measurable (fun ω : ℤ × ℤ → ℝ =>
            ∑ a ∈ s, clampUnit (ω a) / (2 * (n : ℝ) + 1))) ?_ ?_
        · exact measurable_const
        · intro a s ha ih
          simp only [Finset.sum_insert ha]
          exact Measurable.add
            ((measurable_clampUnit.comp (measurable_pi_apply a)).div_const (2 * (n : ℝ) + 1)) ih
      exact h.aemeasurable)).mpr inferInstance⟩

/-- **Closed statement (no hypotheses).** `radBoxLaw n → N(0,1)` weakly. -/
theorem iid_rademacher_boxes_clt :
    Tendsto radBoxLaw atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_gaussian_iid_boxes_rademacher _ (fun _ => rfl)

end IidConcrete

end SteinGate
