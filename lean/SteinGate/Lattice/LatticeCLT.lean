/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M2c (lattice layer): ℤ² geometry and the L²→L¹ bridge

Lean 4 artifact for the paper
"A spatial Cramér–von Mises test for independence of random fields".

Counting infrastructure for the unconditional lattice CLT (the
instantiation of `tendsto_gaussian_of_blocking` on `ℤ²`):

* `distInf` — the ℓ∞ (Chebyshev) distance on `ℤ²`, the natural metric
  for box-shaped neighborhoods;
* `card_ball_le` — `#{b ∈ F : d(a,b) ≤ m} ≤ (2m+1)²`;
* `card_sphere_le` — `#{b ∈ F : d(a,b) = k} ≤ 8k` for `k ≥ 1`
  (the discrete annulus bound, Bolthausen's counting step);
* `sum_dist_far_le` — the distance-grouped tail bound
  `Σ_{b ∈ F, d(a,b) ≥ m+1} φ(d(a,b)) ≤ 8·Σ'_{k ≥ m+1} k·φ(k)`
  for nonnegative `φ` with summable `k·φ(k)`;
* `tendsto_integral_abs_of_sq` — on a probability space, if
  `E[Z_n²] → 0` then `E|Z_n| → 0` (the elementary ε-trick replacing
  the L¹ ≤ L² embedding) — the bridge from the variance computation
  to the `h1` hypothesis of `tendsto_gaussian_of_blocking`.
-/
import Mathlib
import SteinGate.Lattice.BlockingCLT

namespace SteinGate

open Finset

/-! ## The ℓ∞ distance on ℤ² -/

/-- The Chebyshev (ℓ∞) distance on the integer lattice. -/
noncomputable def distInf (a b : ℤ × ℤ) : ℕ :=
  max (a.1 - b.1).natAbs (a.2 - b.2).natAbs

/-- The closed `m`-box around `a`, as a `Finset`. -/
noncomputable def box (a : ℤ × ℤ) (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (a.1 - m) (a.1 + m) ×ˢ Finset.Icc (a.2 - m) (a.2 + m)

lemma mem_box {a b : ℤ × ℤ} {m : ℕ} :
    b ∈ box a m ↔ distInf a b ≤ m := by
  unfold box distInf
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, max_le_iff]
  omega

lemma card_box (a : ℤ × ℤ) (m : ℕ) : (box a m).card = (2 * m + 1) ^ 2 := by
  unfold box
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : a.1 + m + 1 - (a.1 - m) = 2 * m + 1 := by ring
  have h2 : a.2 + m + 1 - (a.2 - m) = 2 * m + 1 := by ring
  rw [h1, h2]
  have : ((2 * (m : ℤ) + 1).toNat) = 2 * m + 1 := by
    omega
  rw [this]
  ring

/-- **Ball cardinality**: at most `(2m+1)²` sites within distance `m`. -/
theorem card_ball_le (F : Finset (ℤ × ℤ)) (a : ℤ × ℤ) (m : ℕ) :
    (F.filter fun b => distInf a b ≤ m).card ≤ (2 * m + 1) ^ 2 := by
  calc (F.filter fun b => distInf a b ≤ m).card
      ≤ (box a m).card := by
        apply Finset.card_le_card
        intro b hb
        rw [Finset.mem_filter] at hb
        exact mem_box.mpr hb.2
    _ = (2 * m + 1) ^ 2 := card_box a m

/-- **Sphere cardinality**: at most `8k` sites at distance exactly
`k ≥ 1` (the discrete annulus bound). -/
theorem card_sphere_le (F : Finset (ℤ × ℤ)) (a : ℤ × ℤ) {k : ℕ}
    (hk : 1 ≤ k) :
    (F.filter fun b => distInf a b = k).card ≤ 8 * k := by
  have hsub : (F.filter fun b => distInf a b = k) ⊆ box a k \ box a (k - 1) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_sdiff]
    constructor
    · exact mem_box.mpr (le_of_eq hb.2)
    · intro hmem
      have := mem_box.mp hmem
      omega
  calc (F.filter fun b => distInf a b = k).card
      ≤ (box a k \ box a (k - 1)).card := Finset.card_le_card hsub
    _ = (box a k).card - (box a (k - 1)).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr]
        intro b hb
        rw [mem_box] at hb ⊢
        omega
    _ = (2 * k + 1) ^ 2 - (2 * (k - 1) + 1) ^ 2 := by
        rw [card_box, card_box]
    _ ≤ 8 * k := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have h1 : 2 * (j + 1) + 1 = 2 * j + 3 := by ring
        have h2 : (j + 1) - 1 = j := by omega
        rw [h1, h2]
        have h3 : (2 * j + 3) ^ 2 = (2 * j + 1) ^ 2 + 8 * (j + 1) := by ring
        omega

/-- **Distance-grouped tail bound**: for nonnegative `φ` with
`Σ k·φ(k) < ∞`,

    Σ_{b ∈ F, d(a,b) ≥ m+1} φ(d(a,b)) ≤ 8·Σ'_{k} [m+1 ≤ k]·k·φ(k). -/
theorem sum_dist_far_le (F : Finset (ℤ × ℤ)) (a : ℤ × ℤ) (m : ℕ)
    (φ : ℕ → ℝ) (hφ0 : ∀ k, 0 ≤ φ k)
    (hsum : Summable (fun k : ℕ => (k : ℝ) * φ k)) :
    ∑ b ∈ F.filter (fun b => m + 1 ≤ distInf a b), φ (distInf a b)
      ≤ 8 * ∑' k : ℕ, (if m + 1 ≤ k then (k : ℝ) * φ k else 0) := by
  set Ffar := F.filter (fun b => m + 1 ≤ distInf a b) with hFfar
  -- group by distance
  have hgroup : ∑ b ∈ Ffar, φ (distInf a b)
      = ∑ k ∈ Ffar.image (distInf a),
          ∑ b ∈ Ffar.filter (fun b => distInf a b = k), φ (distInf a b) := by
    exact (Finset.sum_fiberwise_of_maps_to
      (fun b hb => Finset.mem_image_of_mem _ hb) _).symm
  rw [hgroup]
  have hfiber : ∀ k ∈ Ffar.image (distInf a),
      ∑ b ∈ Ffar.filter (fun b => distInf a b = k), φ (distInf a b)
        ≤ 8 * ((k : ℝ) * φ k) := by
    intro k hk
    obtain ⟨b₀, hb₀, hd⟩ := Finset.mem_image.mp hk
    have hk1 : m + 1 ≤ k := by
      rw [hFfar, Finset.mem_filter] at hb₀
      omega
    calc ∑ b ∈ Ffar.filter (fun b => distInf a b = k), φ (distInf a b)
        = ∑ b ∈ Ffar.filter (fun b => distInf a b = k), φ k := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [hb.2]
      _ = (Ffar.filter (fun b => distInf a b = k)).card * φ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * k : ℕ) * φ k := by
          apply mul_le_mul_of_nonneg_right _ (hφ0 k)
          have hcard : (Ffar.filter (fun b => distInf a b = k)).card ≤ 8 * k := by
            calc (Ffar.filter (fun b => distInf a b = k)).card
                ≤ (F.filter (fun b => distInf a b = k)).card := by
                  apply Finset.card_le_card
                  intro b hb
                  rw [Finset.mem_filter] at hb ⊢
                  rw [hFfar, Finset.mem_filter] at hb
                  exact ⟨hb.1.1, hb.2⟩
              _ ≤ 8 * k := card_sphere_le F a (by omega)
          exact_mod_cast hcard
      _ = 8 * ((k : ℝ) * φ k) := by
          push_cast
          ring
  calc ∑ k ∈ Ffar.image (distInf a),
        ∑ b ∈ Ffar.filter (fun b => distInf a b = k), φ (distInf a b)
      ≤ ∑ k ∈ Ffar.image (distInf a), 8 * ((k : ℝ) * φ k) :=
        Finset.sum_le_sum hfiber
    _ = 8 * ∑ k ∈ Ffar.image (distInf a), (k : ℝ) * φ k := by
        rw [Finset.mul_sum]
    _ ≤ 8 * ∑' k : ℕ, (if m + 1 ≤ k then (k : ℝ) * φ k else 0) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hsum' : Summable (fun k : ℕ =>
            if m + 1 ≤ k then (k : ℝ) * φ k else 0) := by
          apply Summable.of_nonneg_of_le ?_ ?_ hsum
          · intro k
            split
            · exact mul_nonneg (Nat.cast_nonneg k) (hφ0 k)
            · exact le_rfl
          · intro k
            split
            · exact le_rfl
            · exact mul_nonneg (Nat.cast_nonneg k) (hφ0 k)
        calc ∑ k ∈ Ffar.image (distInf a), (k : ℝ) * φ k
            = ∑ k ∈ Ffar.image (distInf a),
                (if m + 1 ≤ k then (k : ℝ) * φ k else 0) := by
              apply Finset.sum_congr rfl
              intro k hk
              obtain ⟨b₀, hb₀, hd⟩ := Finset.mem_image.mp hk
              rw [hFfar, Finset.mem_filter] at hb₀
              rw [ite_eq_left (by omega)]
          _ ≤ ∑' k : ℕ, (if m + 1 ≤ k then (k : ℝ) * φ k else 0) := by
              apply hsum'.sum_le_tsum
              intro k _
              split
              · exact mul_nonneg (Nat.cast_nonneg k) (hφ0 k)
              · exact le_rfl

/-! ## The L² → L¹ bridge -/

section L2L1

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- On a probability space, `E[Z_n²] → 0` implies `E|Z_n| → 0`
(elementary ε-trick: `|z| ≤ ε/4 + z²/ε`). -/
theorem tendsto_integral_abs_of_sq (Z : ℕ → Ω → ℝ)
    (hZi : ∀ n, Integrable (Z n) μ)
    (hZsqi : ∀ n, Integrable (fun ω => Z n ω ^ 2) μ)
    (h : Tendsto (fun n => ∫ ω, Z n ω ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |Z n ω| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hsq := hN n hn
  rw [Real.dist_eq, sub_zero] at hsq ⊢
  have hsqpos : ∫ ω, Z n ω ^ 2 ∂μ < ε ^ 2 / 2 :=
    lt_of_le_of_lt (le_abs_self _) hsq
  have habs : ∫ ω, |Z n ω| ∂μ
      ≤ ε / 4 + (∫ ω, Z n ω ^ 2 ∂μ) / ε := by
    have hpt : ∀ ω, |Z n ω| ≤ ε / 4 + Z n ω ^ 2 / ε := by
      intro ω
      have h1 : ε * (ε / 4 + Z n ω ^ 2 / ε - |Z n ω|)
          = (|Z n ω| - ε / 2) ^ 2 := by
        rw [← sq_abs (Z n ω)]
        field_simp
        ring
      nlinarith [sq_nonneg (|Z n ω| - ε / 2), h1, hε]
    calc ∫ ω, |Z n ω| ∂μ
        ≤ ∫ ω, (ε / 4 + Z n ω ^ 2 / ε) ∂μ := by
          apply integral_mono (hZi n).abs _ hpt
          exact (integrable_const _).add ((hZsqi n).div_const ε)
      _ = ε / 4 + (∫ ω, Z n ω ^ 2 ∂μ) / ε := by
          rw [integral_add (integrable_const _) ((hZsqi n).div_const ε),
            integral_const, integral_div]
          simp
  have hnonneg : 0 ≤ ∫ ω, |Z n ω| ∂μ :=
    integral_nonneg fun ω => abs_nonneg _
  rw [abs_of_nonneg hnonneg]
  have hzsq_nonneg : 0 ≤ ∫ ω, Z n ω ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  have hdiv : (∫ ω, Z n ω ^ 2 ∂μ) / ε < ε / 2 := by
    rw [div_lt_iff₀ hε]
    nlinarith [hsqpos, hε]
  calc ∫ ω, |Z n ω| ∂μ ≤ ε / 4 + (∫ ω, Z n ω ^ 2 ∂μ) / ε := habs
    _ < ε / 4 + ε / 2 := by linarith
    _ < ε := by linarith

end L2L1


/-! ## Field-level helpers -/

section FieldHelpers

open MeasureTheory Filter Topology

variable {Ω : Type*}

/-- Triangle inequality for the ℓ∞ lattice distance. -/
lemma distInf_triangle (a b c : ℤ × ℤ) :
    distInf a c ≤ distInf a b + distInf b c := by
  unfold distInf
  simp only [max_le_iff]
  omega

lemma distInf_symm (a b : ℤ × ℤ) : distInf a b = distInf b a := by
  unfold distInf
  omega

/-- **Pair covariance bound**: for a centered bounded mixing field,
`|E[X_a X_b]| ≤ 4C²·φ(d(a,b))`. -/
lemma abs_integral_mul_le_of_mix
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) {C : ℝ}
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hC0 : 0 ≤ C)
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {φ : ℕ → ℝ}
    (hmix : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (a b : ℤ × ℤ) :
    |∫ ω, X a ω * X b ω ∂μ| ≤ 4 * C ^ 2 * φ (distInf a b) := by
  have hα : @alphaMixCoef Ω m0 μ (fieldSigma X {a}) (fieldSigma X {b})
      ≤ φ (distInf a b) := by
    apply hmix (distInf a b) {a} {b}
    intro p hp q hq
    rw [Set.mem_singleton_iff] at hp hq
    subst hp; subst hq
    exact le_refl _
  have hcov := @abs_cov_le_four_mul_alphaMixCoef Ω m0 μ inferInstance
    (fieldSigma X {a}) (fieldSigma X {b})
    (fieldSigma_le X hXm _) (fieldSigma_le X hXm _)
    (X a) (X b)
    (measurable_fieldSigma_apply X (Set.mem_singleton a))
    (measurable_fieldSigma_apply X (Set.mem_singleton b))
    C C (hXb a) (hXb b) hC0 hC0
  rw [hXc a, hXc b, mul_zero, sub_zero] at hcov
  calc |∫ ω, X a ω * X b ω ∂μ|
      ≤ 4 * C * C * @alphaMixCoef Ω m0 μ (fieldSigma X {a}) (fieldSigma X {b}) :=
        hcov
    _ ≤ 4 * C ^ 2 * φ (distInf a b) := by
        have h0 := @alphaMixCoef_nonneg Ω m0 μ inferInstance
          (fieldSigma X {a}) (fieldSigma X {b})
        nlinarith [hα]

/-- The mixing tail object `tailT φ m = Σ'_{k ≥ m+1} k·φ(k)`. -/
noncomputable def tailT (φ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, (if m + 1 ≤ k then (k : ℝ) * φ k else 0)

lemma tailT_nonneg {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (m : ℕ) :
    0 ≤ tailT φ m :=
  tsum_nonneg fun k => by
    split
    · exact mul_nonneg (Nat.cast_nonneg k) (hφ0 k)
    · exact le_rfl

/-- The tail vanishes: `tailT φ m → 0` as `m → ∞`. -/
lemma tendsto_tailT {φ : ℕ → ℝ} (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k)) :
    Tendsto (tailT φ) atTop (𝓝 0) := by
  set g : ℕ → ℝ := fun k => (k : ℝ) * φ k with hg
  have heq : ∀ m, tailT φ m = ∑' i : ℕ, g (i + (m + 1)) := by
    intro m
    unfold tailT
    have hinj : Function.Injective (fun i : ℕ => i + (m + 1)) :=
      add_left_injective _
    have hzero : ∀ x ∉ Set.range (fun i : ℕ => i + (m + 1)),
        (if m + 1 ≤ x then (x : ℝ) * φ x else 0) = 0 := by
      intro x hx
      rw [ite_eq_right]
      intro hle
      refine hx ⟨x - (m + 1), ?_⟩
      simp only []
      omega
    rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hzero)]
    exact tsum_congr fun i => by
      rw [ite_eq_left (by omega)]
  have hsplit : ∀ k, (∑' i, g (i + k))
      = (∑' i, g i) - ∑ i ∈ Finset.range k, g i := by
    intro k
    have h := hφsum.sum_add_tsum_nat_add k
    rw [hg] at h ⊢
    linarith
  have hpart : Tendsto (fun m => ∑ i ∈ Finset.range (m + 1), g i)
      atTop (𝓝 (∑' i, g i)) :=
    hφsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hfinal := (tendsto_const_nhds (x := ∑' i, g i)
    (f := atTop (α := ℕ))).sub hpart
  rw [sub_self] at hfinal
  refine hfinal.congr fun m => ?_
  rw [← hsplit (m + 1), ← heq m]

end FieldHelpers


/-! ## Fixed-n estimates for the three Bolthausen terms -/

section FixedN

open MeasureTheory Filter Topology

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
variable {X : (ℤ × ℤ) → Ω → ℝ} {C : ℝ} {φ : ℕ → ℝ}

/-- The near set of `a` in `F` at radius `mrad` (complement-filter form,
so the near/far split of `Σ_F` is `sum_filter_add_sum_filter_not`). -/
noncomputable def nearSet (F : Finset (ℤ × ℤ)) (mrad : ℕ) (a : ℤ × ℤ) :
    Finset (ℤ × ℤ) :=
  F.filter (fun b => ¬ (mrad + 1 ≤ distInf a b))

noncomputable def farSet (F : Finset (ℤ × ℤ)) (mrad : ℕ) (a : ℤ × ℤ) :
    Finset (ℤ × ℤ) :=
  F.filter (fun b => mrad + 1 ≤ distInf a b)

lemma card_nearSet_le (F : Finset (ℤ × ℤ)) (mrad : ℕ) (a : ℤ × ℤ) :
    (nearSet F mrad a).card ≤ (2 * mrad + 1) ^ 2 := by
  calc (nearSet F mrad a).card
      ≤ (F.filter fun b => distInf a b ≤ mrad).card := by
        apply Finset.card_le_card
        intro b hb
        rw [nearSet, Finset.mem_filter] at hb
        rw [Finset.mem_filter]
        exact ⟨hb.1, by omega⟩
    _ ≤ (2 * mrad + 1) ^ 2 := card_ball_le F a mrad

/-- The pointwise bound `|T_a| ≤ (2m+1)²·C/σ` on the normalized
neighborhood sum. -/
lemma abs_nearSum_le (hXb : ∀ a ω, |X a ω| ≤ C)
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (a : ℤ × ℤ) (ω : Ω) :
    |∑ b ∈ nearSet F mrad a, X b ω / σv| ≤ (2 * mrad + 1) ^ 2 * C / σv := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hXb a ω)
  calc |∑ b ∈ nearSet F mrad a, X b ω / σv|
      ≤ ∑ b ∈ nearSet F mrad a, |X b ω / σv| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ nearSet F mrad a, C / σv := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_div, abs_of_pos hσ]
        gcongr
        exact hXb b ω
    _ = (nearSet F mrad a).card * (C / σv) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * mrad + 1) ^ 2 : ℕ) * (C / σv) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_nearSet_le F mrad a
    _ = (2 * mrad + 1) ^ 2 * C / σv := by
        push_cast
        ring


/-- **`h2` at fixed `n`**: `Σ_a E[|Y_a|·T_a²] ≤ card·C³(2m+1)⁴/σ³`. -/
lemma sum_integral_YT_sq_le
    (hC0 : 0 ≤ C)
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv) :
    ∑ a ∈ F, ∫ ω, |X a ω / σv|
        * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ
      ≤ F.card * (C ^ 3 * (2 * mrad + 1) ^ 4) / σv ^ 3 := by
  have hcell : ∀ a ∈ F, ∫ ω, |X a ω / σv|
      * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ
        ≤ C ^ 3 * (2 * mrad + 1) ^ 4 / σv ^ 3 := by
    intro a _
    have hpt : ∀ ω, |X a ω / σv|
        * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2
          ≤ C ^ 3 * (2 * mrad + 1) ^ 4 / σv ^ 3 := by
      intro ω
      have h1 : |X a ω / σv| ≤ C / σv := by
        rw [abs_div, abs_of_pos hσ]
        gcongr
        exact hXb a ω
      have h2 := abs_nearSum_le hXb F mrad hσ a ω
      have h3 : (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2
          ≤ ((2 * mrad + 1) ^ 2 * C / σv) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _) h2
      calc |X a ω / σv| * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2
          ≤ (C / σv) * ((2 * mrad + 1) ^ 2 * C / σv) ^ 2 := by
            apply mul_le_mul h1 h3 (sq_nonneg _) (by positivity)
        _ = C ^ 3 * (2 * mrad + 1) ^ 4 / σv ^ 3 := by
            field_simp
    calc ∫ ω, |X a ω / σv| * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ
        ≤ ∫ _ω, C ^ 3 * (2 * mrad + 1) ^ 4 / σv ^ 3 ∂μ := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun ω =>
              mul_nonneg (abs_nonneg _) (sq_nonneg _))
            (integrable_const _)
            (Filter.Eventually.of_forall hpt)
      _ = C ^ 3 * (2 * mrad + 1) ^ 4 / σv ^ 3 := by
          simp
  calc ∑ a ∈ F, ∫ ω, |X a ω / σv|
        * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ
      ≤ ∑ _a ∈ F, C ^ 3 * (2 * mrad + 1) ^ 4 / σv ^ 3 :=
        Finset.sum_le_sum hcell
    _ = F.card * (C ^ 3 * (2 * mrad + 1) ^ 4) / σv ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

omit [IsProbabilityMeasure μ] in
/-- **`h3` at fixed `n`**: the mixing sum is at most
`16·C·card·φ(m+1)/σ`. -/
lemma sum_mix_le
    (hC0 : 0 ≤ C)
    (hmix : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv) :
    ∑ a ∈ F, 16 * (C / σv)
        * @alphaMixCoef Ω m0 μ (fieldSigma X {a})
            (fieldSigma X ↑(farSet F mrad a))
      ≤ 16 * C * F.card * φ (mrad + 1) / σv := by
  have hcell : ∀ a ∈ F, 16 * (C / σv)
      * @alphaMixCoef Ω m0 μ (fieldSigma X {a})
          (fieldSigma X ↑(farSet F mrad a))
        ≤ 16 * (C / σv) * φ (mrad + 1) := by
    intro a _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hmix (mrad + 1) {a} ↑(farSet F mrad a)
    intro p hp q hq
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [Finset.mem_coe, farSet, Finset.mem_filter] at hq
    exact hq.2
  calc ∑ a ∈ F, 16 * (C / σv)
        * @alphaMixCoef Ω m0 μ (fieldSigma X {a})
            (fieldSigma X ↑(farSet F mrad a))
      ≤ ∑ _a ∈ F, 16 * (C / σv) * φ (mrad + 1) :=
        Finset.sum_le_sum hcell
    _ = 16 * C * F.card * φ (mrad + 1) / σv := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring


/-- Expansion of the second moment of a finite sum (bounded fields). -/
lemma integral_sq_sum_eq {ι : Type*} (F : Finset ι) (W : ι → Ω → ℝ)
    (hm : ∀ a, Measurable (W a)) {Cb : ι → ℝ} (hb : ∀ a ω, |W a ω| ≤ Cb a) :
    ∫ ω, (∑ a ∈ F, W a ω) ^ 2 ∂μ
      = ∑ a ∈ F, ∑ b ∈ F, ∫ ω, W a ω * W b ω ∂μ := by
  have hWWi : ∀ a b, Integrable (fun ω => W a ω * W b ω) μ := fun a b =>
    Integrable.mono' (integrable_const (Cb a * Cb b))
      ((hm a).mul (hm b)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb a ω) (hb b ω) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hb a ω)))
  have hpt : ∀ ω, (∑ a ∈ F, W a ω) ^ 2
      = ∑ a ∈ F, ∑ b ∈ F, W a ω * W b ω := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hpt]
  rw [integral_finsetSum F fun a _ => integrable_finsetSum F
    fun b _ => hWWi a b]
  exact Finset.sum_congr rfl fun a _ =>
    integral_finsetSum F fun b _ => hWWi a b

/-- **The bias bound** (`h1`, first half):
`|1 − E[Σ_a Y_aT_a]| ≤ 32·C²·card·tailT(m)/σ²`. -/
lemma abs_one_sub_integral_V_le
    (hC0 : 0 ≤ C)
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    (hmix : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hvar : ∫ ω, (∑ a ∈ F, X a ω) ^ 2 ∂μ = σv ^ 2) :
    |1 - ∫ ω, ∑ a ∈ F, (X a ω / σv)
        * (∑ b ∈ nearSet F mrad a, X b ω / σv) ∂μ|
      ≤ 32 * C ^ 2 * F.card * tailT φ mrad / σv ^ 2 := by
  have hXXi : ∀ a b, Integrable (fun ω => (X a ω / σv) * (X b ω / σv)) μ :=
    fun a b =>
    Integrable.mono' (integrable_const ((C / σv) * (C / σv)))
      (((hXm a).div_const _).mul ((hXm b).div_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
        · rw [abs_div, abs_of_pos hσ]
          gcongr
          exact hXb a ω
        · rw [abs_div, abs_of_pos hσ]
          gcongr
          exact hXb b ω)
  -- ∫V as a double sum
  have hVint : ∫ ω, ∑ a ∈ F, (X a ω / σv)
      * (∑ b ∈ nearSet F mrad a, X b ω / σv) ∂μ
        = ∑ a ∈ F, ∑ b ∈ nearSet F mrad a,
            ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ := by
    have hpt : ∀ ω, ∑ a ∈ F, (X a ω / σv)
        * (∑ b ∈ nearSet F mrad a, X b ω / σv)
          = ∑ a ∈ F, ∑ b ∈ nearSet F mrad a,
              (X a ω / σv) * (X b ω / σv) := by
      intro ω
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    simp_rw [hpt]
    rw [integral_finsetSum F fun a _ => integrable_finsetSum _
      fun b _ => hXXi a b]
    exact Finset.sum_congr rfl fun a _ =>
      integral_finsetSum _ fun b _ => hXXi a b
  -- 1 as the full double sum
  have hone : (1 : ℝ) = ∑ a ∈ F, ∑ b ∈ F,
      ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ := by
    have hsq : ∫ ω, (∑ a ∈ F, X a ω / σv) ^ 2 ∂μ = 1 := by
      have hdiv : ∀ ω, (∑ a ∈ F, X a ω / σv) ^ 2
          = (∑ a ∈ F, X a ω) ^ 2 / σv ^ 2 := by
        intro ω
        rw [← Finset.sum_div]
        rw [div_pow]
      simp_rw [hdiv]
      rw [integral_div, hvar]
      field_simp
    rw [← hsq]
    have hYbd : ∀ (a : ℤ × ℤ) (ω : Ω), |X a ω / σv| ≤ C / σv := by
      intro a ω
      rw [abs_div, abs_of_pos hσ]
      exact (div_le_div_iff_of_pos_right hσ).mpr (hXb a ω)
    exact integral_sq_sum_eq F (fun a ω => X a ω / σv)
      (fun a => (hXm a).div_const _) (Cb := fun _ => C / σv) hYbd
  rw [hVint, hone]
  -- the difference is the far double sum
  have hsplit : ∀ a ∈ F,
      (∑ b ∈ F, ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ)
        - ∑ b ∈ nearSet F mrad a, ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ
      = ∑ b ∈ farSet F mrad a, ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ := by
    intro a _
    have h := Finset.sum_filter_add_sum_filter_not F
      (fun b => mrad + 1 ≤ distInf a b)
      (fun b => ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ)
    rw [farSet, nearSet]
    linarith
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hsplit]
  -- bound each far pair by the mixing decay
  have hpair : ∀ (a b : ℤ × ℤ),
      |∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ|
        ≤ 4 * C ^ 2 * φ (distInf a b) / σv ^ 2 := by
    intro a b
    have hXX : (fun ω => (X a ω / σv) * (X b ω / σv))
        = fun ω => (X a ω * X b ω) / σv ^ 2 := by
      funext ω
      field_simp
    rw [hXX, integral_div, abs_div, abs_of_pos (a := σv ^ 2) (by positivity)]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr
      (abs_integral_mul_le_of_mix X hXm hXb hC0 hXc hmix a b)
  calc |∑ a ∈ F, ∑ b ∈ farSet F mrad a,
          ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ|
      ≤ ∑ a ∈ F, |∑ b ∈ farSet F mrad a,
          ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ F, ∑ b ∈ farSet F mrad a,
          4 * C ^ 2 * φ (distInf a b) / σv ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun b _ => hpair a b)
    _ ≤ ∑ _a ∈ F, 4 * C ^ 2 / σv ^ 2 * (8 * tailT φ mrad) := by
        apply Finset.sum_le_sum
        intro a _
        have hfar := sum_dist_far_le F a mrad φ hφ0 hφsum
        calc ∑ b ∈ farSet F mrad a, 4 * C ^ 2 * φ (distInf a b) / σv ^ 2
            = 4 * C ^ 2 / σv ^ 2
                * ∑ b ∈ farSet F mrad a, φ (distInf a b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
          _ ≤ 4 * C ^ 2 / σv ^ 2 * (8 * tailT φ mrad) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact hfar
    _ = 32 * C ^ 2 * F.card * tailT φ mrad / σv ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring


/-- `Σ k·φ(k) < ∞` implies `Σ φ(k) < ∞`. -/
lemma summable_of_summable_nat_mul {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k)) :
    Summable φ := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => hφ0 (k + 1)) (fun k => ?_)
    ((summable_nat_add_iff 1).mpr hφsum)
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith [hφ0 (k + 1)]

/-- Summability of the `2m`-shifted weight `k·φ(k − 2m)`. -/
lemma summable_shift_mul {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k)) (mrad : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) * φ (k - 2 * mrad)) := by
  rw [← summable_nat_add_iff (2 * mrad)]
  have hcongr : (fun k : ℕ => ((k + 2 * mrad : ℕ) : ℝ)
      * φ (k + 2 * mrad - 2 * mrad))
      = fun k : ℕ => (k : ℝ) * φ k + (2 * mrad : ℝ) * φ k := by
    funext k
    have h1 : k + 2 * mrad - 2 * mrad = k := by omega
    rw [h1]
    push_cast
    ring
  rw [hcongr]
  exact hφsum.add ((summable_of_summable_nat_mul hφ0 hφsum).mul_left _)

/-- **Shifted-tail comparison**:
`Σ'_{k ≥ 3m+2} k·φ(k−2m) ≤ 3·tailT(m)`. -/
lemma tsum_shift_tail_le {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k)) (mrad : ℕ) :
    (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
        then (k : ℝ) * φ (k - 2 * mrad) else 0))
      ≤ 3 * tailT φ mrad := by
  have hshift := summable_shift_mul hφ0 hφsum mrad
  have hnn : ∀ (c : ℝ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) →
      ∀ k : ℕ, 0 ≤ (if 3 * mrad + 1 + 1 ≤ k then g k else 0) := by
    intro c g hg k
    split
    · exact hg k
    · exact le_rfl
  have hg1 : ∀ k : ℕ, 0 ≤ (k : ℝ) * φ (k - 2 * mrad) := fun k =>
    mul_nonneg (Nat.cast_nonneg k) (hφ0 _)
  have hg2 : ∀ k : ℕ, 0 ≤ 3 * (((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad)) :=
    fun k => mul_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (hφ0 _))
  have hs1 : Summable (fun k : ℕ =>
      if 3 * mrad + 1 + 1 ≤ k then (k : ℝ) * φ (k - 2 * mrad) else 0) := by
    refine Summable.of_nonneg_of_le (hnn 1 _ hg1) (fun k => ?_) hshift
    split
    · exact le_rfl
    · exact hg1 k
  have hmid_le : ∀ k : ℕ, 3 * (((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad))
      ≤ 3 * ((k : ℝ) * φ (k - 2 * mrad)) := by
    intro k
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (hφ0 _)
    exact_mod_cast Nat.sub_le k (2 * mrad)
  have hs2 : Summable (fun k : ℕ =>
      if 3 * mrad + 1 + 1 ≤ k
        then 3 * (((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad)) else 0) := by
    refine Summable.of_nonneg_of_le (hnn 1 _ hg2) (fun k => ?_)
      (hshift.mul_left 3)
    split
    · exact hmid_le k
    · exact mul_nonneg (by norm_num) (hg1 k)
  -- step 1: termwise k ≤ 3(k − 2m) on the tail
  have hstep1 : (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
      then (k : ℝ) * φ (k - 2 * mrad) else 0))
      ≤ ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
        then 3 * (((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad)) else 0) := by
    apply hs1.tsum_mono hs2
    intro k
    dsimp only
    split_ifs with hk
    · have h2m : 2 * mrad ≤ k := by omega
      have hcast : ((k - 2 * mrad : ℕ) : ℝ) = (k : ℝ) - 2 * mrad := by
        push_cast [Nat.cast_sub h2m]
        ring
      have hkr : (3 * mrad + 2 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hk
      have hineq : (k : ℝ) ≤ 3 * ((k - 2 * mrad : ℕ) : ℝ) := by
        rw [hcast]
        linarith
      calc (k : ℝ) * φ (k - 2 * mrad)
          ≤ (3 * ((k - 2 * mrad : ℕ) : ℝ)) * φ (k - 2 * mrad) :=
            mul_le_mul_of_nonneg_right hineq (hφ0 _)
        _ = 3 * (((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad)) := by ring
    · exact le_rfl
  -- step 2: factor out 3
  have hstep2 : (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
      then 3 * (((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad)) else 0))
      = 3 * ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
        then ((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad) else 0) := by
    rw [← tsum_mul_left]
    congr 1
    funext k
    rw [mul_ite, mul_zero]
  -- step 3: reindex j = k − 2m
  have hstep3 : (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
      then ((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad) else 0))
      = ∑' j : ℕ, (if mrad + 2 ≤ j then (j : ℝ) * φ j else 0) := by
    have hinj : Function.Injective (fun j : ℕ => j + 2 * mrad) :=
      add_left_injective _
    have hzero : ∀ k ∉ Set.range (fun j : ℕ => j + 2 * mrad),
        (if 3 * mrad + 1 + 1 ≤ k
          then ((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad) else 0) = 0 := by
      intro k hk
      rw [ite_eq_right]
      intro hle
      refine hk ⟨k - 2 * mrad, ?_⟩
      simp only []
      omega
    rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hzero)]
    apply tsum_congr
    intro j
    have h1 : j + 2 * mrad - 2 * mrad = j := by omega
    rw [h1]
    by_cases hj : mrad + 2 ≤ j
    · rw [ite_eq_left (by omega), ite_eq_left hj]
    · rw [ite_eq_right (by omega), ite_eq_right hj]
  -- step 4: tail monotonicity in the threshold
  have hstep4 : (∑' j : ℕ, (if mrad + 2 ≤ j then (j : ℝ) * φ j else 0))
      ≤ tailT φ mrad := by
    unfold tailT
    have hsl : Summable (fun j : ℕ =>
        if mrad + 2 ≤ j then (j : ℝ) * φ j else 0) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hφsum
      · split
        · exact mul_nonneg (Nat.cast_nonneg j) (hφ0 j)
        · exact le_rfl
      · split
        · exact le_rfl
        · exact mul_nonneg (Nat.cast_nonneg j) (hφ0 j)
    have hsr : Summable (fun j : ℕ =>
        if mrad + 1 ≤ j then (j : ℝ) * φ j else 0) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hφsum
      · split
        · exact mul_nonneg (Nat.cast_nonneg j) (hφ0 j)
        · exact le_rfl
      · split
        · exact le_rfl
        · exact mul_nonneg (Nat.cast_nonneg j) (hφ0 j)
    apply hsl.tsum_mono hsr
    intro j
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact mul_nonneg (Nat.cast_nonneg j) (hφ0 j)
    · exact le_rfl
  calc (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
        then (k : ℝ) * φ (k - 2 * mrad) else 0))
      ≤ ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
          then 3 * (((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad)) else 0) :=
        hstep1
    _ = 3 * ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
          then ((k - 2 * mrad : ℕ) : ℝ) * φ (k - 2 * mrad) else 0) := hstep2
    _ = 3 * ∑' j : ℕ, (if mrad + 2 ≤ j then (j : ℝ) * φ j else 0) := by
        rw [hstep3]
    _ ≤ 3 * tailT φ mrad := by
        apply mul_le_mul_of_nonneg_left hstep4 (by norm_num)


/-- **The variance bound** (`h1`, second half): with
`D = (2m+1)²C²/σ²`,

    Var(Σ_a Y_aT_a) ≤ card·D²·(2(6m+3)² + 96·tailT(m)). -/
lemma abs_var_V_le
    (hC0 : 0 ≤ C)
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    (hmix : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv) :
    |(∫ ω, (∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv)) ^ 2 ∂μ)
      - (∫ ω, ∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv) ∂μ) ^ 2|
      ≤ F.card * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2
          * (2 * (6 * mrad + 3) ^ 2 + 96 * tailT φ mrad) := by
  set D : ℝ := (2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2 with hD_def
  have hD0 : 0 ≤ D := by rw [hD_def]; positivity
  set W : (ℤ × ℤ) → Ω → ℝ := fun a ω => (X a ω / σv)
    * (∑ b ∈ nearSet F mrad a, X b ω / σv) with hW_def
  have hWm : ∀ a, Measurable (W a) := fun a =>
    ((hXm a).div_const _).mul
      (Finset.measurable_sum _ fun b _ => (hXm b).div_const _)
  have hWb : ∀ a ω, |W a ω| ≤ D := by
    intro a ω
    have h1 : |X a ω / σv| ≤ C / σv := by
      rw [abs_div, abs_of_pos hσ]
      exact (div_le_div_iff_of_pos_right hσ).mpr (hXb a ω)
    have h2 := abs_nearSum_le hXb F mrad hσ a ω
    calc |W a ω|
        = |X a ω / σv| * |∑ b ∈ nearSet F mrad a, X b ω / σv| := by
          rw [hW_def, abs_mul]
      _ ≤ (C / σv) * ((2 * mrad + 1) ^ 2 * C / σv) := by
          apply mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = D := by
          rw [hD_def]
          field_simp
  have habsint : ∀ (f : Ω → ℝ) (K : ℝ), (∀ ω, |f ω| ≤ K) →
      |∫ ω, f ω ∂μ| ≤ K := by
    intro f K hK
    calc |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, K ∂μ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => abs_nonneg _)
          (integrable_const _)
          (Filter.Eventually.of_forall hK)
      _ = K := by simp
  -- local measurability of W_a (for the mixing bound at far pairs)
  have hWloc : ∀ a ∈ F, @Measurable Ω ℝ
      (fieldSigma X ↑(nearSet F mrad a)) _ (W a) := by
    intro a ha
    have hmema : a ∈ (↑(nearSet F mrad a) : Set (ℤ × ℤ)) := by
      rw [Finset.mem_coe, nearSet, Finset.mem_filter]
      have hzero : distInf a a = 0 := by
        unfold distInf
        simp
      refine ⟨ha, by omega⟩
    have h1 : @Measurable Ω ℝ (fieldSigma X ↑(nearSet F mrad a)) _
        (fun ω => X a ω / σv) :=
      (measurable_fieldSigma_apply X hmema).div_const _
    have h2 : @Measurable Ω ℝ (fieldSigma X ↑(nearSet F mrad a)) _
        (fun ω => ∑ b ∈ nearSet F mrad a, X b ω / σv) := by
      have hsum := measurable_fieldSigma_sum X (nearSet F mrad a)
        (le_refl (↑(nearSet F mrad a) : Set (ℤ × ℤ)))
      have heq : (fun ω => ∑ b ∈ nearSet F mrad a, X b ω / σv)
          = fun ω => (∑ b ∈ nearSet F mrad a, X b ω) / σv :=
        funext fun ω => (Finset.sum_div _ _ _).symm
      rw [heq]
      exact hsum.div_const _
    exact h1.mul h2
  -- per-pair covariance bound
  set β : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun a b =>
    if distInf a b ≤ 3 * mrad + 1 then 2 * D ^ 2
    else 4 * D ^ 2 * φ (distInf a b - 2 * mrad) with hβ_def
  have hcov : ∀ a ∈ F, ∀ b ∈ F,
      |(∫ ω, W a ω * W b ω ∂μ)
        - (∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)| ≤ β a b := by
    intro a ha b hb
    rw [hβ_def]
    dsimp only
    split_ifs with hd
    · -- close pairs: crude bound
      have h1 : |∫ ω, W a ω * W b ω ∂μ| ≤ D ^ 2 := by
        apply habsint
        intro ω
        rw [abs_mul, sq]
        exact mul_le_mul (hWb a ω) (hWb b ω) (abs_nonneg _) hD0
      have h2 : |(∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)| ≤ D ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (habsint _ _ (hWb a)) (habsint _ _ (hWb b))
          (abs_nonneg _) hD0
      calc |(∫ ω, W a ω * W b ω ∂μ)
            - (∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)|
          ≤ |∫ ω, W a ω * W b ω ∂μ|
            + |(∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)| := abs_sub _ _
        _ ≤ 2 * D ^ 2 := by linarith
    · -- far pairs: the M2a/M2b machinery
      push Not at hd
      have hsep : ∀ p ∈ (↑(nearSet F mrad a) : Set (ℤ × ℤ)),
          ∀ q ∈ (↑(nearSet F mrad b) : Set (ℤ × ℤ)),
          distInf a b - 2 * mrad ≤ distInf p q := by
        intro p hp q hq
        rw [Finset.mem_coe, nearSet, Finset.mem_filter] at hp hq
        have h1 : distInf a p ≤ mrad := by omega
        have h2 : distInf b q ≤ mrad := by omega
        have h3 := distInf_triangle a p q
        have h4 := distInf_triangle p q b
        have h5 := distInf_triangle a p b
        have h6 := distInf_triangle a q b
        have h7 : distInf a b ≤ distInf a p + distInf p q + distInf q b := by
          calc distInf a b ≤ distInf a p + distInf p b := distInf_triangle a p b
            _ ≤ distInf a p + (distInf p q + distInf q b) := by
                have := distInf_triangle p q b
                omega
            _ = distInf a p + distInf p q + distInf q b := by ring
        have h8 : distInf q b = distInf b q := distInf_symm q b
        omega
      have hα := hmix (distInf a b - 2 * mrad)
        ↑(nearSet F mrad a) ↑(nearSet F mrad b) hsep
      have hcov4 := @abs_cov_le_four_mul_alphaMixCoef Ω m0 μ inferInstance
        (fieldSigma X ↑(nearSet F mrad a))
        (fieldSigma X ↑(nearSet F mrad b))
        (fieldSigma_le X hXm _) (fieldSigma_le X hXm _)
        (W a) (W b) (hWloc a ha) (hWloc b hb)
        D D (hWb a) (hWb b) hD0 hD0
      calc |(∫ ω, W a ω * W b ω ∂μ)
            - (∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)|
          ≤ 4 * D * D * @alphaMixCoef Ω m0 μ
              (fieldSigma X ↑(nearSet F mrad a))
              (fieldSigma X ↑(nearSet F mrad b)) := hcov4
        _ ≤ 4 * D ^ 2 * φ (distInf a b - 2 * mrad) := by
            have h0 := @alphaMixCoef_nonneg Ω m0 μ inferInstance
              (fieldSigma X ↑(nearSet F mrad a))
              (fieldSigma X ↑(nearSet F mrad b))
            nlinarith [hα]
  -- assemble via the variance-expansion engine
  have hengine := abs_var_sum_le_sum_covBound F W hWm (C := fun _ => D)
    (fun a ω => hWb a ω) hcov
  -- bound the double β-sum
  have hβsum : ∑ a ∈ F, ∑ b ∈ F, β a b
      ≤ F.card * D ^ 2 * (2 * (6 * mrad + 3) ^ 2 + 96 * tailT φ mrad) := by
    have hper : ∀ a ∈ F, ∑ b ∈ F, β a b
        ≤ D ^ 2 * (2 * (6 * mrad + 3) ^ 2 + 96 * tailT φ mrad) := by
      intro a _
      have hsplit := Finset.sum_filter_add_sum_filter_not F
        (fun b => distInf a b ≤ 3 * mrad + 1) (β a)
      have hclose : ∑ b ∈ F.filter (fun b => distInf a b ≤ 3 * mrad + 1),
          β a b ≤ (6 * mrad + 3) ^ 2 * (2 * D ^ 2) := by
        calc ∑ b ∈ F.filter (fun b => distInf a b ≤ 3 * mrad + 1), β a b
            = ∑ b ∈ F.filter (fun b => distInf a b ≤ 3 * mrad + 1),
                2 * D ^ 2 := by
              apply Finset.sum_congr rfl
              intro b hb
              rw [Finset.mem_filter] at hb
              rw [hβ_def]
              dsimp only
              rw [ite_eq_left hb.2]
          _ = (F.filter (fun b => distInf a b ≤ 3 * mrad + 1)).card
              * (2 * D ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 * (3 * mrad + 1) + 1) ^ 2 : ℕ) * (2 * D ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast card_ball_le F a (3 * mrad + 1)
          _ = (6 * mrad + 3) ^ 2 * (2 * D ^ 2) := by
              push_cast
              ring
      have hfar : ∑ b ∈ F.filter (fun b => ¬ (distInf a b ≤ 3 * mrad + 1)),
          β a b ≤ 4 * D ^ 2 * (8 * (3 * tailT φ mrad)) := by
        have hpred : F.filter (fun b => ¬ (distInf a b ≤ 3 * mrad + 1))
            = F.filter (fun b => (3 * mrad + 1) + 1 ≤ distInf a b) := by
          apply Finset.filter_congr
          intro b _
          constructor <;> intro h <;> omega
        rw [hpred]
        have hval : ∀ b ∈ F.filter
            (fun b => (3 * mrad + 1) + 1 ≤ distInf a b),
            β a b = 4 * D ^ 2 * φ (distInf a b - 2 * mrad) := by
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [hβ_def]
          dsimp only
          rw [ite_eq_right (by omega)]
        rw [Finset.sum_congr rfl hval]
        have hfar2 := sum_dist_far_le F a (3 * mrad + 1)
          (fun k => φ (k - 2 * mrad)) (fun k => hφ0 _)
          (summable_shift_mul hφ0 hφsum mrad)
        have htail := tsum_shift_tail_le hφ0 hφsum mrad
        calc ∑ b ∈ F.filter (fun b => (3 * mrad + 1) + 1 ≤ distInf a b),
              4 * D ^ 2 * φ (distInf a b - 2 * mrad)
            = 4 * D ^ 2 * ∑ b ∈ F.filter
                (fun b => (3 * mrad + 1) + 1 ≤ distInf a b),
                φ (distInf a b - 2 * mrad) := by
              rw [Finset.mul_sum]
          _ ≤ 4 * D ^ 2 * (8 * ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
                then (k : ℝ) * φ (k - 2 * mrad) else 0)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc ∑ b ∈ F.filter
                    (fun b => (3 * mrad + 1) + 1 ≤ distInf a b),
                    φ (distInf a b - 2 * mrad)
                  ≤ 8 * ∑' k : ℕ, (if (3 * mrad + 1) + 1 ≤ k
                      then (k : ℝ) * φ (k - 2 * mrad) else 0) := hfar2
                _ = 8 * ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
                      then (k : ℝ) * φ (k - 2 * mrad) else 0) := rfl
          _ ≤ 4 * D ^ 2 * (8 * (3 * tailT φ mrad)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_left htail (by norm_num)
      calc ∑ b ∈ F, β a b
          = (∑ b ∈ F.filter (fun b => distInf a b ≤ 3 * mrad + 1), β a b)
            + ∑ b ∈ F.filter (fun b => ¬ (distInf a b ≤ 3 * mrad + 1)),
                β a b := hsplit.symm
        _ ≤ (6 * mrad + 3) ^ 2 * (2 * D ^ 2)
            + 4 * D ^ 2 * (8 * (3 * tailT φ mrad)) := by
            exact add_le_add hclose hfar
        _ = D ^ 2 * (2 * (6 * mrad + 3) ^ 2 + 96 * tailT φ mrad) := by
            ring
    calc ∑ a ∈ F, ∑ b ∈ F, β a b
        ≤ ∑ _a ∈ F, D ^ 2 * (2 * (6 * mrad + 3) ^ 2 + 96 * tailT φ mrad) :=
          Finset.sum_le_sum hper
      _ = F.card * D ^ 2 * (2 * (6 * mrad + 3) ^ 2 + 96 * tailT φ mrad) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  calc |(∫ ω, (∑ a ∈ F, W a ω) ^ 2 ∂μ) - (∫ ω, ∑ a ∈ F, W a ω ∂μ) ^ 2|
      ≤ ∑ a ∈ F, ∑ b ∈ F, β a b := hengine
    _ ≤ F.card * D ^ 2 * (2 * (6 * mrad + 3) ^ 2 + 96 * tailT φ mrad) :=
        hβsum
    _ = F.card * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2
        * (2 * (6 * mrad + 3) ^ 2 + 96 * tailT φ mrad) := by
        rw [hD_def]

end FixedN




/-! ## The unconditional lattice CLT -/

section LatticeCLT

open MeasureTheory Filter Topology

variable {Ω : Type*}

/-- **The lattice CLT** (M2c/M2d fully instantiated on ℤ²): a centered,
uniformly bounded, α-mixing random field on the integer lattice with
summable mixing weight `Σ k·φ(k) < ∞` satisfies the CLT along any site
sequence `F n` with exact normalization `σ_n² = Var(Σ_{F n} X)` and a
block-radius sequence `m n` satisfying the four elementary rate
conditions.  All probabilistic content is kernel-checked; the rate
conditions are the explicit ℤ²-counting versions of Bolthausen's
conditions. -/
theorem tendsto_gaussian_of_lattice_mixing
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    (hmix : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : ℕ → Finset (ℤ × ℤ)) (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, X a ω) ^ 2 ∂μ = σ n ^ 2)
    (m : ℕ → ℕ)
    (hr3 : Tendsto (fun n => ((F n).card : ℝ) * φ (m n + 1) / σ n)
      atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 3)
      atTop (𝓝 0))
    (hr1a : Tendsto (fun n => ((F n).card : ℝ) * tailT φ (m n) / σ n ^ 2)
      atTop (𝓝 0))
    (hr1b : Tendsto (fun n => ((F n).card : ℝ)
        * ((2 * m n + 1) ^ 2 / σ n ^ 2) ^ 2
        * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n))) atTop (𝓝 0))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ)
      = μ.map (fun ω => ∑ a ∈ F n, X a ω / σ n)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  -- instantiate the abstract blocking CLT
  apply tendsto_gaussian_of_blocking F
    (fun n a ω => X a ω / σ n)
    (fun n a ω => ∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)
    (fun n a => fieldSigma X {a})
    (fun n a => fieldSigma X ↑(farSet (F n) (m n) a))
    (fun n a => fieldSigma_le X hXm _)
    (fun n a => fieldSigma_le X hXm _)
    (fun n a => (measurable_fieldSigma_apply X (Set.mem_singleton a)).div_const _)
    ?hRloc ?hTm (CY := fun n a => C / σ n)
    (CT := fun n a => (2 * m n + 1) ^ 2 * C / σ n)
    ?hYb ?hTb ?hCY0 ?hcent (Cmom := 1) ?hmom ν hν ?h1 ?h2 ?h3
  case hRloc =>
    intro n a
    have heq : (fun ω => (∑ b ∈ F n, X b ω / σ n)
        - ∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)
        = fun ω => (∑ b ∈ farSet (F n) (m n) a, X b ω) / σ n := by
      funext ω
      have hsplit := Finset.sum_filter_add_sum_filter_not (F n)
        (fun b => m n + 1 ≤ distInf a b) (fun b => X b ω / σ n)
      rw [Finset.sum_div]
      rw [farSet] at *
      rw [nearSet]
      linarith
    rw [heq]
    exact (measurable_fieldSigma_sum X (farSet (F n) (m n) a)
      (le_refl _)).div_const _
  case hTm =>
    intro n a
    exact Finset.measurable_sum _ fun b _ => (hXm b).div_const _
  case hYb =>
    intro n a ω
    rw [abs_div, abs_of_pos (hσ n)]
    exact (div_le_div_iff_of_pos_right (hσ n)).mpr (hXb a ω)
  case hTb =>
    intro n a ω
    exact abs_nearSum_le hXb (F n) (m n) (hσ n) a ω
  case hCY0 =>
    intro n a
    exact div_nonneg hC0 (hσ n).le
  case hcent =>
    intro n a
    rw [integral_div, hXc a, zero_div]
  case hmom =>
    intro n
    -- E|S̄| ≤ (1 + E S̄²)/2 = 1
    have hSb : ∀ ω, |∑ a ∈ F n, X a ω / σ n|
        ≤ (F n).card * (C / σ n) := by
      intro ω
      calc |∑ a ∈ F n, X a ω / σ n|
          ≤ ∑ a ∈ F n, |X a ω / σ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ F n, C / σ n := by
            apply Finset.sum_le_sum
            intro a _
            rw [abs_div, abs_of_pos (hσ n)]
            exact (div_le_div_iff_of_pos_right (hσ n)).mpr (hXb a ω)
        _ = (F n).card * (C / σ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hSm : Measurable (fun ω => ∑ a ∈ F n, X a ω / σ n) :=
      Finset.measurable_sum _ fun a _ => (hXm a).div_const _
    have hSi : Integrable (fun ω => ∑ a ∈ F n, X a ω / σ n) μ :=
      Integrable.mono' (integrable_const _) hSm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact hSb ω)
    have hSsqi : Integrable (fun ω => (∑ a ∈ F n, X a ω / σ n) ^ 2) μ :=
      Integrable.mono' (integrable_const (((F n).card * (C / σ n)) ^ 2))
        (hSm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          apply pow_le_pow_left₀ (abs_nonneg _) (hSb ω))
    have hSsq : ∫ ω, (∑ a ∈ F n, X a ω / σ n) ^ 2 ∂μ = 1 := by
      have hdiv : ∀ ω, (∑ a ∈ F n, X a ω / σ n) ^ 2
          = (∑ a ∈ F n, X a ω) ^ 2 / σ n ^ 2 := by
        intro ω
        rw [← Finset.sum_div, div_pow]
      simp_rw [hdiv]
      rw [integral_div, hvar n]
      exact div_self (pow_ne_zero 2 (hσ n).ne')
    calc ∫ ω, |∑ a ∈ F n, X a ω / σ n| ∂μ
        ≤ ∫ ω, (1 + (∑ a ∈ F n, X a ω / σ n) ^ 2) / 2 ∂μ := by
          apply integral_mono hSi.abs
            (((integrable_const (1:ℝ)).add hSsqi).div_const 2)
          intro ω
          have h := sq_nonneg (|∑ a ∈ F n, X a ω / σ n| - 1)
          have h2 : |∑ a ∈ F n, X a ω / σ n| ^ 2
              = (∑ a ∈ F n, X a ω / σ n) ^ 2 := sq_abs _
          dsimp only [Pi.add_apply]
          nlinarith [abs_nonneg (∑ a ∈ F n, X a ω / σ n)]
      _ = 1 := by
          rw [integral_div, integral_add (integrable_const _) hSsqi,
            integral_const, hSsq]
          simp
  case h2 =>
    apply squeeze_zero
      (g := fun n => ((F n).card : ℝ)
        * (C ^ 3 * (2 * m n + 1) ^ 4) / σ n ^ 3)
    · intro n
      apply Finset.sum_nonneg
      intro a _
      apply integral_nonneg
      intro ω
      exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · intro n
      exact sum_integral_YT_sq_le hC0 hXm hXb (F n) (m n) (hσ n)
    · have hfact : ∀ n, ((F n).card : ℝ)
          * (C ^ 3 * (2 * m n + 1) ^ 4) / σ n ^ 3
          = C ^ 3 * (((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 3) := by
        intro n
        ring
      simp_rw [hfact]
      simpa using hr2.const_mul (C ^ 3)
  case h3 =>
    apply squeeze_zero
      (g := fun n => 16 * C * ((F n).card : ℝ) * φ (m n + 1) / σ n)
    · intro n
      apply Finset.sum_nonneg
      intro a _
      apply mul_nonneg
        (mul_nonneg (by norm_num) (div_nonneg hC0 (hσ n).le))
      exact @alphaMixCoef_nonneg Ω m0 μ inferInstance _ _
    · intro n
      exact sum_mix_le hC0 hmix (F n) (m n) (hσ n)
    · have hfact : ∀ n, 16 * C * ((F n).card : ℝ) * φ (m n + 1) / σ n
          = 16 * C * (((F n).card : ℝ) * φ (m n + 1) / σ n) := by
        intro n
        ring
      simp_rw [hfact]
      simpa using hr3.const_mul (16 * C)
  case h1 =>
    -- E|1 − ΣY_aT_a| → 0 via the L²→L¹ bridge
    set Z : ℕ → Ω → ℝ := fun n ω =>
      1 - ∑ a ∈ F n, (X a ω / σ n)
        * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n) with hZ_def
    set Dn : ℕ → ℝ := fun n => (2 * m n + 1) ^ 2 * C ^ 2 / σ n ^ 2
      with hDn_def
    have hWb : ∀ n a ω, |(X a ω / σ n)
        * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)| ≤ Dn n := by
      intro n a ω
      have h1 : |X a ω / σ n| ≤ C / σ n := by
        rw [abs_div, abs_of_pos (hσ n)]
        exact (div_le_div_iff_of_pos_right (hσ n)).mpr (hXb a ω)
      have h2 := abs_nearSum_le hXb (F n) (m n) (hσ n) a ω
      calc |(X a ω / σ n) * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)|
          = |X a ω / σ n| * |∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n| :=
            abs_mul _ _
        _ ≤ (C / σ n) * ((2 * m n + 1) ^ 2 * C / σ n) := by
            apply mul_le_mul h1 h2 (abs_nonneg _)
              (div_nonneg hC0 (hσ n).le)
        _ = Dn n := by
            rw [hDn_def]
            field_simp
    have hZb : ∀ n ω, |Z n ω| ≤ 1 + (F n).card * Dn n := by
      intro n ω
      rw [hZ_def]
      calc |1 - ∑ a ∈ F n, (X a ω / σ n)
              * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)|
          ≤ |(1:ℝ)| + |∑ a ∈ F n, (X a ω / σ n)
              * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)| := abs_sub _ _
        _ ≤ 1 + (F n).card * Dn n := by
            rw [abs_one]
            gcongr
            calc |∑ a ∈ F n, (X a ω / σ n)
                  * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)|
                ≤ ∑ a ∈ F n, |(X a ω / σ n)
                  * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _a ∈ F n, Dn n :=
                  Finset.sum_le_sum fun a _ => hWb n a ω
              _ = (F n).card * Dn n := by
                  rw [Finset.sum_const, nsmul_eq_mul]
    have hZm : ∀ n, Measurable (Z n) := by
      intro n
      rw [hZ_def]
      apply Measurable.sub measurable_const
      apply Finset.measurable_sum
      intro a _
      exact ((hXm a).div_const _).mul
        (Finset.measurable_sum _ fun b _ => (hXm b).div_const _)
    have hZi : ∀ n, Integrable (Z n) μ := fun n =>
      Integrable.mono' (integrable_const _) (hZm n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact hZb n ω)
    have hZsqi : ∀ n, Integrable (fun ω => Z n ω ^ 2) μ := fun n =>
      Integrable.mono' (integrable_const ((1 + (F n).card * Dn n) ^ 2))
        ((hZm n).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          apply pow_le_pow_left₀ (abs_nonneg _) (hZb n ω))
    apply tendsto_integral_abs_of_sq Z hZi hZsqi
    -- E[Z²] = bias² + Var V → 0
    apply squeeze_zero
      (g := fun n => (32 * C ^ 2 * ((F n).card : ℝ)
          * tailT φ (m n) / σ n ^ 2) ^ 2
        + C ^ 4 * (((F n).card : ℝ) * ((2 * m n + 1) ^ 2 / σ n ^ 2) ^ 2
            * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n))))
    · intro n
      exact integral_nonneg fun ω => sq_nonneg _
    · intro n
      -- the decomposition E[Z²] = (1 − E V)² + Var V
      set V : Ω → ℝ := fun ω => ∑ a ∈ F n, (X a ω / σ n)
        * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n) with hV_def
      have hVm : Measurable V := by
        rw [hV_def]
        apply Finset.measurable_sum
        intro a _
        exact ((hXm a).div_const _).mul
          (Finset.measurable_sum _ fun b _ => (hXm b).div_const _)
      have hVb : ∀ ω, |V ω| ≤ (F n).card * Dn n := by
        intro ω
        rw [hV_def]
        calc |∑ a ∈ F n, (X a ω / σ n)
              * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)|
            ≤ ∑ a ∈ F n, |(X a ω / σ n)
              * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a ∈ F n, Dn n := Finset.sum_le_sum fun a _ => hWb n a ω
          _ = (F n).card * Dn n := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hVi : Integrable V μ :=
        Integrable.mono' (integrable_const _) hVm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            exact hVb ω)
      have hVsqi : Integrable (fun ω => V ω ^ 2) μ :=
        Integrable.mono' (integrable_const (((F n).card * Dn n) ^ 2))
          (hVm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_pow]
            apply pow_le_pow_left₀ (abs_nonneg _) (hVb ω))
      have hexp : ∫ ω, Z n ω ^ 2 ∂μ
          = (1 - ∫ ω, V ω ∂μ) ^ 2
            + ((∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2) := by
        have hpt : ∀ ω, Z n ω ^ 2 = 1 - 2 * V ω + V ω ^ 2 := by
          intro ω
          rw [hZ_def, hV_def]
          dsimp only
          ring
        simp_rw [hpt]
        have hI1 : Integrable (fun ω => 1 - 2 * V ω) μ :=
          Integrable.mono' (integrable_const (1 + 2 * ((F n).card * Dn n)))
            (measurable_const.sub (hVm.const_mul 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs]
              have := hVb ω
              have := abs_le.mp this
              rw [abs_le]
              constructor <;> nlinarith [this.1, this.2])
        rw [integral_add hI1 hVsqi]
        rw [integral_sub (integrable_const _) (hVi.const_mul 2),
          integral_const, integral_const_mul]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        ring
      rw [hexp]
      have hbias := abs_one_sub_integral_V_le hC0 hXm hXb hXc hφ0 hφsum
        hmix (F n) (m n) (hσ n) (hvar n)
      have hvarV := abs_var_V_le hC0 hXm hXb hφ0 hφsum hmix
        (F n) (m n) (hσ n)
      apply add_le_add
      · -- (1 − E V)² ≤ bias²
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        exact hbias
      · -- Var V ≤ C⁴ · rate term
        calc (∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2
            ≤ |(∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2| := le_abs_self _
          _ ≤ ((F n).card : ℝ)
              * ((2 * m n + 1) ^ 2 * C ^ 2 / σ n ^ 2) ^ 2
              * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n)) := hvarV
          _ = C ^ 4 * (((F n).card : ℝ)
              * ((2 * m n + 1) ^ 2 / σ n ^ 2) ^ 2
              * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n))) := by
              ring
    · -- the rate sum vanishes
      have hb2 : Tendsto (fun n => (32 * C ^ 2 * ((F n).card : ℝ)
          * tailT φ (m n) / σ n ^ 2) ^ 2) atTop (𝓝 0) := by
        have hb : Tendsto (fun n => 32 * C ^ 2
            * (((F n).card : ℝ) * tailT φ (m n) / σ n ^ 2))
            atTop (𝓝 0) := by
          simpa using hr1a.const_mul (32 * C ^ 2)
        have hsq := hb.mul hb
        rw [mul_zero] at hsq
        refine hsq.congr fun n => ?_
        ring
      have hv2 : Tendsto (fun n => C ^ 4
          * (((F n).card : ℝ) * ((2 * m n + 1) ^ 2 / σ n ^ 2) ^ 2
            * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n))))
          atTop (𝓝 0) := by
        simpa using hr1b.const_mul (C ^ 4)
      simpa using hb2.add hv2

end LatticeCLT


/-! ## Convenience corollary: exponentially mixing fields -/

section ExpDecay

open MeasureTheory Filter Topology

variable {Ω : Type*}

/-- `tailT` is antitone in the cutoff. -/
lemma tailT_anti {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    {m m' : ℕ} (h : m ≤ m') : tailT φ m' ≤ tailT φ m := by
  unfold tailT
  have hsl : ∀ (j : ℕ), Summable (fun k : ℕ =>
      if j + 1 ≤ k then (k : ℝ) * φ k else 0) := by
    intro j
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hφsum
    · split
      · exact mul_nonneg (Nat.cast_nonneg k) (hφ0 k)
      · exact le_rfl
    · split
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg k) (hφ0 k)
  apply (hsl m').tsum_mono (hsl m)
  intro k
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact mul_nonneg (Nat.cast_nonneg k) (hφ0 k)
  · exact le_rfl

/-- Summability of the exponential mixing weight `k·C_μ·e^{−ck}`. -/
lemma summable_nat_mul_expDecay {Cμ c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => (k : ℝ) * (Cμ * Real.exp (-c * k))) := by
  have hgeom : Summable (fun k : ℕ => (k : ℝ) ^ 1 * (Real.exp (-c)) ^ k) := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_lt_one_iff]
    linarith
  have heq : (fun k : ℕ => (k : ℝ) * (Cμ * Real.exp (-c * k)))
      = fun k : ℕ => Cμ * ((k : ℝ) ^ 1 * (Real.exp (-c)) ^ k) := by
    funext k
    rw [← Real.exp_nat_mul]
    have : (k : ℝ) * (-c) = -c * k := by ring
    rw [this]
    ring
  rw [heq]
  exact hgeom.mul_left Cμ

/-- **Exponential-decay convenience corollary** (the `ExpDecayMixing`
form of the lattice CLT): for a centered bounded field on `ℤ²` with
exponential mixing `α(σ(X_P), σ(X_Q)) ≤ C_μ·e^{−ck}` at separation
`k` (the conclusion packaged by `ExpDecayMixing` /
`alpha_of_expDecay`), the four rate conditions of
`tendsto_gaussian_of_lattice_mixing` reduce to three natural
hypotheses on the block radii: `m_n → ∞`, `m_n⁸/|F_n| → 0`, and
`√|F_n|·e^{−c m_n} → 0` (e.g. any `m_n ≍ |F_n|^{1/9}` works), plus
the variance-growth condition `c₀·|F_n| ≤ σ_n²`. -/
theorem tendsto_gaussian_of_lattice_expDecay
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {Cμ c : ℝ} (hCμ : 0 ≤ Cμ) (hc : 0 < c)
    (hmix : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q)
        ≤ Cμ * Real.exp (-c * k))
    (F : ℕ → Finset (ℤ × ℤ)) (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, X a ω) ^ 2 ∂μ = σ n ^ 2)
    (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    (hpoly : Tendsto (fun n => ((m n : ℝ)) ^ 8 / ((F n).card : ℝ))
      atTop (𝓝 0))
    (hexp : Tendsto (fun n => Real.sqrt ((F n).card : ℝ)
      * Real.exp (-c * (m n + 1))) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgrow : ∀ n, c₀ * ((F n).card : ℝ) ≤ σ n ^ 2)
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ)
      = μ.map (fun ω => ∑ a ∈ F n, X a ω / σ n)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  set φ : ℕ → ℝ := fun k => Cμ * Real.exp (-c * k) with hφ_def
  have hφ0 : ∀ k, 0 ≤ φ k := fun k =>
    mul_nonneg hCμ (Real.exp_pos _).le
  have hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k) :=
    summable_nat_mul_expDecay hc
  -- common facts
  have hcard0 : ∀ n, (0:ℝ) ≤ ((F n).card : ℝ) := fun n => Nat.cast_nonneg _
  have hσsq : ∀ n, Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ) ≤ σ n := by
    intro n
    have h1 : Real.sqrt (c₀ * ((F n).card : ℝ)) ≤ Real.sqrt (σ n ^ 2) :=
      Real.sqrt_le_sqrt (hgrow n)
    rw [Real.sqrt_sq (hσ n).le, Real.sqrt_mul hc₀.le] at h1
    exact h1
  have hT0 : (0:ℝ) ≤ tailT φ 0 := tailT_nonneg hφ0 0
  -- m ≥ 1 eventually
  have hm1 : ∀ᶠ n in atTop, 1 ≤ m n := hm.eventually_ge_atTop 1
  apply tendsto_gaussian_of_lattice_mixing X hC0 hXm hXb hXc hφ0 hφsum
    hmix F σ hσ hvar m ?hr3 ?hr2 ?hr1a ?hr1b ν hν
  case hr3 =>
    -- card·φ(m+1)/σ ≤ (Cμ/√c₀)·√card·e^{−c(m+1)}
    apply squeeze_zero' (g := fun n => Cμ / Real.sqrt c₀
      * (Real.sqrt ((F n).card : ℝ) * Real.exp (-c * (m n + 1))))
    · filter_upwards with n
      apply div_nonneg (mul_nonneg (hcard0 n) (hφ0 _)) (hσ n).le
    · filter_upwards with n
      have hs := hσsq n
      have hsq : Real.sqrt ((F n).card : ℝ)
          * Real.sqrt ((F n).card : ℝ) = ((F n).card : ℝ) :=
        Real.mul_self_sqrt (hcard0 n)
      have hexp_pos := Real.exp_pos (-c * (m n + 1))
      have hc₀s : (0:ℝ) < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
      rw [hφ_def]
      dsimp only
      rw [div_le_iff₀ (hσ n)]
      have hφcast : Cμ * Real.exp (-c * ((m n + 1 : ℕ) : ℝ))
          = Cμ * Real.exp (-c * ((m n : ℝ) + 1)) := by
        push_cast
        try ring
      rw [hφcast]
      have key : ((F n).card : ℝ) * Real.sqrt c₀
          ≤ Real.sqrt ((F n).card : ℝ) * σ n := by
        nlinarith [Real.sqrt_nonneg ((F n).card : ℝ), hs, hsq]
      have hfac : (0:ℝ) ≤ Cμ * Real.exp (-c * ((m n : ℝ) + 1)) :=
        mul_nonneg hCμ (Real.exp_pos _).le
      calc ((F n).card : ℝ) * (Cμ * Real.exp (-c * ((m n : ℝ) + 1)))
          = (Cμ * Real.exp (-c * ((m n : ℝ) + 1))) * ((F n).card : ℝ) := by
            ring
        _ ≤ (Cμ * Real.exp (-c * ((m n : ℝ) + 1)))
            * (Real.sqrt ((F n).card : ℝ) * σ n / Real.sqrt c₀) := by
            apply mul_le_mul_of_nonneg_left _ hfac
            rw [le_div_iff₀ hc₀s]
            nlinarith [key]
        _ = Cμ / Real.sqrt c₀ * (Real.sqrt ((F n).card : ℝ)
            * Real.exp (-c * ((m n : ℝ) + 1))) * σ n := by
            field_simp
            try ring
    · have := hexp.const_mul (Cμ / Real.sqrt c₀)
      simpa using this
  case hr1a =>
    -- card·tailT(m)/σ² ≤ tailT(m)/c₀
    apply squeeze_zero' (g := fun n => tailT φ (m n) / c₀)
    · filter_upwards with n
      apply div_nonneg (mul_nonneg (hcard0 n) (tailT_nonneg hφ0 _))
        (sq_nonneg _)
    · filter_upwards with n
      rw [div_le_div_iff₀ (pow_pos (hσ n) 2) hc₀]
      nlinarith [hgrow n, tailT_nonneg hφ0 (m n), hcard0 n,
        sq_nonneg (σ n)]
    · have htail : Tendsto (fun n => tailT φ (m n)) atTop (𝓝 0) :=
        (tendsto_tailT hφsum).comp hm
      simpa using htail.div_const c₀
  case hr2 =>
    -- card·(2m+1)⁴/σ³ ≤ (81/(c₀√c₀))·(m⁴/√card)  eventually (m ≥ 1)
    have hm4 : Tendsto (fun n => ((m n : ℝ)) ^ 4
        / Real.sqrt ((F n).card : ℝ)) atTop (𝓝 0) := by
      have hsq := hpoly.sqrt
      rw [Real.sqrt_zero] at hsq
      refine hsq.congr fun n => ?_
      rw [show ((m n : ℝ)) ^ 8 = (((m n : ℝ)) ^ 4) ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    apply squeeze_zero' (g := fun n => 81 / (c₀ * Real.sqrt c₀)
      * (((m n : ℝ)) ^ 4 / Real.sqrt ((F n).card : ℝ)))
    · filter_upwards with n
      apply div_nonneg (mul_nonneg (hcard0 n) (by positivity))
        (pow_pos (hσ n) 3).le
    · filter_upwards [hm1] with n hn
      rcases Nat.eq_zero_or_pos (F n).card with h0 | hpos
      · rw [h0]
        simp only [Nat.cast_zero, zero_mul, zero_div]
        apply mul_nonneg
        · apply div_nonneg (by norm_num)
          exact mul_nonneg hc₀.le (Real.sqrt_nonneg _)
        · apply div_nonneg (by positivity) (Real.sqrt_nonneg _)
      · have hcardpos : (0:ℝ) < ((F n).card : ℝ) := by
          exact_mod_cast hpos
        have hs := hσsq n
        have hsqc : Real.sqrt ((F n).card : ℝ)
            * Real.sqrt ((F n).card : ℝ) = ((F n).card : ℝ) :=
          Real.mul_self_sqrt (hcard0 n)
        have hsc₀ : Real.sqrt c₀ * Real.sqrt c₀ = c₀ :=
          Real.mul_self_sqrt hc₀.le
        have hscpos : (0:ℝ) < Real.sqrt ((F n).card : ℝ) :=
          Real.sqrt_pos.mpr hcardpos
        have hc₀spos : (0:ℝ) < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
        have hmr : (1:ℝ) ≤ (m n : ℝ) := by exact_mod_cast hn
        have hmono : (2 * (m n : ℝ) + 1) ^ 4 ≤ 81 * ((m n : ℝ)) ^ 4 := by
          have h3 : (2 * (m n : ℝ) + 1) ≤ 3 * (m n : ℝ) := by linarith
          calc (2 * (m n : ℝ) + 1) ^ 4 ≤ (3 * (m n : ℝ)) ^ 4 := by
                apply pow_le_pow_left₀ (by linarith) h3
            _ = 81 * ((m n : ℝ)) ^ 4 := by ring
        have ht0 : (0:ℝ) ≤ Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ) :=
          mul_nonneg hc₀spos.le hscpos.le
        have hcube : (Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ)) ^ 3
            ≤ σ n ^ 3 := pow_le_pow_left₀ ht0 hs 3
        have hcube_val : (Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ)) ^ 3
            = c₀ * Real.sqrt c₀ * (((F n).card : ℝ)
              * Real.sqrt ((F n).card : ℝ)) := by
          have e1 : (Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ)) ^ 3
              = (Real.sqrt c₀ * Real.sqrt c₀) * Real.sqrt c₀
                * ((Real.sqrt ((F n).card : ℝ)
                  * Real.sqrt ((F n).card : ℝ))
                  * Real.sqrt ((F n).card : ℝ)) := by ring
          rw [e1, hsc₀, hsqc]
        rw [div_le_iff₀ (pow_pos (hσ n) 3)]
        have hrhs : 81 / (c₀ * Real.sqrt c₀)
            * (((m n : ℝ)) ^ 4 / Real.sqrt ((F n).card : ℝ)) * σ n ^ 3
            = 81 * ((m n : ℝ)) ^ 4 * σ n ^ 3
              / (c₀ * Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ)) := by
          field_simp
        rw [hrhs, le_div_iff₀ (by positivity)]
        have key : ((F n).card : ℝ)
            * (c₀ * Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ))
            ≤ σ n ^ 3 := by
          calc ((F n).card : ℝ)
              * (c₀ * Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ))
              = c₀ * Real.sqrt c₀ * (((F n).card : ℝ)
                * Real.sqrt ((F n).card : ℝ)) := by ring
            _ = (Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ)) ^ 3 :=
                hcube_val.symm
            _ ≤ σ n ^ 3 := hcube
        calc ((F n).card : ℝ) * (2 * (m n : ℝ) + 1) ^ 4
              * (c₀ * Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ))
            = (2 * (m n : ℝ) + 1) ^ 4 * (((F n).card : ℝ)
              * (c₀ * Real.sqrt c₀ * Real.sqrt ((F n).card : ℝ))) := by
              ring
          _ ≤ (81 * ((m n : ℝ)) ^ 4) * σ n ^ 3 := by
              apply mul_le_mul hmono key
                (mul_nonneg (hcard0 n) (by positivity)) (by positivity)
          _ = 81 * ((m n : ℝ)) ^ 4 * σ n ^ 3 := by ring
    · simpa using hm4.const_mul (81 / (c₀ * Real.sqrt c₀))
  case hr1b =>
    set T0 : ℝ := tailT φ 0 with hT0_def
    set K : ℝ := 81 * (162 + 96 * T0) / c₀ ^ 2 with hK_def
    apply squeeze_zero' (g := fun n => K * (((m n : ℝ)) ^ 8
      / ((F n).card : ℝ)))
    · filter_upwards with n
      have h1 : (0:ℝ) ≤ ((2 * (m n : ℝ) + 1) ^ 2 / σ n ^ 2) ^ 2 :=
        sq_nonneg _
      have h2 : (0:ℝ) ≤ 2 * (6 * (m n : ℝ) + 3) ^ 2
          + 96 * tailT φ (m n) := by
        have := tailT_nonneg hφ0 (m n)
        positivity
      exact mul_nonneg (mul_nonneg (hcard0 n) h1) h2
    · filter_upwards [hm1] with n hn
      rcases Nat.eq_zero_or_pos (F n).card with h0 | hpos
      · rw [h0]
        simp only [Nat.cast_zero, zero_mul, div_zero, mul_zero]
        exact le_rfl
      · have hcardpos : (0:ℝ) < ((F n).card : ℝ) := by
          exact_mod_cast hpos
        have hmr : (1:ℝ) ≤ (m n : ℝ) := by exact_mod_cast hn
        have htail_le : tailT φ (m n) ≤ T0 := by
          rw [hT0_def]
          exact tailT_anti hφ0 hφsum (Nat.zero_le _)
        have htail0 : 0 ≤ tailT φ (m n) := tailT_nonneg hφ0 _
        have hT00 : (0:ℝ) ≤ T0 := by
          rw [hT0_def]
          exact tailT_nonneg hφ0 0
        have hσ4 : c₀ ^ 2 * ((F n).card : ℝ) ^ 2 ≤ σ n ^ 4 := by
          have h := hgrow n
          have h2 := mul_le_mul h h
            (mul_nonneg hc₀.le (hcard0 n)) (sq_nonneg (σ n))
          nlinarith [h2]
        have h1 : (2 * (m n : ℝ) + 1) ^ 4 ≤ 81 * ((m n : ℝ)) ^ 4 := by
          have h3 : (2 * (m n : ℝ) + 1) ≤ 3 * (m n : ℝ) := by linarith
          calc (2 * (m n : ℝ) + 1) ^ 4 ≤ (3 * (m n : ℝ)) ^ 4 := by
                apply pow_le_pow_left₀ (by linarith) h3
            _ = 81 * ((m n : ℝ)) ^ 4 := by ring
        have h2 : (6 * (m n : ℝ) + 3) ^ 2 ≤ 81 * ((m n : ℝ)) ^ 2 := by
          have h9 : (6 * (m n : ℝ) + 3) ≤ 9 * (m n : ℝ) := by linarith
          calc (6 * (m n : ℝ) + 3) ^ 2 ≤ (9 * (m n : ℝ)) ^ 2 := by
                apply pow_le_pow_left₀ (by linarith) h9
            _ = 81 * ((m n : ℝ)) ^ 2 := by ring
        have hbr : 2 * (6 * (m n : ℝ) + 3) ^ 2 + 96 * tailT φ (m n)
            ≤ (162 + 96 * T0) * ((m n : ℝ)) ^ 2 := by
          have hT0m : 96 * tailT φ (m n)
              ≤ 96 * T0 * ((m n : ℝ)) ^ 2 := by
            nlinarith [htail_le, htail0, hmr]
          nlinarith [h2]
        have hnum : (2 * (m n : ℝ) + 1) ^ 4
            * (2 * (6 * (m n : ℝ) + 3) ^ 2 + 96 * tailT φ (m n))
            ≤ 81 * (162 + 96 * T0) * ((m n : ℝ)) ^ 8 := by
          calc (2 * (m n : ℝ) + 1) ^ 4
                * (2 * (6 * (m n : ℝ) + 3) ^ 2 + 96 * tailT φ (m n))
              ≤ (81 * ((m n : ℝ)) ^ 4)
                * ((162 + 96 * T0) * ((m n : ℝ)) ^ 2) := by
                apply mul_le_mul h1 hbr _ (by positivity)
                positivity
            _ = 81 * (162 + 96 * T0) * ((m n : ℝ)) ^ 6 := by ring
            _ ≤ 81 * (162 + 96 * T0) * ((m n : ℝ)) ^ 8 := by
                have hm68 : ((m n : ℝ)) ^ 6 ≤ ((m n : ℝ)) ^ 8 := by
                  calc ((m n : ℝ)) ^ 6 = ((m n : ℝ)) ^ 6 * 1 := by ring
                    _ ≤ ((m n : ℝ)) ^ 6 * ((m n : ℝ)) ^ 2 := by
                        apply mul_le_mul_of_nonneg_left _ (by positivity)
                        nlinarith [hmr]
                    _ = ((m n : ℝ)) ^ 8 := by ring
                apply mul_le_mul_of_nonneg_left hm68
                have : (0:ℝ) ≤ 162 + 96 * T0 := by linarith
                positivity
        have hlhs : ((F n).card : ℝ)
            * ((2 * (m n : ℝ) + 1) ^ 2 / σ n ^ 2) ^ 2
            * (2 * (6 * (m n : ℝ) + 3) ^ 2 + 96 * tailT φ (m n))
            = ((F n).card : ℝ) * (2 * (m n : ℝ) + 1) ^ 4
              * (2 * (6 * (m n : ℝ) + 3) ^ 2 + 96 * tailT φ (m n))
              / σ n ^ 4 := by
          have hσn := (hσ n).ne'
          field_simp
          try ring
        rw [hlhs, hK_def, div_le_iff₀ (pow_pos (hσ n) 4)]
        have hrhs2 : 81 * (162 + 96 * T0) / c₀ ^ 2
            * (((m n : ℝ)) ^ 8 / ((F n).card : ℝ)) * σ n ^ 4
            = 81 * (162 + 96 * T0) * ((m n : ℝ)) ^ 8 * σ n ^ 4
              / (c₀ ^ 2 * ((F n).card : ℝ)) := by
          have hc₀n := hc₀.ne'
          have hcn := hcardpos.ne'
          field_simp
          try ring
        rw [hrhs2, le_div_iff₀ (mul_pos (pow_pos hc₀ 2) hcardpos)]
        have hbrnn : (0:ℝ) ≤ 2 * (6 * (m n : ℝ) + 3) ^ 2
            + 96 * tailT φ (m n) := by positivity
        calc ((F n).card : ℝ) * (2 * (m n : ℝ) + 1) ^ 4
              * (2 * (6 * (m n : ℝ) + 3) ^ 2 + 96 * tailT φ (m n))
              * (c₀ ^ 2 * ((F n).card : ℝ))
            = ((2 * (m n : ℝ) + 1) ^ 4
              * (2 * (6 * (m n : ℝ) + 3) ^ 2 + 96 * tailT φ (m n)))
              * (c₀ ^ 2 * ((F n).card : ℝ) ^ 2) := by ring
          _ ≤ (81 * (162 + 96 * T0) * ((m n : ℝ)) ^ 8) * σ n ^ 4 := by
              apply mul_le_mul hnum hσ4 (by positivity)
              have : (0:ℝ) ≤ 162 + 96 * T0 := by linarith
              positivity
          _ = 81 * (162 + 96 * T0) * ((m n : ℝ)) ^ 8 * σ n ^ 4 := by
              ring
    · simpa using hpoly.const_mul K

end ExpDecay



end SteinGate
