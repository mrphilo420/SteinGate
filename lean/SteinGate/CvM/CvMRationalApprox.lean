/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Every point of `cvmProcessRel` is approximated by a rational point, quantitatively

Combines `CvMRationalClose.lean`'s close-and-matching rational point with
`CvMCornerCdfLipschitz.lean`'s Lipschitz bound: since `cvmInd` matches *exactly* at the
constructed rational point (for every sample simultaneously), the only remaining
discrepancy between `cvmProcessRel l0 n (c,q) ω` and `cvmProcessRel l0 n (c,pt) ω` is the
`cornerCdf` correction term — a *constant* (not depending on the sample index), bounded via
the Lipschitz property. This gives a genuine quantitative approximation:
`|cvmProcessRel l0 n (c,q) ω − cvmProcessRel l0 n (c,pt) ω| ≤ √n · d · δ`, for any `δ > 0`
controlling how close `q` is to `pt` coordinatewise.
-/
import Mathlib
import SteinGate.CvM.CvMRationalClose
import SteinGate.CvM.CvMRationalMatch
import SteinGate.CvM.CvMCornerCdfLipschitz

open SteinGate

namespace SteinGate

open Set

/-- **The composed close-and-matching rational point, across all `d` coordinates and `n`
samples.** -/
theorem exists_ratPoint_close_matching_cornerLe {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (hX : ∀ i k, X i k ∈ Icc (0:ℝ) 1)
    (pt : Fin d → Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (q : Fin d → ℚ) (hq : ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1),
      (∀ i, cornerLe c (X i) (fun k => ((ratPoint q hq) k : ℝ))
        ↔ cornerLe c (X i) (fun k => (pt k : ℝ)))
      ∧ ∀ k, |(pt k : ℝ) - (q k : ℝ)| < δ := by
  have hchoice : ∀ k : Fin d, ∃ q : ℚ, (q : ℝ) ∈ Icc (0:ℝ) 1 ∧
      (∀ t ∈ (Finset.univ.image (fun i => X i k)),
        ((if c k then (q:ℝ) ≤ t else t ≤ (q:ℝ)) ↔ (if c k then (pt k : ℝ) ≤ t else t ≤ (pt k:ℝ))))
      ∧ |(pt k : ℝ) - (q:ℝ)| < δ := by
    intro k
    apply exists_rat_matching_close_cornerCoord
    · intro t ht
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ht
      rw [← hi]; exact hX i k
    · exact (pt k).2
    · exact hδ
  choose q hq1 hq2 hq3 using hchoice
  refine ⟨q, hq1, ?_, hq3⟩
  intro i
  unfold cornerLe ratPoint
  simp only
  constructor
  · intro h k
    have hmem : X i k ∈ (Finset.univ.image (fun j => X j k)) :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact (hq2 k (X i k) hmem).mp (h k)
  · intro h k
    have hmem : X i k ∈ (Finset.univ.image (fun j => X j k)) :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact (hq2 k (X i k) hmem).mpr (h k)

/-- **The cocycle-style identity: the increment difference is a constant, equal to the
negative `cornerCdf` difference.** Since `cvmInd` matches exactly (`hmatch`), the only
surviving term is the `cornerCdf` correction. -/
private theorem cvmIncrement_sub_of_cvmInd_eq {d : ℕ} (c : Corner d) (l0 : CvMIndex d)
    (pt1 pt2 : Fin d → Icc (0:ℝ) 1) (a : Fin d → ℝ)
    (hmatch : cvmInd (c, pt1) a = cvmInd (c, pt2) a) :
    cvmIncrement (c, pt1) l0 a - cvmIncrement (c, pt2) l0 a
      = cornerCdf c (fun k => (pt2 k : ℝ)) - cornerCdf c (fun k => (pt1 k : ℝ)) := by
  unfold cvmIncrement CvMIndex.pt
  simp only
  rw [hmatch]
  ring

/-- **The main quantitative approximation.** For any `pt`, `δ > 0`, and sample `ω`, there
is a rational-coordinate `q` with `|cvmProcessRel l0 n (c,q) ω − cvmProcessRel l0 n (c,pt)
ω| ≤ (n:ℝ).sqrt * d * δ`. -/
theorem exists_ratPoint_cvmProcessRel_approx {d n : ℕ} (l0 : CvMIndex d) (c : Corner d)
    (pt : Fin d → Icc (0:ℝ) 1) (ω : Fin n → (Fin d → ℝ))
    (hω : ∀ i k, ω i k ∈ Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (q : Fin d → ℚ) (hq : ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1),
      |cvmProcessRel l0 n (c, ratPoint q hq) ω - cvmProcessRel l0 n (c, pt) ω|
        ≤ (n : ℝ).sqrt * d * δ := by
  obtain ⟨q, hq, hqmatch, hqclose⟩ := exists_ratPoint_close_matching_cornerLe c ω hω pt δ hδ
  refine ⟨q, hq, ?_⟩
  have hind_eq : ∀ i, cvmInd (c, ratPoint q hq) (ω i) = cvmInd (c, pt) (ω i) := by
    intro i
    unfold cvmInd
    exact if_congr (hqmatch i) rfl rfl
  have hconst : ∀ i, cvmIncrement (c, ratPoint q hq) l0 (ω i) - cvmIncrement (c, pt) l0 (ω i)
      = cornerCdf c (fun k => (pt k : ℝ)) - cornerCdf c (fun k => ((ratPoint q hq) k : ℝ)) :=
    fun i => cvmIncrement_sub_of_cvmInd_eq c l0 (ratPoint q hq) pt (ω i) (hind_eq i)
  have hcdf_bound : |cornerCdf c (fun k => (pt k : ℝ)) - cornerCdf c (fun k => ((ratPoint q hq) k : ℝ))|
      ≤ (d : ℝ) * δ := by
    refine (abs_cornerCdf_sub_cornerCdf_le c _ _ (fun k => (pt k).2) (fun k => hq k)).trans ?_
    calc ∑ k : Fin d, |(pt k : ℝ) - (q k : ℝ)| ≤ ∑ _k : Fin d, δ :=
          Finset.sum_le_sum (fun k _ => le_of_lt (hqclose k))
      _ = (d : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  unfold cvmProcessRel
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [abs_mul]
  calc |(n:ℝ)⁻¹.sqrt| * |(n:ℝ) * (cornerCdf c (fun k => (pt k : ℝ))
        - cornerCdf c (fun k => ((ratPoint q hq) k : ℝ)))|
      = (n:ℝ)⁻¹.sqrt * ((n:ℝ) * |cornerCdf c (fun k => (pt k : ℝ))
        - cornerCdf c (fun k => ((ratPoint q hq) k : ℝ))|) := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ (n:ℝ)⁻¹.sqrt * ((n:ℝ) * ((d:ℝ) * δ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_left hcdf_bound (Nat.cast_nonneg n)
    _ = (n:ℝ).sqrt * (d:ℝ) * δ := by
        rcases Nat.eq_zero_or_pos n with hn0 | hn0
        · simp [hn0]
        · have hnR : (0:ℝ) < n := by exact_mod_cast hn0
          have hkey : (n:ℝ)⁻¹.sqrt * (n:ℝ) = (n:ℝ).sqrt := by
            rw [Real.sqrt_inv, inv_mul_eq_div, eq_comm,
              eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr hnR))]
            exact Real.mul_self_sqrt hnR.le
          calc (n:ℝ)⁻¹.sqrt * ((n:ℝ) * ((d:ℝ) * δ))
              = (n:ℝ)⁻¹.sqrt * (n:ℝ) * ((d:ℝ) * δ) := by ring
            _ = (n:ℝ).sqrt * ((d:ℝ) * δ) := by rw [hkey]
            _ = (n:ℝ).sqrt * (d:ℝ) * δ := by ring

/-- **Any upper bound for `cvmProcessRel` over rational-coordinate points is an upper
bound everywhere.** This is the key consequence: combined with `le_csSup` applied to the
(bounded, hence `sSup`-admitting) set of rational-coordinate values, it shows
`sSup {cvmProcessRel l0 n j ω | j : CvMIndex d} = sSup` over the countable rational-grid
subset — a countable supremum, hence measurable in `ω` — resolving the measurability
question `SltDudley.lean`'s inapplicable continuity-based reduction was meant to answer. -/
theorem cvmProcessRel_le_of_ratPoint_le {d n : ℕ} (l0 : CvMIndex d) (c : Corner d)
    (pt : Fin d → Icc (0:ℝ) 1) (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Icc (0:ℝ) 1)
    (M : ℝ) (hM : ∀ (q : Fin d → ℚ) (hq : ∀ k, (q k : ℝ) ∈ Icc (0:ℝ) 1),
      cvmProcessRel l0 n (c, ratPoint q hq) ω ≤ M) :
    cvmProcessRel l0 n (c, pt) ω ≤ M := by
  by_contra hcon
  push Not at hcon
  set ε := cvmProcessRel l0 n (c, pt) ω - M with hεdef
  have hε_pos : 0 < ε := by linarith
  set C := (n : ℝ).sqrt * (d : ℝ) with hCdef
  have hC_nonneg : 0 ≤ C := by positivity
  set δ := ε / (2 * (C + 1)) with hδdef
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨q, hq, happrox⟩ := exists_ratPoint_cvmProcessRel_approx l0 c pt ω hω δ hδ_pos
  have hCδ_lt : C * δ < ε := by
    have h2C1 : (0:ℝ) < 2 * (C + 1) := by positivity
    have heq : C * δ = (C * ε) / (2 * (C + 1)) := by rw [hδdef]; ring
    rw [heq, div_lt_iff₀ h2C1]
    nlinarith [hε_pos, hC_nonneg]
  have hq_le_M : cvmProcessRel l0 n (c, ratPoint q hq) ω ≤ M := hM q hq
  have habs := abs_le.mp happrox
  have hstep : cvmProcessRel l0 n (c, pt) ω ≤ cvmProcessRel l0 n (c, ratPoint q hq) ω + C * δ := by
    have := habs.1
    rw [hCdef]
    linarith
  linarith

end SteinGate
