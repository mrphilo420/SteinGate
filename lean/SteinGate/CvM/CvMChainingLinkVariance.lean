/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The chaining-link variance bound, from the combined grid

`OPEN_OBLIGATIONS.md` Obligation #11's vdV&W Theorem 2.5.2 route needs, as its next step after
`CvMCombinedGrid.lean::cornerLe_and_cornerCdf_grid`, a way to turn that grid's two closeness
guarantees (empirical `cornerLe` disagreement fraction `≤ ε`, population `cornerCdf` gap `≤ ε`)
into control on the **Rademacher-conditional chaining link** between a continuum index `j` and
its nearby grid point `j'`: the sub-Gaussian parameter of `radCvmProcessRel l0 j −
radCvmProcessRel l0 j'` (`CvMSymmetrization.lean`'s already-proven object).

**What this closes.** Two pieces:

1. `cvmIncrement_diff_sq_mean_le`: the deterministic algebra connecting the grid's two bounds to
   the empirical second moment of `cvmIncrement j l0 − cvmIncrement j' l0` — the base point
   `l0`'s own contribution cancels exactly (`cvmIncrement j l0 a − cvmIncrement j' l0 a =
   (cvmInd j a − cvmInd j' a) − (cornerCdf j.1 j.pt − cornerCdf j'.1 j'.pt)`, independent of
   `l0`), leaving `(1/n)·∑ᵢ(cvmIncrement j l0 (Xᵢ) − cvmIncrement j' l0 (Xᵢ))² ≤ ε + 3ε²`: since
   `cvmInd j (Xᵢ) − cvmInd j' (Xᵢ) ∈ {−1,0,1}` is nonzero exactly on the (grid-bounded)
   disagreement event, its empirical second moment *is* the disagreement fraction (`≤ ε`), and
   expanding `(D − K)²` picks up two more `O(ε²)` cross/constant terms from the (grid-bounded)
   population gap `K`.
2. `hasSubgaussianMGF_radCvmProcessRel_diff`: the direct analogue of `CvMSymmetrization.lean::
   hasSubgaussianMGF_radCvmProcessRel` for the *difference* `radCvmProcessRel l0 j −
   radCvmProcessRel l0 j'` — the same proof mechanism
   (`hasSubgaussianMGF_radWeighted_sum`) applies verbatim, since the difference is linear in the
   underlying weights, giving the exact empirical second moment as its sub-Gaussian parameter.
   Combined with (1), this parameter is `≤ ε + 3ε²` whenever `j, j'` are within the combined
   grid's tolerance — the shrinking-with-`ε` variance a genuine chaining argument needs.

Both zero `sorry`.

**Honest scope.** The maximal inequality over the finite grid (`expected_max_subGaussian`
applied with this per-link bound), and the final assembly into a continuum sup-norm tightness
bound via `cvmProcessRel_finiteSup_le_radCvmProcessRel`, remain.
-/
import SteinGate.CvM.CvMCombinedGrid
import SteinGate.CvM.CvMBernsteinIncrement
import SteinGate.CvM.CvMSymmetrization

open Finset SteinGate ProbabilityTheory

namespace SteinGate

/-- **The `cvmIncrement`-difference mean-square bound**: for two indices `j, j'` sharing a
corner, the grid's two bounds (empirical `cornerLe` disagreement fraction `≤ ε`, population
`cornerCdf` gap `≤ ε`) together control the empirical second moment of `cvmIncrement j l0 −
cvmIncrement j' l0` over a sample `X` — the base point `l0`'s own contribution cancels
exactly, leaving a bound depending only on `j`, `j'`. -/
theorem cvmIncrement_diff_sq_mean_le {d n : ℕ} (l0 j j' : CvMIndex d) (hcorner : j.1 = j'.1)
    (X : Fin n → Fin d → ℝ) (hn : (0 : ℝ) < n) (ε : ℝ) (hε : 0 ≤ ε)
    (hdis : ((univ.filter (fun i => cornerLe j.1 (X i) j.pt ≠ cornerLe j.1 (X i) j'.pt)).card
      : ℝ) / n ≤ ε)
    (hcdf : |cornerCdf j.1 j.pt - cornerCdf j'.1 j'.pt| ≤ ε) :
    (∑ i, (cvmIncrement j l0 (X i) - cvmIncrement j' l0 (X i)) ^ 2) / n ≤ ε + 3 * ε ^ 2 := by
  set D : Fin n → ℝ := fun i => cvmInd j (X i) - cvmInd j' (X i) with hDdef
  set K : ℝ := cornerCdf j.1 j.pt - cornerCdf j'.1 j'.pt with hKdef
  have hcancel : ∀ i, cvmIncrement j l0 (X i) - cvmIncrement j' l0 (X i) = D i - K := by
    intro i
    unfold cvmIncrement
    rw [hDdef, hKdef]
    ring
  -- Pointwise facts about `D i`, derived by a single case split on the two indicators.
  have hDcase : ∀ i, (D i = 0 ∧ ¬ (cornerLe j.1 (X i) j.pt ≠ cornerLe j.1 (X i) j'.pt)) ∨
      ((D i = 1 ∨ D i = -1) ∧ (cornerLe j.1 (X i) j.pt ≠ cornerLe j.1 (X i) j'.pt)) := by
    intro i
    rw [hDdef]
    unfold cvmInd
    rw [hcorner]
    by_cases h1 : cornerLe j'.1 (X i) j.pt <;> by_cases h2 : cornerLe j'.1 (X i) j'.pt <;>
      simp [h1, h2]
  have hDsq : ∀ i, D i ^ 2 = if cornerLe j.1 (X i) j.pt ≠ cornerLe j.1 (X i) j'.pt then 1 else 0 := by
    intro i
    rcases hDcase i with ⟨hd0, hnd⟩ | ⟨hd1, hd⟩
    · rw [hd0, ite_eq_right hnd]; ring
    · rw [ite_eq_left hd]; rcases hd1 with h | h <;> rw [h] <;> ring
  have habs : ∀ i, |D i| = if cornerLe j.1 (X i) j.pt ≠ cornerLe j.1 (X i) j'.pt then 1 else 0 := by
    intro i
    rcases hDcase i with ⟨hd0, hnd⟩ | ⟨hd1, hd⟩
    · rw [hd0, ite_eq_right hnd]; simp
    · rw [ite_eq_left hd]; rcases hd1 with h | h <;> rw [h] <;> norm_num
  have hDsq_eq_abs : ∀ i, D i ^ 2 = |D i| := by
    intro i; rw [hDsq i, habs i]
  have hDsq_eq_card : (∑ i, D i ^ 2) = (univ.filter
      (fun i => cornerLe j.1 (X i) j.pt ≠ cornerLe j.1 (X i) j'.pt)).card := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    exact hDsq i
  have hDsq_mean_le : (∑ i, D i ^ 2) / n ≤ ε := by rw [hDsq_eq_card]; exact hdis
  have hDsq_nonneg_sum : (0 : ℝ) ≤ ∑ i, D i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hDsum_abs_le : |∑ i, D i| ≤ ε * n := by
    calc |∑ i, D i| ≤ ∑ i, |D i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, D i ^ 2 := by apply Finset.sum_congr rfl; intro i _; rw [hDsq_eq_abs i]
      _ ≤ ε * n := by
          rw [div_le_iff₀ hn] at hDsq_mean_le
          linarith
  have hKabs : |K| ≤ ε := by rw [hKdef]; exact hcdf
  have hexpand : ∑ i, (D i - K) ^ 2 = (∑ i, D i ^ 2) - 2 * K * (∑ i, D i) + (n : ℝ) * K ^ 2 := by
    have : ∑ i : Fin n, (D i - K) ^ 2 = ∑ i : Fin n, (D i ^ 2 - 2 * K * D i + K ^ 2) := by
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfinal : ∑ i, (D i - K) ^ 2 ≤ ε * n + 2 * ε * (ε * n) + (n : ℝ) * ε ^ 2 := by
    rw [hexpand]
    have h1 : (∑ i, D i ^ 2) ≤ ε * n := by
      rw [div_le_iff₀ hn] at hDsq_mean_le; linarith
    have h2 : -2 * K * (∑ i, D i) ≤ 2 * ε * (ε * n) := by
      have h2a : -2 * K * (∑ i, D i) ≤ 2 * |K| * |∑ i, D i| := by
        have hle : -(2 * K * (∑ i, D i)) ≤ |2 * K * (∑ i, D i)| := neg_le_abs _
        rw [abs_mul, abs_mul] at hle
        have h2abs : |(2 : ℝ)| = 2 := by norm_num
        rw [h2abs] at hle
        linarith [hle]
      calc -2 * K * (∑ i, D i) ≤ 2 * |K| * |∑ i, D i| := h2a
        _ ≤ 2 * ε * (ε * n) := by
            apply mul_le_mul (by linarith [hKabs]) hDsum_abs_le (abs_nonneg _) (by positivity)
    have h3 : (n : ℝ) * K ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hn.le
      nlinarith [hKabs, abs_nonneg K, sq_abs K]
    linarith
  have hcongr : ∑ i, (cvmIncrement j l0 (X i) - cvmIncrement j' l0 (X i)) ^ 2
      = ∑ i, (D i - K) ^ 2 := by
    apply Finset.sum_congr rfl; intro i _; rw [hcancel i]
  rw [hcongr, div_le_iff₀ hn]
  calc ∑ i, (D i - K) ^ 2 ≤ ε * n + 2 * ε * (ε * n) + (n : ℝ) * ε ^ 2 := hfinal
    _ = (ε + 3 * ε ^ 2) * n := by ring

/-- **The Rademacher-symmetrized difference `radCvmProcessRel l0 j − radCvmProcessRel l0 j'` is
sub-Gaussian**, with the exact empirical second-moment parameter of `cvmIncrement j l0 −
cvmIncrement j' l0`. Direct analogue of `hasSubgaussianMGF_radCvmProcessRel`, replacing the
single-index weight `cvmIncrement j l0 (ω i)` by the two-index difference — the same proof
mechanism (`hasSubgaussianMGF_radWeighted_sum`) applies verbatim, since `radCvmProcessRel`'s
difference is linear in the underlying weights. -/
theorem hasSubgaussianMGF_radCvmProcessRel_diff {d : ℕ} (l0 j j' : CvMIndex d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) :
    HasSubgaussianMGF
      (fun r => radCvmProcessRel l0 j ω r - radCvmProcessRel l0 j' ω r)
      (((∑ i, (cvmIncrement j l0 (ω i) - cvmIncrement j' l0 (ω i)) ^ 2) / n).toNNReal)
      (radSampleMeasure n) := by
  have hpt : ∀ r : Fin n → Bool, radCvmProcessRel l0 j ω r - radCvmProcessRel l0 j' ω r
      = (n : ℝ)⁻¹.sqrt * ∑ i, (cvmIncrement j l0 (ω i) - cvmIncrement j' l0 (ω i)) * radSign (r i) := by
    intro r
    unfold radCvmProcessRel
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [hpt]
  have hbase := hasSubgaussianMGF_radWeighted_sum
    (fun i => cvmIncrement j l0 (ω i) - cvmIncrement j' l0 (ω i))
  have hscaled := hbase.const_mul ((n : ℝ)⁻¹.sqrt)
  have hc : NNReal.mk (((n : ℝ)⁻¹.sqrt) ^ 2) (sq_nonneg _) *
      (∑ i, ‖cvmIncrement j l0 (ω i) - cvmIncrement j' l0 (ω i)‖₊ ^ 2)
      = ((∑ i, (cvmIncrement j l0 (ω i) - cvmIncrement j' l0 (ω i)) ^ 2) / n).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sum, NNReal.coe_pow, coe_nnnorm]
    rw [Real.coe_toNNReal _ (by positivity)]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    have hsum : (∑ i, ‖cvmIncrement j l0 (ω i) - cvmIncrement j' l0 (ω i)‖ ^ 2)
        = ∑ i, (cvmIncrement j l0 (ω i) - cvmIncrement j' l0 (ω i)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs, sq_abs]
    rw [hsum]; ring
  exact hc ▸ hscaled

end SteinGate
