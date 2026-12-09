/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The population-level `cornerCdf` grid

`OPEN_OBLIGATIONS.md` Obligation #11's tightness route (van der Vaart & Wellner 1996 Theorem
2.5.2, symmetrize then chain conditionally with a uniform covering-number bound) hit a genuine
gap while starting the chaining step: `cvmIncrement j l a = (cvmInd j a − cvmInd l a) −
(cornerCdf j − cornerCdf l)` — the centering term `cornerCdf` is a **population** quantity
(expectation under `cvmP`, the uniform/Lebesgue measure), while `CvMOrthantGrid.lean`'s covering
guarantee controls closeness w.r.t. the **empirical** measure of whichever sample is realized —
a different measure. Being empirically close does not imply `cornerCdf` closeness.

This file closes that gap directly, and turns out simpler than feared: `cornerCdf`'s existing
Lipschitz bound (`CvMCornerCdfLipschitz.lean::abs_cornerCdf_sub_cornerCdf_le`) is stated in
**raw coordinate distance**, not tied to any measure at all — so a simple, fixed, sample-
independent uniform grid over `[0,1]^d` suffices, with no quantile-style construction needed.

**What this closes.** `cornerCdf_grid`: a fixed grid of size `≤ (⌈d/ε⌉₊ + 1)^d` such that every
point in `[0,1]^d` has a grid point within `ε` in `cornerCdf`. Zero `sorry`.
-/
import SteinGate.CvM.CvMCornerCdfLipschitz

open Set Finset SteinGate

namespace SteinGate

/-- **A single point of `[0,1]` rounds to a uniform `δ`-grid point below it, within `δ`.** -/
theorem exists_uniform_grid_point {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ m : ℕ, m ≤ ⌈(1 : ℝ) / δ⌉₊ ∧ t - (m : ℝ) * δ ∈ Ico (0 : ℝ) δ := by
  set m := ⌊t / δ⌋₊ with hmdef
  have hnonneg : 0 ≤ t / δ := div_nonneg ht.1 hδ.le
  have hmle : (m : ℝ) ≤ t / δ := Nat.floor_le hnonneg
  have hmlt : t / δ < m + 1 := Nat.lt_floor_add_one _
  refine ⟨m, ?_, ?_, ?_⟩
  · have h1 : t / δ ≤ 1 / δ := by gcongr; exact ht.2
    have h2 : (m : ℝ) ≤ 1 / δ := hmle.trans h1
    have h3 : (m : ℝ) ≤ (⌈(1 : ℝ) / δ⌉₊ : ℝ) := h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  · rw [le_div_iff₀ hδ] at hmle
    linarith
  · rw [div_lt_iff₀ hδ] at hmlt
    linarith

/-- **The population (`cornerCdf`-based) grid**: a fixed, sample-independent grid over
`[0,1]^d`, of polynomial size, such that every point has a grid point within `ε` in
`cornerCdf`. No measure-theoretic subtlety needed — `cornerCdf`'s Lipschitz bound is in raw
coordinates. -/
theorem cornerCdf_grid {d : ℕ} (hd : 0 < d) (c : Corner d) (ε : ℝ) (hε : 0 < ε) :
    ∃ Gd : Finset (Fin d → ℝ), Gd.card ≤ (⌈(d : ℝ) / ε⌉₊ + 1) ^ d ∧
      ∀ pt : Fin d → ℝ, (∀ k, pt k ∈ Icc (0 : ℝ) 1) →
        ∃ pt' ∈ Gd, (∀ k, pt' k ∈ Icc (0 : ℝ) 1) ∧ |cornerCdf c pt - cornerCdf c pt'| ≤ ε := by
  classical
  set δ := ε / d with hδdef
  have hδ : 0 < δ := by positivity
  have hgrid1 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ m : ℕ, m ≤ ⌈(1 : ℝ) / δ⌉₊ ∧ t - (m : ℝ) * δ ∈ Ico (0 : ℝ) δ :=
    fun t ht => exists_uniform_grid_point hδ t ht
  choose! mfun hmfun_le hmfun_gap using hgrid1
  set Gd : Finset (Fin d → ℝ) :=
    Fintype.piFinset
      (fun _ : Fin d => Finset.image (fun m : ℕ => (m : ℝ) * δ) (Finset.range (⌈(1 : ℝ) / δ⌉₊ + 1)))
    with hGddef
  refine ⟨Gd, ?_, ?_⟩
  · rw [hGddef, Fintype.card_piFinset]
    calc ∏ _k : Fin d, (Finset.image (fun m : ℕ => (m : ℝ) * δ)
          (Finset.range (⌈(1 : ℝ) / δ⌉₊ + 1))).card
        ≤ ∏ _k : Fin d, (⌈(1 : ℝ) / δ⌉₊ + 1) := by
          apply Finset.prod_le_prod
          intro k _
          calc (Finset.image (fun m : ℕ => (m : ℝ) * δ) (Finset.range (⌈(1 : ℝ) / δ⌉₊ + 1))).card
              ≤ (Finset.range (⌈(1 : ℝ) / δ⌉₊ + 1)).card := Finset.card_image_le
            _ = ⌈(1 : ℝ) / δ⌉₊ + 1 := Finset.card_range _
      _ = (⌈(1 : ℝ) / δ⌉₊ + 1) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (⌈(d : ℝ) / ε⌉₊ + 1) ^ d := by
          congr 2
          rw [hδdef]
          congr 1
          field_simp
  · intro pt hpt
    refine ⟨fun k => (mfun (pt k) : ℝ) * δ, ?_, ?_, ?_⟩
    · rw [hGddef]
      apply Fintype.mem_piFinset.mpr
      intro k
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨mfun (pt k), Nat.lt_succ_of_le (hmfun_le (pt k) (hpt k)), rfl⟩
    · intro k
      have hgap := hmfun_gap (pt k) (hpt k)
      constructor
      · nlinarith [hgap.1, hgap.2, hδ]
      · nlinarith [hgap.1, hgap.2, hδ, hpt k |>.2]
    · have hle : |cornerCdf c pt - cornerCdf c (fun k => (mfun (pt k) : ℝ) * δ)|
          ≤ ∑ k : Fin d, |pt k - (mfun (pt k) : ℝ) * δ| :=
        abs_cornerCdf_sub_cornerCdf_le c pt (fun k => (mfun (pt k) : ℝ) * δ) hpt
          (fun k => by
            have hgap := hmfun_gap (pt k) (hpt k)
            constructor
            · nlinarith [hgap.1, hgap.2, hδ]
            · nlinarith [hgap.1, hgap.2, hδ, hpt k |>.2])
      refine hle.trans ?_
      calc ∑ k : Fin d, |pt k - (mfun (pt k) : ℝ) * δ| ≤ ∑ _k : Fin d, δ := by
            apply Finset.sum_le_sum
            intro k _
            have hgap := hmfun_gap (pt k) (hpt k)
            rw [abs_of_nonneg hgap.1]
            linarith [hgap.2]
        _ = (d : ℝ) * δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε := by rw [hδdef]; field_simp

end SteinGate
