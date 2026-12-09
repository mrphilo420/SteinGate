/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A sharp uniform bound for the bivariate independence CvM statistic

`BivariateIndependenceCvM.lean` builds `bkrStat` and its exact `O(n²)` computing formula,
and checks it against three extremal dependence structures. What is *not* there is a
uniform bound: a statement of the form `bkrStat X Y s ω ≤ c` for an absolute constant `c`,
valid for every sample, every `ω`, and every pair of fields, with no probabilistic
hypothesis whatsoever.

This file supplies exactly that, with the constant `c = 1/16`.

**Why this is the right next lemma.** Every downstream route to a concentration inequality
for `bkrStat` — in particular the Efron–Stein/bounded-difference route already scaffolded in
`BivariateIndependenceCvMEfronStein.lean` and consumed by `SteinGate.efronStein`
(`ChainingInfra/SltEfronStein.lean`, ported from `SLT/EfronStein.lean`) — needs an a priori
range for the functional before any variance or tail bound can be stated. `bkrStat_nonneg`
gives the left endpoint; this file gives the right one.

**The mechanism is the Fréchet–Hoeffding rank-count sandwich.** At every sample point `k`,
the joint and marginal rank counts satisfy, with no hypothesis on `X` and `Y` at all,
`R_k + S_k - n ≤ N_k ≤ min(R_k, S_k)`. The upper half is `Finset.card_le_card` on the
filters; the lower half is inclusion–exclusion (`Finset.card_union_add_card_inter`), the
same tool `rankCountX_add_rankCountY_eq_of_anticomonotone` uses to get its *equality* — the
anti-comonotone case is precisely the case where the lower half is tight. Dividing by `n`,
the empirical discrepancy `Ĥ - F̂Ĝ` is trapped between `-(1-F̂)(1-Ĝ)` and `min(F̂,Ĝ) - F̂Ĝ`,
and elementary algebra caps `|Ĥ - F̂Ĝ|` at `1/4`. Averaging squares gives `1/16`.

**How sharp is `1/16`?** The pointwise `1/4` is sharp *as a bound on the Fréchet–Hoeffding
window*: it is attained at `F̂ = Ĝ = 1/2` with `Ĥ` at either end of the sandwich, so
`bivariate_abs_sub_mul_le_quarter` cannot be improved as a statement about four reals. Whether
`1/16` is attained, or even approached, by `bkrStat` itself is **not** settled here and is
not claimed: `bkrStat` averages the squared discrepancy over *all* `k ∈ s`, and the
rank-count configuration realizing the pointwise extremum at one sample point constrains
the configurations available at the others. The supremum of `bkrStat` over all samples is
left open.

**Scope.** This is a deterministic bound — pure combinatorics and algebra, no probability
content, holding for every `ω` rather than almost surely or in expectation. It is *not* a
concentration inequality, and no variance or tail bound for `bkrStat` is derived here.
-/
import SteinGate.CvM.BivariateIndependenceCvM

namespace SteinGate

open Finset

variable {Ω ι : Type*}

/-! ## The Fréchet–Hoeffding sandwich for the rank counts -/

/-- *The joint rank count never exceeds the `X`-marginal rank count.* The upper half of the
Fréchet–Hoeffding sandwich: the sites counted by `N_k` are exactly those counted by `R_k`
that additionally satisfy the `Y`-constraint. No hypothesis on `X`, `Y`. -/
theorem jointRankCount_le_rankCountX (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    jointRankCount X Y s k ω ≤ rankCountX X s k ω := by
  unfold jointRankCount rankCountX
  apply Finset.card_le_card
  intro a ha
  obtain ⟨has, hXa, _⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨has, hXa⟩

/-- *The joint rank count never exceeds the `Y`-marginal rank count.* Mirror of
`jointRankCount_le_rankCountX`. -/
theorem jointRankCount_le_rankCountY (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    jointRankCount X Y s k ω ≤ rankCountY Y s k ω := by
  unfold jointRankCount rankCountY
  apply Finset.card_le_card
  intro a ha
  obtain ⟨has, _, hYa⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨has, hYa⟩

/-- *Each marginal rank count is at most the sample size.* -/
theorem rankCountX_le_card (X : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    rankCountX X s k ω ≤ s.card :=
  Finset.card_filter_le _ _

/-- *Each marginal rank count is at most the sample size.* -/
theorem rankCountY_le_card (Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    rankCountY Y s k ω ≤ s.card :=
  Finset.card_filter_le _ _

/-- *The unconditional Fréchet–Hoeffding lower bound on the joint rank count*:
`R_k + S_k ≤ n + N_k` for every sample, every `k`, every `ω`, with **no** hypothesis
relating `X` and `Y`.

This is the general inequality of which `rankCountX_add_rankCountY_eq_of_anticomonotone` is
the equality case: inclusion–exclusion gives `|A| + |B| = |A ∪ B| + |A ∩ B|` exactly, and
here `A ∪ B ⊆ s` is merely a subset rather than all of `s` (the anti-comonotone hypothesis
is exactly what forces `A ∪ B = s`). -/
theorem rankCountX_add_rankCountY_le_card_add_jointRankCount
    [DecidableEq ι] (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    rankCountX X s k ω + rankCountY Y s k ω ≤ s.card + jointRankCount X Y s k ω := by
  unfold rankCountX rankCountY jointRankCount
  set A : Finset ι := s.filter (fun a => X a ω ≤ X k ω) with hA_def
  set B : Finset ι := s.filter (fun a => Y a ω ≤ Y k ω) with hB_def
  have hunion : (A ∪ B).card ≤ s.card := by
    apply Finset.card_le_card
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  have hinter : A ∩ B = s.filter (fun a => X a ω ≤ X k ω ∧ Y a ω ≤ Y k ω) := by
    apply Finset.Subset.antisymm
    · intro a ha
      rcases Finset.mem_inter.mp ha with ⟨haA, haB⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haA).1,
        (Finset.mem_filter.mp haA).2, (Finset.mem_filter.mp haB).2⟩
    · intro a ha
      obtain ⟨has, hXa, hYa⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨has, hXa⟩,
        Finset.mem_filter.mpr ⟨has, hYa⟩⟩
  have hcard := Finset.card_union_add_card_inter A B
  rw [hinter] at hcard
  omega

/-! ## The elementary two-variable inequality behind the `1/4` -/

/-- *The algebraic core.* If `H` is trapped in the Fréchet–Hoeffding window
`max(0, F + G - 1) ≤ H ≤ min(F, G)` with `F, G ≤ 1`, then `|H - F·G| ≤ 1/4`.

Both halves are the same `t(1-t) ≤ 1/4` fact wearing different clothes: above,
`H - FG ≤ min(F,G)(1 - max(F,G)) ≤ t(1-t)`; below,
`FG - H ≤ min(FG, (1-F)(1-G)) ≤ 1/4`, since `FG` and `(1-F)(1-G)` cannot both exceed `1/4`.
No probability content — this is a statement about four real numbers. -/
theorem bivariate_abs_sub_mul_le_quarter {H F G : ℝ} (hH0 : 0 ≤ H) (hHF : H ≤ F) (hHG : H ≤ G)
    (hF1 : F ≤ 1) (hG1 : G ≤ 1) (hlow : F + G ≤ 1 + H) :
    |H - F * G| ≤ 1 / 4 := by
  have hF0 : 0 ≤ F := hH0.trans hHF
  have hG0 : 0 ≤ G := hH0.trans hHG
  rw [abs_le]
  constructor
  · -- `-(1/4) ≤ H - F*G`, i.e. `F*G - H ≤ 1/4`.
    rcases le_total (F + G) 1 with hsum | hsum
    · -- `F*G ≤ ((F+G)/2)^2 ≤ 1/4` and `H ≥ 0`.
      nlinarith [sq_nonneg (F - G)]
    · -- `F*G - H ≤ F*G - (F+G-1) = (1-F)*(1-G) ≤ 1/4`.
      nlinarith [sq_nonneg (F - G)]
  · -- `H - F*G ≤ 1/4`.
    rcases le_total F G with hFG | hFG
    · -- `H - F*G ≤ F*(1-G) ≤ F*(1-F) ≤ 1/4`.
      nlinarith [sq_nonneg (F - 1 / 2), mul_nonneg hF0 (sub_nonneg.mpr hFG)]
    · -- `H - F*G ≤ G*(1-F) ≤ G*(1-G) ≤ 1/4`.
      nlinarith [sq_nonneg (G - 1 / 2), mul_nonneg hG0 (sub_nonneg.mpr hFG)]

/-- *The algebraic core, in rank-count coordinates.* The `ℕ`-valued Fréchet–Hoeffding
sandwich, divided through by the sample size, lands in the hypotheses of
`bivariate_abs_sub_mul_le_quarter`. Separated out so that the cast bookkeeping happens once. -/
theorem abs_rank_ratio_sub_mul_le_quarter {n N R S : ℕ} (hn : 0 < n)
    (hNR : N ≤ R) (hNS : N ≤ S) (hRn : R ≤ n) (hSn : S ≤ n) (hlow : R + S ≤ n + N) :
    |(n : ℝ)⁻¹ * (N : ℝ) - (n : ℝ)⁻¹ * (R : ℝ) * ((n : ℝ)⁻¹ * (S : ℝ))| ≤ 1 / 4 := by
  have hx : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hx0 : (n : ℝ) ≠ 0 := hx.ne'
  have hNR' : (N : ℝ) ≤ (R : ℝ) := by exact_mod_cast hNR
  have hNS' : (N : ℝ) ≤ (S : ℝ) := by exact_mod_cast hNS
  have hRn' : (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hRn
  have hSn' : (S : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
  have hlow' : (R : ℝ) + (S : ℝ) ≤ (n : ℝ) + (N : ℝ) := by exact_mod_cast hlow
  have hrw : (n : ℝ)⁻¹ * (N : ℝ) - (n : ℝ)⁻¹ * (R : ℝ) * ((n : ℝ)⁻¹ * (S : ℝ))
      = (N : ℝ) / (n : ℝ) - (R : ℝ) / (n : ℝ) * ((S : ℝ) / (n : ℝ)) := by
    field_simp
  rw [hrw]
  apply bivariate_abs_sub_mul_le_quarter
  · positivity
  · gcongr
  · gcongr
  · exact (div_le_one hx).mpr hRn'
  · exact (div_le_one hx).mpr hSn'
  · have h1 : (R : ℝ) / (n : ℝ) + (S : ℝ) / (n : ℝ) = ((R : ℝ) + (S : ℝ)) / (n : ℝ) := by
      ring
    have h2 : (1 : ℝ) + (N : ℝ) / (n : ℝ) = ((n : ℝ) + (N : ℝ)) / (n : ℝ) := by
      field_simp
    rw [h1, h2]
    gcongr

/-! ## The pointwise bound on the empirical discrepancy -/

/-- *At every observed sample pair, the empirical discrepancy is at most `1/4` in absolute
value*: `|Ĥ_n(X_k,Y_k) - F̂_n(X_k)·Ĝ_n(Y_k)| ≤ 1/4`, for every sample, every `ω`, with no
hypothesis on `X`, `Y`.

Note this is strictly sharper than the trivial `≤ 1` available from `0 ≤ Ĥ, F̂Ĝ ≤ 1`: the
improvement is exactly the Fréchet–Hoeffding constraint linking the joint and marginal
empirical distribution functions at a *common* sample point. -/
theorem abs_jointEdf_sub_margEdf_mul_le_quarter
    [DecidableEq ι] (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    |jointEdf X Y s (X k ω) (Y k ω) ω
      - margEdfX X s (X k ω) ω * margEdfY Y s (Y k ω) ω| ≤ 1 / 4 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [jointEdf, margEdfX, margEdfY]
  rw [jointEdf_eq_jointRankCount, margEdfX_eq_rankCountX, margEdfY_eq_rankCountY]
  exact abs_rank_ratio_sub_mul_le_quarter (Finset.card_pos.mpr hs)
    (jointRankCount_le_rankCountX X Y s k ω) (jointRankCount_le_rankCountY X Y s k ω)
    (rankCountX_le_card X s k ω) (rankCountY_le_card Y s k ω)
    (rankCountX_add_rankCountY_le_card_add_jointRankCount X Y s k ω)

theorem abs_jointEdf_sub_margEdf_mul_le_quarter_any
    (X Y : ι → Ω → ℝ) (s : Finset ι) (x y : ℝ) (ω : Ω) :
    |jointEdf X Y s x y ω - margEdfX X s x ω * margEdfY Y s y ω| ≤ 1 / 4 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [jointEdf, margEdfX, margEdfY]
  set n : ℕ := s.card with hn_def
  have hn : 0 < n := by simpa [hn_def] using Finset.card_pos.mpr hs
  set A : Finset ι := s.filter (fun a => X a ω ≤ x) with hA_def
  set B : Finset ι := s.filter (fun a => Y a ω ≤ y) with hB_def
  set C : Finset ι := s.filter (fun a => X a ω ≤ x ∧ Y a ω ≤ y) with hC_def
  have hA : margEdfX X s x ω = (A.card : ℝ) / (n : ℝ) := by
    unfold margEdfX
    have hsum : (∑ a ∈ s, (if X a ω ≤ x then (1 : ℝ) else 0)) = (A.card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum]
    simp only [n]
    ring
  have hB : margEdfY Y s y ω = (B.card : ℝ) / (n : ℝ) := by
    unfold margEdfY
    have hsum : (∑ a ∈ s, (if Y a ω ≤ y then (1 : ℝ) else 0)) = (B.card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum]
    simp only [n]
    ring
  have hJ : jointEdf X Y s x y ω = (C.card : ℝ) / (n : ℝ) := by
    unfold jointEdf
    have hsum : (∑ a ∈ s,
        (if X a ω ≤ x then (1 : ℝ) else 0) * (if Y a ω ≤ y then (1 : ℝ) else 0))
        = (C.card : ℝ) := by
      rw [show (∑ a ∈ s,
          (if X a ω ≤ x then (1 : ℝ) else 0) * (if Y a ω ≤ y then (1 : ℝ) else 0))
          = ∑ a ∈ s, (if X a ω ≤ x ∧ Y a ω ≤ y then (1 : ℝ) else 0) by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hx : X a ω ≤ x <;> by_cases hy : Y a ω ≤ y <;> simp [hx, hy]]
      rw [Finset.sum_boole]
    rw [hsum]
    simp only [n]
    ring
  have hC : C = A ∩ B := by
    ext a
    simp only [A, B, C, Finset.mem_filter, Finset.mem_inter]
    tauto
  have hCN : C.card ≤ A.card := by
    rw [hC]
    exact Finset.card_le_card Finset.inter_subset_left
  have hCS : C.card ≤ B.card := by
    rw [hC]
    exact Finset.card_le_card Finset.inter_subset_right
  have hAn : A.card ≤ n := by
    simpa [n] using Finset.card_le_card (Finset.filter_subset _ _)
  have hBn : B.card ≤ n := by
    simpa [n] using Finset.card_le_card (Finset.filter_subset _ _)
  have hlow : A.card + B.card ≤ n + C.card := by
    have hunion : (A ∪ B).card ≤ n := by
      apply Finset.card_le_card
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · exact Finset.mem_filter.mp h |>.1
      · exact Finset.mem_filter.mp h |>.1
    have h := Finset.card_union_add_card_inter A B
    rw [← hC] at h
    omega
  have hmain := abs_rank_ratio_sub_mul_le_quarter (n := n) (N := C.card) (R := A.card) (S := B.card)
    hn hCN hCS hAn hBn hlow
  rw [hJ, hA, hB]
  convert hmain using 2 <;> field_simp [show (n : ℝ) ≠ 0 by positivity]

/-! ## The uniform bound -/

/-- **The bivariate independence CvM statistic is uniformly bounded by `1/16`.**

`bkrStat X Y s ω ≤ 1/16` for every finite sample `s`, every `ω`, and every pair of fields
`X, Y : ι → Ω → ℝ` — no independence, no continuity, no injectivity, no distributional
hypothesis of any kind. Together with `bkrStat_nonneg` this pins the statistic's range to
`[0, 1/16]`.

The pointwise bound it is built from is sharp
(`abs_jointEdf_sub_margEdf_mul_le_quarter`, attained at `F̂ = Ĝ = 1/2`); whether `1/16` is
attained by `bkrStat` itself is open and is not claimed.

Deterministic: this is a combinatorial/algebraic bound, not a concentration inequality. Its
intended downstream role is as the a priori range hypothesis for the Efron–Stein/bounded-
difference machinery scaffolded in `BivariateIndependenceCvMEfronStein.lean`. -/
theorem bkrStat_le_one_div_sixteen
    [DecidableEq ι] (X Y : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) :
    bkrStat X Y s ω ≤ 1 / 16 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [bkrStat]
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  unfold bkrStat
  -- Each summand is at most `1/16`, by squaring the pointwise `1/4` bound.
  have hterm : ∀ k ∈ s,
      (jointEdf X Y s (X k ω) (Y k ω) ω
        - margEdfX X s (X k ω) ω * margEdfY Y s (Y k ω) ω) ^ 2 ≤ 1 / 16 := by
    intro k _
    have h := abs_jointEdf_sub_margEdf_mul_le_quarter X Y s k ω
    have hsq := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
    linarith [hsq]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [inv_mul_le_iff₀ hn_pos]
  linarith [hsum]

end SteinGate
