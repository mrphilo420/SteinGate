/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Rank invariance of the bivariate independence CvM statistic

`bkrStat` is a *rank* statistic: `bkrStat_computing_formula` expresses it through the rank
counts `N_k, R_k, S_k` alone, and those counts depend on the data only through the weak
orderings the two fields induce on the sample. Consequently `bkrStat` is unchanged when `X`
is replaced by `φ ∘ X` and `Y` by `ψ ∘ Y` for **separate** strictly monotone reparametrizations
`φ, ψ : ℝ → ℝ`.

This is the finite-sample form of the distribution-freeness that motivates rank-based
independence tests in the first place: it is what lets one speak of the null distribution of
`bkrStat` without reference to the marginal laws, since any continuous marginal can be pushed
to any other by a strictly increasing map.

The proof is short — under a `StrictMono` map the defining filters are literally equal, by
`StrictMono.le_iff_le` — but the statement is load-bearing for how the statistic is
described, so it is recorded rather than left as a remark.

**Scope.** This says nothing about the *distribution* of `bkrStat`; it is a deterministic
identity between two evaluations of the statistic, holding at every `ω`. Deducing
distribution-freeness under a null from it would additionally need a probabilistic
transformation argument (e.g. the probability integral transform), which is not carried out
anywhere in this development.
-/
import SteinGate.CvM.BivariateIndependenceCvM

namespace SteinGate

open Finset

variable {Ω ι : Type*}

/-! ## Invariance of the rank counts -/

/-- *The `X`-marginal rank count is unchanged by a strictly monotone reparametrization of
`X`.* The two filters are equal, not merely equinumerous. -/
theorem rankCountX_comp_strictMono (X : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    rankCountX (fun i ω => φ (X i ω)) s k ω = rankCountX X s k ω := by
  unfold rankCountX
  congr 1
  exact Finset.filter_congr fun a _ => by simp [hφ.le_iff_le]

/-- *The `Y`-marginal rank count is unchanged by a strictly monotone reparametrization of
`Y`.* -/
theorem rankCountY_comp_strictMono (Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ) :
    rankCountY (fun i ω => ψ (Y i ω)) s k ω = rankCountY Y s k ω := by
  unfold rankCountY
  congr 1
  exact Finset.filter_congr fun a _ => by simp [hψ.le_iff_le]

/-- *The joint rank count is unchanged by strictly monotone reparametrizations applied
separately to the two fields.* -/
theorem jointRankCount_comp_strictMono (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    jointRankCount (fun i ω => φ (X i ω)) (fun i ω => ψ (Y i ω)) s k ω
      = jointRankCount X Y s k ω := by
  unfold jointRankCount
  congr 1
  exact Finset.filter_congr fun a _ => by simp [hφ.le_iff_le, hψ.le_iff_le]

/-! ## Invariance of the empirical distribution functions at the observed sample points -/

/-- *The joint empirical distribution function, evaluated at the reparametrized sample point,
returns its original value.* -/
theorem jointEdf_comp_strictMono (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    jointEdf (fun i ω => φ (X i ω)) (fun i ω => ψ (Y i ω)) s (φ (X k ω)) (ψ (Y k ω)) ω
      = jointEdf X Y s (X k ω) (Y k ω) ω := by
  unfold jointEdf
  congr 1
  exact Finset.sum_congr rfl fun a _ => by simp [hφ.le_iff_le, hψ.le_iff_le]

/-- *The `X`-marginal empirical distribution function, evaluated at the reparametrized
sample point, returns its original value.* -/
theorem margEdfX_comp_strictMono (X : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    margEdfX (fun i ω => φ (X i ω)) s (φ (X k ω)) ω = margEdfX X s (X k ω) ω := by
  unfold margEdfX
  congr 1
  exact Finset.sum_congr rfl fun a _ => by simp [hφ.le_iff_le]

/-- *The `Y`-marginal empirical distribution function, evaluated at the reparametrized
sample point, returns its original value.* -/
theorem margEdfY_comp_strictMono (Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ) :
    margEdfY (fun i ω => ψ (Y i ω)) s (ψ (Y k ω)) ω = margEdfY Y s (Y k ω) ω := by
  unfold margEdfY
  congr 1
  exact Finset.sum_congr rfl fun a _ => by simp [hψ.le_iff_le]

/-! ## Invariance of the statistic -/

/-- **`bkrStat` is invariant under separate strictly monotone reparametrizations of the two
fields.**

For any strictly monotone `φ, ψ : ℝ → ℝ`,
`bkrStat (φ ∘ X) (ψ ∘ Y) s ω = bkrStat X Y s ω`, at every sample and every `ω`. The two
reparametrizations are entirely independent of each other; neither continuity nor
surjectivity of `φ, ψ` is required, only strict monotonicity, and no hypothesis whatsoever
is placed on `X`, `Y`, or the sample.

This is the sense in which `bkrStat` is a rank statistic: it sees the data only through the
pair of weak orderings induced on the sample, which strictly monotone maps preserve. -/
theorem bkrStat_comp_strictMono (X Y : ι → Ω → ℝ) (s : Finset ι) (ω : Ω)
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    bkrStat (fun i ω => φ (X i ω)) (fun i ω => ψ (Y i ω)) s ω = bkrStat X Y s ω := by
  unfold bkrStat
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [jointEdf_comp_strictMono X Y s k ω hφ hψ, margEdfX_comp_strictMono X s k ω hφ,
    margEdfY_comp_strictMono Y s k ω hψ]

end SteinGate
