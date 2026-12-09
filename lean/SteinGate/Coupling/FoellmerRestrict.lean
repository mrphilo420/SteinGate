/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# #3 restriction/fiber transfer

The uncountable-index case of Föllmer's countable theorem reduces a measurable function
`f : Config ι S → ℝ` to a countable dependence set `I` (`exists_countable_dependence_real`).
This module supplies the *transfer* half: an estimate proved on the countable index type `I`
pulls back to the ambient `ι`, with the coefficient vector extended by zero off `I`.

* `foellmerRestrictConfig` — the restriction `x ↦ x|_I`.
* `osc_restrict_eq` — for `i ∈ I`, `osc_i (f' ∘ restrict) = osc_i f'`.
* `osc_restrict_eq_zero` — for `i ∉ I`, `osc_i (f' ∘ restrict) = 0`.
* `tsum_osc_restrict` — the weighted oscillation sum on `ι` equals the one on `I`.
* `estimate_restrict` — the estimate transfers whenever the two expectation functionals agree
  on pullbacks (`E1 (f' ∘ restrict) = E1' f'`, likewise `E2`).

**Scope.** This is the transfer, not the general-`f` estimate on the countable index. The latter
is the missing direct covariance argument; once it is available for a countably-supported `f'`,
this module turns it into the estimate on the original uncountable product. The fiber-constancy
input itself is `exists_countable_dependence_real`.

## Roadmap

- ✔ `foellmerRestrictConfig`, `foellmerRestrictConfig_update`, `foellmerRestrictConfig_update_of_not_mem`
- ✔ `osc_restrict_eq`, `osc_restrict_eq_zero`
- ✔ `tsum_osc_restrict`
- ✔ `estimate_restrict`
- ⏳ the countable-index general-`f` estimate (the missing direct covariance argument)
-/
import SteinGate.Coupling.FoellmerCountable

namespace SteinGate
open Classical
open scoped BigOperators ENNReal

variable {ι : Type*} [DecidableEq ι]
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- **Restriction of a configuration to a set of sites.** -/
def foellmerRestrictConfig (I : Set ι) (x : Config ι S) : I → S := fun i => x i

omit [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S] in
@[simp] lemma foellmerRestrictConfig_apply (I : Set ι) (x : Config ι S) (i : I) :
    foellmerRestrictConfig I x i = x i := rfl

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Updating a site inside `I` commutes with restriction. -/
lemma foellmerRestrictConfig_update (I : Set ι) (x : Config ι S) (i : I) (s : S) :
    foellmerRestrictConfig I (Function.update x i s) = Function.update (foellmerRestrictConfig I x) i s := by
  funext j
  simp only [foellmerRestrictConfig]
  by_cases h : j = i
  · subst h
    simp
  · rw [Function.update_of_ne (fun hji => h (Subtype.ext hji)),
      Function.update_of_ne h]
    rfl

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Updating a site outside `I` does not change the restriction. -/
lemma foellmerRestrictConfig_update_of_not_mem (I : Set ι) (x : Config ι S) {i : ι} (hi : i ∉ I)
    (s : S) : foellmerRestrictConfig I (Function.update x i s) = foellmerRestrictConfig I x := by
  funext j
  have hji : (j : ι) ≠ i := fun h => hi (h ▸ j.2)
  rw [foellmerRestrictConfig_apply, Function.update_of_ne hji, foellmerRestrictConfig_apply]

omit [Fintype S] [DecidableEq S] in
/-- **Oscillation agrees on the dependence set.** For `i ∈ I`, pulling `f'` back along the
restriction does not change the oscillation at `i`. -/
theorem osc_restrict_eq (I : Set ι) (f' : Config I S → ℝ) (i : I) :
    osc (i : ι) (fun x => f' (foellmerRestrictConfig I x)) = osc i f' := by
  classical
  apply le_antisymm
  · refine iSup_le fun q => ?_
    have hq : f' (foellmerRestrictConfig I (Function.update q.2.2 (i : ι) q.1))
        = f' (Function.update (foellmerRestrictConfig I q.2.2) i q.1) := by
      rw [foellmerRestrictConfig_update]
    have hq' : f' (foellmerRestrictConfig I (Function.update q.2.2 (i : ι) q.2.1))
        = f' (Function.update (foellmerRestrictConfig I q.2.2) i q.2.1) := by
      rw [foellmerRestrictConfig_update]
    change ENNReal.ofReal
      |f' (foellmerRestrictConfig I (Function.update q.2.2 (i : ι) q.1))
        - f' (foellmerRestrictConfig I (Function.update q.2.2 (i : ι) q.2.1))| ≤ osc i f'
    rw [hq, hq']
    exact le_iSup (fun q' : S × S × Config I S =>
      ENNReal.ofReal |f' (Function.update q'.2.2 i q'.1)
        - f' (Function.update q'.2.2 i q'.2.1)|) (q.1, q.2.1, foellmerRestrictConfig I q.2.2)
  · refine iSup_le fun q' => ?_
    let x : Config ι S := fun j =>
      if h : j ∈ I then q'.2.2 ⟨j, h⟩ else Classical.arbitrary S
    have hx : foellmerRestrictConfig I x = q'.2.2 := by
      funext j
      simp [foellmerRestrictConfig, x, j.2]
    have h1 : f' (foellmerRestrictConfig I (Function.update x (i : ι) q'.1))
        = f' (Function.update q'.2.2 i q'.1) := by
      rw [foellmerRestrictConfig_update, hx]
    have h2 : f' (foellmerRestrictConfig I (Function.update x (i : ι) q'.2.1))
        = f' (Function.update q'.2.2 i q'.2.1) := by
      rw [foellmerRestrictConfig_update, hx]
    change ENNReal.ofReal |f' (Function.update q'.2.2 i q'.1)
      - f' (Function.update q'.2.2 i q'.2.1)| ≤ osc (i : ι) (fun x => f' (foellmerRestrictConfig I x))
    rw [← h1, ← h2]
    exact le_iSup (fun q : S × S × Config ι S =>
      ENNReal.ofReal |f' (foellmerRestrictConfig I (Function.update q.2.2 (i : ι) q.1))
        - f' (foellmerRestrictConfig I (Function.update q.2.2 (i : ι) q.2.1))|)
      (q'.1, q'.2.1, x)

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **Oscillation vanishes outside the dependence set.** -/
theorem osc_restrict_eq_zero (I : Set ι) (f' : Config I S → ℝ) {i : ι} (hi : i ∉ I) :
    osc i (fun x => f' (foellmerRestrictConfig I x)) = 0 := by
  apply le_antisymm
  · refine iSup_le fun q => ?_
    have hx : foellmerRestrictConfig I (Function.update q.2.2 i q.1) = foellmerRestrictConfig I q.2.2 :=
      foellmerRestrictConfig_update_of_not_mem I q.2.2 hi q.1
    have hy : foellmerRestrictConfig I (Function.update q.2.2 i q.2.1) = foellmerRestrictConfig I q.2.2 :=
      foellmerRestrictConfig_update_of_not_mem I q.2.2 hi q.2.1
    simp [hx, hy]
  · exact bot_le

omit [Fintype S] [DecidableEq S] in
/-- **The weighted oscillation sum transfers.** Extending the coefficient vector by zero off
`I` gives the same weighted sum as on the subtype. -/
theorem tsum_osc_restrict (I : Set ι) (a' : I → ℝ≥0∞) (f' : Config I S → ℝ) :
    (∑' i : ι, (if h : i ∈ I then a' ⟨i, h⟩ else 0)
        * osc i (fun x => f' (foellmerRestrictConfig I x)))
      = ∑' i : I, a' i * osc i f' := by
  classical
  let F : ι → ℝ≥0∞ := fun i => if h : i ∈ I then a' ⟨i, h⟩ * osc ⟨i, h⟩ f' else 0
  have hF : (∑' i : ι, (if h : i ∈ I then a' ⟨i, h⟩ else 0)
        * osc i (fun x => f' (foellmerRestrictConfig I x)))
      = ∑' i : ι, I.indicator F i := by
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ I
    · rw [dite_eq_left hi, Set.indicator_of_mem hi, osc_restrict_eq I f' ⟨i, hi⟩]
      simp only [F, dite_eq_left hi]
    · rw [dite_eq_right hi, Set.indicator_of_notMem hi, zero_mul]
  rw [hF, ← tsum_subtype I F]
  refine tsum_congr fun i => ?_
  simp only [F, dite_eq_left i.2]

omit [Fintype S] [DecidableEq S] in
/-- **Restriction/fiber transfer of an estimate.** If the expectation functionals on `ι` agree
with those on `I` on pullbacks, then any estimate for `f'` on the countable index pulls back to
the ambient product, with the coefficient vector extended by zero. -/
theorem estimate_restrict (I : Set ι) (E1 E2 : (Config ι S → ℝ) → ℝ)
    (E1' E2' : (Config I S → ℝ) → ℝ)
    (hE1 : ∀ g : Config I S → ℝ, E1 (fun x => g (foellmerRestrictConfig I x)) = E1' g)
    (hE2 : ∀ g : Config I S → ℝ, E2 (fun x => g (foellmerRestrictConfig I x)) = E2' g)
    {a' : I → ℝ≥0∞}
    (ha' : ∀ (g : Config I S → ℝ) (M : ℝ), IsBoundedBy M g →
      ENNReal.ofReal |E1' g - E2' g| ≤ ∑' i : I, a' i * osc i g)
    (f' : Config I S → ℝ) (M : ℝ) (hf' : IsBoundedBy M f') :
    ENNReal.ofReal
        |E1 (fun x => f' (foellmerRestrictConfig I x)) - E2 (fun x => f' (foellmerRestrictConfig I x))|
      ≤ ∑' i : ι, (if h : i ∈ I then a' ⟨i, h⟩ else 0)
          * osc i (fun x => f' (foellmerRestrictConfig I x)) := by
  classical
  rw [hE1 f', hE2 f', tsum_osc_restrict]
  exact ha' f' M hf'

end SteinGate
