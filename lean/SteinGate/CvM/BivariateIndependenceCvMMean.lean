/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The exact-mean thread for the CvM independence grid

**Why this file.** `BivariateIndependenceCvMEfronStein.lean` defines `efronC` as the cardinality
of the intersection of the top-`k` `X`-set and the top-`l` `Y`-set, i.e. the **diagonal** count
`∑_a 1{a ∈ A_a ∧ a ∈ B_a}`. This file records two facts used by the exact-mean thread:

- `sum_rankIndicators_eq`: the **double (product) sum** `∑_a ∑_b 1{A_a}1{B_b}` equals `k l`.
  It factorises as `(∑_a 1{A_a})(∑_b 1{B_b})` and is **not** the mean of `efronC`.
- `Measure.pi_map_perm` / `efronMeasure_map_perm`: a constant product measure is invariant under
  coordinate permutations. This is the symmetry tool for the rank-uniformity/independence route to
  `∫ efronC = k l / n`:
  `E[efronC] = ∑_a P(A_a ∩ B_a) = ∑_a P(A_a)P(B_a) = n (k/n)(l/n)`.

**Status.** The mean `∫ efronC = k l / n` is proved here (`integral_efronC`), as is the a.e.
bounded-difference hypothesis (`efronC_boundedDiff_ae`) consumed by the concentration module.
The remaining P12 `hD` work is recorded in `docs/closure_reports.md` and `OPEN_OBLIGATIONS.md`.

## Roadmap

- ✔ `sum_rankIndicators_eq` — the product-count identity.
- ✔ `Measure.pi_map_perm`, `efronMeasure_map_perm` — permutation invariance.
- ✔ `efronX_indepFun_efronY` — the two coordinate blocks are independent.
- ✔ `integral_rankIndicators_mul` — the rectangle-event independence factorisation.
- ✔ `ae_sum_rankX_indicators` / `sum_integral_rankX` — the `X`-rank indicators sum to `k`.
- ✔ `ae_sum_rankY_indicators` / `sum_integral_rankY` — the `Y`-rank indicators sum to `l`.
- ✔ `integral_rankX_indicator_const` — rank-uniformity `P(rankX(a) ≤ k) = k/n`.
- ✔ `integral_rankY_indicator_const` — rank-uniformity `P(rankY(a) ≤ l) = l/n`.
- ✔ `integral_efronC` — the exact mean `∫ efronC = k l / n`.
- ✔ `efronC_boundedDiff_ae` — the a.e. bounded-difference hypothesis for `efronC`.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMEfronStein

namespace SteinGate

open MeasureTheory ProbabilityTheory Finset

open scoped Real NNReal ENNReal

/-- **The double-sum (product-count) rank identity.** On the injective set, the sum over all
index pairs `(a,b)` of the indicator "`X`-rank of `a` at most `k` and `Y`-rank of `b` at most
`l`" is exactly `k * l`. It factorises as the product of the two top-set cardinalities, i.e. it
is the mean of the **product count** `(∑_a 1{A_a})(∑_b 1{B_b})`. It is **not** the mean of the
diagonal count `efronC`; that needs the rank-uniformity and independence route. -/
theorem sum_rankIndicators_eq (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hkn : k ≤ n)
    (hln : l ≤ n) (ω : EfronOmega n)
    (hXinj : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))) :
    ∑ a : Fin n, ∑ b : Fin n,
        (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k ∧
            (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
          then (1 : ℝ) else 0) = (k : ℝ) * (l : ℝ) := by
  classical
  have hkn' : k ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hkn
  have hln' : l ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hln
  have hXsum : ∑ a : Fin n,
      (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
        then (1 : ℝ) else 0) = (k : ℝ) := by
    have hmemeq : ∀ a : Fin n,
        ((Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k)
          ↔ a ∈ topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hkn' := by
      intro a
      exact (mem_topKSetX_iff (s := Finset.univ) hXinj k hk1 hkn' (Finset.mem_univ a)).symm
    rw [show (∑ a : Fin n,
        (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0))
        = ∑ a : Fin n,
          (if a ∈ topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hkn'
            then (1 : ℝ) else 0) from by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
      · rw [if_pos h, if_pos ((hmemeq a).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hmemeq a).mpr h'))]]
    have hsb := Finset.sum_boole (R := ℝ) (fun a : Fin n =>
      a ∈ topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hkn') (Finset.univ)
    rw [show (Finset.univ.filter (fun a : Fin n =>
        a ∈ topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hkn'))
        = topKSetX (X := efronX n) (ω := ω) hXinj k hk1 hkn' from by ext a; simp] at hsb
    rw [hsb]
    simp [card_topKSetX]
  have hYsum : ∑ b : Fin n,
      (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
        then (1 : ℝ) else 0) = (l : ℝ) := by
    have hmemeq : ∀ b : Fin n,
        ((Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l)
          ↔ b ∈ topLSetY (Y := efronY n) (ω := ω) hYinj l hl1 hln' := by
      intro b
      exact (mem_topLSetY_iff (s := Finset.univ) hYinj l hl1 hln' (Finset.mem_univ b)).symm
    rw [show (∑ b : Fin n,
        (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
          then (1 : ℝ) else 0))
        = ∑ b : Fin n,
          (if b ∈ topLSetY (Y := efronY n) (ω := ω) hYinj l hl1 hln'
            then (1 : ℝ) else 0) from by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
      · rw [if_pos h, if_pos ((hmemeq b).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hmemeq b).mpr h'))]]
    have hsb := Finset.sum_boole (R := ℝ) (fun b : Fin n =>
      b ∈ topLSetY (Y := efronY n) (ω := ω) hYinj l hl1 hln') (Finset.univ)
    rw [show (Finset.univ.filter (fun b : Fin n =>
        b ∈ topLSetY (Y := efronY n) (ω := ω) hYinj l hl1 hln'))
        = topLSetY (Y := efronY n) (ω := ω) hYinj l hl1 hln' from by ext b; simp] at hsb
    rw [hsb]
    simp [card_topLSetY]
  have hprod : ∀ a b : Fin n,
      (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k ∧
          (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
        then (1 : ℝ) else 0)
      = (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0) *
        (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
          then (1 : ℝ) else 0) := by
    intro a b
    by_cases h1 : (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k <;>
      by_cases h2 : (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l <;>
      simp [h1, h2]
  calc ∑ a : Fin n, ∑ b : Fin n,
        (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k ∧
            (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
          then (1 : ℝ) else 0)
      = ∑ a : Fin n, ∑ b : Fin n,
          (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
            then (1 : ℝ) else 0) *
          (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
            then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact hprod a b
    _ = (∑ a : Fin n,
          (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
            then (1 : ℝ) else 0)) *
        (∑ b : Fin n,
          (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
            then (1 : ℝ) else 0)) :=
        (Finset.sum_mul_sum (Finset.univ) (Finset.univ) _ _).symm
    _ = (k : ℝ) * (l : ℝ) := by rw [hXsum, hYsum]

/-- **A constant product measure is invariant under coordinate permutations.** -/
theorem Measure.pi_map_perm {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (σ : Equiv.Perm ι) :
    (Measure.pi (fun _ : ι => μ)).map (fun f : ι → α => fun i => f (σ i))
      = Measure.pi (fun _ : ι => μ) := by
  have h := Measure.pi_map_piCongrLeft (e := σ.symm) (β := fun _ : ι => α) (μ := fun _ => μ)
  have hfun : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => α) σ.symm))
      = fun f : ι → α => fun i => f (σ i) := by
    funext f i
    change (Equiv.piCongrLeft (fun _ : ι => α) σ.symm) f i = f (σ i)
    rw [Equiv.piCongrLeft_apply]
    simp
  rw [hfun] at h
  exact h

/-- The `2n`-coordinate Efron product measure is invariant under coordinate permutations. -/
theorem efronMeasure_map_perm (n : ℕ) (σ : Equiv.Perm (Fin (n + n))) :
    (efronMeasure n).map (fun ω : EfronOmega n => fun i => ω (σ i)) = efronMeasure n := by
  unfold efronMeasure efronMeasures
  exact Measure.pi_map_perm uniformOnUnitInterval σ


/-- The `X`-block and the `Y`-block are independent under `efronMeasure n`. -/
theorem efronX_indepFun_efronY (n : ℕ) :
    IndepFun (fun ω : EfronOmega n => fun a : Fin n => efronX n a ω)
      (fun ω : EfronOmega n => fun b : Fin n => efronY n b ω) (efronMeasure n) := by
  classical
  set S : Finset (Fin (n + n)) := Finset.univ.image (Fin.castAdd n) with hS
  set T : Finset (Fin (n + n)) := Finset.univ.image (Fin.natAdd n) with hT
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rw [hS] at hi
    rw [hT] at hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hj
    exact castAdd_ne_natAdd n a b hb.symm
  have h := (efron_proj_iIndepFun n).indepFun_finset S T hST (fun i => measurable_pi_apply i)
  have hX : (fun ω : EfronOmega n => fun a : Fin n => efronX n a ω)
      = (fun x : S → ℝ => fun a : Fin n =>
          x ⟨Fin.castAdd n a, by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
        ∘ (fun ω : EfronOmega n => fun i : S => ω i) := rfl
  have hY : (fun ω : EfronOmega n => fun b : Fin n => efronY n b ω)
      = (fun y : T → ℝ => fun b : Fin n =>
          y ⟨Fin.natAdd n b, by rw [hT]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
        ∘ (fun ω : EfronOmega n => fun i : T => ω i) := rfl
  rw [hX, hY]
  exact h.comp (measurable_pi_iff.2 (fun a => measurable_pi_apply _))
    (measurable_pi_iff.2 (fun b => measurable_pi_apply _))

/-- The indicator of the `X`-rank event is measurable on the `X`-tuple. -/
theorem measurable_rankX_indicator (n k : ℕ) (a : Fin n) :
    Measurable (fun x : Fin n → ℝ =>
      (if (Finset.univ.filter (fun c => x c ≤ x a)).card ≤ k then (1 : ℝ) else 0)) := by
  have hcard : Measurable (fun x : Fin n → ℝ => (Finset.univ.filter (fun c => x c ≤ x a)).card) := by
    have hsum : (fun x : Fin n → ℝ => ((Finset.univ.filter (fun c => x c ≤ x a)).card : ℕ))
        = fun x => ∑ c : Fin n, (if x c ≤ x a then (1 : ℕ) else 0) := by
      funext x
      rw [Finset.card_filter]
    rw [hsum]
    exact Finset.measurable_sum _ (fun c _ => Measurable.ite
      (measurableSet_le (measurable_pi_apply c) (measurable_pi_apply a))
      measurable_const measurable_const)
  exact Measurable.ite (measurableSet_le hcard measurable_const) measurable_const measurable_const

/-- The indicator of the `Y`-rank event is measurable on the `Y`-tuple. -/
theorem measurable_rankY_indicator (n l : ℕ) (a : Fin n) :
    Measurable (fun y : Fin n → ℝ =>
      (if (Finset.univ.filter (fun c => y c ≤ y a)).card ≤ l then (1 : ℝ) else 0)) := by
  have hcard : Measurable (fun y : Fin n → ℝ => (Finset.univ.filter (fun c => y c ≤ y a)).card) := by
    have hsum : (fun y : Fin n → ℝ => ((Finset.univ.filter (fun c => y c ≤ y a)).card : ℕ))
        = fun y => ∑ c : Fin n, (if y c ≤ y a then (1 : ℕ) else 0) := by
      funext y
      rw [Finset.card_filter]
    rw [hsum]
    exact Finset.measurable_sum _ (fun c _ => Measurable.ite
      (measurableSet_le (measurable_pi_apply c) (measurable_pi_apply a))
      measurable_const measurable_const)
  exact Measurable.ite (measurableSet_le hcard measurable_const) measurable_const measurable_const

/-- **Independence factorisation for the rectangle events.** The probability that the `X`-rank
event of index `a` and the `Y`-rank event of index `a` both hold factorises. -/
theorem integral_rankIndicators_mul (n k l : ℕ) (a : Fin n) :
    ∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0) *
        (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n)
      = (∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0) ∂(efronMeasure n)) *
        (∫ ω, (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n)) := by
  have hXY := efronX_indepFun_efronY n
  have hA := measurable_rankX_indicator n k a
  have hB := measurable_rankY_indicator n l a
  have hind := hXY.comp hA hB
  have hXA : (fun ω : EfronOmega n =>
      (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
        then (1 : ℝ) else 0))
      = (fun x : Fin n → ℝ =>
          (if (Finset.univ.filter (fun c => x c ≤ x a)).card ≤ k then (1 : ℝ) else 0))
        ∘ (fun ω : EfronOmega n => fun b : Fin n => efronX n b ω) := rfl
  have hYB : (fun ω : EfronOmega n =>
      (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
        then (1 : ℝ) else 0))
      = (fun y : Fin n → ℝ =>
          (if (Finset.univ.filter (fun c => y c ≤ y a)).card ≤ l then (1 : ℝ) else 0))
        ∘ (fun ω : EfronOmega n => fun b : Fin n => efronY n b ω) := rfl
  exact hind.integral_mul_eq_mul_integral
    (hA.comp (measurable_pi_iff.2 (fun _ => measurable_pi_apply _))).aestronglyMeasurable
    (hB.comp (measurable_pi_iff.2 (fun _ => measurable_pi_apply _))).aestronglyMeasurable


/-- **The rank-indicator sum is `k` almost surely.** On the injective set the indicators
`1{rankX(a) ≤ k}` sum to the cardinality of the top-`k` set, which is `k`. -/
theorem ae_sum_rankX_indicators (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ᵐ ω ∂(efronMeasure n),
      (∑ a : Fin n,
        (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0)) = (k : ℝ) := by
  classical
  have hkn' : k ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hkn
  filter_upwards [efronX_ae_injective n] with ω hXinj
  have hmemeq : ∀ a : Fin n,
      ((Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k)
        ↔ a ∈ topKSetX (X := efronX n) (ω := ω) hXinj.injOn k hk1 hkn' := by
    intro a
    exact (mem_topKSetX_iff (s := Finset.univ) hXinj.injOn k hk1 hkn' (Finset.mem_univ a)).symm
  have hcongr : (∑ a : Fin n,
        (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0))
      = ∑ a : Fin n,
          (if a ∈ topKSetX (X := efronX n) (ω := ω) hXinj.injOn k hk1 hkn'
            then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
    · rw [if_pos h, if_pos ((hmemeq a).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((hmemeq a).mpr h'))]
  rw [hcongr]
  have hsb := Finset.sum_boole (R := ℝ) (fun a : Fin n =>
    a ∈ topKSetX (X := efronX n) (ω := ω) hXinj.injOn k hk1 hkn') (Finset.univ)
  rw [show (Finset.univ.filter (fun a : Fin n =>
      a ∈ topKSetX (X := efronX n) (ω := ω) hXinj.injOn k hk1 hkn'))
      = topKSetX (X := efronX n) (ω := ω) hXinj.injOn k hk1 hkn' from by ext a; simp] at hsb
  rw [hsb]
  simp [card_topKSetX]

/-- Measurability of the `X`-rank indicator as a function of the whole outcome. -/
theorem measurable_rankX_indicator_omega (n k : ℕ) (a : Fin n) :
    Measurable (fun ω : EfronOmega n =>
      (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
        then (1 : ℝ) else 0)) := by
  have hcard : Measurable (fun ω : EfronOmega n =>
      (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card) := by
    have hsum : (fun ω : EfronOmega n =>
        ((Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card : ℕ))
        = fun ω => ∑ c : Fin n, (if efronX n c ω ≤ efronX n a ω then (1 : ℕ) else 0) := by
      funext ω
      rw [Finset.card_filter]
    rw [hsum]
    exact Finset.measurable_sum _ (fun c _ => Measurable.ite
      (measurableSet_le (efronX_measurable n c) (efronX_measurable n a))
      measurable_const measurable_const)
  exact Measurable.ite (measurableSet_le hcard measurable_const) measurable_const measurable_const

/-- **The expected number of `X`-rank events is `k`.** -/
theorem sum_integral_rankX (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (∑ a : Fin n, ∫ ω,
        (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0) ∂(efronMeasure n)) = (k : ℝ) := by
  classical
  rw [← integral_finsetSum]
  · rw [integral_congr_ae (ae_sum_rankX_indicators n k hk1 hkn)]
    simp [integral_const, probReal_univ]
  · intro a _
    refine Integrable.of_bound (measurable_rankX_indicator_omega n k a).aestronglyMeasurable 1
      (ae_of_all _ ?_)
    intro ω
    by_cases h : (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k <;>
      simp [h, Real.norm_eq_abs]


/-- **The `Y`-rank indicator sum is `l` almost surely.** -/
theorem ae_sum_rankY_indicators (n l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    ∀ᵐ ω ∂(efronMeasure n),
      (∑ a : Fin n,
        (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
          then (1 : ℝ) else 0)) = (l : ℝ) := by
  classical
  have hln' : l ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hln
  filter_upwards [efronY_ae_injective n] with ω hYinj
  have hmemeq : ∀ a : Fin n,
      ((Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l)
        ↔ a ∈ topLSetY (Y := efronY n) (ω := ω) hYinj.injOn l hl1 hln' := by
    intro a
    exact (mem_topLSetY_iff (s := Finset.univ) hYinj.injOn l hl1 hln' (Finset.mem_univ a)).symm
  have hcongr : (∑ a : Fin n,
        (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
          then (1 : ℝ) else 0))
      = ∑ a : Fin n,
          (if a ∈ topLSetY (Y := efronY n) (ω := ω) hYinj.injOn l hl1 hln'
            then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
    · rw [if_pos h, if_pos ((hmemeq a).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((hmemeq a).mpr h'))]
  rw [hcongr]
  have hsb := Finset.sum_boole (R := ℝ) (fun a : Fin n =>
    a ∈ topLSetY (Y := efronY n) (ω := ω) hYinj.injOn l hl1 hln') (Finset.univ)
  rw [show (Finset.univ.filter (fun a : Fin n =>
      a ∈ topLSetY (Y := efronY n) (ω := ω) hYinj.injOn l hl1 hln'))
      = topLSetY (Y := efronY n) (ω := ω) hYinj.injOn l hl1 hln' from by ext a; simp] at hsb
  rw [hsb]
  simp [card_topLSetY]

/-- Measurability of the `Y`-rank indicator as a function of the whole outcome. -/
theorem measurable_rankY_indicator_omega (n l : ℕ) (a : Fin n) :
    Measurable (fun ω : EfronOmega n =>
      (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
        then (1 : ℝ) else 0)) := by
  have hcard : Measurable (fun ω : EfronOmega n =>
      (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card) := by
    have hsum : (fun ω : EfronOmega n =>
        ((Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card : ℕ))
        = fun ω => ∑ c : Fin n, (if efronY n c ω ≤ efronY n a ω then (1 : ℕ) else 0) := by
      funext ω
      rw [Finset.card_filter]
    rw [hsum]
    exact Finset.measurable_sum _ (fun c _ => Measurable.ite
      (measurableSet_le (efronY_measurable n c) (efronY_measurable n a))
      measurable_const measurable_const)
  exact Measurable.ite (measurableSet_le hcard measurable_const) measurable_const measurable_const

/-- **The expected number of `Y`-rank events is `l`.** -/
theorem sum_integral_rankY (n l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (∑ a : Fin n, ∫ ω,
        (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n)) = (l : ℝ) := by
  classical
  rw [← integral_finsetSum]
  · rw [integral_congr_ae (ae_sum_rankY_indicators n l hl1 hln)]
    simp [integral_const, probReal_univ]
  · intro a _
    refine Integrable.of_bound (measurable_rankY_indicator_omega n l a).aestronglyMeasurable 1
      (ae_of_all _ ?_)
    intro ω
    by_cases h : (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l <;>
      simp [h, Real.norm_eq_abs]

/-- The coordinate transposition swapping the two `X`-coordinates `a` and `a'`. -/
noncomputable def xSwap (n : ℕ) (a a' : Fin n) : Equiv.Perm (Fin (n + n)) :=
  Equiv.swap (Fin.castAdd n a) (Fin.castAdd n a')

theorem xSwap_castAdd (n : ℕ) (a a' c : Fin n) :
    xSwap n a a' (Fin.castAdd n c) = Fin.castAdd n (Equiv.swap a a' c) := by
  by_cases h1 : c = a
  · subst h1; simp [xSwap]
  by_cases h2 : c = a'
  · subst h2; simp [xSwap]
  · have h1' : Fin.castAdd n c ≠ Fin.castAdd n a := fun h => h1 (Fin.castAdd_injective n n h)
    have h2' : Fin.castAdd n c ≠ Fin.castAdd n a' := fun h => h2 (Fin.castAdd_injective n n h)
    rw [xSwap, Equiv.swap_apply_of_ne_of_ne h1' h2']
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem xSwap_natAdd (n : ℕ) (a a' c : Fin n) :
    xSwap n a a' (Fin.natAdd n c) = Fin.natAdd n c := by
  have h1 : Fin.natAdd n c ≠ Fin.castAdd n a := fun h => castAdd_ne_natAdd n a c h.symm
  have h2 : Fin.natAdd n c ≠ Fin.castAdd n a' := fun h => castAdd_ne_natAdd n a' c h.symm
  rw [xSwap, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem efronX_xSwap (n : ℕ) (a a' : Fin n) (ω : EfronOmega n) (c : Fin n) :
    efronX n c (fun i => ω (xSwap n a a' i)) = efronX n (Equiv.swap a a' c) ω := by
  simp [efronX, xSwap_castAdd]

/-- **Rank transformation under a block transposition.** -/
theorem rankX_comp_xSwap (n : ℕ) (a a' : Fin n) (ω : EfronOmega n) (b : Fin n) :
    (Finset.univ.filter (fun c => efronX n c (fun i => ω (xSwap n a a' i))
        ≤ efronX n b (fun i => ω (xSwap n a a' i)))).card
      = (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n (Equiv.swap a a' b) ω)).card := by
  have hXc : ∀ c : Fin n,
      efronX n c (fun i => ω (xSwap n a a' i)) = efronX n (Equiv.swap a a' c) ω :=
    fun c => efronX_xSwap n a a' ω c
  have hXb : efronX n b (fun i => ω (xSwap n a a' i)) = efronX n (Equiv.swap a a' b) ω :=
    efronX_xSwap n a a' ω b
  simp only [hXc, hXb]
  have himg : (Finset.univ.filter (fun c : Fin n =>
        efronX n (Equiv.swap a a' c) ω ≤ efronX n (Equiv.swap a a' b) ω))
      = (Finset.univ.filter (fun c : Fin n =>
          efronX n c ω ≤ efronX n (Equiv.swap a a' b) ω)).image (Equiv.swap a a') := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨Equiv.swap a a' c, by simpa using h, by simp⟩
    · rintro ⟨c', h, rfl⟩
      simpa using h
  rw [himg, Finset.card_image_of_injective _ (Equiv.swap a a').injective]

/-- **The `X`-rank event probability is independent of the index.** -/
theorem integral_rankX_indicator_eq (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (a a' : Fin n) :
    (∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0) ∂(efronMeasure n))
      = (∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a' ω)).card ≤ k
          then (1 : ℝ) else 0) ∂(efronMeasure n)) := by
  classical
  let τ := xSwap n a a'
  let Φ : EfronOmega n → EfronOmega n := fun ω => fun i => ω (τ i)
  have hmp : MeasurePreserving Φ (efronMeasure n) (efronMeasure n) :=
    ⟨measurable_pi_iff.2 (fun i => measurable_pi_apply (τ i)), efronMeasure_map_perm n τ⟩
  have hΦ : AEMeasurable Φ (efronMeasure n) :=
    (measurable_pi_iff.2 (fun i => measurable_pi_apply (τ i))).aemeasurable
  have hg : AEStronglyMeasurable (fun ω : EfronOmega n =>
      (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
        then (1 : ℝ) else 0)) (Measure.map Φ (efronMeasure n)) := by
    rw [efronMeasure_map_perm n τ]
    exact (measurable_rankX_indicator_omega n k a).aestronglyMeasurable
  have h1 : (∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
        then (1 : ℝ) else 0) ∂(efronMeasure n))
      = ∫ ω, (if (Finset.univ.filter (fun c => efronX n c (Φ ω) ≤ efronX n a (Φ ω))).card ≤ k
          then (1 : ℝ) else 0) ∂(efronMeasure n) := by
    calc (∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0) ∂(efronMeasure n))
        = ∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
            then (1 : ℝ) else 0) ∂(Measure.map Φ (efronMeasure n)) := by
          rw [efronMeasure_map_perm n τ]
      _ = ∫ ω, (if (Finset.univ.filter (fun c => efronX n c (Φ ω) ≤ efronX n a (Φ ω))).card ≤ k
            then (1 : ℝ) else 0) ∂(efronMeasure n) := integral_map hΦ hg
  rw [h1]
  apply integral_congr_ae
  filter_upwards with ω
  have hrank : (Finset.univ.filter (fun c => efronX n c (Φ ω) ≤ efronX n a (Φ ω))).card
      = (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a' ω)).card := by
    have h := rankX_comp_xSwap n a a' ω a
    simpa [Φ, τ, Equiv.swap_apply_left] using h
  rw [hrank]

/-- **Rank-uniformity: `P(rankX(a) ≤ k) = k / n`.** -/
theorem integral_rankX_indicator_const (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (a : Fin n) :
    (∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0) ∂(efronMeasure n)) = (k : ℝ) / (n : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < k) hkn)
  have hsum := sum_integral_rankX n k hk1 hkn
  have hconst : ∀ b : Fin n,
      (∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n b ω)).card ≤ k
          then (1 : ℝ) else 0) ∂(efronMeasure n))
        = (∫ ω, (if (Finset.univ.filter (fun c => efronX n c ω ≤ efronX n a ω)).card ≤ k
          then (1 : ℝ) else 0) ∂(efronMeasure n)) :=
    fun b => integral_rankX_indicator_eq n k hk1 hkn b a
  rw [Finset.sum_congr rfl (fun b _ => hconst b)] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  field_simp at hsum ⊢
  linarith


/-- The coordinate transposition swapping the two `Y`-coordinates `a` and `a'`. -/
noncomputable def ySwap (n : ℕ) (a a' : Fin n) : Equiv.Perm (Fin (n + n)) :=
  Equiv.swap (Fin.natAdd n a) (Fin.natAdd n a')

theorem ySwap_natAdd (n : ℕ) (a a' c : Fin n) :
    ySwap n a a' (Fin.natAdd n c) = Fin.natAdd n (Equiv.swap a a' c) := by
  by_cases h1 : c = a
  · subst h1; simp [ySwap]
  by_cases h2 : c = a'
  · subst h2; simp [ySwap]
  · have h1' : Fin.natAdd n c ≠ Fin.natAdd n a := fun h => h1 (Fin.natAdd_injective n n h)
    have h2' : Fin.natAdd n c ≠ Fin.natAdd n a' := fun h => h2 (Fin.natAdd_injective n n h)
    rw [ySwap, Equiv.swap_apply_of_ne_of_ne h1' h2']
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem ySwap_castAdd (n : ℕ) (a a' c : Fin n) :
    ySwap n a a' (Fin.castAdd n c) = Fin.castAdd n c := by
  have h1 : Fin.castAdd n c ≠ Fin.natAdd n a := castAdd_ne_natAdd n c a
  have h2 : Fin.castAdd n c ≠ Fin.natAdd n a' := castAdd_ne_natAdd n c a'
  rw [ySwap, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem efronY_ySwap (n : ℕ) (a a' : Fin n) (ω : EfronOmega n) (c : Fin n) :
    efronY n c (fun i => ω (ySwap n a a' i)) = efronY n (Equiv.swap a a' c) ω := by
  simp only [efronY]
  rw [ySwap_natAdd]

/-- **Rank transformation under a `Y`-block transposition.** -/
theorem rankY_comp_ySwap (n : ℕ) (a a' : Fin n) (ω : EfronOmega n) (b : Fin n) :
    (Finset.univ.filter (fun c => efronY n c (fun i => ω (ySwap n a a' i))
        ≤ efronY n b (fun i => ω (ySwap n a a' i)))).card
      = (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n (Equiv.swap a a' b) ω)).card := by
  have hYc : ∀ c : Fin n,
      efronY n c (fun i => ω (ySwap n a a' i)) = efronY n (Equiv.swap a a' c) ω :=
    fun c => efronY_ySwap n a a' ω c
  have hYb : efronY n b (fun i => ω (ySwap n a a' i)) = efronY n (Equiv.swap a a' b) ω :=
    efronY_ySwap n a a' ω b
  simp only [hYc, hYb]
  have himg : (Finset.univ.filter (fun c : Fin n =>
        efronY n (Equiv.swap a a' c) ω ≤ efronY n (Equiv.swap a a' b) ω))
      = (Finset.univ.filter (fun c : Fin n =>
          efronY n c ω ≤ efronY n (Equiv.swap a a' b) ω)).image (Equiv.swap a a') := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨Equiv.swap a a' c, by simpa using h, by simp⟩
    · rintro ⟨c', h, rfl⟩
      simpa using h
  rw [himg, Finset.card_image_of_injective _ (Equiv.swap a a').injective]

/-- **The `Y`-rank event probability is independent of the index.** -/
theorem integral_rankY_indicator_eq (n l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n) (a a' : Fin n) :
    (∫ ω, (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n))
      = (∫ ω, (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a' ω)).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n)) := by
  classical
  let τ := ySwap n a a'
  let Φ : EfronOmega n → EfronOmega n := fun ω => fun i => ω (τ i)
  have hΦ : AEMeasurable Φ (efronMeasure n) :=
    (measurable_pi_iff.2 (fun i => measurable_pi_apply (τ i))).aemeasurable
  have hg : AEStronglyMeasurable (fun ω : EfronOmega n =>
      (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
        then (1 : ℝ) else 0)) (Measure.map Φ (efronMeasure n)) := by
    rw [efronMeasure_map_perm n τ]
    exact (measurable_rankY_indicator_omega n l a).aestronglyMeasurable
  have h1 : (∫ ω, (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
        then (1 : ℝ) else 0) ∂(efronMeasure n))
      = ∫ ω, (if (Finset.univ.filter (fun c => efronY n c (Φ ω) ≤ efronY n a (Φ ω))).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n) := by
    calc (∫ ω, (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n))
        = ∫ ω, (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
            then (1 : ℝ) else 0) ∂(Measure.map Φ (efronMeasure n)) := by
          rw [efronMeasure_map_perm n τ]
      _ = ∫ ω, (if (Finset.univ.filter (fun c => efronY n c (Φ ω) ≤ efronY n a (Φ ω))).card ≤ l
            then (1 : ℝ) else 0) ∂(efronMeasure n) := integral_map hΦ hg
  rw [h1]
  apply integral_congr_ae
  filter_upwards with ω
  have hrank : (Finset.univ.filter (fun c => efronY n c (Φ ω) ≤ efronY n a (Φ ω))).card
      = (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a' ω)).card := by
    have h := rankY_comp_ySwap n a a' ω a
    simpa [Φ, τ, Equiv.swap_apply_left] using h
  rw [hrank]

/-- **`Y`-rank-uniformity: `P(rankY(a) ≤ l) = l / n`.** -/
theorem integral_rankY_indicator_const (n l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n) (a : Fin n) :
    (∫ ω, (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n)) = (l : ℝ) / (n : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < l) hln)
  have hsum := sum_integral_rankY n l hl1 hln
  have hconst : ∀ b : Fin n,
      (∫ ω, (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n b ω)).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n))
        = (∫ ω, (if (Finset.univ.filter (fun c => efronY n c ω ≤ efronY n a ω)).card ≤ l
          then (1 : ℝ) else 0) ∂(efronMeasure n)) :=
    fun b => integral_rankY_indicator_eq n l hl1 hln b a
  rw [Finset.sum_congr rfl (fun b _ => hconst b)] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  field_simp at hsum ⊢
  linarith


/-- **The exact mean of the rank-restricted rectangle count.**
`∫ efronC = k l / n`. -/
theorem integral_efronC (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hkn : k ≤ n) (hln : l ≤ n) :
    (∫ ω, (efronC n k l hk1 hl1 hkn hln ω : ℝ) ∂(efronMeasure n))
      = (k : ℝ) * (l : ℝ) / (n : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < k) hkn)
  -- replace `efronC` by its a.e. rank form
  have hae : (fun ω => (efronC n k l hk1 hl1 hkn hln ω : ℝ))
      =ᵐ[efronMeasure n] efronCRank n k l := by
    filter_upwards [efronX_ae_injective n, efronY_ae_injective n] with ω hx hy
    exact efronC_eq_efronCRank_of_injOn n k l hk1 hl1 hkn hln ω hx.injOn hy.injOn
  rw [integral_congr_ae hae]
  unfold efronCRank
  rw [integral_finsetSum]
  · have hterm : ∀ a : Fin n,
        (∫ ω, (if (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ k
              ∧ (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ l
            then (1 : ℝ) else 0) ∂(efronMeasure n))
          = (k : ℝ) / (n : ℝ) * ((l : ℝ) / (n : ℝ)) := by
      intro a
      have hprod : (fun ω : EfronOmega n =>
            (if (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ k
              ∧ (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ l
            then (1 : ℝ) else 0))
          =ᵐ[efronMeasure n] (fun ω =>
            (if (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ k
              then (1 : ℝ) else 0) *
            (if (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ l
              then (1 : ℝ) else 0)) := by
        filter_upwards with ω
        by_cases hp : (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ k <;>
          by_cases hq : (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ l <;>
          simp [hp, hq]
      rw [integral_congr_ae hprod]
      rw [integral_rankIndicators_mul n k l a]
      rw [integral_rankX_indicator_const n k hk1 hkn a,
        integral_rankY_indicator_const n l hl1 hln a]
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro a _
    refine Integrable.of_bound ?_ 1 (ae_of_all _ ?_)
    · have hX : Measurable (fun ω : EfronOmega n =>
          (if (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ k
            then (1 : ℝ) else 0)) := measurable_rankX_indicator_omega n k a
      have hY : Measurable (fun ω : EfronOmega n =>
          (if (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ l
            then (1 : ℝ) else 0)) := measurable_rankY_indicator_omega n l a
      have heq : (fun ω : EfronOmega n =>
            (if (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ k
              ∧ (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ l
            then (1 : ℝ) else 0))
          = fun ω =>
            (if (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ k
              then (1 : ℝ) else 0) *
            (if (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ l
              then (1 : ℝ) else 0) := by
        funext ω
        by_cases hp : (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ k <;>
          by_cases hq : (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ l <;>
          simp [hp, hq]
      rw [heq]
      exact (hX.mul hY).aestronglyMeasurable
    · intro ω
      by_cases h : (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ k
          ∧ (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ l <;>
        simp [h, Real.norm_eq_abs]


/-- **The a.e. bounded-difference hypothesis for `efronC`.** On the full-measure good set, and
for almost every resampled value (the tie values are null), resampling one coordinate changes
`efronC` by at most `1`. This is the hypothesis form the a.e. McDiarmid step consumes. -/
theorem efronC_boundedDiff_ae (n k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hkn : k ≤ n) (hln : l ≤ n) :
    ∀ᵐ ω ∂(efronMeasure n), ∀ (i : Fin (n + n)), ∀ᵐ y ∂(efronMeasures n i),
      |(efronC n k l hk1 hl1 hkn hln ω : ℝ)
        - (efronC n k l hk1 hl1 hkn hln (Function.update ω i y) : ℝ)| ≤ 1 := by
  filter_upwards [efronX_ae_injective n, efronY_ae_injective n] with ω hx hy
  intro i
  filter_upwards [good_update_ae n i ω hx.injOn hy.injOn] with y hgood
  exact efronC_update_abs_le n k l hk1 hl1 hkn hln i ω y hx.injOn hy.injOn hgood.1 hgood.2


end SteinGate
