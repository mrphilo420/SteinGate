/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The sample order-statistic grid for the bivariate independence CvM sandwich

`BivariateIndependenceCvMGridSandwich.lean` supplies the *structural* facts
(monotonicity, nonnegativity, the four bound inequalities) that let
`abs_sub_lt_of_grid_2d_scaled` apply to `H := jointEdf X Y s`,
`K := fun x y => margEdfX X s x ω * margEdfY Y s y ω` — but leaves the
*grid-dependent* hypotheses (`h_first_x`, `h_last_x`, `h_mesh_x` and their
`y`-analogues) unaddressed, flagging that they need "an actual choice of grid
... the natural one being the sample's own order statistics."  This file
builds that grid for the `x`-direction.

**The construction.** Given a finite index sample `s` and an outcome `ω` at
which `X` is injective on `s` (the standard "continuous marginal ⟹ a.s. no
ties" assumption, discharged elsewhere by `OrderStatistics.lean`'s
`ae_injective_of_atomless`), `xValues X s ω := s.image (fun a => X a ω)` is a
Finset of size `s.card =: n`, and `Finset.orderEmbOfFin` gives the increasing
enumeration `xOrderStat : Fin n ↪o ℝ` of that Finset — the sample's order
statistics. The grid used by `abs_sub_lt_of_grid_2d_scaled` is 1-indexed with
`m = n + 1` points: `q 1` is a sentinel strictly below every order statistic
(giving `jointEdf` value exactly `0` there), and `q (j + 1) := xOrderStat
⟨j - 1, _⟩` for `j = 1, …, n` walks through the order statistics themselves
(so `q (n+1)` is the sample maximum, where `jointEdf` saturates to its row
total `margEdfY`).

**Correcting an imprecision in `BivariateIndependenceCvMGridSandwich.lean`'s
own scope note.** That file's docstring describes the order-statistic grid as
giving "an *exact* zero mesh `δx = δy = 0` between consecutive grid points."
This is not quite right: `jointEdf(q(k+1), y) - jointEdf(q(k), y)` for
consecutive grid points is the contribution of the *one* sample point whose
`X`-value is the newly-included order statistic, i.e. `(1/n) · 𝟙{Y_a ≤ y}`,
which is `≤ 1/n` — not literally `0` — since that one point genuinely enters
`jointEdf`'s sum at that step. The correct, and still very strong, statement
is **mesh `≤ 1/n`** uniformly across every step (row-total and column-total
edge steps included), vanishing as the sample size grows. This file proves
exactly that (`δx := 1/n`), which is what actually gets consumed by
`abs_sub_lt_of_grid_2d_scaled`; no code in `BivariateIndependenceCvMGridSandwich.lean`
needs correcting; only its own doc-comment's description of the future grid
was imprecise. What *is* exact is the geometric fact this file's key lemma
(`no_xValue_strictly_between`) establishes: no sample point's `X`-value lies
strictly between two consecutive order statistics, which is what makes the
`1/n` bound tight (a single indicator's worth) rather than a loose estimate.

**Scope.** This file covers both the `x`-direction grid (`h_first_x`, `h_last_x`,
`h_mesh_x`) and, by exact mirror-image construction, the `y`-direction grid
(`h_first_y`, `h_last_y`, `h_mesh_y`) — `yValues`/`yOrderStat`/`yGrid` and their
supporting lemmas repeat the `x`-direction argument verbatim with `X ↔ Y` and
rows ↔ columns swapped. `bivariateIndependenceCvM_sandwich_of_hD` assembles
both directions into the full instantiation of
`abs_sub_lt_of_grid_2d_scaled`, taking the probabilistic grid-point control
`hD` as an explicit hypothesis — the one genuinely remaining gap (a
Hoeffding/DKW-type union bound over the `O(n²)` grid corners), not attempted
here.

**Grid-to-rank bridge.** `le_xGrid_iff_rank_le` and `le_yGrid_iff_rank_le` identify a threshold
comparison at an interior grid point with a rank-count inequality, and
`jointEdf_xGrid_yGrid_eq_rankSum` turns the joint EDF at an interior corner into a normalised
rank count. `BivariateIndependenceCvMGridBridge.lean` specialises the latter to `efronCRank`.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMBounded
import SteinGate.CvM.BivariateIndependenceCvMGridSandwich

namespace SteinGate

open Finset

variable {ι Ω : Type*} {X Y : ι → Ω → ℝ} {s : Finset ι} {ω : Ω}

/-! ## Generic order-statistic core

The `x`- and `y`-direction constructions below are verbatim mirrors of each
other (`X ↔ Y`, rows ↔ columns). Every proof that mentions only an arbitrary
scalar function `f : ι → ℝ` injective on the sample — and no EDF quantity — is
stated once, here, for `f`; the `x`/`y` lemmas below are thin wrappers whose
*statements* are unchanged (their order-statistic arguments are definitionally
equal to `orderStatOf`, so each wrapper closes in term mode). -/

/-- The `j`-th order statistic (`j : Fin s.card`, 0-indexed) of an arbitrary
scalar function `f` on the sample `s` — the `f`-analogue of `xOrderStat`, to
which it is definitionally equal at `f := fun a => X a ω`. -/
noncomputable def orderStatOf {f : ι → ℝ} (hf : Set.InjOn f s) (j : Fin s.card) : ℝ :=
  (s.image f).orderEmbOfFin (Finset.card_image_of_injOn hf) j

theorem orderStatOf_strictMono {f : ι → ℝ} (hf : Set.InjOn f s) :
    StrictMono (orderStatOf (f := f) (s := s) hf) :=
  (s.image f).orderEmbOfFin (Finset.card_image_of_injOn hf) |>.strictMono

/-- No sample `f`-value lies strictly between two consecutive order statistics
of `f` — the generic form of `no_xValue_strictly_between` and its `Y`-mirror:
the order statistics enumerate *all* of `s.image f`, with nothing else in
between. -/
theorem no_fValue_strictly_between {f : ι → ℝ} (hf : Set.InjOn f s)
    (j : Fin s.card) (hj : j.val + 1 < s.card) {a : ι} (ha : a ∈ s) :
    ¬ (orderStatOf hf j < f a ∧ f a < orderStatOf hf ⟨j.val + 1, hj⟩) := by
  rintro ⟨hlt1, hlt2⟩
  have hmem : f a ∈ s.image f := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hrange : f a ∈ Set.range
      ((s.image f).orderEmbOfFin (Finset.card_image_of_injOn hf)) := by
    rw [Finset.range_orderEmbOfFin]
    exact hmem
  obtain ⟨j', hj'⟩ := hrange
  have heq : orderStatOf hf j' = f a := hj'
  have hj1 : j < j' := by
    have h : orderStatOf hf j < orderStatOf hf j' := by rw [heq]; exact hlt1
    exact (orderStatOf_strictMono hf).lt_iff_lt.mp h
  have hj2 : j' < ⟨j.val + 1, hj⟩ := by
    have h : orderStatOf hf j' < orderStatOf hf ⟨j.val + 1, hj⟩ := by rw [heq]; exact hlt2
    exact (orderStatOf_strictMono hf).lt_iff_lt.mp h
  have : j.val < j'.val := hj1
  have : j'.val < j.val + 1 := hj2
  omega

/-- The `0`-th order statistic of `f` is a lower bound for every sample
`f`-value — the generic form of `xOrderStat_zero_le` / `yOrderStat_zero_le`. -/
theorem orderStatOf_zero_le {f : ι → ℝ} (hf : Set.InjOn f s) (hs : s.Nonempty)
    {a : ι} (ha : a ∈ s) : orderStatOf hf ⟨0, hs.card_pos⟩ ≤ f a := by
  have hmem : f a ∈ s.image f := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hrange : f a ∈ Set.range
      ((s.image f).orderEmbOfFin (Finset.card_image_of_injOn hf)) := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  obtain ⟨j', hj'⟩ := hrange
  have heq : orderStatOf hf j' = f a := hj'
  have hle0 : (⟨0, hs.card_pos⟩ : Fin s.card) ≤ j' := by
    simp only [Fin.le_def]; exact Nat.zero_le _
  have : orderStatOf hf ⟨0, hs.card_pos⟩ ≤ orderStatOf hf j' :=
    (orderStatOf_strictMono hf).monotone hle0
  rw [heq] at this
  exact this

/-- **Exact count (generic form).** Exactly `jv + 1` sample points have `f`-value
`≤` the `jv`-th order statistic of `f`. The witness at each step is the unique
preimage of that order statistic, using `no_fValue_strictly_between` /
`orderStatOf_strictMono` exactly as `card_filter_Ioc_orderStat_le_one` does, but
concluding equality (via `Finset.card_insert_of_notMem`) rather than an upper
bound. This is the shared content of `card_filter_Iic_xOrderStat_eq_aux` and its
`Y`-mirror, stated once so the mirrors need not repeat the induction. -/
theorem card_filter_Iic_orderStatOf_eq_aux [DecidableEq ι] {f : ι → ℝ}
    (hf : Set.InjOn f s) :
    ∀ (jv : ℕ) (hjv : jv < s.card),
      (s.filter (fun a => f a ≤ orderStatOf hf ⟨jv, hjv⟩)).card = jv + 1 := by
  intro jv
  induction jv with
  | zero =>
    intro hjv
    have hmem : orderStatOf hf ⟨0, hjv⟩ ∈ s.image f :=
      Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨a₀, ha₀s, ha₀eq⟩ := Finset.mem_image.mp hmem
    have hset : s.filter (fun a => f a ≤ orderStatOf hf ⟨0, hjv⟩) = {a₀} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨has, hale⟩
        have hge : orderStatOf hf ⟨0, hjv⟩ ≤ f a :=
          orderStatOf_zero_le hf ⟨a₀, ha₀s⟩ has
        have heq : f a = orderStatOf hf ⟨0, hjv⟩ := le_antisymm hale hge
        exact hf has ha₀s (heq.trans ha₀eq.symm)
      · rintro rfl
        exact ⟨ha₀s, ha₀eq.le⟩
    rw [hset, Finset.card_singleton]
  | succ jv' ih =>
    intro hjv
    have hjv' : jv' < s.card := by omega
    have hmem : orderStatOf hf ⟨jv' + 1, hjv⟩ ∈ s.image f :=
      Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨a₀, ha₀s, ha₀eq⟩ := Finset.mem_image.mp hmem
    have hnotmem : a₀ ∉ s.filter (fun a => f a ≤ orderStatOf hf ⟨jv', hjv'⟩) := by
      simp only [Finset.mem_filter, not_and, not_le]
      intro _
      have hstrict : orderStatOf hf ⟨jv', hjv'⟩ < orderStatOf hf ⟨jv' + 1, hjv⟩ :=
        (orderStatOf_strictMono hf)
          (show (⟨jv', hjv'⟩ : Fin s.card) < ⟨jv' + 1, hjv⟩ by
            simp only [Fin.lt_def]; omega)
      rw [ha₀eq]
      exact hstrict
    have hset : s.filter (fun a => f a ≤ orderStatOf hf ⟨jv' + 1, hjv⟩) =
        insert a₀ (s.filter (fun a => f a ≤ orderStatOf hf ⟨jv', hjv'⟩)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨has, hale⟩
        rcases lt_or_eq_of_le hale with hlt | heq
        · right
          refine ⟨has, ?_⟩
          by_contra hcon
          push Not at hcon
          exact absurd ⟨hcon, hlt⟩
            (no_fValue_strictly_between hf ⟨jv', hjv'⟩ hjv has)
        · left
          exact hf has ha₀s (heq.trans ha₀eq.symm)
      · rintro (rfl | ⟨has, hale⟩)
        · exact ⟨ha₀s, ha₀eq.le⟩
        · refine ⟨has, hale.trans ?_⟩
          exact (orderStatOf_strictMono hf
            (show (⟨jv', hjv'⟩ : Fin s.card) < ⟨jv' + 1, hjv⟩ by
              simp only [Fin.lt_def]; omega)).le
    rw [hset, Finset.card_insert_of_notMem hnotmem, ih hjv']

/-! ## The finite set of observed `X`-values and its order statistics -/

/-- The finite set of observed `X`-values over the sample `s` at outcome `ω`. -/
noncomputable def xValues (X : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) : Finset ℝ :=
  s.image (fun a => X a ω)

theorem card_xValues_of_injOn (hXinj : Set.InjOn (fun a => X a ω) s) :
    (xValues X s ω).card = s.card :=
  Finset.card_image_of_injOn hXinj

/-- The `j`-th order statistic (`j : Fin s.card`, 0-indexed) of the `X`-sample over `s`. -/
noncomputable def xOrderStat (hXinj : Set.InjOn (fun a => X a ω) s) (j : Fin s.card) : ℝ :=
  (xValues X s ω).orderEmbOfFin (card_xValues_of_injOn hXinj) j

theorem xOrderStat_strictMono (hXinj : Set.InjOn (fun a => X a ω) s) :
    StrictMono (xOrderStat (X := X) (s := s) (ω := ω) hXinj) :=
  (xValues X s ω).orderEmbOfFin (card_xValues_of_injOn hXinj) |>.strictMono

/-- **The key geometric fact.** No sample `X`-value lies strictly between two
consecutive order statistics — the order statistics enumerate *all* of
`xValues X s ω`, with nothing else in between. The `X`-instance of the generic
`no_fValue_strictly_between`, whose docstring carries the argument. -/
theorem no_xValue_strictly_between (hXinj : Set.InjOn (fun a => X a ω) s)
    (j : Fin s.card) (hj : j.val + 1 < s.card) {a : ι} (ha : a ∈ s) :
    ¬ (xOrderStat hXinj j < X a ω ∧ X a ω < xOrderStat hXinj ⟨j.val + 1, hj⟩) :=
  no_fValue_strictly_between hXinj j hj ha

/-! ## From a cardinality bound to a `jointEdf` mesh bound -/

/-- **The generic mesh estimate.** If `a ≤ b` and at most one sample point's `X`-value lies
in `(a, b]`, then `jointEdf`'s jump from `a` to `b` (at any fixed `y`) is at most `1/s.card`. -/
theorem jointEdf_diff_le_of_card_le_one {a b : ℝ} (hab : a ≤ b)
    (hcard : (s.filter (fun a' => a < X a' ω ∧ X a' ω ≤ b)).card ≤ 1) (y : ℝ) :
    jointEdf X Y s b y ω - jointEdf X Y s a y ω ≤ (s.card : ℝ)⁻¹ := by
  unfold jointEdf
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ a' ∈ s,
      (if X a' ω ≤ b then (1 : ℝ) else 0) * (if Y a' ω ≤ y then (1 : ℝ) else 0) -
        (if X a' ω ≤ a then (1 : ℝ) else 0) * (if Y a' ω ≤ y then (1 : ℝ) else 0) ≤
      (if a < X a' ω ∧ X a' ω ≤ b then (1 : ℝ) else 0) := by
    intro a' _
    by_cases h1 : X a' ω ≤ a
    · have h2 : X a' ω ≤ b := h1.trans hab
      simp only [h1, h2, ite_true]
      split_ifs <;> norm_num
    · by_cases h3 : X a' ω ≤ b
      · have hand : a < X a' ω ∧ X a' ω ≤ b := ⟨not_le.mp h1, h3⟩
        simp only [h1, h3, hand, ite_true, ite_false]
        by_cases h4 : Y a' ω ≤ y <;> simp [h4]
      · simp [h1, h3]
  have hsum : ∑ a' ∈ s,
        ((if X a' ω ≤ b then (1 : ℝ) else 0) * (if Y a' ω ≤ y then (1 : ℝ) else 0) -
          (if X a' ω ≤ a then (1 : ℝ) else 0) * (if Y a' ω ≤ y then (1 : ℝ) else 0))
      ≤ (1 : ℝ) := by
    calc ∑ a' ∈ s,
          ((if X a' ω ≤ b then (1 : ℝ) else 0) * (if Y a' ω ≤ y then (1 : ℝ) else 0) -
            (if X a' ω ≤ a then (1 : ℝ) else 0) * (if Y a' ω ≤ y then (1 : ℝ) else 0))
        ≤ ∑ a' ∈ s, (if a < X a' ω ∧ X a' ω ≤ b then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hterm
      _ = (s.filter (fun a' => a < X a' ω ∧ X a' ω ≤ b)).card := by
          rw [Finset.sum_boole]
      _ ≤ (1 : ℝ) := by exact_mod_cast hcard
  have hinv : (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc (s.card : ℝ)⁻¹ * ∑ a' ∈ s,
        ((if X a' ω ≤ b then (1 : ℝ) else 0) * (if Y a' ω ≤ y then (1 : ℝ) else 0) -
          (if X a' ω ≤ a then (1 : ℝ) else 0) * (if Y a' ω ≤ y then (1 : ℝ) else 0))
      ≤ (s.card : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum hinv
    _ = (s.card : ℝ)⁻¹ := mul_one _

/-! ## The step-cardinality bounds at consecutive order statistics -/

/-- Between two *consecutive* order statistics, at most one sample point's `X`-value falls
in the half-open interval `(orderStat j, orderStat (j+1)]` — namely the point achieving
`orderStat (j+1)` itself, by `no_xValue_strictly_between` plus injectivity. -/
theorem card_filter_Ioc_orderStat_le_one (hXinj : Set.InjOn (fun a => X a ω) s)
    (j : Fin s.card) (hj : j.val + 1 < s.card) :
    (s.filter (fun a' => xOrderStat hXinj j < X a' ω ∧
      X a' ω ≤ xOrderStat hXinj ⟨j.val + 1, hj⟩)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  obtain ⟨has, ha1, ha2⟩ := ha
  obtain ⟨hbs, hb1, hb2⟩ := hb
  have haeq : X a ω = xOrderStat hXinj ⟨j.val + 1, hj⟩ := by
    rcases lt_or_eq_of_le ha2 with hlt | heq
    · exact absurd ⟨ha1, hlt⟩ (no_xValue_strictly_between hXinj j hj has)
    · exact heq
  have hbeq : X b ω = xOrderStat hXinj ⟨j.val + 1, hj⟩ := by
    rcases lt_or_eq_of_le hb2 with hlt | heq
    · exact absurd ⟨hb1, hlt⟩ (no_xValue_strictly_between hXinj j hj hbs)
    · exact heq
  exact hXinj has hbs (haeq.trans hbeq.symm)

/-- The `0`-th order statistic is a lower bound for every sample `X`-value —
the `X`-instance of the generic `orderStatOf_zero_le`. -/
theorem xOrderStat_zero_le (hXinj : Set.InjOn (fun a => X a ω) s) (hs : s.Nonempty)
    {a : ι} (ha : a ∈ s) : xOrderStat hXinj ⟨0, hs.card_pos⟩ ≤ X a ω :=
  orderStatOf_zero_le hXinj hs ha

/-- The last order statistic is an upper bound for every sample `X`-value. -/
theorem xOrderStat_last_ge (hXinj : Set.InjOn (fun a => X a ω) s) (hs : s.Nonempty)
    {a : ι} (ha : a ∈ s) :
    X a ω ≤ xOrderStat hXinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ := by
  have hmem : X a ω ∈ xValues X s ω := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hrange : X a ω ∈ Set.range
      ((xValues X s ω).orderEmbOfFin (card_xValues_of_injOn hXinj)) := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  obtain ⟨j', hj'⟩ := hrange
  have heq : xOrderStat hXinj j' = X a ω := hj'
  have hle : j' ≤ (⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ : Fin s.card) := by
    have := j'.isLt
    simp only [Fin.le_def]
    omega
  have : xOrderStat hXinj j' ≤
      xOrderStat hXinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ :=
    (xOrderStat_strictMono (X := X) (s := s) (ω := ω) hXinj).monotone hle
  rw [heq] at this
  exact this

/-- Between the sentinel (any point below the sample minimum) and the minimum itself, at most
one sample point qualifies — the one achieving the minimum. -/
theorem card_filter_Ioc_sentinel_le_one (hXinj : Set.InjOn (fun a => X a ω) s)
    (hs : s.Nonempty) {sentinel : ℝ}
    (hsent : sentinel < xOrderStat hXinj ⟨0, hs.card_pos⟩) :
    (s.filter (fun a' => sentinel < X a' ω ∧
      X a' ω ≤ xOrderStat hXinj ⟨0, hs.card_pos⟩)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  obtain ⟨has, _, ha2⟩ := ha
  obtain ⟨hbs, _, hb2⟩ := hb
  have ha0 := xOrderStat_zero_le (X := X) (s := s) (ω := ω) hXinj hs has
  have hb0 := xOrderStat_zero_le (X := X) (s := s) (ω := ω) hXinj hs hbs
  have haeq : X a ω = xOrderStat hXinj ⟨0, hs.card_pos⟩ := le_antisymm ha2 ha0
  have hbeq : X b ω = xOrderStat hXinj ⟨0, hs.card_pos⟩ := le_antisymm hb2 hb0
  exact hXinj has hbs (haeq.trans hbeq.symm)

/-! ## Exact rank counts at order statistics (toward `hD`: reducing `margEdfX`/`margEdfY` at
grid points to exact rank fractions, isolating what actually needs a probability argument) -/

/-- **Exact count**, not just the `≤ 1` step bound: exactly `jv + 1` sample points have
`X`-value `≤` the `jv`-th order statistic. The `X`-instance of the generic
`card_filter_Iic_orderStatOf_eq_aux`, whose docstring carries the induction. -/
theorem card_filter_Iic_xOrderStat_eq_aux [DecidableEq ι]
    (hXinj : Set.InjOn (fun a => X a ω) s) :
    ∀ (jv : ℕ) (hjv : jv < s.card),
      (s.filter (fun a => X a ω ≤ xOrderStat hXinj ⟨jv, hjv⟩)).card = jv + 1 :=
  card_filter_Iic_orderStatOf_eq_aux hXinj

/-- **`margEdfX` at an order statistic is exactly the rank fraction `(j+1)/n`** — no
probability needed, a purely combinatorial identity. -/
theorem margEdfX_xOrderStat_eq [DecidableEq ι]
    (hXinj : Set.InjOn (fun a => X a ω) s) (j : Fin s.card) :
    margEdfX X s (xOrderStat hXinj j) ω = ((j.val + 1 : ℕ) : ℝ) / (s.card : ℝ) := by
  unfold margEdfX
  rw [Finset.sum_boole, card_filter_Iic_xOrderStat_eq_aux hXinj j.val j.isLt]
  ring

/-! ## The concrete grid, and the sandwich hypotheses it discharges -/

/-- **The `x`-direction order-statistic grid**, 1-indexed with `m = s.card + 1` points:
`xGrid 1` is a sentinel strictly below every sample `X`-value, and `xGrid (j + 2) := ` the
`j`-th order statistic (`j = 0, …, s.card - 1`), so `xGrid (s.card + 1)` is the sample
maximum. -/
noncomputable def xGrid (hXinj : Set.InjOn (fun a => X a ω) s) (hs : s.Nonempty) : ℕ → ℝ :=
  fun k =>
    if h : 2 ≤ k ∧ k ≤ s.card + 1 then
      xOrderStat hXinj ⟨k - 2, by omega⟩
    else
      xOrderStat hXinj ⟨0, hs.card_pos⟩ - 1

theorem xGrid_one (hXinj : Set.InjOn (fun a => X a ω) s) (hs : s.Nonempty) :
    xGrid hXinj hs 1 = xOrderStat hXinj ⟨0, hs.card_pos⟩ - 1 := by
  unfold xGrid
  rw [dite_eq_right (by omega)]

theorem xGrid_eq (hXinj : Set.InjOn (fun a => X a ω) s) (hs : s.Nonempty)
    {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ s.card + 1) :
    xGrid hXinj hs k = xOrderStat hXinj ⟨k - 2, by omega⟩ := by
  unfold xGrid
  rw [dite_eq_left ⟨h1, h2⟩]

/-- **`h_first_x`.** At the sentinel grid point, `jointEdf` is exactly `0` (no sample `X`-value
is that small), well within the mesh bound `1/s.card`. -/
theorem jointEdf_xGrid_one_le (hXinj : Set.InjOn (fun a => X a ω) s) (hs : s.Nonempty) (y : ℝ) :
    jointEdf X Y s (xGrid hXinj hs 1) y ω ≤ (s.card : ℝ)⁻¹ := by
  rw [xGrid_one]
  have hzero : jointEdf X Y s (xOrderStat hXinj ⟨0, hs.card_pos⟩ - 1) y ω = 0 := by
    unfold jointEdf
    have : ∀ a ∈ s, (if X a ω ≤ xOrderStat hXinj ⟨0, hs.card_pos⟩ - 1 then (1 : ℝ) else 0) *
        (if Y a ω ≤ y then (1 : ℝ) else 0) = 0 := by
      intro a ha
      have hge := xOrderStat_zero_le (X := X) (s := s) (ω := ω) hXinj hs ha
      rw [ite_eq_right (by linarith)]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero, mul_zero]
  rw [hzero]
  positivity

/-- **`h_last_x`.** At the sample-maximum grid point, `jointEdf` saturates *exactly* to the
row total `margEdfY`, so the deficit is `0`, well within the mesh bound `1/s.card`. -/
theorem margEdfY_sub_jointEdf_xGrid_last_le (hXinj : Set.InjOn (fun a => X a ω) s)
    (hs : s.Nonempty) (y : ℝ) :
    margEdfY Y s y ω - jointEdf X Y s (xGrid hXinj hs (s.card + 1)) y ω ≤ (s.card : ℝ)⁻¹ := by
  have hcard := hs.card_pos
  have hkey : xGrid hXinj hs (s.card + 1) =
      xOrderStat hXinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ := by
    rw [xGrid_eq hXinj hs (by omega) (by omega)]
    congr 1
  rw [hkey]
  have heq : jointEdf X Y s
      (xOrderStat hXinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩) y ω
      = margEdfY Y s y ω := by
    unfold jointEdf margEdfY
    have : ∀ a ∈ s,
        (if X a ω ≤ xOrderStat hXinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩
          then (1 : ℝ) else 0) * (if Y a ω ≤ y then (1 : ℝ) else 0)
        = (if Y a ω ≤ y then (1 : ℝ) else 0) := by
      intro a ha
      rw [ite_eq_left (xOrderStat_last_ge (X := X) (s := s) (ω := ω) hXinj hs ha), one_mul]
    rw [Finset.sum_congr rfl this]
  rw [heq]
  have : (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  linarith

/-- **`h_mesh_x`.** Every step of the grid — sentinel-to-minimum, and each pair of consecutive
order statistics — increases `jointEdf` by at most `1/s.card`. -/
theorem jointEdf_xGrid_mesh_le (hXinj : Set.InjOn (fun a => X a ω) s) (hs : s.Nonempty)
    (y : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < s.card + 1) :
    jointEdf X Y s (xGrid hXinj hs (k + 1)) y ω - jointEdf X Y s (xGrid hXinj hs k) y ω
      ≤ (s.card : ℝ)⁻¹ := by
  have hcard := hs.card_pos
  rcases hk1.eq_or_lt with hk1' | hk2
  · -- k = 1: sentinel to minimum.
    have hkeq : k = 1 := hk1'.symm
    subst hkeq
    rw [xGrid_one, xGrid_eq hXinj hs (by omega) (by omega)]
    have hj0 : (⟨1 - 2, by omega⟩ : Fin s.card) = ⟨0, hs.card_pos⟩ := rfl
    rw [hj0]
    apply jointEdf_diff_le_of_card_le_one
    · linarith
    · exact card_filter_Ioc_sentinel_le_one (X := X) (s := s) (ω := ω) hXinj hs (by linarith)
  · -- 2 ≤ k ≤ s.card: two consecutive order statistics.
    rw [xGrid_eq hXinj hs (by omega) (by omega), xGrid_eq hXinj hs (by omega) (by omega)]
    have hjlt : (k - 2) + 1 < s.card := by omega
    have hjeq : (⟨(k - 2) + 1, hjlt⟩ : Fin s.card) = ⟨(k + 1) - 2, by omega⟩ := by
      simp only [Fin.mk.injEq]; omega
    rw [← hjeq]
    apply jointEdf_diff_le_of_card_le_one
    · exact (xOrderStat_strictMono (X := X) (s := s) (ω := ω) hXinj
        (show (⟨k - 2, by omega⟩ : Fin s.card) < ⟨(k - 2) + 1, hjlt⟩ by
          simp only [Fin.lt_def]; omega)).le
    · exact card_filter_Ioc_orderStat_le_one (X := X) (s := s) (ω := ω) hXinj
        ⟨k - 2, by omega⟩ hjlt

/-! ## The `y`-direction: exact mirror image of the `x`-direction construction above -/

/-- The finite set of observed `Y`-values over the sample `s` at outcome `ω`. -/
noncomputable def yValues (Y : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) : Finset ℝ :=
  s.image (fun a => Y a ω)

theorem card_yValues_of_injOn (hYinj : Set.InjOn (fun a => Y a ω) s) :
    (yValues Y s ω).card = s.card :=
  Finset.card_image_of_injOn hYinj

/-- The `j`-th order statistic (`j : Fin s.card`, 0-indexed) of the `Y`-sample over `s`. -/
noncomputable def yOrderStat (hYinj : Set.InjOn (fun a => Y a ω) s) (j : Fin s.card) : ℝ :=
  (yValues Y s ω).orderEmbOfFin (card_yValues_of_injOn hYinj) j

theorem yOrderStat_strictMono (hYinj : Set.InjOn (fun a => Y a ω) s) :
    StrictMono (yOrderStat (Y := Y) (s := s) (ω := ω) hYinj) :=
  (yValues Y s ω).orderEmbOfFin (card_yValues_of_injOn hYinj) |>.strictMono

/-- No sample `Y`-value lies strictly between two consecutive `Y`-order statistics —
the `Y`-instance of the generic `no_fValue_strictly_between`. -/
theorem no_yValue_strictly_between (hYinj : Set.InjOn (fun a => Y a ω) s)
    (j : Fin s.card) (hj : j.val + 1 < s.card) {a : ι} (ha : a ∈ s) :
    ¬ (yOrderStat hYinj j < Y a ω ∧ Y a ω < yOrderStat hYinj ⟨j.val + 1, hj⟩) :=
  no_fValue_strictly_between hYinj j hj ha

/-- **The generic `y`-mesh estimate**, at any fixed `x`. If `a ≤ b` and at most one sample
point's `Y`-value lies in `(a, b]`, then `jointEdf`'s jump from `a` to `b` (at fixed `x`) is
at most `1/s.card`. -/
theorem jointEdf_diff_le_of_card_le_one_y (x : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hcard : (s.filter (fun a' => a < Y a' ω ∧ Y a' ω ≤ b)).card ≤ 1) :
    jointEdf X Y s x b ω - jointEdf X Y s x a ω ≤ (s.card : ℝ)⁻¹ := by
  unfold jointEdf
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ a' ∈ s,
      (if X a' ω ≤ x then (1 : ℝ) else 0) * (if Y a' ω ≤ b then (1 : ℝ) else 0) -
        (if X a' ω ≤ x then (1 : ℝ) else 0) * (if Y a' ω ≤ a then (1 : ℝ) else 0) ≤
      (if a < Y a' ω ∧ Y a' ω ≤ b then (1 : ℝ) else 0) := by
    intro a' _
    by_cases h1 : Y a' ω ≤ a
    · have h2 : Y a' ω ≤ b := h1.trans hab
      simp only [h1, h2, ite_true]
      split_ifs <;> norm_num
    · by_cases h3 : Y a' ω ≤ b
      · have hand : a < Y a' ω ∧ Y a' ω ≤ b := ⟨not_le.mp h1, h3⟩
        simp only [h1, h3, hand, ite_true, ite_false]
        by_cases h4 : X a' ω ≤ x <;> simp [h4]
      · simp [h1, h3]
  have hsum : ∑ a' ∈ s,
        ((if X a' ω ≤ x then (1 : ℝ) else 0) * (if Y a' ω ≤ b then (1 : ℝ) else 0) -
          (if X a' ω ≤ x then (1 : ℝ) else 0) * (if Y a' ω ≤ a then (1 : ℝ) else 0))
      ≤ (1 : ℝ) := by
    calc ∑ a' ∈ s,
          ((if X a' ω ≤ x then (1 : ℝ) else 0) * (if Y a' ω ≤ b then (1 : ℝ) else 0) -
            (if X a' ω ≤ x then (1 : ℝ) else 0) * (if Y a' ω ≤ a then (1 : ℝ) else 0))
        ≤ ∑ a' ∈ s, (if a < Y a' ω ∧ Y a' ω ≤ b then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hterm
      _ = (s.filter (fun a' => a < Y a' ω ∧ Y a' ω ≤ b)).card := by
          rw [Finset.sum_boole]
      _ ≤ (1 : ℝ) := by exact_mod_cast hcard
  have hinv : (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc (s.card : ℝ)⁻¹ * ∑ a' ∈ s,
        ((if X a' ω ≤ x then (1 : ℝ) else 0) * (if Y a' ω ≤ b then (1 : ℝ) else 0) -
          (if X a' ω ≤ x then (1 : ℝ) else 0) * (if Y a' ω ≤ a then (1 : ℝ) else 0))
      ≤ (s.card : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum hinv
    _ = (s.card : ℝ)⁻¹ := mul_one _

/-- Between two consecutive `Y`-order statistics, at most one sample point qualifies. -/
theorem card_filter_Ioc_orderStat_le_one_y (hYinj : Set.InjOn (fun a => Y a ω) s)
    (j : Fin s.card) (hj : j.val + 1 < s.card) :
    (s.filter (fun a' => yOrderStat hYinj j < Y a' ω ∧
      Y a' ω ≤ yOrderStat hYinj ⟨j.val + 1, hj⟩)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  obtain ⟨has, ha1, ha2⟩ := ha
  obtain ⟨hbs, hb1, hb2⟩ := hb
  have haeq : Y a ω = yOrderStat hYinj ⟨j.val + 1, hj⟩ := by
    rcases lt_or_eq_of_le ha2 with hlt | heq
    · exact absurd ⟨ha1, hlt⟩ (no_yValue_strictly_between hYinj j hj has)
    · exact heq
  have hbeq : Y b ω = yOrderStat hYinj ⟨j.val + 1, hj⟩ := by
    rcases lt_or_eq_of_le hb2 with hlt | heq
    · exact absurd ⟨hb1, hlt⟩ (no_yValue_strictly_between hYinj j hj hbs)
    · exact heq
  exact hYinj has hbs (haeq.trans hbeq.symm)

/-- The `0`-th `Y`-order statistic is a lower bound for every sample `Y`-value —
the `Y`-instance of the generic `orderStatOf_zero_le`. -/
theorem yOrderStat_zero_le (hYinj : Set.InjOn (fun a => Y a ω) s) (hs : s.Nonempty)
    {a : ι} (ha : a ∈ s) : yOrderStat hYinj ⟨0, hs.card_pos⟩ ≤ Y a ω :=
  orderStatOf_zero_le hYinj hs ha

/-- The last `Y`-order statistic is an upper bound for every sample `Y`-value. -/
theorem yOrderStat_last_ge (hYinj : Set.InjOn (fun a => Y a ω) s) (hs : s.Nonempty)
    {a : ι} (ha : a ∈ s) :
    Y a ω ≤ yOrderStat hYinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ := by
  have hmem : Y a ω ∈ yValues Y s ω := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hrange : Y a ω ∈ Set.range
      ((yValues Y s ω).orderEmbOfFin (card_yValues_of_injOn hYinj)) := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  obtain ⟨j', hj'⟩ := hrange
  have heq : yOrderStat hYinj j' = Y a ω := hj'
  have hle : j' ≤ (⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ : Fin s.card) := by
    have := j'.isLt
    simp only [Fin.le_def]
    omega
  have : yOrderStat hYinj j' ≤
      yOrderStat hYinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ :=
    (yOrderStat_strictMono (Y := Y) (s := s) (ω := ω) hYinj).monotone hle
  rw [heq] at this
  exact this

/-- Between the `Y`-sentinel and the `Y`-minimum, at most one sample point qualifies. -/
theorem card_filter_Ioc_sentinel_le_one_y (hYinj : Set.InjOn (fun a => Y a ω) s)
    (hs : s.Nonempty) {sentinel : ℝ}
    (hsent : sentinel < yOrderStat hYinj ⟨0, hs.card_pos⟩) :
    (s.filter (fun a' => sentinel < Y a' ω ∧
      Y a' ω ≤ yOrderStat hYinj ⟨0, hs.card_pos⟩)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  obtain ⟨has, _, ha2⟩ := ha
  obtain ⟨hbs, _, hb2⟩ := hb
  have ha0 := yOrderStat_zero_le (Y := Y) (s := s) (ω := ω) hYinj hs has
  have hb0 := yOrderStat_zero_le (Y := Y) (s := s) (ω := ω) hYinj hs hbs
  have haeq : Y a ω = yOrderStat hYinj ⟨0, hs.card_pos⟩ := le_antisymm ha2 ha0
  have hbeq : Y b ω = yOrderStat hYinj ⟨0, hs.card_pos⟩ := le_antisymm hb2 hb0
  exact hYinj has hbs (haeq.trans hbeq.symm)

/-- **Exact count**, the `Y`-mirror of `card_filter_Iic_xOrderStat_eq_aux` — the
`Y`-instance of the generic `card_filter_Iic_orderStatOf_eq_aux`. -/
theorem card_filter_Iic_yOrderStat_eq_aux [DecidableEq ι]
    (hYinj : Set.InjOn (fun a => Y a ω) s) :
    ∀ (jv : ℕ) (hjv : jv < s.card),
      (s.filter (fun a => Y a ω ≤ yOrderStat hYinj ⟨jv, hjv⟩)).card = jv + 1 :=
  card_filter_Iic_orderStatOf_eq_aux hYinj

/-- **`margEdfY` at an order statistic is exactly the rank fraction `(j+1)/n`.** -/
theorem margEdfY_yOrderStat_eq [DecidableEq ι]
    (hYinj : Set.InjOn (fun a => Y a ω) s) (j : Fin s.card) :
    margEdfY Y s (yOrderStat hYinj j) ω = ((j.val + 1 : ℕ) : ℝ) / (s.card : ℝ) := by
  unfold margEdfY
  rw [Finset.sum_boole, card_filter_Iic_yOrderStat_eq_aux hYinj j.val j.isLt]
  ring

/-- **The `y`-direction order-statistic grid**, the exact mirror of `xGrid`. -/
noncomputable def yGrid (hYinj : Set.InjOn (fun a => Y a ω) s) (hs : s.Nonempty) : ℕ → ℝ :=
  fun l =>
    if h : 2 ≤ l ∧ l ≤ s.card + 1 then
      yOrderStat hYinj ⟨l - 2, by omega⟩
    else
      yOrderStat hYinj ⟨0, hs.card_pos⟩ - 1

theorem yGrid_one (hYinj : Set.InjOn (fun a => Y a ω) s) (hs : s.Nonempty) :
    yGrid hYinj hs 1 = yOrderStat hYinj ⟨0, hs.card_pos⟩ - 1 := by
  unfold yGrid
  rw [dite_eq_right (by omega)]

theorem yGrid_eq (hYinj : Set.InjOn (fun a => Y a ω) s) (hs : s.Nonempty)
    {l : ℕ} (h1 : 2 ≤ l) (h2 : l ≤ s.card + 1) :
    yGrid hYinj hs l = yOrderStat hYinj ⟨l - 2, by omega⟩ := by
  unfold yGrid
  rw [dite_eq_left ⟨h1, h2⟩]

/-- **`h_first_y`.** At the `Y`-sentinel grid point, `jointEdf` is exactly `0`. -/
theorem jointEdf_yGrid_one_le (hYinj : Set.InjOn (fun a => Y a ω) s) (hs : s.Nonempty) (x : ℝ) :
    jointEdf X Y s x (yGrid hYinj hs 1) ω ≤ (s.card : ℝ)⁻¹ := by
  rw [yGrid_one]
  have hzero : jointEdf X Y s x (yOrderStat hYinj ⟨0, hs.card_pos⟩ - 1) ω = 0 := by
    unfold jointEdf
    have : ∀ a ∈ s, (if X a ω ≤ x then (1 : ℝ) else 0) *
        (if Y a ω ≤ yOrderStat hYinj ⟨0, hs.card_pos⟩ - 1 then (1 : ℝ) else 0) = 0 := by
      intro a ha
      have hge := yOrderStat_zero_le (Y := Y) (s := s) (ω := ω) hYinj hs ha
      have hnot : ¬ (Y a ω ≤ yOrderStat hYinj ⟨0, hs.card_pos⟩ - 1) := by linarith
      rw [ite_eq_right hnot, mul_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero, mul_zero]
  rw [hzero]
  positivity

/-- **`h_last_y`.** At the `Y`-sample-maximum grid point, `jointEdf` saturates exactly to the
column total `margEdfX`. -/
theorem margEdfX_sub_jointEdf_yGrid_last_le (hYinj : Set.InjOn (fun a => Y a ω) s)
    (hs : s.Nonempty) (x : ℝ) :
    margEdfX X s x ω - jointEdf X Y s x (yGrid hYinj hs (s.card + 1)) ω ≤ (s.card : ℝ)⁻¹ := by
  have hcard := hs.card_pos
  have hkey : yGrid hYinj hs (s.card + 1) =
      yOrderStat hYinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ := by
    rw [yGrid_eq hYinj hs (by omega) (by omega)]
    congr 1
  rw [hkey]
  have heq : jointEdf X Y s x
      (yOrderStat hYinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩) ω
      = margEdfX X s x ω := by
    unfold jointEdf margEdfX
    have : ∀ a ∈ s,
        (if X a ω ≤ x then (1 : ℝ) else 0) * (if Y a ω ≤
          yOrderStat hYinj ⟨s.card - 1, Nat.sub_lt hs.card_pos Nat.one_pos⟩ then (1 : ℝ) else 0)
        = (if X a ω ≤ x then (1 : ℝ) else 0) := by
      intro a ha
      rw [ite_eq_left (yOrderStat_last_ge (Y := Y) (s := s) (ω := ω) hYinj hs ha), mul_one]
    rw [Finset.sum_congr rfl this]
  rw [heq]
  have : (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  linarith

/-- **`h_mesh_y`.** Every step of the `Y`-grid increases `jointEdf` by at most `1/s.card`. -/
theorem jointEdf_yGrid_mesh_le (hYinj : Set.InjOn (fun a => Y a ω) s) (hs : s.Nonempty)
    (x : ℝ) {l : ℕ} (hl1 : 1 ≤ l) (hlm : l < s.card + 1) :
    jointEdf X Y s x (yGrid hYinj hs (l + 1)) ω - jointEdf X Y s x (yGrid hYinj hs l) ω
      ≤ (s.card : ℝ)⁻¹ := by
  have hcard := hs.card_pos
  rcases hl1.eq_or_lt with hl1' | hl2
  · have hleq : l = 1 := hl1'.symm
    subst hleq
    rw [yGrid_one, yGrid_eq hYinj hs (by omega) (by omega)]
    have hj0 : (⟨1 - 2, by omega⟩ : Fin s.card) = ⟨0, hs.card_pos⟩ := rfl
    rw [hj0]
    apply jointEdf_diff_le_of_card_le_one_y
    · linarith
    · exact card_filter_Ioc_sentinel_le_one_y (Y := Y) (s := s) (ω := ω) hYinj hs
        (by linarith)
  · rw [yGrid_eq hYinj hs (by omega) (by omega), yGrid_eq hYinj hs (by omega) (by omega)]
    have hjlt : (l - 2) + 1 < s.card := by omega
    have hjeq : (⟨(l - 2) + 1, hjlt⟩ : Fin s.card) = ⟨(l + 1) - 2, by omega⟩ := by
      simp only [Fin.mk.injEq]; omega
    rw [← hjeq]
    apply jointEdf_diff_le_of_card_le_one_y
    · exact (yOrderStat_strictMono (Y := Y) (s := s) (ω := ω) hYinj
        (show (⟨l - 2, by omega⟩ : Fin s.card) < ⟨(l - 2) + 1, hjlt⟩ by
          simp only [Fin.lt_def]; omega)).le
    · exact card_filter_Ioc_orderStat_le_one_y (Y := Y) (s := s) (ω := ω) hYinj
        ⟨l - 2, by omega⟩ hjlt

/-! ## Grid-level rank fractions, covering the sentinel uniformly -/

/-- **`margEdfX` at every grid point is exactly the rank fraction `(k-1)/n`** — `k = 1`
(the sentinel) gives `0`, matching the order-statistic formula's own value there. -/
theorem margEdfX_xGrid_eq [DecidableEq ι] (hXinj : Set.InjOn (fun a => X a ω) s)
    (hs : s.Nonempty) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ s.card + 1) :
    margEdfX X s (xGrid hXinj hs k) ω = ((k - 1 : ℕ) : ℝ) / (s.card : ℝ) := by
  rcases hk1.eq_or_lt with hk1' | hk2
  · have hkeq : k = 1 := hk1'.symm
    subst hkeq
    rw [xGrid_one]
    have hzero : margEdfX X s (xOrderStat hXinj ⟨0, hs.card_pos⟩ - 1) ω = 0 := by
      unfold margEdfX
      have : ∀ a ∈ s,
          (if X a ω ≤ xOrderStat hXinj ⟨0, hs.card_pos⟩ - 1 then (1 : ℝ) else 0) = 0 := by
        intro a ha
        have hge := xOrderStat_zero_le (X := X) (s := s) (ω := ω) hXinj hs ha
        rw [ite_eq_right (by linarith)]
      rw [Finset.sum_congr rfl this, Finset.sum_const_zero, mul_zero]
    simp [hzero]
  · rw [xGrid_eq hXinj hs (by omega) hkm, margEdfX_xOrderStat_eq hXinj]
    have hk2' : (k - 2) + 1 = k - 1 := by omega
    rw [hk2']

/-- **`margEdfY` at every grid point is exactly the rank fraction `(l-1)/n`.** -/
theorem margEdfY_yGrid_eq [DecidableEq ι] (hYinj : Set.InjOn (fun a => Y a ω) s)
    (hs : s.Nonempty) {l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ s.card + 1) :
    margEdfY Y s (yGrid hYinj hs l) ω = ((l - 1 : ℕ) : ℝ) / (s.card : ℝ) := by
  rcases hl1.eq_or_lt with hl1' | hl2
  · have hleq : l = 1 := hl1'.symm
    subst hleq
    rw [yGrid_one]
    have hzero : margEdfY Y s (yOrderStat hYinj ⟨0, hs.card_pos⟩ - 1) ω = 0 := by
      unfold margEdfY
      have : ∀ a ∈ s,
          (if Y a ω ≤ yOrderStat hYinj ⟨0, hs.card_pos⟩ - 1 then (1 : ℝ) else 0) = 0 := by
        intro a ha
        have hge := yOrderStat_zero_le (Y := Y) (s := s) (ω := ω) hYinj hs ha
        rw [ite_eq_right (by linarith)]
      rw [Finset.sum_congr rfl this, Finset.sum_const_zero, mul_zero]
    simp [hzero]
  · rw [yGrid_eq hYinj hs (by omega) hlm, margEdfY_yOrderStat_eq hYinj]
    have hl2' : (l - 2) + 1 = l - 1 := by omega
    rw [hl2']

/-- **The independence-copula target at every grid corner, in closed form.** This is exactly
what `hD` needs to compare `jointEdf` against: no probability content here either, only the
combinatorial rank-fraction product. -/
theorem margProd_xGrid_yGrid_eq [DecidableEq ι] (hXinj : Set.InjOn (fun a => X a ω) s)
    (hYinj : Set.InjOn (fun a => Y a ω) s) (hs : s.Nonempty) {k l : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ s.card + 1) (hl1 : 1 ≤ l) (hlm : l ≤ s.card + 1) :
    margEdfX X s (xGrid hXinj hs k) ω * margEdfY Y s (yGrid hYinj hs l) ω =
      ((k - 1 : ℕ) : ℝ) * ((l - 1 : ℕ) : ℝ) / (s.card : ℝ) ^ 2 := by
  rw [margEdfX_xGrid_eq hXinj hs hk1 hkm, margEdfY_yGrid_eq hYinj hs hl1 hlm]
  ring

/-! ## Toward `hD`: the bounded-difference property of the "top-k" set

The real remaining content of `hD` is a concentration inequality for the rank-restricted
rectangle count `C(k,l)`. Neither Mathlib nor this project has hypergeometric/finite-population
concentration machinery (confirmed by direct search), nor a usable "bounded ⟹ conditionally
sub-Gaussian" building block for a from-scratch Azuma-Hoeffding route (the same wall this
project's Gap B investigation hit). The tractable route is Efron–Stein (a genuine, general,
already-proved variance inequality in the vendored `external/lean-stat-learning-theory` reference
project's `SLT/EfronStein.lean`) combined with Chebyshev — an honest, non-sharp, but *real* bound,
matching this project's own precedent of accepting a non-sharp constant when the sharp one is a
separate residual (`DKWGridding.lean`'s own docstring does exactly this).

Efron–Stein needs a **bounded-difference** property: resampling one coordinate changes the
statistic by a bounded amount. This section proves exactly that for the ingredient Efron–Stein
actually needs — the "top-`k`" order-statistic set itself — *not yet* wired into the full
concentration argument (which additionally needs porting `SLT/EfronStein.lean`, translating this
`Finset ι`/order-statistic setup into the `Fin n`/iid-product-space form `efronStein` requires,
and a final Chebyshev step — all separate, substantial, not attempted here). -/

/-- **The `k`-th "top set"**: the (unique, by `card_filter_Iic_xOrderStat_eq_aux`) `k`-element
subset of `s` whose `X`-values are the `k` smallest. -/
noncomputable def topKSetX (hXinj : Set.InjOn (fun a => X a ω) s) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k ≤ s.card) : Finset ι :=
  s.filter (fun a => X a ω ≤ xOrderStat hXinj ⟨k - 1, by omega⟩)

theorem card_topKSetX [DecidableEq ι] (hXinj : Set.InjOn (fun a => X a ω) s) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k ≤ s.card) : (topKSetX hXinj k hk1 hkn).card = k := by
  unfold topKSetX
  rw [card_filter_Iic_xOrderStat_eq_aux hXinj (k - 1) (by omega)]
  omega

/-- **Membership in the top-`k` set is a rank-count condition.** `a` is among the `k` smallest
`X`-values iff at most `k` sample points (including `a`) have `X`-value at most `X a`. Purely
order-theoretic — injectivity of `X` is not used. The forward direction is monotonicity of
sub-level filters through the threshold `xOrderStat ⟨k-1, _⟩`; the reverse combines
`eq_of_subset_of_card_le` with the fact that `a` itself is counted on the left (reflexively)
but not the right when `X a` exceeds the threshold. -/
theorem mem_topKSetX_iff [DecidableEq ι] (hXinj : Set.InjOn (fun a => X a ω) s) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k ≤ s.card) {a : ι} (ha : a ∈ s) :
    a ∈ topKSetX hXinj k hk1 hkn ↔ (s.filter (fun b => X b ω ≤ X a ω)).card ≤ k := by
  unfold topKSetX
  have hka : k - 1 < s.card := by omega
  have hcard_k : (s.filter (fun b => X b ω ≤ xOrderStat hXinj ⟨k - 1, hka⟩)).card = k := by
    have h := card_filter_Iic_xOrderStat_eq_aux hXinj (k - 1) hka
    omega
  constructor
  · intro hmem
    have hle : X a ω ≤ xOrderStat hXinj ⟨k - 1, hka⟩ := (Finset.mem_filter.mp hmem).2
    have hsub : s.filter (fun b => X b ω ≤ X a ω) ⊆
        s.filter (fun b => X b ω ≤ xOrderStat hXinj ⟨k - 1, hka⟩) := by
      intro b hb
      have hb' : b ∈ s ∧ X b ω ≤ X a ω := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hb'.1, hb'.2.trans hle⟩
    exact (Finset.card_le_card hsub).trans_eq hcard_k
  · intro hrank
    rw [Finset.mem_filter]
    refine ⟨ha, ?_⟩
    by_contra hnot
    have hgt : xOrderStat hXinj ⟨k - 1, hka⟩ < X a ω := lt_of_not_ge hnot
    have hsub : s.filter (fun b => X b ω ≤ xOrderStat hXinj ⟨k - 1, hka⟩) ⊆
        s.filter (fun b => X b ω ≤ X a ω) := by
      intro b hb
      have hb' : b ∈ s ∧ X b ω ≤ xOrderStat hXinj ⟨k - 1, hka⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hb'.1, hb'.2.trans hgt.le⟩
    have hcardle : (s.filter (fun b => X b ω ≤ X a ω)).card ≤
        (s.filter (fun b => X b ω ≤ xOrderStat hXinj ⟨k - 1, hka⟩)).card := by
      rw [hcard_k]
      exact hrank
    have heq : s.filter (fun b => X b ω ≤ xOrderStat hXinj ⟨k - 1, hka⟩) =
        s.filter (fun b => X b ω ≤ X a ω) :=
      Finset.eq_of_subset_of_card_le hsub hcardle
    have ha_in : a ∈ s.filter (fun b => X b ω ≤ X a ω) := Finset.mem_filter.mpr ⟨ha, le_rfl⟩
    have ha_notin : a ∉ s.filter (fun b => X b ω ≤ xOrderStat hXinj ⟨k - 1, hka⟩) := by
      intro ha'
      exact (not_le_of_gt hgt) (Finset.mem_filter.mp ha').2
    exact ha_notin (heq ▸ ha_in)

/-- **Generic bounded-difference lemma.** Two sub-level filters of the same sample `s` — by
thresholds `v` and `v'` of two functions `f` and `g` that agree off a single index `a₀` —
that have the same cardinality `k` differ in at most one element. The argument: split each
filter into its part on `s.erase a₀` (where `f = g` by hypothesis, so the two parts are
filters of the *same* function by two thresholds — hence nested by `le_total`) and its
membership of `a₀` alone (at most one element); the common `s.erase a₀`-part therefore has
cardinality `k` or `k - 1`, pinning the difference at exactly `1`, not a looser estimate.
This is the shared content of `card_sdiff_topKSetX_le_one` and `card_sdiff_topLSetY_le_one`,
stated once so the `x`/`y` mirrors need not repeat it. -/
theorem card_sdiff_filter_le_one [DecidableEq ι] {a₀ : ι} (ha₀ : a₀ ∈ s)
    {f g : ι → ℝ} (hagree : ∀ a ∈ s, a ≠ a₀ → f a = g a) {v v' : ℝ} {k : ℕ}
    (hcard : (s.filter (fun a => f a ≤ v)).card = k)
    (hcard' : (s.filter (fun a => g a ≤ v')).card = k) :
    ((s.filter (fun a => f a ≤ v)) \ (s.filter (fun a => g a ≤ v'))).card ≤ 1 := by
  set T := s.filter (fun a => f a ≤ v) with hT_def
  set T' := s.filter (fun a => g a ≤ v') with hT'_def
  set s' : Finset ι := s.erase a₀ with hs'_def
  have hTcard : T.card = k := hcard
  have hT'card : T'.card = k := hcard'
  have hTs' : T ∩ s' = s'.filter (fun a => f a ≤ v) := by
    ext a
    simp only [Finset.mem_inter, hT_def, Finset.mem_filter, hs'_def, Finset.mem_erase]
    tauto
  have hT's'_step1 : T' ∩ s' = s'.filter (fun a => g a ≤ v') := by
    ext a
    simp only [Finset.mem_inter, hT'_def, Finset.mem_filter, hs'_def, Finset.mem_erase]
    tauto
  have hT's' : T' ∩ s' = s'.filter (fun a => f a ≤ v') := by
    rw [hT's'_step1]
    apply Finset.filter_congr
    intro a ha
    rw [hs'_def, Finset.mem_erase] at ha
    rw [hagree a ha.2 ha.1]
  -- The two `s'`-parts are comparable: sub-level sets of the same function are nested.
  have hcompar : T ∩ s' ⊆ T' ∩ s' ∨ T' ∩ s' ⊆ T ∩ s' := by
    rcases le_total v v' with hle | hle
    · left
      rw [hTs', hT's']
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.trans hle⟩
    · right
      rw [hTs', hT's']
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.trans hle⟩
  -- Each `s'`-part has cardinality `k` or `k-1` (it is the filter minus possibly `a₀`).
  have hTs'card : k - 1 ≤ (T ∩ s').card := by
    have hsplit : T = (T ∩ s') ∪ (T ∩ {a₀}) := by
      ext a
      have hTs : a ∈ T → a ∈ s := fun h => by
        rw [hT_def, Finset.mem_filter] at h; exact h.1
      simp only [Finset.mem_union, Finset.mem_inter, hs'_def, Finset.mem_erase,
        Finset.mem_singleton]
      tauto
    have hcardle : T.card ≤ (T ∩ s').card + (T ∩ {a₀}).card := by
      calc T.card = ((T ∩ s') ∪ (T ∩ {a₀})).card := by rw [← hsplit]
        _ ≤ (T ∩ s').card + (T ∩ {a₀}).card := Finset.card_union_le _ _
    have hcardsmall : (T ∩ {a₀}).card ≤ 1 := by
      calc (T ∩ {a₀}).card ≤ ({a₀} : Finset ι).card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = 1 := Finset.card_singleton a₀
    omega
  have hT's'card : k - 1 ≤ (T' ∩ s').card := by
    have hsplit : T' = (T' ∩ s') ∪ (T' ∩ {a₀}) := by
      ext a
      have hT's : a ∈ T' → a ∈ s := fun h => by
        rw [hT'_def, Finset.mem_filter] at h; exact h.1
      simp only [Finset.mem_union, Finset.mem_inter, hs'_def, Finset.mem_erase,
        Finset.mem_singleton]
      tauto
    have hcardle : T'.card ≤ (T' ∩ s').card + (T' ∩ {a₀}).card := by
      calc T'.card = ((T' ∩ s') ∪ (T' ∩ {a₀})).card := by rw [← hsplit]
        _ ≤ (T' ∩ s').card + (T' ∩ {a₀}).card := Finset.card_union_le _ _
    have hcardsmall : (T' ∩ {a₀}).card ≤ 1 := by
      calc (T' ∩ {a₀}).card ≤ ({a₀} : Finset ι).card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = 1 := Finset.card_singleton a₀
    omega
  -- Combine: `T ∩ T' ⊇` the smaller of the two comparable `s'`-parts, which has card `≥ k-1`.
  have hinter : k - 1 ≤ (T ∩ T').card := by
    rcases hcompar with hsub | hsub
    · have hsube : T ∩ s' ⊆ T ∩ T' := fun a ha =>
        Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp (hsub ha)).1⟩
      exact hTs'card.trans (Finset.card_le_card hsube)
    · have hsube : T' ∩ s' ⊆ T ∩ T' := fun a ha =>
        Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (hsub ha)).1, (Finset.mem_inter.mp ha).1⟩
      exact hT's'card.trans (Finset.card_le_card hsube)
  have hsdiff : (T \ T').card = T.card - (T' ∩ T).card := Finset.card_sdiff
  rw [Finset.inter_comm] at hsdiff
  omega

/-- **The bounded-difference property.** Resampling `X` at a single index `a₀` (holding every
other index's `X`-value fixed) changes the top-`k` set by at most one element in each
direction — the `X`-instance of `card_sdiff_filter_le_one`, whose docstring carries the
shared argument. -/
theorem card_sdiff_topKSetX_le_one [DecidableEq ι]
    {a₀ : ι} (ha₀ : a₀ ∈ s) {ω' : Ω} (hagree : ∀ a ∈ s, a ≠ a₀ → X a ω = X a ω')
    (hXinj : Set.InjOn (fun a => X a ω) s) (hXinj' : Set.InjOn (fun a => X a ω') s)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ s.card) :
    ((topKSetX hXinj k hk1 hkn) \ (topKSetX (ω := ω') hXinj' k hk1 hkn)).card ≤ 1 := by
  exact card_sdiff_filter_le_one ha₀ hagree (card_topKSetX hXinj k hk1 hkn)
    (card_topKSetX (ω := ω') hXinj' k hk1 hkn)

/-- **The `l`-th "top set" in `Y`**, the exact mirror of `topKSetX`. -/
noncomputable def topLSetY (hYinj : Set.InjOn (fun a => Y a ω) s) (l : ℕ)
    (hl1 : 1 ≤ l) (hln : l ≤ s.card) : Finset ι :=
  s.filter (fun a => Y a ω ≤ yOrderStat hYinj ⟨l - 1, by omega⟩)

theorem card_topLSetY [DecidableEq ι] (hYinj : Set.InjOn (fun a => Y a ω) s) (l : ℕ)
    (hl1 : 1 ≤ l) (hln : l ≤ s.card) : (topLSetY hYinj l hl1 hln).card = l := by
  unfold topLSetY
  rw [card_filter_Iic_yOrderStat_eq_aux hYinj (l - 1) (by omega)]
  omega

/-- **The `Y`-mirror of `mem_topKSetX_iff`**: membership in the top-`l` set in `Y` is the
rank-count condition `#{b : Y b ≤ Y a} ≤ l`. -/
theorem mem_topLSetY_iff [DecidableEq ι] (hYinj : Set.InjOn (fun a => Y a ω) s) (l : ℕ)
    (hl1 : 1 ≤ l) (hln : l ≤ s.card) {a : ι} (ha : a ∈ s) :
    a ∈ topLSetY hYinj l hl1 hln ↔ (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤ l := by
  unfold topLSetY
  have hla : l - 1 < s.card := by omega
  have hcard_l : (s.filter (fun b => Y b ω ≤ yOrderStat hYinj ⟨l - 1, hla⟩)).card = l := by
    have h := card_filter_Iic_yOrderStat_eq_aux hYinj (l - 1) hla
    omega
  constructor
  · intro hmem
    have hle : Y a ω ≤ yOrderStat hYinj ⟨l - 1, hla⟩ := (Finset.mem_filter.mp hmem).2
    have hsub : s.filter (fun b => Y b ω ≤ Y a ω) ⊆
        s.filter (fun b => Y b ω ≤ yOrderStat hYinj ⟨l - 1, hla⟩) := by
      intro b hb
      have hb' : b ∈ s ∧ Y b ω ≤ Y a ω := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hb'.1, hb'.2.trans hle⟩
    exact (Finset.card_le_card hsub).trans_eq hcard_l
  · intro hrank
    rw [Finset.mem_filter]
    refine ⟨ha, ?_⟩
    by_contra hnot
    have hgt : yOrderStat hYinj ⟨l - 1, hla⟩ < Y a ω := lt_of_not_ge hnot
    have hsub : s.filter (fun b => Y b ω ≤ yOrderStat hYinj ⟨l - 1, hla⟩) ⊆
        s.filter (fun b => Y b ω ≤ Y a ω) := by
      intro b hb
      have hb' : b ∈ s ∧ Y b ω ≤ yOrderStat hYinj ⟨l - 1, hla⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hb'.1, hb'.2.trans hgt.le⟩
    have hcardle : (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤
        (s.filter (fun b => Y b ω ≤ yOrderStat hYinj ⟨l - 1, hla⟩)).card := by
      rw [hcard_l]
      exact hrank
    have heq : s.filter (fun b => Y b ω ≤ yOrderStat hYinj ⟨l - 1, hla⟩) =
        s.filter (fun b => Y b ω ≤ Y a ω) :=
      Finset.eq_of_subset_of_card_le hsub hcardle
    have ha_in : a ∈ s.filter (fun b => Y b ω ≤ Y a ω) := Finset.mem_filter.mpr ⟨ha, le_rfl⟩
    have ha_notin : a ∉ s.filter (fun b => Y b ω ≤ yOrderStat hYinj ⟨l - 1, hla⟩) := by
      intro ha'
      exact (not_le_of_gt hgt) (Finset.mem_filter.mp ha').2
    exact ha_notin (heq ▸ ha_in)

/-- **The intersection count as a rank-sum.** The number of sample points lying in *both* the
top-`k`-in-`X` set and the top-`l`-in-`Y` set equals the sum, over `a ∈ s`, of the indicator of
"`X`-rank of `a` `≤ k` and `Y`-rank of `a` `≤ l`" — a direct consequence of
`mem_topKSetX_iff` / `mem_topLSetY_iff` and `Finset.card_filter`. This is the bridge that lets
`efronC`'s measurability be read off a finite sum of coordinate-comparison indicators. -/
theorem card_topKSetX_inter_topLSetY_eq [DecidableEq ι]
    (hXinj : Set.InjOn (fun a => X a ω) s) (hYinj : Set.InjOn (fun a => Y a ω) s)
    (k l : ℕ) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hkn : k ≤ s.card) (hln : l ≤ s.card) :
    ((topKSetX hXinj k hk1 hkn ∩ topLSetY hYinj l hl1 hln).card : ℝ)
      = ∑ a ∈ s, (if (s.filter (fun b => X b ω ≤ X a ω)).card ≤ k
            ∧ (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤ l then (1 : ℝ) else 0) := by
  have hkey : ∀ a ∈ s,
      (a ∈ topKSetX hXinj k hk1 hkn ∧ a ∈ topLSetY hYinj l hl1 hln) ↔
        (s.filter (fun b => X b ω ≤ X a ω)).card ≤ k ∧
          (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤ l := by
    intro a ha
    exact (mem_topKSetX_iff hXinj k hk1 hkn ha).and (mem_topLSetY_iff hYinj l hl1 hln ha)
  have hset : topKSetX hXinj k hk1 hkn ∩ topLSetY hYinj l hl1 hln =
      s.filter (fun a => a ∈ topKSetX hXinj k hk1 hkn ∧ a ∈ topLSetY hYinj l hl1 hln) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨haK, haL⟩
      exact ⟨(Finset.mem_filter.mp haK).1, haK, haL⟩
    · rintro ⟨_, haK, haL⟩
      exact ⟨haK, haL⟩
  calc
    ((topKSetX hXinj k hk1 hkn ∩ topLSetY hYinj l hl1 hln).card : ℝ)
        = ∑ a ∈ s, (if a ∈ topKSetX hXinj k hk1 hkn ∧ a ∈ topLSetY hYinj l hl1 hln
            then (1 : ℝ) else 0) := by
          rw [hset]
          exact (Finset.sum_boole (fun a => a ∈ topKSetX hXinj k hk1 hkn ∧ a ∈ topLSetY hYinj l hl1 hln) s).symm
    _ = ∑ a ∈ s, (if (s.filter (fun b => X b ω ≤ X a ω)).card ≤ k
            ∧ (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤ l then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun a ha => by
            by_cases hP : a ∈ topKSetX hXinj k hk1 hkn ∧ a ∈ topLSetY hYinj l hl1 hln
            · simp [hP, (hkey a ha).mp hP]
            · have hQ : ¬ ((s.filter (fun b => X b ω ≤ X a ω)).card ≤ k ∧
                  (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤ l) := (Iff.not (hkey a ha)).mp hP
              simp [hP, hQ])

/-- **The bounded-difference property for `Y`** — the `Y`-instance of
`card_sdiff_filter_le_one`, mirroring `card_sdiff_topKSetX_le_one`. -/
theorem card_sdiff_topLSetY_le_one [DecidableEq ι]
    {a₀ : ι} (ha₀ : a₀ ∈ s) {ω' : Ω} (hagree : ∀ a ∈ s, a ≠ a₀ → Y a ω = Y a ω')
    (hYinj : Set.InjOn (fun a => Y a ω) s) (hYinj' : Set.InjOn (fun a => Y a ω') s)
    (l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ s.card) :
    ((topLSetY hYinj l hl1 hln) \ (topLSetY (ω := ω') hYinj' l hl1 hln)).card ≤ 1 := by
  exact card_sdiff_filter_le_one ha₀ hagree (card_topLSetY hYinj l hl1 hln)
    (card_topLSetY (ω := ω') hYinj' l hl1 hln)

/-! ## Assembling both directions: what remains is exactly `hD` -/

/-- **The full grid-sandwich instantiation, modulo the one remaining gap.** Given the
grid-point control `hD` (the probabilistic union bound over the `(s.card+1)²` grid corners —
the one piece not built here), the bivariate independence CvM discrepancy is controlled
*everywhere*, not just at grid points: `|margEdfX·margEdfY − jointEdf| < D + 2/s.card`. This
shows precisely what closing Gap A's linearization at this level of generality still needs:
`hD` alone, nothing else. -/
theorem bivariateIndependenceCvM_sandwich_of_hD
    (hXinj : Set.InjOn (fun a => X a ω) s) (hYinj : Set.InjOn (fun a => Y a ω) s)
    (hs : s.Nonempty) {D : ℝ}
    (hD : ∀ k l, 1 ≤ k → k ≤ s.card + 1 → 1 ≤ l → l ≤ s.card + 1 →
      |margEdfX X s (xGrid hXinj hs k) ω * margEdfY Y s (yGrid hYinj hs l) ω -
        jointEdf X Y s (xGrid hXinj hs k) (yGrid hYinj hs l) ω| < D)
    (x y : ℝ) :
    |margEdfX X s x ω * margEdfY Y s y ω - jointEdf X Y s x y ω| < D + 2 * (s.card : ℝ)⁻¹ := by
  have hcard := hs.card_pos
  have hkey := abs_sub_lt_of_grid_2d_scaled
    (H := fun x y => jointEdf X Y s x y ω)
    (K := fun x y => margEdfX X s x ω * margEdfY Y s y ω)
    (fun y => jointEdf_monotone_x s y ω) (fun y => margProd_monotone_x s y ω)
    (fun x => jointEdf_monotone_y s x ω) (fun x => margProd_monotone_y s x ω)
    (fun x y => jointEdf_nonneg s x y ω) (fun x y => margProd_nonneg s x y ω)
    (MX := fun y => margEdfY Y s y ω) (fun y => margEdfY_nonneg s y ω)
    (fun x y => jointEdf_le_margEdfY s x y ω) (fun x y => margProd_le_margEdfY s x y ω)
    (MY := fun x => margEdfX X s x ω) (fun x => margEdfX_nonneg s x ω)
    (fun x y => jointEdf_le_margEdfX s x y ω) (fun x y => margProd_le_margEdfX s x y ω)
    (m := s.card + 1) (by omega) (xGrid hXinj hs)
    (jointEdf_xGrid_one_le hXinj hs) (margEdfY_sub_jointEdf_xGrid_last_le hXinj hs)
    (jointEdf_xGrid_mesh_le hXinj hs)
    (m' := s.card + 1) (by omega) (yGrid hYinj hs)
    (jointEdf_yGrid_one_le hYinj hs) (margEdfX_sub_jointEdf_yGrid_last_le hYinj hs)
    (jointEdf_yGrid_mesh_le hYinj hs)
    hD x y
  have habs : |margEdfX X s x ω * margEdfY Y s y ω - jointEdf X Y s x y ω| =
      |(fun x y => margEdfX X s x ω * margEdfY Y s y ω) x y -
        (fun x y => jointEdf X Y s x y ω) x y| := rfl
  rw [habs]
  linarith [hkey]

/-- **Weak unconditional grid sandwich.** The grid-point hypothesis `hD` is
available with `D = 1/4` from the Fréchet--Hoeffding bound at arbitrary
thresholds, so the sandwich holds with no probabilistic hypothesis:
`|F̂(x)Ĝ(y) - Ĥ(x,y)| ≤ 1/4 + 2/n`. This is not the sharp `D → 0` statement
needed for consistency; it isolates the remaining content of `hD` as a
concentration/sharpness gap, not a correctness gap. -/
theorem bivariateIndependenceCvM_sandwich_quarter
    (hXinj : Set.InjOn (fun a => X a ω) s) (hYinj : Set.InjOn (fun a => Y a ω) s)
    (hs : s.Nonempty) (x y : ℝ) :
    |margEdfX X s x ω * margEdfY Y s y ω - jointEdf X Y s x y ω|
      ≤ 1 / 4 + 2 * (s.card : ℝ)⁻¹ := by
  apply le_of_forall_pos_lt_add
  intro δ hδ
  have hD : ∀ k l, 1 ≤ k → k ≤ s.card + 1 → 1 ≤ l → l ≤ s.card + 1 →
      |margEdfX X s (xGrid hXinj hs k) ω * margEdfY Y s (yGrid hYinj hs l) ω -
        jointEdf X Y s (xGrid hXinj hs k) (yGrid hYinj hs l) ω| < 1 / 4 + δ / 2 := by
    intro k l _ _ _ _
    have hq := abs_jointEdf_sub_margEdf_mul_le_quarter_any X Y s
      (xGrid hXinj hs k) (yGrid hYinj hs l) ω
    exact lt_of_le_of_lt (by simpa only [abs_sub_comm] using hq) (by linarith)
  have h := bivariateIndependenceCvM_sandwich_of_hD hXinj hYinj hs hD x y
  linarith

/-- **Rank characterization of an interior grid point (`X` direction).** At the grid index
`k ∈ [2, s.card + 1]` the `X`-value of `a` is at most the grid value iff at most `k - 1`
sample points have `X`-value at most `X a`. -/
theorem le_xGrid_iff_rank_le [DecidableEq ι] (hXinj : Set.InjOn (fun a => X a ω) s)
    (hs : s.Nonempty) {k : ℕ} (hk1 : 2 ≤ k) (hkn : k ≤ s.card + 1) {a : ι} (ha : a ∈ s) :
    X a ω ≤ xGrid (X := X) (s := s) (ω := ω) hXinj hs k
      ↔ (s.filter (fun b => X b ω ≤ X a ω)).card ≤ k - 1 := by
  classical
  rw [show xGrid (X := X) (s := s) (ω := ω) hXinj hs k
      = xOrderStat (X := X) (s := s) (ω := ω) hXinj ⟨k - 1 - 1, by omega⟩ from by
    rw [xGrid_eq (X := X) (s := s) (ω := ω) hXinj hs hk1 hkn]
    congr 1]
  have h := mem_topKSetX_iff (X := X) (s := s) (ω := ω) hXinj (k - 1) (by omega) (by omega) ha
  simpa [topKSetX, ha] using h

/-- **Rank characterization of an interior grid point (`Y` direction).** -/
theorem le_yGrid_iff_rank_le [DecidableEq ι] (hYinj : Set.InjOn (fun a => Y a ω) s)
    (hs : s.Nonempty) {l : ℕ} (hl1 : 2 ≤ l) (hln : l ≤ s.card + 1) {a : ι} (ha : a ∈ s) :
    Y a ω ≤ yGrid (Y := Y) (s := s) (ω := ω) hYinj hs l
      ↔ (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤ l - 1 := by
  classical
  rw [show yGrid (Y := Y) (s := s) (ω := ω) hYinj hs l
      = yOrderStat (Y := Y) (s := s) (ω := ω) hYinj ⟨l - 1 - 1, by omega⟩ from by
    rw [yGrid_eq (Y := Y) (s := s) (ω := ω) hYinj hs hl1 hln]
    congr 1]
  have h := mem_topLSetY_iff (Y := Y) (s := s) (ω := ω) hYinj (l - 1) (by omega) (by omega) ha
  simpa [topLSetY, ha] using h

/-- **The joint EDF at an interior grid corner is a rank count.** For `k, l ∈ [2, s.card + 1]`,
`jointEdf` at the corner `(xGrid k, yGrid l)` is the normalised number of sample points whose
`X`-rank is at most `k - 1` and whose `Y`-rank is at most `l - 1`. -/
theorem jointEdf_xGrid_yGrid_eq_rankSum [DecidableEq ι]
    (hXinj : Set.InjOn (fun a => X a ω) s) (hYinj : Set.InjOn (fun a => Y a ω) s)
    (hs : s.Nonempty) {k l : ℕ} (hk1 : 2 ≤ k) (hkn : k ≤ s.card + 1)
    (hl1 : 2 ≤ l) (hln : l ≤ s.card + 1) :
    jointEdf X Y s (xGrid (X := X) (s := s) (ω := ω) hXinj hs k)
        (yGrid (Y := Y) (s := s) (ω := ω) hYinj hs l) ω
      = (s.card : ℝ)⁻¹ * ∑ a ∈ s,
          (if (s.filter (fun b => X b ω ≤ X a ω)).card ≤ k - 1
              ∧ (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤ l - 1
            then (1 : ℝ) else 0) := by
  classical
  unfold jointEdf
  congr 1
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have hx := le_xGrid_iff_rank_le (X := X) (s := s) (ω := ω) hXinj hs hk1 hkn ha
  have hy := le_yGrid_iff_rank_le (Y := Y) (s := s) (ω := ω) hYinj hs hl1 hln ha
  simp only [hx, hy]
  by_cases h1 : (s.filter (fun b => X b ω ≤ X a ω)).card ≤ k - 1
  · by_cases h2 : (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤ l - 1 <;> simp [h1, h2]
  · by_cases h2 : (s.filter (fun b => Y b ω ≤ Y a ω)).card ≤ l - 1 <;> simp [h1, h2]

end SteinGate
