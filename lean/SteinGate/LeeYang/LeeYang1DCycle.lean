/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7 (1D Lee–Yang arc condition): the cyclic transfer-matrix identity

**Goal.** *Fix the obstacle flagged in `LEEYANG_1D_ARC_CONDITION.md`: the project's own
`isingCoeff`/`isingPolynomial` crossing-set recursion for the OPEN 1D chain (path graph) is
provably **not** a pure matrix trace (`c₁ ≠ c₂` in the eigenvalue decomposition, checked by hand
in that file). The fix is to switch from the open path to the **cyclic** (periodic-boundary) 1D
chain: for that graph, the crossing-sum partition function IS exactly a matrix trace, with no
boundary-vector asymmetry — closing Route 1 of that file's "recommended next session's plan."*

## Why the cycle (not the path) gives a genuine trace

For an *open* chain, the partition function is a boundary-vector pairing `uᵀ M^{N-1} v` (`u, v`
reflecting free boundary conditions), which is generically **not** proportional to `Tr(M^{N-1})`
— this is exactly the `c₁ ≠ c₂` obstruction. For a *cyclic* chain (periodic boundary conditions,
the last site coupled back to the first), the standard statistical-mechanics fact is that the
partition function literally **is** `Tr(Mᴺ)` — no boundary vectors needed, since the chain closes
into a loop. This is verified computationally in this file's development (checked symbolically for
`N = 3, …, 7` before writing any Lean) and proved here for all `N` via a clean induction that
avoids the general "closed-walk-sum-equals-trace" combinatorics being awkward under modular
(wraparound) indexing: reformulate as a sum over `σ : Fin (N+1) → Bool` with the *constraint*
`σ 0 = σ (Fin.last N)` (an *open* path of length `N` returning to its own start), which relates to
`Fin N → Bool`-indexed sums with no modular arithmetic at all, via `Fin.snoc`/`Fin.castSucc`
peeling — the same one-coordinate-at-a-time technique used throughout this project
(`FoellmerEstimate.lean`'s `splitAt`, `EfronSteinBoundedDifference.lean`'s Fubini peel).

## What this file proves

1. **`pathSum_eq_pow_apply`** (general, no Ising content): for any `Fintype β`, `Matrix β β ℂ`,
   `N : ℕ`, `s t : β`, the sum over `σ : Fin (N+1) → β` with `σ 0 = s`, `σ (Fin.last N) = t` of the
   step-by-step product `∏ i : Fin N, M (σ i.castSucc) (σ i.succ)` equals `(M ^ N) s t` — the
   standard "path sum = matrix-power entry" fact, proved by induction on `N` via `Matrix.mul_apply`.
2. **`closedWalkSum_eq_trace`** — the `s = t`, summed-over-`s` corollary: closed-walk sums equal
   `Matrix.trace (M ^ N)`.
3. **`cycleEdges`** — the cyclic 1D edge list on `Fin N` (uniform coupling `a`).
4. **`isingPartitionFun_cycleEdges_eq_trace`** — the payoff: `isingPartitionFun (cycleEdges N a) ζ
   = Matrix.trace (isingTransferMatrix ζ a ^ N)`, bridging the crossing-sum definition to the
   closed-walk sum via the bijection `Finset (Fin N) ≃ (Fin N → Bool)` (indicator functions) and
   an explicit reindexing `Fin N → β` (wraparound) `≃ {σ : Fin (N+1) → β // σ 0 = σ (last N)}`.

## What is NOT yet in this file (honest scope boundary)

The analytic zero-locus argument (EltonZhu §3's `cos(Nα) = 0`-style analysis, now legitimately
applicable since the trace form has no `c₁ ≠ c₂` obstruction) and the resulting `a ≥ 1/2` arc-
condition threshold are **not attempted here** — this file closes exactly the algebraic
obstacle the prior session's investigation flagged (Route 1), leaving the complex-analytic
root-locus extraction as the next concrete step before wiring a new lemma into
`LeeYangArcCondition.lean`.

**Reference.** `lean/SteinGate/LEEYANG_1D_ARC_CONDITION.md` (this project, 2026-07-07); Elton Yechao Zhu
(2014), "Lee-Yang theorem," §3 (1D transfer-matrix computation, the model this cyclic identity now
legitimately connects to).
-/
import Mathlib
import SteinGate.LeeYang.LeeYangCircle
import SteinGate.LeeYang.LeeYangIsing

namespace SteinGate

open scoped BigOperators Matrix

/-! ## The general "path sum = matrix power entry" identity -/

section PathSum

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- **The path-sum**: sum over all length-`N` paths from `s` to `t` (a `β`-valued sequence of
`N + 1` states with fixed endpoints) of the step-by-step product of `M`'s entries along the path.
Equals `(M ^ N) s t` (`pathSum_eq_pow_apply`). -/
noncomputable def pathSum (M : Matrix β β ℂ) (N : ℕ) (s t : β) : ℂ :=
  ∑ σ : Fin (N + 1) → β,
    if σ 0 = s ∧ σ (Fin.last N) = t then ∏ i : Fin N, M (σ i.castSucc) (σ i.succ) else 0

theorem pathSum_zero (M : Matrix β β ℂ) (s t : β) :
    pathSum M 0 s t = if s = t then (1 : ℂ) else 0 := by
  unfold pathSum
  have hlast : (Fin.last 0 : Fin 1) = (0 : Fin 1) := rfl
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) β)
    (fun σ => if σ 0 = s ∧ σ (Fin.last 0) = t then ∏ i : Fin 0, M (σ i.castSucc) (σ i.succ) else 0)
    (fun v => if v = s ∧ v = t then (1 : ℂ) else 0)
    (fun σ => by simp [hlast])]
  by_cases h : s = t
  · subst h; simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro v _
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h rfl

omit [Fintype β] [DecidableEq β] in
/-- **The product-splitting identity**: for `σ = Fin.snoc σ' w`, the step-product over
`Fin (N+1)` splits into the step-product over `Fin N` along `σ'` times the final step
`M (σ' (last N)) w`. -/
theorem prod_snoc_eq (M : Matrix β β ℂ) (N : ℕ) (σ' : Fin (N + 1) → β) (w : β) :
    ∏ i : Fin (N + 1),
      M ((Fin.snoc σ' w : Fin (N + 1 + 1) → β) i.castSucc)
        ((Fin.snoc σ' w : Fin (N + 1 + 1) → β) i.succ)
      = (∏ i : Fin N, M (σ' i.castSucc) (σ' i.succ)) * M (σ' (Fin.last N)) w := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    · rw [Fin.snoc_castSucc]
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

theorem pathSum_succ (M : Matrix β β ℂ) (N : ℕ) (s t : β) :
    pathSum M (N + 1) s t = ∑ r : β, pathSum M N s r * M r t := by
  unfold pathSum
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (N + 1 + 1) => β))
    (fun σ => if σ 0 = s ∧ σ (Fin.last (N + 1)) = t
      then ∏ i : Fin (N + 1), M (σ i.castSucc) (σ i.succ) else 0)]
  refine (Finset.sum_congr rfl (g := fun p : β × (Fin (N + 1) → β) =>
      if p.2 0 = s ∧ p.1 = t
      then (∏ i : Fin N, M (p.2 i.castSucc) (p.2 i.succ)) * M (p.2 (Fin.last N)) p.1
      else 0) fun p _ => ?_).trans ?_
  · have h0 : (Fin.snocEquiv (fun _ : Fin (N + 1 + 1) => β)) p 0 = p.2 0 := by
      simp only [Fin.snocEquiv_apply]
      have hz : (0 : Fin (N + 1 + 1)) = Fin.castSucc (0 : Fin (N + 1)) := rfl
      rw [hz, Fin.snoc_castSucc]
    have hlast : (Fin.snocEquiv (fun _ : Fin (N + 1 + 1) => β)) p (Fin.last (N + 1)) = p.1 := by
      simp only [Fin.snocEquiv_apply]
      exact Fin.snoc_last _ _
    have hprod : ∏ i : Fin (N + 1),
        M ((Fin.snocEquiv (fun _ : Fin (N + 1 + 1) => β)) p i.castSucc)
          ((Fin.snocEquiv (fun _ : Fin (N + 1 + 1) => β)) p i.succ)
      = (∏ i : Fin N, M (p.2 i.castSucc) (p.2 i.succ)) * M (p.2 (Fin.last N)) p.1 := by
      simp only [Fin.snocEquiv_apply]
      exact prod_snoc_eq M N p.2 p.1
    by_cases h : p.2 0 = s ∧ p.1 = t
    · simp only [h0, hlast, hprod, h, ite_true]
    · simp only [h0, hlast, h, ite_false]
  rw [Fintype.sum_prod_type]
  -- For fixed `w`, group the `σ'`-sum by `r := σ' (last N)` (`Finset.sum_fiberwise`).
  have hw_eq : ∀ w : β, ∑ σ' : Fin (N + 1) → β,
      (if σ' 0 = s ∧ w = t
          then (∏ i : Fin N, M (σ' i.castSucc) (σ' i.succ)) * M (σ' (Fin.last N)) w
          else 0)
        = (if w = t then ∑ r : β, pathSum M N s r * M r w else 0) := by
    intro w
    by_cases hwt : w = t
    · subst hwt
      simp only [and_true, ite_true]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (N + 1) → β))
        (fun σ' => σ' (Fin.last N))
        (fun σ' => if σ' 0 = s then
          (∏ i : Fin N, M (σ' i.castSucc) (σ' i.succ)) * M (σ' (Fin.last N)) w else 0)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hpath : pathSum M N s r
          = ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin (N + 1) → β => σ' (Fin.last N) = r),
              (if σ' 0 = s then ∏ i : Fin N, M (σ' i.castSucc) (σ' i.succ) else 0) := by
        unfold pathSum
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ' _ => ?_
        by_cases hr : σ' (Fin.last N) = r
        · rw [ite_eq_left hr]
          by_cases hs : σ' 0 = s
          · rw [ite_eq_left ⟨hs, hr⟩, ite_eq_left hs]
          · rw [ite_eq_right (fun h => hs h.1), ite_eq_right hs]
        · rw [ite_eq_right hr, ite_eq_right (fun h => hr h.2)]
      have hfactor : ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin (N + 1) → β => σ' (Fin.last N) = r),
          (if σ' 0 = s then (∏ i : Fin N, M (σ' i.castSucc) (σ' i.succ)) * M (σ' (Fin.last N)) w
            else 0)
          = (∑ σ' ∈ Finset.univ.filter (fun σ' : Fin (N + 1) → β => σ' (Fin.last N) = r),
              (if σ' 0 = s then ∏ i : Fin N, M (σ' i.castSucc) (σ' i.succ) else 0)) * M r w := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ' hσ' => ?_
        rw [Finset.mem_filter] at hσ'
        rw [hσ'.2]
        by_cases hs : σ' 0 = s
        · rw [ite_eq_left hs, ite_eq_left hs]
        · rw [ite_eq_right hs, ite_eq_right hs, zero_mul]
      rw [hfactor, ← hpath]
    · simp [hwt]
  rw [Finset.sum_congr rfl (fun w _ => hw_eq w)]
  rw [Finset.sum_ite_eq' Finset.univ t (fun w => ∑ r : β, pathSum M N s r * M r w)]
  simp only [Finset.mem_univ, ite_true]
  unfold pathSum
  rfl

/-- **The path-sum-equals-matrix-power-entry identity.** -/
theorem pathSum_eq_pow_apply (M : Matrix β β ℂ) (N : ℕ) (s t : β) :
    pathSum M N s t = (M ^ N) s t := by
  induction N generalizing t with
  | zero => rw [pathSum_zero]; simp [Matrix.one_apply]
  | succ n ih =>
    rw [pathSum_succ, pow_succ, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [ih r]

/-- **The closed-walk-sum (`s = t`, summed) equals the trace of `M ^ N`.** -/
theorem closedWalkSum_eq_trace (M : Matrix β β ℂ) (N : ℕ) :
    ∑ s : β, pathSum M N s s = Matrix.trace (M ^ N) := by
  unfold Matrix.trace Matrix.diag
  exact Finset.sum_congr rfl fun s _ => pathSum_eq_pow_apply M N s s

omit [Fintype β] [DecidableEq β] in
/-- **The wraparound-to-endpoint-matching reindexing**: for `τ : Fin N → β` and `i : Fin N`,
extending `τ` by repeating its own value at `0` (`Fin.snoc τ (τ 0) : Fin (N+1) → β`) sends the
`i.succ` position to `τ (i + 1)` — the *wraparound* (`Fin N`'s own cyclic) successor of `i`. This
is the bridge between the crossing-sum's natural wraparound indexing and `pathSum`'s
endpoint-matching formulation. -/
theorem snoc_self_succ_eq (τ : Fin (n + 1) → β) (i : Fin (n + 1)) :
    (Fin.snoc τ (τ 0) : Fin (n + 2) → β) i.succ = τ (i + 1) := by
  by_cases hi : i = Fin.last n
  · subst hi
    rw [Fin.succ_last, Fin.snoc_last]
    congr 1
    have hv : ((Fin.last n : Fin (n + 1)) + 1).val = 0 := by
      rw [Fin.val_add_one]; simp
    exact (Fin.ext hv).symm
  · have hval : (i + 1 : Fin (n + 1)).val = i.val + 1 := by
      rw [Fin.val_add_one, ite_eq_right hi]
    have heq : i.succ = (Fin.castSucc (i + 1) : Fin (n + 2)) := by
      apply Fin.ext
      simp [Fin.val_succ, hval]
    rw [heq, Fin.snoc_castSucc]

end PathSum

/-! ## The cyclic 1D Ising edge list and its transfer matrix -/

/-- **The cyclic (periodic-boundary) 1D chain**: `n + 1` sites `Fin (n+1)`, uniform coupling `a`,
each site `i` bonded to its wraparound successor `i + 1`. -/
noncomputable def cycleEdges (n : ℕ) (a : ℝ) : List (Fin (n + 1) × Fin (n + 1) × ℝ) :=
  (List.finRange (n + 1)).map (fun i => (i, i + 1, a))

/-- **The Ising transfer matrix** on the two-element state space `Bool` (`true` = occupied): row
`b`, column `b'` is `(if b then ζ else 1) * (if b = b' then 1 else a)` — occupying the row-site
contributes `ζ`, and a `b ≠ b'` transition (a crossing edge) contributes the coupling `a`. -/
noncomputable def isingCycleM (ζ : ℂ) (a : ℝ) : Matrix Bool Bool ℂ :=
  fun b b' => (if b then ζ else 1) * (if b = b' then (1 : ℂ) else (a : ℂ))

section CycleBridge

variable (n : ℕ) (a : ℝ) (ζ : ℂ)

/-- `isingCoeff` for the cyclic edge list is the wraparound crossing-product. -/
theorem isingCoeff_cycleEdges (S : Finset (Fin (n + 1))) :
    isingCoeff (cycleEdges n a) S
      = ∏ i : Fin (n + 1), (if crosses i (i + 1) S then a else 1) := by
  unfold isingCoeff cycleEdges
  rw [List.map_map]
  exact Fin.prod_univ_def (fun i => if crosses i (i + 1) S then a else 1) |>.symm

/-- **The indicator-function equivalence**: an occupation set `S : Finset α` corresponds to its
membership indicator `α → Bool`. -/
def finsetBoolEquiv (α : Type*) [Fintype α] [DecidableEq α] : Finset α ≃ (α → Bool) where
  toFun S i := decide (i ∈ S)
  invFun f := Finset.univ.filter (fun i => f i = true)
  left_inv S := by ext i; simp
  right_inv f := by funext i; simp

@[simp] theorem finsetBoolEquiv_apply {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (i : α) : finsetBoolEquiv α S i = decide (i ∈ S) := rfl

theorem finsetBoolEquiv_mem_iff {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (i : α) :
    finsetBoolEquiv α S i = true ↔ i ∈ S := by simp

/-- **The indicator-function reindexing**: `Finset (Fin (n+1))` (occupation sets) corresponds to
`Fin (n+1) → Bool` (occupation indicators) via `finsetBoolEquiv`, matching `isingCoeff`'s
crossing product to `isingCycleM`'s wraparound-successor product. -/
theorem isingPartitionFun_cycleEdges_eq_sum_indicator :
    isingPartitionFun (cycleEdges n a) ζ
      = ∑ σ : Fin (n + 1) → Bool, ∏ i : Fin (n + 1), isingCycleM ζ a (σ i) (σ (i + 1)) := by
  unfold isingPartitionFun
  rw [← Equiv.sum_comp (finsetBoolEquiv (Fin (n + 1)))]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [isingCoeff_cycleEdges]
  set σ := finsetBoolEquiv (Fin (n + 1)) S with hσ
  have hprod_eq : ∏ i : Fin (n + 1), isingCycleM ζ a (σ i) (σ (i + 1))
      = (∏ i : Fin (n + 1), (if σ i then ζ else 1))
        * ∏ i : Fin (n + 1), (if σ i = σ (i + 1) then (1:ℂ) else (a:ℂ)) := by
    unfold isingCycleM
    rw [← Finset.prod_mul_distrib]
  have hoccup : ∏ i : Fin (n + 1), (if σ i then ζ else (1:ℂ)) = ζ ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => σ i = true)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i => σ i = true), (if σ i then ζ else (1:ℂ))
        = ∏ _i ∈ Finset.univ.filter (fun i => σ i = true), ζ :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; simp
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ σ i = true), (if σ i then ζ else (1:ℂ))
        = ∏ _i ∈ Finset.univ.filter (fun i => ¬ σ i = true), (1:ℂ) :=
      Finset.prod_congr rfl fun i hi => by
        have := (Finset.mem_filter.mp hi).2
        simp only [Bool.not_eq_true] at this
        rw [this]; simp
    rw [h1, h2, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    have hSeq : Finset.univ.filter (fun i : Fin (n + 1) => σ i = true) = S := by
      ext i; simp [hσ, finsetBoolEquiv_apply]
    rw [hSeq]
  have hcross : ∏ i : Fin (n + 1), (if σ i = σ (i + 1) then (1:ℂ) else (a:ℂ))
      = ∏ i : Fin (n + 1), (if crosses i (i + 1) S then (a:ℂ) else 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hiff : (σ i = σ (i + 1)) ↔ ((i ∈ S) ↔ ((i + 1) ∈ S)) := by
      simp only [hσ, finsetBoolEquiv_apply, decide_eq_decide]
    by_cases hc : σ i = σ (i + 1)
    · rw [ite_eq_left hc, ite_eq_right]
      intro hcr
      unfold crosses at hcr
      exact hcr (hiff.mp hc)
    · rw [ite_eq_right hc, ite_eq_left]
      unfold crosses
      intro hcontra
      exact hc (hiff.mpr hcontra)
  rw [hprod_eq, hoccup, hcross, mul_comm (ζ ^ S.card)]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **The wraparound-sum equals the closed-walk-sum**: the sum over `τ : Fin (n+1) → β` of the
wraparound step-product equals `∑ s, pathSum M (n+1) s s` — bridging the crossing-sum's natural
indexing to `pathSum`'s endpoint-matching indexing via `Fin.snoc τ (τ 0)` and
`snoc_self_succ_eq`. -/
theorem sum_wraparound_eq_closedWalkSum {β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix β β ℂ) (n : ℕ) :
    ∑ τ : Fin (n + 1) → β, ∏ i : Fin (n + 1), M (τ i) (τ (i + 1))
      = ∑ s : β, pathSum M (n + 1) s s := by
  have hcollapse : ∀ s : β, pathSum M (n + 1) s s
      = ∑ σ : Fin (n + 2) → β,
          if σ 0 = s ∧ σ (Fin.last (n + 1)) = s
            then ∏ i : Fin (n + 1), M (σ i.castSucc) (σ i.succ) else 0 := fun s => rfl
  rw [Finset.sum_congr rfl (fun s _ => hcollapse s)]
  rw [Finset.sum_comm]
  have hcollapse2 : ∀ σ : Fin (n + 2) → β,
      ∑ s : β, (if σ 0 = s ∧ σ (Fin.last (n + 1)) = s
          then ∏ i : Fin (n + 1), M (σ i.castSucc) (σ i.succ) else 0)
        = if σ 0 = σ (Fin.last (n + 1))
          then ∏ i : Fin (n + 1), M (σ i.castSucc) (σ i.succ) else 0 := by
    intro σ
    by_cases heq : σ 0 = σ (Fin.last (n + 1))
    · rw [ite_eq_left heq]
      rw [Finset.sum_eq_single (σ 0)]
      · rw [ite_eq_left ⟨rfl, heq.symm⟩]
      · intro s _ hs
        rw [ite_eq_right (fun h => hs h.1.symm)]
      · intro h; exact absurd (Finset.mem_univ (σ 0)) h
    · rw [ite_eq_right heq]
      apply Finset.sum_eq_zero
      intro s _
      rw [ite_eq_right]
      rintro ⟨rfl, h⟩
      exact heq h.symm
  rw [Finset.sum_congr rfl (fun σ _ => hcollapse2 σ)]
  have hrhs : (∑ σ : Fin (n + 2) → β,
        if σ 0 = σ (Fin.last (n + 1))
          then ∏ i : Fin (n + 1), M (σ i.castSucc) (σ i.succ) else 0)
      = ∑ p : β × (Fin (n + 1) → β),
        if p.2 0 = p.1 then ∏ i : Fin (n + 1), M (p.2 i) (p.2 (i + 1)) else 0 := by
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1 + 1) => β))]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (if (Fin.snoc p.2 p.1 : Fin (n + 1 + 1) → β) 0
            = (Fin.snoc p.2 p.1 : Fin (n + 1 + 1) → β) (Fin.last (n + 1))
          then ∏ i : Fin (n + 1),
            M ((Fin.snoc p.2 p.1 : Fin (n + 1 + 1) → β) i.castSucc)
              ((Fin.snoc p.2 p.1 : Fin (n + 1 + 1) → β) i.succ)
          else 0)
        = if p.2 0 = p.1 then ∏ i : Fin (n + 1), M (p.2 i) (p.2 (i + 1)) else 0
    have h0 : (Fin.snoc p.2 p.1 : Fin (n + 1 + 1) → β) 0 = p.2 0 := by
      have hz : (0 : Fin (n + 1 + 1)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
      rw [hz, Fin.snoc_castSucc]
    have hlast : (Fin.snoc p.2 p.1 : Fin (n + 1 + 1) → β) (Fin.last (n + 1)) = p.1 :=
      Fin.snoc_last _ _
    rw [h0, hlast]
    by_cases heq : p.2 0 = p.1
    · rw [ite_eq_left heq, ite_eq_left heq]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.snoc_castSucc]
      congr 1
      rw [← heq]
      exact snoc_self_succ_eq p.2 i
    · rw [ite_eq_right heq, ite_eq_right heq]
  rw [hrhs, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (τ 0)]
  · rw [ite_eq_left rfl]
  · intro w _ hw
    rw [ite_eq_right (Ne.symm hw)]
  · intro h; exact absurd (Finset.mem_univ (τ 0)) h

/-- **The payoff**: the cyclic 1D Ising partition function is exactly the trace of the transfer
matrix's `(n+1)`-th power — no boundary-vector asymmetry, closing Route 1 of
`LEEYANG_1D_ARC_CONDITION.md`. -/
theorem isingPartitionFun_cycleEdges_eq_trace (n : ℕ) (a : ℝ) (ζ : ℂ) :
    isingPartitionFun (cycleEdges n a) ζ = Matrix.trace (isingCycleM ζ a ^ (n + 1)) := by
  rw [isingPartitionFun_cycleEdges_eq_sum_indicator, sum_wraparound_eq_closedWalkSum,
    closedWalkSum_eq_trace]

end CycleBridge

end SteinGate
