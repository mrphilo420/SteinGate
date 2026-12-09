/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The multi-level chaining construction

`OPEN_OBLIGATIONS.md` Obligation #11's chaining assembly finally has every ingredient it needs:
`cvmChainingLevelStepRobust` (a single, collapse-safe step), `radCvmProcessRel_pairwise_coarse_
bound` (the coarsest-level anchor), and `cvmCombinedGrid_chainingSeries_summable` (confirming the
resulting per-level bounds sum to a finite total). This file assembles the first of these into a
genuine `K`-level sequence, by induction on `K`.

**The construction.** Starting from any index set `T0` (corner `c`, `card ≥ 2`) and a fixed
padding pair `p0 ≠ p1` (both corner `c`, reused at every level), `cvmChainingMultiLevel` produces,
for every depth `K` with `n` large enough for the deepest level's tolerance `(1/2)^K` (i.e.
`1/n ≤ (1/2)^K/(4d)` — matching the geometric schedule `cvmCombinedGrid_chainingSeries_summable`
already assumes), a genuine sequence `T 0 = T0, T 1, …, T K` with a `target k : CvMIndex d →
CvMIndex d` at each level `k < K` mapping `T k` into `T (k+1)`, and the expected link sup at
level `k` bounded by the `(1/2)^(k+1)`-tolerance chaining-link rate.

**The key Lean-mechanical device.** The inductive step extends the previous level's sequence
`T, target` (valid up to `K`) by *redefining* both functions at exactly the new index via
`if-then-else` (`T' m := if m = K+1 then Tnext else T m`, similarly for `target'`) rather than
`Function.update` — the latter's simp-normal-form rewriting interacted poorly with the dependent
`Finset.sup'` nonempty-witness argument appearing in the conclusion, while `ite_eq_left`/`ite_eq_right`
composed cleanly with plain `rw`/`simp only` throughout. The `hTne` witness (needed to form
`Finset.sup'` in the statement itself) is threaded through the existential as an *explicit*
dependent component (`∃ … (hTne : ∀ k < K, (T k).Nonempty), …`), avoiding a self-referential
"prove nonempty using a not-yet-established later conjunct" issue a flatter `∧`-chain would hit.

**What this closes.** `cvmChainingMultiLevel`: the `K`-level sequence's existence, zero `sorry`.

**Honest scope.** This does not yet telescope the per-level bounds into a single cumulative
bound (summing across `k = 0, …, K-1` via `cvmCombinedGrid_chainingSeries_summable`), extend to
the continuum via `CvMOscillationModulus.lean`/`CvMRatCvMIndexExhaustion.lean`, combine with the
coarsest-level anchor bound, handle the `2^d`-corner case, or wire through
`cvmProcessRel_finiteSup_le_radCvmProcessRel`. Each remains open.
-/
import SteinGate.CvM.CvMChainingLevelStep

open Finset SteinGate ProbabilityTheory MeasureTheory Real

namespace SteinGate

/-- **The multi-level chaining construction**: for a starting index set `T0` (corner `c`,
`card≥2`), a fixed padding pair `p0,p1`, and any depth `K` with `n` large enough for the deepest
level's tolerance `(1/2)^K`, there is a genuine `K`-level sequence `T 0, T 1, …, T K` (via
`cvmChainingLevelStepRobust` iterated, `T 0 = T0`) with each level's `target` function mapping
into the next level's index set, and each level's expected link sup bounded by the
`(1/2)^(k+1)`-tolerance link bound. -/
theorem cvmChainingMultiLevel {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (p0 p1 : CvMIndex d) (hp0c : p0.1 = c) (hp1c : p1.1 = c) (hp01 : p0 ≠ p1)
    (T0 : Finset (CvMIndex d)) (hT0c : ∀ j ∈ T0, j.1 = c) (hT02 : 2 ≤ T0.card) :
    ∀ K : ℕ, (1 : ℝ) / n ≤ (1 / 2 : ℝ) ^ K / (4 * d) →
      ∃ (T : ℕ → Finset (CvMIndex d)) (target : ℕ → CvMIndex d → CvMIndex d)
        (hTne : ∀ k, k < K → (T k).Nonempty),
        T 0 = T0 ∧
        (∀ k ≤ K, ∀ j ∈ T k, j.1 = c) ∧
        (∀ k ≤ K, 2 ≤ (T k).card) ∧
        (∀ k < K, ∀ j ∈ T k, target k j ∈ T (k + 1)) ∧
        (∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
              (fun j => radCvmProcessRel j (target k j) ω r) ∂(radSampleMeasure n)
            ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (T k).card)) := by
  intro K
  induction K with
  | zero =>
    intro _
    exact ⟨fun _ => T0, fun _ _ => p0, fun k hk => absurd hk (by omega), rfl, fun k _ => hT0c,
      fun k _ => hT02, fun k hk => by omega, fun k hk => by omega⟩
  | succ K ih =>
    intro hnK1
    have hpow : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ K := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) K]
    have hnK : (1 : ℝ) / n ≤ (1 / 2 : ℝ) ^ K / (4 * d) := by
      calc (1 : ℝ) / n ≤ (1 / 2 : ℝ) ^ (K + 1) / (4 * d) := hnK1
        _ ≤ (1 / 2 : ℝ) ^ K / (4 * d) := by gcongr
    obtain ⟨T, target, hTne, hT0, hTc, hTcard, hmem, hbound⟩ := ih hnK
    obtain ⟨Tnext, targetK, hTnextc, hTnextcard, hmemK, hboundK⟩ :=
      cvmChainingLevelStepRobust hd hn c ω hω hωinj ((1 / 2 : ℝ) ^ (K + 1)) (by positivity) hnK1
        (T K) (hTc K (le_refl K)) (hTcard K (le_refl K)) p0 p1 hp0c hp1c hp01
    set T' : ℕ → Finset (CvMIndex d) := fun m => if m = K + 1 then Tnext else T m with hT'def
    set target' : ℕ → CvMIndex d → CvMIndex d :=
      fun m => if m = K then targetK else target m with htarget'def
    have hT'eq1 : T' (K + 1) = Tnext := ite_eq_left rfl
    have hT'eq0 : ∀ m, m ≠ K + 1 → T' m = T m := fun m hm => ite_eq_right hm
    have htarget'eq1 : target' K = targetK := ite_eq_left rfl
    have htarget'eq0 : ∀ m, m ≠ K → target' m = target m := fun m hm => ite_eq_right hm
    refine ⟨T', target', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · rw [hT'eq0 k (by omega)]; exact hTne k hlt
      · rw [heq, hT'eq0 K (by omega)]
        exact Finset.card_pos.mp (by have := hTcard K (le_refl K); omega)
    · rw [hT'eq0 0 (by omega)]; exact hT0
    · intro k hk j hj
      rcases eq_or_lt_of_le hk with heq | hlt
      · rw [heq, hT'eq1] at hj; exact hTnextc j hj
      · rw [hT'eq0 k (by omega)] at hj; exact hTc k (by omega) j hj
    · intro k hk
      rcases eq_or_lt_of_le hk with heq | hlt
      · rw [heq, hT'eq1]; exact hTnextcard
      · rw [hT'eq0 k (by omega)]; exact hTcard k (by omega)
    · intro k hk j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · rw [hT'eq0 k (by omega)] at hj
        rw [htarget'eq0 k (by omega), hT'eq0 (k + 1) (by omega)]
        exact hmem k hlt j hj
      · subst heq
        rw [hT'eq0 k (by omega)] at hj
        rw [htarget'eq1, hT'eq1]
        exact hmemK j hj
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · have hTeq : T' k = T k := hT'eq0 k (by omega)
        have htargeteq : target' k = target k := htarget'eq0 k (by omega)
        simp only [hTeq, htargeteq]
        exact hbound k hlt
      · subst heq
        have hTeq : T' k = T k := hT'eq0 k (by omega)
        simp only [hTeq, htarget'eq1]
        exact hboundK

end SteinGate
