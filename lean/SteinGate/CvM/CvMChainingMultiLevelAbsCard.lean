/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The multi-level chaining construction, with a concrete cardinality upper bound

`CvMChainingMultiLevelAbs.lean`'s `cvmChainingMultiLevelAbs` builds the multi-level index
sets `T k` via `cvmChainingLevelStepRobustAbs`, which only lower-bounds `(T k).card` (`2 ≤
(T k).card`, needed to keep iterating) — it never upper-bounds it, so the resulting `Real.log
(2 * (T k).card)` factor in the per-level tail bound is `ω`-dependent (through the grid `T k`
is built from) with no fixed numeric ceiling.

`CvMChainingLevelStepAbsCard.lean`'s `cvmChainingLevelStepRobustAbs'` supplies the missing
per-level cardinality upper bound, `ω`-independent by construction (`Gd.card ≤ (⌈4d/ε⌉₊+⌈d/ε⌉₊
+4)^d`, hence `Tnext.card ≤ (...)^d + 2`) — but that file's own "honest scope" note flags
propagating it through a `K`-level induction as genuinely new, not-yet-attempted work. This
file is that induction: it mirrors `cvmChainingMultiLevelAbs` verbatim, substituting the
cardinality-tracked step and threading through a concrete, `ω`-independent bound function
`cvmChainingCardBound d M0`, closed-form in `d` and the level index alone.

**What this closes.** `CvMChainingTelescopedAbsTailUniform.lean`'s `cvmChainingTelescopedAbsTail
Uniform` needs `T`, `target`, and an `ω`-independent `M` with `(T k).card ≤ M k` for `k < K` —
exactly what `cvmChainingMultiLevelAbsCard` below supplies, for `M := cvmChainingCardBound d M0`.
Combined with `cvmChainingMultiLevelAbsCard`'s own `hbound` output (identical in shape to
`cvmChainingMultiLevelAbs`'s), step 1 of Obligation #11's roadmap (`OPEN_OBLIGATIONS.md`) is now
fully closed: `T`, `target`, `M` are concretely instantiated and their defining properties hold
for every `ω` satisfying the standing range/injectivity hypotheses, not just some fixed one
(the induction is universally quantified over `ω`, `p0`, `p1`, `T0` exactly as
`cvmChainingMultiLevelAbs` already was).

**Honest scope.** Steps 2-3 of Obligation #11 (the crossing union bound over the sample
measure) remain untouched — this file only finishes step 1's "concrete instantiation" gap.
-/
import SteinGate.CvM.CvMChainingLevelStepAbsCard

open Finset SteinGate ProbabilityTheory MeasureTheory Real

namespace SteinGate

/-- **The concrete, `ω`-independent cardinality upper bound.** `cvmChainingCardBound d M0 0 =
M0` (the caller-supplied bound on the starting set `T0`), and for `k ≥ 1`,
`cvmChainingCardBound d M0 k` is exactly `cvmChainingLevelStepRobustAbs'`'s own cardinality
upper-bound formula at `ε = (1/2)^k` (the step size used to build level `k` from level `k-1`).
Depends only on `d`, `M0`, and `k` — no dependence on `ω`, `T`, or any sample data. -/
noncomputable def cvmChainingCardBound (d : ℕ) (M0 : ℕ) : ℕ → ℕ
  | 0 => M0
  | (k + 1) =>
      (⌈(4 * d : ℝ) / (1 / 2 : ℝ) ^ (k + 1)⌉₊ + ⌈(d : ℝ) / (1 / 2 : ℝ) ^ (k + 1)⌉₊ + 4) ^ d + 2

/-- **The multi-level chaining construction, with a concrete cardinality upper bound.**
Cardinality-tracked analog of `cvmChainingMultiLevelAbs`: same `T`, `target`, and per-level
tail bound, plus `(T k).card ≤ cvmChainingCardBound d M0 k` for every `k ≤ K`, for the
concrete, `ω`-independent bound function `cvmChainingCardBound`. -/
theorem cvmChainingMultiLevelAbsCard {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (p0 p1 : CvMIndex d) (hp0c : p0.1 = c) (hp1c : p1.1 = c) (hp01 : p0 ≠ p1)
    (T0 : Finset (CvMIndex d)) (hT0c : ∀ j ∈ T0, j.1 = c) (hT02 : 2 ≤ T0.card)
    (M0 : ℕ) (hM0 : T0.card ≤ M0) :
    ∀ K : ℕ, (1 : ℝ) / n ≤ (1 / 2 : ℝ) ^ K / (4 * d) →
      ∃ (T : ℕ → Finset (CvMIndex d)) (target : ℕ → CvMIndex d → CvMIndex d)
        (hTne : ∀ k, k < K → (T k).Nonempty),
        T 0 = T0 ∧
        (∀ k ≤ K, ∀ j ∈ T k, j.1 = c) ∧
        (∀ k ≤ K, 2 ≤ (T k).card) ∧
        (∀ k ≤ K, (T k).card ≤ cvmChainingCardBound d M0 k) ∧
        (∀ k < K, ∀ j ∈ T k, target k j ∈ T (k + 1)) ∧
        (∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
              (fun j => |radCvmProcessRel j (target k j) ω r|) ∂(radSampleMeasure n)
            ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (2 * (T k).card))) := by
  intro K
  induction K with
  | zero =>
    intro _
    exact ⟨fun _ => T0, fun _ _ => p0, fun k hk => absurd hk (by omega), rfl, fun k _ => hT0c,
      fun k _ => hT02, fun k hk => by
        interval_cases k
        simpa [cvmChainingCardBound] using hM0,
      fun k hk => by omega, fun k hk => by omega⟩
  | succ K ih =>
    intro hnK1
    have hpow : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ K := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) K]
    have hnK : (1 : ℝ) / n ≤ (1 / 2 : ℝ) ^ K / (4 * d) := by
      calc (1 : ℝ) / n ≤ (1 / 2 : ℝ) ^ (K + 1) / (4 * d) := hnK1
        _ ≤ (1 / 2 : ℝ) ^ K / (4 * d) := by gcongr
    obtain ⟨T, target, hTne, hT0, hTc, hTcard, hMcard, hmem, hbound⟩ := ih hnK
    obtain ⟨Tnext, targetK, hTnextc, hTnextcard, hTnextcardUB, hmemK, hboundK⟩ :=
      cvmChainingLevelStepRobustAbs' hd hn c ω hω hωinj ((1 / 2 : ℝ) ^ (K + 1)) (by positivity)
        hnK1 (T K) (hTc K (le_refl K)) (hTcard K (le_refl K)) p0 p1 hp0c hp1c hp01
    set T' : ℕ → Finset (CvMIndex d) := fun m => if m = K + 1 then Tnext else T m with hT'def
    set target' : ℕ → CvMIndex d → CvMIndex d :=
      fun m => if m = K then targetK else target m with htarget'def
    have hT'eq1 : T' (K + 1) = Tnext := ite_eq_left rfl
    have hT'eq0 : ∀ m, m ≠ K + 1 → T' m = T m := fun m hm => ite_eq_right hm
    have htarget'eq1 : target' K = targetK := ite_eq_left rfl
    have htarget'eq0 : ∀ m, m ≠ K → target' m = target m := fun m hm => ite_eq_right hm
    refine ⟨T', target', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro k hk
      rcases eq_or_lt_of_le hk with heq | hlt
      · rw [heq, hT'eq1]
        simpa [cvmChainingCardBound] using hTnextcardUB
      · rw [hT'eq0 k (by omega)]; exact hMcard k (by omega)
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
