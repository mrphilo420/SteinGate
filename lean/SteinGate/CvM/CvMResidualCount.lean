/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The uniform fine-level residual, via per-coordinate grid-cell counts

The second genuinely-new sample-measure probabilistic piece of the Obligation #11
steps 2–3 design (`OPEN_OBLIGATIONS.md`; design doc
`docs/superpowers/specs/2026-07-21-obligation11-steps23-fixed-net-design.md`, §4): the
chaining telescope must stop at a finite level `m`, and the last jump — from an arbitrary
index `q` to its rounding `fixedRound m q` — must be bounded **uniformly over the
continuum of `q` simultaneously**, which no union bound over `q` can do. The resolution
is that the jump is controlled by a single sample statistic: `cellCount d n m ω`, the
maximum number of sample coordinate values in any one grid cell
`[g/m, (g+1)/m]` (there are only `d·(m+1)` cells — per-coordinate, 1-D, *not* `m^d`):

- `cvmProcessRel_fixedRound_residual_le` (deterministic, per-`ω`): for **every** `q`,
  `|X(q) − X(π_m q)| ≤ d·cellCount/√n + √n·(d/m)` — the indicator mismatches live in `d`
  coordinate slabs each inside one grid cell (`cvmInd_sub_sq_le_sum_between`), and the
  population part is `cornerCdf`'s `ℓ¹`-Lipschitz bound (`abs_cornerCdf_sub_cornerCdf_le`);
- `cellCount_ge_three_tail` (probabilistic): `P(cellCount ≥ 3) ≤ d·(m+1)·n³/m³` — a
  binomial third-moment union bound (`≥ 3` samples in a cell ⟹ some 3-subset of samples
  all landed in a `1/m`-cell, each such cylinder having probability `≤ (1/m)³` under the
  product structure `Measure.pi_pi`);
- `cvmResidual_uniform_tail`: combining the two, with `m ≳ n²` the *uniform-in-`q`*
  residual exceeds `2d/√n + √n·d/m` with probability `≤ d·(m+1)·n³/m³ → 0`.

No net over `q`, no crossing analysis, no sample-dependent index sets anywhere.
-/
import Mathlib
import SteinGate.CvM.CvMFixedDyadicNet
import SteinGate.CvM.CvMChainingTelescope
import SteinGate.CvM.CvMCornerCdfLipschitz

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Classical

/-! ## The cell-count statistic -/

/-- **The grid-cell count statistic**: the maximum, over the `d·(m+1)` per-coordinate
grid cells `[g/m, (g+1)/m]`, of the number of samples whose coordinate lies in that
cell. -/
noncomputable def cellCount (d n m : ℕ) (ω : Fin n → (Fin d → ℝ)) : ℕ :=
  Finset.sup (Finset.univ : Finset (Fin d × Fin (m + 1)))
    (fun p => (Finset.univ.filter
      (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m) ((((p.2 : ℕ) : ℝ) + 1) / m))).card)

/-! ## The deterministic residual bound -/

/-- `|cvmInd j x − cvmInd l x| = (cvmInd j x − cvmInd l x)²` — indicator differences take
values in `{−1, 0, 1}`. -/
private theorem abs_cvmInd_sub_eq_sq {d : ℕ} (j l : CvMIndex d) (x : Fin d → ℝ) :
    |cvmInd j x - cvmInd l x| = (cvmInd j x - cvmInd l x) ^ 2 := by
  rcases cvmInd_bdd j x with h1 | h1 <;> rcases cvmInd_bdd l x with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

/-- **The deterministic residual bound, uniform in `q`**: for every index `q` and every
sample `ω`, the jump from `q` to its level-`m` rounding is at most
`d·cellCount/√n + √n·(d/m)`. -/
theorem cvmProcessRel_fixedRound_residual_le {d m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    (l0 q : CvMIndex d) (ω : Fin n → (Fin d → ℝ)) :
    |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|
      ≤ (d * cellCount d n m ω) / Real.sqrt n + Real.sqrt n * (d / m) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- The difference is the relative process based at the rounding.
  have hco := cvmProcessRel_cocycle l0 (fixedRound m q) q n ω
  have hdiff : cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω
      = cvmProcessRel (fixedRound m q) n q ω := by
    rw [hco]; ring
  rw [hdiff]
  -- Split the increment sum into indicator mismatches and the population part.
  have hcornerEq : q.1 = (fixedRound m q).1 := rfl
  have hcdf : |cornerCdf q.1 q.pt - cornerCdf (fixedRound m q).1 (fixedRound m q).pt|
      ≤ d / m := by
    rw [← hcornerEq]
    calc |cornerCdf q.1 q.pt - cornerCdf q.1 (fixedRound m q).pt|
        ≤ ∑ k : Fin d, |q.pt k - (fixedRound m q).pt k| :=
          abs_cornerCdf_sub_cornerCdf_le q.1 q.pt (fixedRound m q).pt q.pt_mem
            (fixedRound m q).pt_mem
      _ ≤ ∑ _k : Fin d, (1 : ℝ) / m :=
          Finset.sum_le_sum (fun k _ => fixedRound_gap hm q k)
      _ = d / m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- The per-sample indicator mismatch count, summed, is at most `d·cellCount`.
  have hindsum : ∑ i, |cvmInd q (ω i) - cvmInd (fixedRound m q) (ω i)|
      ≤ d * cellCount d n m ω := by
    have hper : ∀ i, |cvmInd q (ω i) - cvmInd (fixedRound m q) (ω i)|
        ≤ ∑ k : Fin d, (if ω i k ∈ Set.uIcc (q.pt k) ((fixedRound m q).pt k)
            then (1 : ℝ) else 0) := by
      intro i
      rw [abs_cvmInd_sub_eq_sq]
      exact cvmInd_sub_sq_le_sum_between q (fixedRound m q) hcornerEq (ω i)
    calc ∑ i, |cvmInd q (ω i) - cvmInd (fixedRound m q) (ω i)|
        ≤ ∑ i, ∑ k : Fin d, (if ω i k ∈ Set.uIcc (q.pt k) ((fixedRound m q).pt k)
            then (1 : ℝ) else 0) := Finset.sum_le_sum (fun i _ => hper i)
      _ = ∑ k : Fin d, ∑ i, (if ω i k ∈ Set.uIcc (q.pt k) ((fixedRound m q).pt k)
            then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ _k : Fin d, (cellCount d n m ω : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          -- The slab for coordinate `k` sits inside grid cell `g_k := ⌊q.pt k · m⌋₊`.
          set g : ℕ := ⌊q.pt k * m⌋₊ with hg
          have hgle : g ≤ m := by
            have h0 : (0 : ℝ) ≤ q.pt k := (q.pt_mem k).1
            have h1 : q.pt k ≤ 1 := (q.pt_mem k).2
            have : (g : ℝ) ≤ m := by
              calc (g : ℝ) ≤ q.pt k * m := Nat.floor_le (mul_nonneg h0 hm'.le)
                _ ≤ 1 * m := by nlinarith
                _ = m := one_mul _
            exact_mod_cast this
          have hglt : g < m + 1 := Nat.lt_succ_of_le hgle
          have hsubslab : Set.uIcc (q.pt k) ((fixedRound m q).pt k)
              ⊆ Set.Icc ((g : ℝ) / m) (((g : ℝ) + 1) / m) := by
            have hround : (fixedRound m q).pt k = (g : ℝ) / m := fixedRound_pt m q k
            have hle : (fixedRound m q).pt k ≤ q.pt k := by
              rw [hround, div_le_iff₀ hm']
              exact Nat.floor_le (mul_nonneg (q.pt_mem k).1 hm'.le)
            have hlt : q.pt k < ((g : ℝ) + 1) / m := by
              rw [lt_div_iff₀ hm']
              exact Nat.lt_floor_add_one _
            rw [Set.uIcc_of_ge hle, hround]
            intro x hx
            exact ⟨le_of_eq_of_le rfl hx.1, hx.2.trans hlt.le⟩
          have hboole : ∑ i, (if ω i k ∈ Set.uIcc (q.pt k) ((fixedRound m q).pt k)
              then (1 : ℝ) else 0)
              = ((Finset.univ.filter (fun i : Fin n =>
                  ω i k ∈ Set.uIcc (q.pt k) ((fixedRound m q).pt k))).card : ℝ) := by
            rw [Finset.sum_boole]
          rw [hboole]
          have hcardle : (Finset.univ.filter (fun i : Fin n =>
                ω i k ∈ Set.uIcc (q.pt k) ((fixedRound m q).pt k))).card
              ≤ cellCount d n m ω := by
            calc (Finset.univ.filter (fun i : Fin n =>
                  ω i k ∈ Set.uIcc (q.pt k) ((fixedRound m q).pt k))).card
                ≤ (Finset.univ.filter (fun i : Fin n =>
                    ω i k ∈ Set.Icc ((g : ℝ) / m) (((g : ℝ) + 1) / m))).card := by
                  apply Finset.card_le_card
                  intro i hi
                  simp only [Finset.mem_filter] at hi ⊢
                  exact ⟨hi.1, hsubslab hi.2⟩
              _ ≤ cellCount d n m ω := by
                  apply Finset.le_sup (f := fun p : Fin d × Fin (m + 1) =>
                    (Finset.univ.filter (fun i : Fin n =>
                      ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
                        ((((p.2 : ℕ) : ℝ) + 1) / m))).card)
                    (Finset.mem_univ (k, ⟨g, hglt⟩))
          exact_mod_cast hcardle
      _ = d * cellCount d n m ω := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Assemble.
  have hsum : |∑ i, cvmIncrement q (fixedRound m q) (ω i)|
      ≤ d * cellCount d n m ω + n * (d / m) := by
    have hsplit : ∀ i, |cvmIncrement q (fixedRound m q) (ω i)|
        ≤ |cvmInd q (ω i) - cvmInd (fixedRound m q) (ω i)|
          + |cornerCdf q.1 q.pt - cornerCdf (fixedRound m q).1 (fixedRound m q).pt| := by
      intro i
      unfold cvmIncrement
      exact abs_sub _ _
    calc |∑ i, cvmIncrement q (fixedRound m q) (ω i)|
        ≤ ∑ i, |cvmIncrement q (fixedRound m q) (ω i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (|cvmInd q (ω i) - cvmInd (fixedRound m q) (ω i)|
          + |cornerCdf q.1 q.pt - cornerCdf (fixedRound m q).1 (fixedRound m q).pt|) :=
          Finset.sum_le_sum (fun i _ => hsplit i)
      _ = (∑ i, |cvmInd q (ω i) - cvmInd (fixedRound m q) (ω i)|)
          + n * |cornerCdf q.1 q.pt - cornerCdf (fixedRound m q).1 (fixedRound m q).pt| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ d * cellCount d n m ω + n * (d / m) := by
          apply add_le_add hindsum
          apply mul_le_mul_of_nonneg_left hcdf (by positivity)
  show |cvmProcessRel (fixedRound m q) n q ω| ≤ _
  unfold cvmProcessRel
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrtinv : ((n : ℝ)⁻¹).sqrt = (Real.sqrt n)⁻¹ := Real.sqrt_inv n
  rw [hsqrtinv]
  have hinvn : (Real.sqrt n)⁻¹ * n = Real.sqrt n := by
    rw [inv_mul_eq_div, div_eq_iff hsq.ne']
    exact (Real.mul_self_sqrt hn'.le).symm
  calc (Real.sqrt n)⁻¹ * |∑ i, cvmIncrement q (fixedRound m q) (ω i)|
      ≤ (Real.sqrt n)⁻¹ * (d * cellCount d n m ω + n * (d / m)) := by
        apply mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (d * cellCount d n m ω) / Real.sqrt n + ((Real.sqrt n)⁻¹ * n) * (d / m) := by
        ring
    _ = (d * cellCount d n m ω) / Real.sqrt n + Real.sqrt n * (d / m) := by
        rw [hinvn]

/-! ## The binomial cell-count tail -/

/-- **The binomial third-moment tail**: `P(cellCount ≥ 3) ≤ d·(m+1)·n³/m³`. Three or more
samples in one `1/m`-cell means some 3-subset of samples all landed in it — a cylinder of
probability `≤ (1/m)³` under the product structure — and there are `n choose 3 ≤ n³`
subsets and `d·(m+1)` cells. -/
theorem cellCount_ge_three_tail {d n m : ℕ} (hm : 0 < m) :
    (cvmSampleMeasure d n) {ω | 3 ≤ cellCount d n m ω}
      ≤ ENNReal.ofReal (d * (m + 1) * n ^ 3 / m ^ 3) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  classical
  -- Reduce to a union over cells.
  have hdecomp : {ω : Fin n → (Fin d → ℝ) | 3 ≤ cellCount d n m ω}
      ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
        {ω : Fin n → (Fin d → ℝ) | 3 ≤ (Finset.univ.filter
          (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
            ((((p.2 : ℕ) : ℝ) + 1) / m))).card} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, cellCount] at hω
    rw [Finset.le_sup_iff (by norm_num : (⊥ : ℕ) < 3)] at hω
    obtain ⟨p, hp, hcard⟩ := hω
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, hcard⟩
  -- Per-cell bound.
  have hcell : ∀ p : Fin d × Fin (m + 1),
      (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | 3 ≤ (Finset.univ.filter
          (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
            ((((p.2 : ℕ) : ℝ) + 1) / m))).card}
        ≤ ENNReal.ofReal ((n : ℝ) ^ 3 * (1 / m) ^ 3) := by
    intro ⟨k, g⟩
    set C : Set ℝ := Set.Icc (((g : ℕ) : ℝ) / m) ((((g : ℕ) : ℝ) + 1) / m) with hC
    set B : Set (Fin d → ℝ) := (fun x : Fin d → ℝ => x k) ⁻¹' C with hB
    have hCmeas : MeasurableSet C := measurableSet_Icc
    have hBmeas : MeasurableSet B := (measurable_pi_apply k) hCmeas
    -- The one-sample cell probability is at most `1/m`.
    have hBprob : (cvmP d) B ≤ ENNReal.ofReal (1 / m) := by
      have hpres := measurePreserving_eval_cvmP d k
      rw [hB, hpres.measure_preimage hCmeas.nullMeasurableSet]
      calc ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) C
          ≤ volume C := Measure.restrict_le_self C
        _ = ENNReal.ofReal ((((g : ℕ) : ℝ) + 1) / m - ((g : ℕ) : ℝ) / m) := by
            rw [hC, Real.volume_Icc]
        _ = ENNReal.ofReal (1 / m) := by
            congr 1
            field_simp
            ring
    -- Union bound over 3-subsets of samples.
    have hsubU : {ω : Fin n → (Fin d → ℝ) | 3 ≤ (Finset.univ.filter
          (fun i : Fin n => ω i k ∈ C)).card}
        ⊆ ⋃ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin n)),
          {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hω
      simp only [Set.mem_iUnion]
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
      intro i hi
      have := hSsub hi
      simp only [Finset.mem_filter] at this
      exact this.2
    -- Each 3-subset cylinder has probability at most `(1/m)³`.
    have hcyl : ∀ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin n)),
        (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B}
          ≤ ENNReal.ofReal ((1 / m) ^ 3) := by
      intro S hS
      have hScard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
      have hseteq : {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B}
          = Set.pi Set.univ (fun i : Fin n => if i ∈ S then B else Set.univ) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
        constructor
        · intro h i
          by_cases hi : i ∈ S
          · rw [ite_eq_left hi]; exact h i hi
          · rw [ite_eq_right hi]; exact Set.mem_univ _
        · intro h i hi
          have := h i
          rwa [ite_eq_left hi] at this
      rw [hseteq, cvmSampleMeasure, Measure.pi_pi]
      have hprodeq : (fun i : Fin n => (cvmP d) (if i ∈ S then B else Set.univ))
          = fun i : Fin n => if i ∈ S then (cvmP d) B else 1 := by
        funext i
        by_cases hi : i ∈ S
        · rw [ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi, measure_univ]
      rw [hprodeq, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hScard]
      calc (cvmP d) B ^ 3 ≤ ENNReal.ofReal (1 / m) ^ 3 := by
            exact pow_le_pow_left' hBprob 3
        _ = ENNReal.ofReal ((1 / m) ^ 3) := by
            rw [ENNReal.ofReal_pow (by positivity)]
    calc (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | 3 ≤ (Finset.univ.filter
          (fun i : Fin n => ω i k ∈ C)).card}
        ≤ (cvmSampleMeasure d n) (⋃ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin n)),
            {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B}) := measure_mono hsubU
      _ ≤ ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin n)),
            (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin n)),
            ENNReal.ofReal ((1 / m) ^ 3) := Finset.sum_le_sum hcyl
      _ = ((n.choose 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / m) ^ 3) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ 3 * (1 / m) ^ 3) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc ((n.choose 3 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 / (Nat.factorial 3 : ℝ) :=
                Nat.choose_le_pow_div 3 n
            _ ≤ (n : ℝ) ^ 3 := by
                have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
                rw [h6]
                have hpos : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
                linarith
  -- Sum over cells.
  calc (cvmSampleMeasure d n) {ω | 3 ≤ cellCount d n m ω}
      ≤ (cvmSampleMeasure d n) (⋃ p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
          {ω : Fin n → (Fin d → ℝ) | 3 ≤ (Finset.univ.filter
            (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
              ((((p.2 : ℕ) : ℝ) + 1) / m))).card}) := measure_mono hdecomp
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
          (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | 3 ≤ (Finset.univ.filter
            (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
              ((((p.2 : ℕ) : ℝ) + 1) / m))).card} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
          ENNReal.ofReal ((n : ℝ) ^ 3 * (1 / m) ^ 3) := Finset.sum_le_sum (fun p _ => hcell p)
    _ = ((d * (m + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ 3 * (1 / m) ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal (d * (m + 1) * n ^ 3 / m ^ 3) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        field_simp

/-! ## The uniform residual tail -/

/-- **The uniform-in-`q` residual tail**: with probability at least
`1 − d·(m+1)·n³/m³`, the jump from **every** index `q` simultaneously to its level-`m`
rounding is at most `2d/√n + √n·(d/m)`. -/
theorem cvmResidual_uniform_tail {d m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n) (l0 : CvMIndex d) :
    (cvmSampleMeasure d n) {ω | ∃ q : CvMIndex d,
        (2 * d) / Real.sqrt n + Real.sqrt n * (d / m)
          < |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|}
      ≤ ENNReal.ofReal (d * (m + 1) * n ^ 3 / m ^ 3) := by
  refine le_trans (measure_mono ?_) (cellCount_ge_three_tail (n := n) hm)
  intro ω hω
  obtain ⟨q, hq⟩ := hω
  simp only [Set.mem_ofPred_eq]
  by_contra hcc
  push Not at hcc
  have hcc2 : cellCount d n m ω ≤ 2 := by omega
  have hres := cvmProcessRel_fixedRound_residual_le hm hn l0 q ω
  have hccR : (d * cellCount d n m ω : ℝ) ≤ 2 * d := by
    have : (cellCount d n m ω : ℝ) ≤ 2 := by exact_mod_cast hcc2
    have hd0 : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have hsq : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have : |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|
      ≤ (2 * d) / Real.sqrt n + Real.sqrt n * (d / m) := by
    calc |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|
        ≤ (d * cellCount d n m ω) / Real.sqrt n + Real.sqrt n * (d / m) := hres
      _ ≤ (2 * d) / Real.sqrt n + Real.sqrt n * (d / m) :=
          add_le_add_left (div_le_div_of_nonneg_right hccR hsq.le) _
  linarith

end SteinGate
