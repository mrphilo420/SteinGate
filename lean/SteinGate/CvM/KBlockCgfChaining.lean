/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# K-block additive cgf bound under mixing (Gap B, item ii)

`BlockMgfDecoupling.lean` supplied the two-block cgf decoupling primitive
(`cgf_add_two_blocks_le`) but explicitly left the genuine `K`-block combination as
"real, comparable-sized remaining work." This file supplies that combination: given
finitely many "blocks" of a field's sites, each contributing a bounded partial sum, and a
mixing bound between every *prefix* of blocks and the *next* block (the natural hypothesis
an α-mixing field actually supplies — Doukhan's mixing-coefficient definition bounds
covariance between any two disjoint finite site sets, not just singletons), the cgf of the
full sum is bounded by the sum of the individual cgfs plus a mixing correction telescoped
one block at a time.

**Route.** Induction on the number of blocks `n`, peeling one block off the *end* of the
prefix at each step and applying `cgf_add_two_blocks_le` with `S₁ :=` the sum over blocks
`0,…,n-1` and `S₂ :=` block `n`. The only measurability input needed is
`FieldCovariance.lean`'s `fieldSigma`/`measurable_fieldSigma_sum`/`fieldSigma_mono` —
block `k`'s sum is `fieldSigma Y (blocks k)`-measurable, and (since `blocks k ⊆ prefixSites
n` for `k < n`) also `fieldSigma Y (prefixSites n)`-measurable, so the prefix sum (itself a
finite sum of such measurable functions) inherits measurability against the *prefix*
σ-algebra without needing block disjointness at all.

* `prefixSites`, `prefixBound` — the running union of block sites and running sum of block
  bounds.
* `cgf_sum_blocks_le` — **the K-block additive cgf bound**:
  $$\mathrm{cgf}\Bigl(\textstyle\sum_{k<n} S_k, t\Bigr) \le \sum_{k<n} \mathrm{cgf}(S_k,t)
    + \sum_{k=1}^{n-1} 4\,e^{2|t|(B_k+b_k)}\cdot\alpha_k,$$
  where `S_k` is the sum of `Y` over block `k`'s sites, `b_k` bounds `|S_k|`, `B_k` is the
  running prefix bound, and `α_k` bounds the mixing coefficient between the sites of blocks
  `0,…,k-1` and block `k`.

## What this does not do

This is the general combinatorial engine, not yet specialized to a genuine dyadic-net
chaining sum. `BernsteinMaximal.lean`'s `expected_max_bernstein` still needs the resulting
`(prefixBound n, α-telescoped remainder)` pair converted into a single `n`-independent
`(C, v, b)` local-cgf triple for a *specific* choice of block sizes/count (e.g. the
`ℤ²`-shell-counting schedule `GapAWindowSumVariance.lean`'s `sum_min_alpha_deltaF_le`
already uses for the variance case) — that instantiation, and the subsequent multi-level
chaining assembly, remain open.
-/
import Mathlib
import SteinGate.CvM.BlockMgfDecoupling
import SteinGate.Lattice.FieldCovariance

namespace SteinGate

open MeasureTheory ProbabilityTheory Real

section KBlockChaining

variable {Ω ι : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The running union of block sites `blocks 0 ∪ ⋯ ∪ blocks (k-1)`. -/
def prefixSites (blocks : ℕ → Finset ι) (k : ℕ) : Set ι :=
  ⋃ i ∈ Finset.range k, (blocks i : Set ι)

/-- The running sum of block bounds `b 0 + ⋯ + b (k-1)`. -/
def prefixBound (b : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, b i

theorem subset_prefixSites (blocks : ℕ → Finset ι) {j k : ℕ} (hjk : j < k) :
    (blocks j : Set ι) ⊆ prefixSites blocks k := by
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjk, hx⟩

variable (Y : ι → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (blocks : ℕ → Finset ι)
variable (b : ℕ → ℝ) (hSb : ∀ k ω, |∑ a ∈ blocks k, Y a ω| ≤ b k)
variable (α : ℕ → ℝ) (t : ℝ)

/-- **The K-block additive cgf bound.** *For blocks `0,…,n-1` of a field's sites, each
contributing a partial sum bounded by `b k`, and a mixing bound `α k` between every prefix
`blocks 0,…,blocks (k-1)` and the next block `blocks k` (for `k ≥ 1`),*
$$\mathrm{cgf}\Bigl(\sum_{k<n} S_k,t\Bigr) \le \sum_{k<n}\mathrm{cgf}(S_k,t)
  + \sum_{k<n}\bigl[k\ne 0\bigr]\cdot 4e^{2|t|(B_k+b_k)}\alpha_k.$$
Proved by induction on `n`, peeling block `n` off the prefix sum via
`cgf_add_two_blocks_le` at each step (trivial — no mixing term, since the prefix is
literally the zero function — when `n = 0`). -/
theorem cgf_sum_blocks_le
    (hYm : ∀ i, Measurable (Y i)) (hSb : ∀ k ω, |∑ a ∈ blocks k, Y a ω| ≤ b k)
    (hmix : ∀ k, 1 ≤ k →
      @alphaMixCoef Ω m0 μ (fieldSigma Y (prefixSites blocks k)) (fieldSigma Y (blocks k))
        ≤ α k) :
    ∀ n : ℕ,
      cgf (fun ω => ∑ k ∈ Finset.range n, ∑ a ∈ blocks k, Y a ω) μ t
        ≤ ∑ k ∈ Finset.range n, cgf (fun ω => ∑ a ∈ blocks k, Y a ω) μ t
          + ∑ k ∈ Finset.range n,
              (if k = 0 then 0 else
                4 * Real.exp (2 * |t| * (prefixBound b k + b k))
                  * α k) := by
  intro n
  induction n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have : (fun _ω : Ω => (0:ℝ)) = (0 : Ω → ℝ) := rfl
      rw [this, cgf_zero_fun]
      simp
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · -- n = 0: the prefix sum is literally the zero function, no two-block argument needed
        subst hn0
        have hz : (fun ω => ∑ k ∈ Finset.range 1, ∑ a ∈ blocks k, Y a ω)
            = (fun ω => ∑ a ∈ blocks 0, Y a ω) := by
          funext ω
          rw [Finset.sum_range_one]
        rw [hz, Finset.sum_range_one, Finset.sum_range_one]
        simp
      · -- n ≥ 1: genuine two-block peel via `cgf_add_two_blocks_le`
        set T : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n, ∑ a ∈ blocks k, Y a ω with hT_def
        set Sn : Ω → ℝ := fun ω => ∑ a ∈ blocks n, Y a ω with hSn_def
        have hTm : @Measurable Ω ℝ (fieldSigma Y (prefixSites blocks n)) _ T := by
          rw [hT_def]
          apply Finset.measurable_sum
          intro k hk
          have hsub : (blocks k : Set ι) ⊆ prefixSites blocks n :=
            subset_prefixSites blocks (Finset.mem_range.mp hk)
          exact (measurable_fieldSigma_sum Y (blocks k) (subset_refl _)).mono
            (fieldSigma_mono Y hsub) le_rfl
        have hSnm : @Measurable Ω ℝ (fieldSigma Y (blocks n)) _ Sn :=
          measurable_fieldSigma_sum Y (blocks n) (subset_refl _)
        have hTb : ∀ ω, |T ω| ≤ prefixBound b n := by
          intro ω
          rw [hT_def, prefixBound]
          calc |∑ k ∈ Finset.range n, ∑ a ∈ blocks k, Y a ω|
              ≤ ∑ k ∈ Finset.range n, |∑ a ∈ blocks k, Y a ω| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range n, b k := Finset.sum_le_sum (fun k _ => hSb k ω)
        have hkey := cgf_add_two_blocks_le (μ := μ)
          (fieldSigma_le Y hYm (prefixSites blocks n)) (fieldSigma_le Y hYm (blocks n : Set ι))
          hTm hSnm hTb (hSb n) t
        have hmixn := hmix n hnpos
        have hcorr : 4 * Real.exp (2 * |t| * (prefixBound b n + b n))
              * @alphaMixCoef Ω m0 μ (fieldSigma Y (prefixSites blocks n)) (fieldSigma Y (blocks n))
            ≤ 4 * Real.exp (2 * |t| * (prefixBound b n + b n)) * α n :=
          mul_le_mul_of_nonneg_left hmixn (by positivity)
        have hsum_eq : (fun ω => ∑ k ∈ Finset.range (n + 1), ∑ a ∈ blocks k, Y a ω)
            = T + Sn := by
          funext ω
          rw [hT_def, hSn_def, Pi.add_apply, Finset.sum_range_succ]
        rw [hsum_eq]
        calc cgf (T + Sn) μ t
            ≤ cgf T μ t + cgf Sn μ t
              + 4 * Real.exp (2 * |t| * (prefixBound b n + b n))
                * @alphaMixCoef Ω m0 μ (fieldSigma Y (prefixSites blocks n)) (fieldSigma Y (blocks n)) :=
              hkey
          _ ≤ cgf T μ t + cgf Sn μ t
              + 4 * Real.exp (2 * |t| * (prefixBound b n + b n)) * α n := by linarith [hcorr]
          _ ≤ (∑ k ∈ Finset.range n, cgf (fun ω => ∑ a ∈ blocks k, Y a ω) μ t
                + ∑ k ∈ Finset.range n,
                    (if k = 0 then 0 else
                      4 * Real.exp (2 * |t| * (prefixBound b k + b k)) * α k))
              + cgf Sn μ t
              + 4 * Real.exp (2 * |t| * (prefixBound b n + b n)) * α n := by
              have hIH := ih
              rw [hT_def] at hIH
              linarith [hIH]
          _ = ∑ k ∈ Finset.range (n + 1), cgf (fun ω => ∑ a ∈ blocks k, Y a ω) μ t
              + ∑ k ∈ Finset.range (n + 1),
                  (if k = 0 then 0 else
                    4 * Real.exp (2 * |t| * (prefixBound b k + b k)) * α k) := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              have hnne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hnpos
              simp only [hnne, ite_false]
              ring

end KBlockChaining

end SteinGate
