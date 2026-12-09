import SteinGate.CvM.CvMChainingMultiLevel
import SteinGate.CvM.CvMChainingAssembly
import SteinGate.CvM.CvMChainingCoarseLevelBound

/-!
# Telescoping the multi-level chaining bound into a single cumulative bound

`cvmChainingMultiLevel` (in `CvMChainingMultiLevel.lean`) produces, for a starting finite set
`T0` and a target depth `K`, a tracked sequence `T, target : ℕ → ...` together with a per-level
expected-sup bound at each level `k < K`. This file telescopes those `K` separate per-level
bounds into a *single* bound on the expected sup, over `T0`, of the full `K`-level chained
difference `radCvmProcessRel j (cvmChainIterate target j K)`.

The key algebraic fact making this possible is the **cocycle identity**
`radCvmProcessRel a b + radCvmProcessRel b c = radCvmProcessRel a c`, which lets the
`K`-level chained difference be rewritten as a telescoping sum of consecutive-level differences
(`radCvmProcessRel_telescope`). Combined with the "sup of a sum ≤ sum of the sups" lemma
`Finset.sup'_sum_le_sum_sup'` (from `CvMChainingAssembly.lean`) and monotonicity of the integral,
this yields `cvmChainingTelescopedBound`.
-/

open Finset SteinGate ProbabilityTheory MeasureTheory Real

/-- **The cocycle identity**: `radCvmProcessRel a b + radCvmProcessRel b c = radCvmProcessRel a
c`, for any three indices `a,b,c` (generalizing `radCvmProcessRel_self_eq_zero`'s `l0`-
cancellation to a three-point telescoping step). -/
theorem radCvmProcessRel_cocycle {d n : ℕ} (a b c : CvMIndex d) (ω : Fin n → (Fin d → ℝ))
    (r : Fin n → Bool) :
    radCvmProcessRel a b ω r + radCvmProcessRel b c ω r = radCvmProcessRel a c ω r := by
  unfold radCvmProcessRel
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have heq : cvmIncrement b a (ω i) + cvmIncrement c b (ω i) = cvmIncrement c a (ω i) := by
    unfold cvmIncrement; ring
  rw [← heq]; ring

/-- **The `k`-fold chain iterate**: `cvmChainIterate target j 0 = j`, `cvmChainIterate target j
(k+1) = target k (cvmChainIterate target j k)`. -/
def cvmChainIterate {d : ℕ} (target : ℕ → CvMIndex d → CvMIndex d) (j : CvMIndex d) :
    ℕ → CvMIndex d
  | 0 => j
  | k + 1 => target k (cvmChainIterate target j k)

/-- **The telescoping sum identity**: `radCvmProcessRel j (cvmChainIterate target j K) = ∑_{k<K}
radCvmProcessRel (cvmChainIterate target j k) (cvmChainIterate target j (k+1))` — by induction on
`K`, via the cocycle identity. -/
theorem radCvmProcessRel_telescope {d n : ℕ} (target : ℕ → CvMIndex d → CvMIndex d)
    (j : CvMIndex d) (ω : Fin n → (Fin d → ℝ)) (r : Fin n → Bool) (K : ℕ) :
    radCvmProcessRel j (cvmChainIterate target j K) ω r
      = ∑ k ∈ Finset.range K, radCvmProcessRel (cvmChainIterate target j k)
          (cvmChainIterate target j (k + 1)) ω r := by
  induction K with
  | zero => simp [cvmChainIterate, radCvmProcessRel_self_eq_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (radCvmProcessRel_cocycle j (cvmChainIterate target j K)
      (cvmChainIterate target j (K + 1)) ω r).symm

/-- **`cvmChainIterate` stays within the tracked sequence**: for `j ∈ T0 = T 0`, the `k`-fold
iterate lies in `T k`, for `k ≤ K` (given the sequence's own bounded `hmem` property). -/
theorem cvmChainIterate_mem {d : ℕ} (T : ℕ → Finset (CvMIndex d))
    (target : ℕ → CvMIndex d → CvMIndex d) (K : ℕ)
    (hmem : ∀ k, k < K → ∀ j ∈ T k, target k j ∈ T (k + 1))
    (j : CvMIndex d) (hj : j ∈ T 0) :
    ∀ k ≤ K, cvmChainIterate target j k ∈ T k := by
  intro k
  induction k with
  | zero => intro _; simpa [cvmChainIterate] using hj
  | succ k ih => intro hk; exact hmem k (by omega) _ (ih (by omega))

/-- **The full telescoped bound**: given a tracked sequence `T, target` (as `cvmChainingMultiLevel`
produces, taken here as hypotheses for a clean separation of concerns), the expected sup over
`T0 = T 0` of `radCvmProcessRel j (cvmChainIterate target j K)` — the `K`-level chained
difference — is bounded by the *finite sum* of the per-level link bounds. Combines the
telescoping identity (`radCvmProcessRel_telescope`), the "sup of sum ≤ sum of sup" lemma
(`Finset.sup'_sum_le_sum_sup'`, already in the tree), `cvmChainIterate_mem`, and monotonicity of
the integral (integrability throughout via `radCvmProcessRel_bounded`). -/
theorem cvmChainingTelescopedBound {d n : ℕ} (T : ℕ → Finset (CvMIndex d))
    (target : ℕ → CvMIndex d → CvMIndex d) (T0 : Finset (CvMIndex d)) (hT0 : T 0 = T0)
    (hT02 : 2 ≤ T0.card) (K : ℕ) (ω : Fin n → (Fin d → ℝ))
    (hmem : ∀ k, k < K → ∀ j ∈ T k, target k j ∈ T (k + 1))
    (hTne : ∀ k, k < K → (T k).Nonempty)
    (hbound : ∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
          (fun j => radCvmProcessRel j (target k j) ω r) ∂(radSampleMeasure n)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (T k).card) ) :
    ∫ r, T0.sup' (Finset.card_pos.mp (by omega))
        (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r) ∂(radSampleMeasure n)
      ≤ ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
            Real.sqrt (2 * Real.log (T k).card) := by
  have hT0ne : T0.Nonempty := Finset.card_pos.mp (by omega)
  have hjmem : ∀ j ∈ T0, ∀ k ≤ K, cvmChainIterate target j k ∈ T k := by
    intro j hj
    apply cvmChainIterate_mem T target K hmem
    rw [hT0]; exact hj
  set g : ℕ → CvMIndex d → (Fin n → Bool) → ℝ :=
    fun k j r => radCvmProcessRel (cvmChainIterate target j k) (cvmChainIterate target j (k + 1)) ω r
    with hgdef
  -- Boundedness of everything in sight, giving integrability for free.
  have hbdd : ∀ (a b : CvMIndex d) (r : Fin n → Bool), |radCvmProcessRel a b ω r| ≤ 2 * Real.sqrt n :=
    fun a b r => radCvmProcessRel_bounded a b ω r
  have hInt_T0sup : ∀ f : CvMIndex d → (Fin n → Bool) → ℝ,
      (∀ j ∈ T0, ∀ r, |f j r| ≤ 2 * Real.sqrt n) →
      (∀ j ∈ T0, Measurable (f j)) →
      Integrable (fun r => T0.sup' hT0ne (fun j => f j r)) (radSampleMeasure n) := by
    intro f hf hfmeas
    have hmeas : Measurable (fun r => T0.sup' hT0ne (fun j => f j r)) := by
      convert Finset.measurable_sup' hT0ne (fun j hj => hfmeas j hj) using 1
      funext r; simp only [Finset.sup'_apply]
    apply Integrable.of_mem_Icc (-(2 * Real.sqrt n)) (2 * Real.sqrt n) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Set.mem_Icc]
    obtain ⟨j0, hj0⟩ := hT0ne
    constructor
    · apply Finset.le_sup'_of_le _ hj0
      linarith [abs_le.mp (hf j0 hj0 r) |>.1]
    · apply Finset.sup'_le; intro j hj
      linarith [abs_le.mp (hf j hj r) |>.2]
  have hInt_Tksup : ∀ k (hk : k < K), Integrable
      (fun r => (T k).sup' (hTne k hk) (fun v => radCvmProcessRel v (target k v) ω r))
      (radSampleMeasure n) := by
    intro k hk
    obtain ⟨v0, hv0⟩ := hTne k hk
    have hmeas : Measurable
        (fun r => (T k).sup' (hTne k hk) (fun v => radCvmProcessRel v (target k v) ω r)) := by
      convert Finset.measurable_sup' (hTne k hk)
        (fun v _ => radCvmProcessRel_meas_snd v (target k v) ω) using 1
      funext r; simp only [Finset.sup'_apply]
    apply Integrable.of_mem_Icc (-(2 * Real.sqrt n)) (2 * Real.sqrt n) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Set.mem_Icc]
    constructor
    · apply Finset.le_sup'_of_le _ hv0
      linarith [abs_le.mp (radCvmProcessRel_bounded v0 (target k v0) ω r) |>.1]
    · apply Finset.sup'_le; intro v hv
      linarith [abs_le.mp (radCvmProcessRel_bounded v (target k v) ω r) |>.2]
  -- Step 1 (pointwise): sup over T0 of the telescoped difference ≤ Σ_{k<K} T0.sup' of the k-th link.
  have hpt1 : ∀ r, T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r)
      ≤ ∑ k ∈ Finset.range K, T0.sup' hT0ne (fun j => g k j r) := by
    intro r
    have heq : T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r)
        = T0.sup' hT0ne (fun j => ∑ k ∈ Finset.range K, g k j r) := by
      apply Finset.sup'_congr hT0ne rfl
      intro j _; exact radCvmProcessRel_telescope target j ω r K
    rw [heq]
    exact Finset.sup'_sum_le_sum_sup' T0 hT0ne K (fun k j => g k j r)
  -- Step 2 (integrate step 1).
  have hInt_lhs : Integrable
      (fun r => T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r))
      (radSampleMeasure n) :=
    hInt_T0sup (fun j r => radCvmProcessRel j (cvmChainIterate target j K) ω r)
      (fun j _ r => hbdd j (cvmChainIterate target j K) r)
      (fun j _ => radCvmProcessRel_meas_snd j (cvmChainIterate target j K) ω)
  have hInt_rhs1 : Integrable (fun r => ∑ k ∈ Finset.range K, T0.sup' hT0ne (fun j => g k j r))
      (radSampleMeasure n) := by
    apply integrable_finsetSum
    intro k _
    exact hInt_T0sup (fun j r => g k j r) (fun j _ r => hbdd _ _ r)
      (fun j _ => radCvmProcessRel_meas_snd (cvmChainIterate target j k) (cvmChainIterate target j (k+1)) ω)
  have hstep2 : ∫ r, T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r)
        ∂(radSampleMeasure n)
      ≤ ∑ k ∈ Finset.range K, ∫ r, T0.sup' hT0ne (fun j => g k j r) ∂(radSampleMeasure n) := by
    calc ∫ r, T0.sup' hT0ne (fun j => radCvmProcessRel j (cvmChainIterate target j K) ω r)
          ∂(radSampleMeasure n)
        ≤ ∫ r, ∑ k ∈ Finset.range K, T0.sup' hT0ne (fun j => g k j r) ∂(radSampleMeasure n) :=
          integral_mono hInt_lhs hInt_rhs1 hpt1
      _ = ∑ k ∈ Finset.range K, ∫ r, T0.sup' hT0ne (fun j => g k j r) ∂(radSampleMeasure n) :=
          integral_finsetSum _ (fun k _ => hInt_T0sup (fun j r => g k j r)
            (fun j _ r => hbdd _ _ r)
            (fun j _ => radCvmProcessRel_meas_snd (cvmChainIterate target j k)
              (cvmChainIterate target j (k+1)) ω))
  refine hstep2.trans (Finset.sum_le_sum ?_)
  intro k hk
  have hklt : k < K := Finset.mem_range.mp hk
  have hpt3 : ∀ r, T0.sup' hT0ne (fun j => g k j r)
      ≤ (T k).sup' (hTne k hklt) (fun v => radCvmProcessRel v (target k v) ω r) := by
    intro r
    apply Finset.sup'_le
    intro j hj
    exact Finset.le_sup'_of_le _ (hjmem j hj k (le_of_lt hklt)) (le_refl _)
  calc ∫ r, T0.sup' hT0ne (fun j => g k j r) ∂(radSampleMeasure n)
      ≤ ∫ r, (T k).sup' (hTne k hklt) (fun v => radCvmProcessRel v (target k v) ω r)
          ∂(radSampleMeasure n) :=
        integral_mono (hInt_T0sup (fun j r => g k j r) (fun j _ r => hbdd _ _ r)
          (fun j _ => radCvmProcessRel_meas_snd (cvmChainIterate target j k)
            (cvmChainIterate target j (k+1)) ω))
          (hInt_Tksup k hklt) hpt3
    _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (T k).card) := hbound k hklt
