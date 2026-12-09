import SteinGate.CvM.CvMChainingAnchoredBound

/-!
# The global Rademacher sign-flip, and the negated mirror of the anchored bound "for free"

`cvmChainingAnchoredBound` bounds `E[sup_{j∈T0} radCvmProcessRel p0 (cvmChainIterate target j
K)]`. To eventually reach an *absolute-value* tail bound (as `cvmProcessRel_finiteSup_le_
radCvmProcessRel`, `CvMSymmetrizationBridge.lean`, will need), the natural next step is a bound
on the *negated* family `E[sup_{j∈T0} (-radCvmProcessRel p0 (…))]` as well. Rather than redoing
the sub-Gaussian maximal-inequality argument a second time (as `radCvmProcessRel_finiteSup_neg_
expectation_le` does for the plain single-anchor case), this file gets the negated bound "for
free" from a purely measure-theoretic fact: the map that flips every Rademacher sign is a
measure-preserving involution of `radSampleMeasure n` (`radSampleMeasure_flip_measurePreserving`,
built from the already-existing single-coordinate fact `radMeasure_map_not` plus Mathlib's
`measurePreserving_pi`), and `radCvmProcessRel` negates *exactly* under this flip
(`radCvmProcessRel_flip`, a one-line algebraic consequence of `radSign`'s own negation-under-flip
identity). Combining these via a change-of-variables integral identity
(`radSampleMeasure_integral_flip_comp`) shows the expected sup of the negated family equals the
expected sup of the original family — so it obeys the exact same bound, with no new proof of
sub-Gaussianity required.
-/

open Finset SteinGate ProbabilityTheory MeasureTheory Real

/-- **The global Rademacher sign-flip is a measure-preserving involution on `radSampleMeasure
n`.** Combines `radMeasure_map_not` (single-coordinate flip invariance) with
`measurePreserving_pi` (coordinatewise maps of measure-preserving maps are measure-preserving for
`Measure.pi`). -/
theorem radSampleMeasure_flip_measurePreserving (n : ℕ) :
    MeasurePreserving (fun (r : Fin n → Bool) (i : Fin n) => !(r i))
      (radSampleMeasure n) (radSampleMeasure n) := by
  unfold radSampleMeasure
  exact measurePreserving_pi (fun _ => radMeasure) (fun _ => radMeasure)
    (fun _ => ⟨by fun_prop, radMeasure_map_not⟩)

/-- **`radCvmProcessRel` negates under the global sign flip.** -/
theorem radCvmProcessRel_flip {d : ℕ} (a b : CvMIndex d) {n : ℕ} (ω : Fin n → (Fin d → ℝ))
    (r : Fin n → Bool) :
    radCvmProcessRel a b ω (fun i => !(r i)) = -radCvmProcessRel a b ω r := by
  unfold radCvmProcessRel
  rw [← mul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hns : radSign (!(r i)) = -radSign (r i) := by cases r i <;> simp [radSign]
  rw [hns]; ring

/-- **Change of variables under the global sign flip**: since the flip is a measure-preserving
involution, integrating any function precomposed with it against `radSampleMeasure n` gives the
same value as integrating the function directly. -/
theorem radSampleMeasure_integral_flip_comp {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∫ r, g (fun i => !(r i)) ∂(radSampleMeasure n) = ∫ r, g r ∂(radSampleMeasure n) := by
  have hinv : Function.Involutive (fun (r : Fin n → Bool) (i : Fin n) => !(r i)) := by
    intro r; funext i; simp
  have hmeas : Measurable (fun (r : Fin n → Bool) (i : Fin n) => !(r i)) :=
    (radSampleMeasure_flip_measurePreserving n).measurable
  have hemb : MeasurableEmbedding (fun (r : Fin n → Bool) (i : Fin n) => !(r i)) :=
    ⟨hinv.injective, hmeas, by
      intro s hs
      have : (fun (r : Fin n → Bool) (i : Fin n) => !(r i)) '' s
          = (fun (r : Fin n → Bool) (i : Fin n) => !(r i)) ⁻¹' s := by
        rw [Set.image_eq_preimage_of_inverse hinv.leftInverse hinv.rightInverse]
      rw [this]; exact hmeas hs⟩
  exact (radSampleMeasure_flip_measurePreserving n).integral_comp hemb g

/-- **The negated mirror of `cvmChainingAnchoredBound`, obtained "for free" via the global
Rademacher sign-flip.** -/
theorem cvmChainingAnchoredNegBound {d n : ℕ} (T : ℕ → Finset (CvMIndex d))
    (target : ℕ → CvMIndex d → CvMIndex d) (T0 : Finset (CvMIndex d)) (hT0 : T 0 = T0)
    (p0 : CvMIndex d) (hT02 : 2 ≤ T0.card) (K : ℕ) (ω : Fin n → (Fin d → ℝ))
    (hn : (0 : ℝ) < n)
    (hmem : ∀ k, k < K → ∀ j ∈ T k, target k j ∈ T (k + 1))
    (hTne : ∀ k, k < K → (T k).Nonempty)
    (hbound : ∀ k, ∀ hk : k < K, ∫ r, (T k).sup' (hTne k hk)
          (fun j => radCvmProcessRel j (target k j) ω r) ∂(radSampleMeasure n)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
          Real.sqrt (2 * Real.log (T k).card) ) :
    ∫ r, T0.sup' (Finset.card_pos.mp (by omega))
        (fun j => -radCvmProcessRel p0 (cvmChainIterate target j K) ω r) ∂(radSampleMeasure n)
      ≤ 2 * Real.sqrt (2 * Real.log T0.card) +
          ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (T k).card) := by
  have hT0ne : T0.Nonempty := Finset.card_pos.mp (by omega)
  have hg := cvmChainingAnchoredBound T target T0 hT0 p0 hT02 K ω hn hmem hTne hbound
  set g : (Fin n → Bool) → ℝ :=
    fun r => T0.sup' hT0ne (fun j => radCvmProcessRel p0 (cvmChainIterate target j K) ω r)
    with hgdef
  have heq : ∀ r, T0.sup' hT0ne (fun j => -radCvmProcessRel p0 (cvmChainIterate target j K) ω r)
      = g (fun i => !(r i)) := by
    intro r
    rw [hgdef]
    apply Finset.sup'_congr hT0ne rfl
    intro j _
    rw [radCvmProcessRel_flip]
  calc ∫ r, T0.sup' hT0ne (fun j => -radCvmProcessRel p0 (cvmChainIterate target j K) ω r)
        ∂(radSampleMeasure n)
      = ∫ r, g (fun i => !(r i)) ∂(radSampleMeasure n) := by
        apply integral_congr_ae; filter_upwards with r; exact heq r
    _ = ∫ r, g r ∂(radSampleMeasure n) := radSampleMeasure_integral_flip_comp g
    _ ≤ 2 * Real.sqrt (2 * Real.log T0.card) +
          ∑ k ∈ Finset.range K, Real.sqrt ((1 / 2 : ℝ) ^ (k + 1) + 3 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) *
              Real.sqrt (2 * Real.log (T k).card) := hg
