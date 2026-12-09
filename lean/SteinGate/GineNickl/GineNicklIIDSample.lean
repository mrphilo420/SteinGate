/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Instantiating the apparatus: the genuine i.i.d. sample structure

**Continues the M4 bracket-residual chaining thread** (`GineNicklEmpiricalProcess.lean`,
`GineNicklDyadicIntervalCover.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). `GineNicklEmpiricalProcess
.lean` built the normalized process `empiricalProcess n X ν f ω := √n·((1/n)Σf(Xᵢω) − ∫f dν)` and
the oscillation-transfer lemma turning `hosc` into a proved fact, but left the sample
`X : Fin n → Ω → S` an arbitrary family of functions — nothing yet required it to be a genuine
i.i.d. draw. This file supplies that: a named bundle of the two properties that make `X` an
honest i.i.d. sample (independence, identical distribution), plus the consequences the rest of
this thread needs from them.

**What this closes.**
- `IsIIDSample` — the bundle: each coordinate `X i` is measurable, has the same law `ν`
  (`Measure.map (X i) μ = ν` for every `i` — the "identically distributed" half), and the family
  is jointly independent (`ProbabilityTheory.iIndepFun X μ` — the "independent" half). This is
  the standard textbook definition of an i.i.d. sample, stated directly against Mathlib's own
  independence/pushforward-measure vocabulary rather than a bespoke one.
- `IsIIDSample.integrable_comp` — integrability transfers along the sample: if `f` is
  `ν`-integrable, `f ∘ X i` is `μ`-integrable for every `i` (`Integrable.comp_measurable`,
  composed with the identical-law hypothesis).
- `IsIIDSample.integral_comp` — the change-of-variables identity `∫ ω, f (X i ω) ∂μ = ∫ s, f s ∂ν`
  every coordinate satisfies (`integral_map`, composed with the identical-law hypothesis).
- `IsIIDSample.integral_empiricalProcess_eq_zero` — **the genuine centering check**: given a real
  i.i.d. sample and an integrable `f`, the normalized empirical process has mean exactly `0`,
  `∫ ω, empiricalProcess n X ν f ω ∂μ = 0` — confirming the normalization
  `GineNicklEmpiricalProcess.lean` built is correctly centered (a real, checkable consequence of
  identical distribution alone — independence is not needed for this particular fact, only for
  the variance/concentration properties a fuller instantiation would need next).

**Honest scope note.** `IsIIDSample` packages what this thread needs (integrability transfer,
centering) — it does not yet derive or use higher moment/concentration facts (sub-Gaussianity of
`empiricalProcess`, needed for the source's explicit `4√n`-type constants via a
Markov/Cauchy–Schwarz step), which would need the *independence* half of the bundle, not just
identical distribution. That step, and a genuine function class `F` living inside the concrete
dyadic cover, remain the next concrete steps toward `BracketResidualHypothesis`. -/
import Mathlib
import SteinGate.GineNickl.GineNicklEmpiricalProcess

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **The genuine i.i.d. sample bundle**: `X : Fin n → Ω → S` is measurable coordinate-wise, has
common law `ν` (identically distributed), and is jointly independent — the standard definition
of an i.i.d. sample, stated against Mathlib's own independence and pushforward-measure API. -/
structure IsIIDSample {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (X : Fin n → Ω → S) (ν : Measure S) : Prop where
  measurable : ∀ i, Measurable (X i)
  identDistrib : ∀ i, Measure.map (X i) μ = ν
  indep : iIndepFun X μ

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
  {X : Fin n → Ω → S} {ν : Measure S}

/-- **Integrability transfers along the sample**: a `ν`-integrable `f` composes with any
coordinate `X i` to a `μ`-integrable function. -/
theorem IsIIDSample.integrable_comp (h : IsIIDSample μ n X ν) {f : S → ℝ} (hf : Integrable f ν)
    (i : Fin n) : Integrable (fun ω => f (X i ω)) μ := by
  have hf' : Integrable f (Measure.map (X i) μ) := (h.identDistrib i).symm ▸ hf
  exact hf'.comp_measurable (h.measurable i)

/-- **Change of variables along the sample**: every coordinate's expectation of `f ∘ X i`
matches the population expectation of `f`. -/
theorem IsIIDSample.integral_comp (h : IsIIDSample μ n X ν) {f : S → ℝ} (hf : Integrable f ν)
    (i : Fin n) : ∫ ω, f (X i ω) ∂μ = ∫ s, f s ∂ν := by
  have hf' : Integrable f (Measure.map (X i) μ) := (h.identDistrib i).symm ▸ hf
  rw [← integral_map (h.measurable i).aemeasurable hf'.aestronglyMeasurable, h.identDistrib i]

/-- **The genuine centering check**: for a real i.i.d. sample, the normalized empirical process
has mean exactly `0` — confirming `empiricalProcess` is correctly centered. Only the
identical-distribution half of `IsIIDSample` is needed here; independence isn't required for a
mean computation. -/
theorem IsIIDSample.integral_empiricalProcess_eq_zero [IsProbabilityMeasure μ]
    (h : IsIIDSample μ n X ν) (hn : 0 < n) {f : S → ℝ}
    (hf : Integrable f ν) : ∫ ω, empiricalProcess n X ν f ω ∂μ = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hintSum : Integrable (fun ω => ∑ i, f (X i ω)) μ :=
    integrable_finsetSum Finset.univ (fun i _ => h.integrable_comp hf i)
  have hsum : ∑ i : Fin n, ∫ ω, f (X i ω) ∂μ = ∑ _i : Fin n, ∫ s, f s ∂ν :=
    Finset.sum_congr rfl fun i _ => h.integral_comp hf i
  have hinner : ∫ ω, ((1 / (n : ℝ)) * ∑ i, f (X i ω) - ∫ s, f s ∂ν) ∂μ = 0 := by
    rw [integral_sub (hintSum.const_mul _) (integrable_const _), integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ => h.integrable_comp hf i), hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
      probReal_univ, one_smul]
    field_simp
    ring
  unfold empiricalProcess
  rw [integral_const_mul, hinner, mul_zero]


/-! ## The concrete product-space instance -/

/-- **The product-space i.i.d. sample**: coordinate `i` of the product `Fin n → S`. -/
noncomputable abbrev iidSample (n : ℕ) : Fin n → (Fin n → S) → S := fun i ω => ω i

/-- **The product law** on `Fin n → S`. -/
noncomputable abbrev iidMeasure (ν : Measure S) (n : ℕ) : Measure (Fin n → S) :=
  Measure.pi (fun _ : Fin n => ν)

instance iidMeasure_isProbabilityMeasure (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (iidMeasure ν n) := by
  unfold iidMeasure
  infer_instance

/-- The coordinates of the product space are independent. -/
theorem iidSample_iIndepFun (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) :
    iIndepFun (iidSample (S := S) n) (iidMeasure ν n) := by
  change iIndepFun (fun i (ω : Fin n → S) => ω i) (Measure.pi (fun _ : Fin n => ν))
  exact iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ : Fin n => id)
    (fun _ => aemeasurable_id)

/-- Each coordinate of the product space is measurable. -/
theorem iidSample_measurable (n : ℕ) (i : Fin n) :
    Measurable (iidSample (S := S) n i) :=
  measurable_pi_apply i

/-- Each coordinate has law `ν`. -/
theorem iidSample_law (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) (i : Fin n) :
    (iidMeasure ν n).map (iidSample (S := S) n i) = ν := by
  change (Measure.pi (fun _ : Fin n => ν)).map (fun ω => ω i) = ν
  simpa using (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq

/-- Any two coordinates are identically distributed. -/
theorem iidSample_identDistrib (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ)
    (i j : Fin n) :
    IdentDistrib (iidSample (S := S) n i) (iidSample (S := S) n j)
      (iidMeasure ν n) (iidMeasure ν n) :=
  ⟨(iidSample_measurable n i).aemeasurable, (iidSample_measurable n j).aemeasurable,
    (iidSample_law ν n i).trans (iidSample_law ν n j).symm⟩

/-- **The product-space instance is a genuine i.i.d. sample** in the sense of `IsIIDSample`. -/
theorem iidSample_isIIDSample (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) :
    IsIIDSample (iidMeasure ν n) n (iidSample (S := S) n) ν where
  measurable := iidSample_measurable n
  identDistrib := iidSample_law ν n
  indep := iidSample_iIndepFun ν n

/-- **The variance identity for the normalized empirical process.** On the product-space
i.i.d. sample, `Z_n(f)` has variance `∫ (f - ∫f)²`. The proof uses `variance_sum_pi` for the
independent coordinates and the mean-zero identity for the centered function. This is the
variance input the explicit Giné–Nickl constants (3.207)–(3.211) need. -/
theorem integral_empiricalProcess_sq (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ)
    (hn : 0 < n) (f : S → ℝ) (hf : MemLp f 2 ν) :
    ∫ ω, (empiricalProcess n (iidSample (S := S) n) ν f ω) ^ 2 ∂(iidMeasure ν n)
      = ∫ s, (f s - ∫ t, f t ∂ν) ^ 2 ∂ν := by
  classical
  set m : ℝ := ∫ t, f t ∂ν with hm
  set g : S → ℝ := fun s => f s - m with hg
  have hgmem : MemLp g 2 ν := hf.sub (memLp_const m)
  have hg_mean : ∫ s, g s ∂ν = 0 := by
    rw [hg, integral_sub (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf) (integrable_const m), hm]
    simp
  have h_eval : ∀ i : Fin n,
      ∫ ω : Fin n → S, g (ω i) ∂(iidMeasure ν n) = ∫ s, g s ∂ν := by
    intro i
    have hmap : (iidMeasure ν n).map (fun ω : Fin n → S => ω i) = ν :=
      iidSample_law ν n i
    have hfm : AEStronglyMeasurable g ((iidMeasure ν n).map (fun ω : Fin n → S => ω i)) := by
      rw [hmap]
      exact hgmem.aestronglyMeasurable
    calc ∫ ω : Fin n → S, g (ω i) ∂(iidMeasure ν n)
        = ∫ s, g s ∂((iidMeasure ν n).map (fun ω : Fin n → S => ω i)) :=
          (integral_map (μ := iidMeasure ν n) (φ := fun ω : Fin n → S => ω i) (f := g)
            (measurable_pi_apply i).aemeasurable hfm).symm
      _ = ∫ s, g s ∂ν := by rw [hmap]
  have hmem_eval : ∀ i : Fin n,
      MemLp (fun ω : Fin n → S => g (ω i)) 2 (iidMeasure ν n) :=
    fun i => hgmem.comp_measurePreserving (measurePreserving_eval _ i)
  have hS_mem : MemLp (fun ω : Fin n → S => ∑ i, g (ω i)) 2 (iidMeasure ν n) :=
    memLp_finsetSum Finset.univ (fun i _ => hmem_eval i)
  have hS_mean : ∫ ω : Fin n → S, ∑ i, g (ω i) ∂(iidMeasure ν n) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ => (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hmem_eval i)))]
    simp_rw [h_eval]
    simp [hg_mean]
  have hS_sq : ∫ ω : Fin n → S, (∑ i, g (ω i)) ^ 2 ∂(iidMeasure ν n)
      = variance (fun ω : Fin n → S => ∑ i, g (ω i)) (iidMeasure ν n) := by
    rw [variance_eq_sub hS_mem, hS_mean]
    simp
  have hvar_sum : variance (fun ω : Fin n → S => ∑ i, g (ω i)) (iidMeasure ν n)
      = ∑ _i : Fin n, variance g ν := by
    rw [show (fun ω : Fin n → S => ∑ i, g (ω i)) = (∑ i, fun ω => g (ω i)) by
      funext ω; simp]
    simpa [iidMeasure] using
      (variance_sum_pi (μ := fun _ : Fin n => ν) (X := fun _ : Fin n => g)
        (fun _ => hgmem))
  have hvar_g : variance g ν = ∫ s, (g s) ^ 2 ∂ν := by
    rw [variance_eq_integral hgmem.aemeasurable]
    simp [hg_mean]
  have hZ : ∀ ω : Fin n → S, empiricalProcess n (iidSample (S := S) n) ν f ω
      = (1 / Real.sqrt n) * ∑ i, g (ω i) := by
    intro ω
    unfold empiricalProcess
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hsqrt : (Real.sqrt n) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    have hsum : ∑ i, g (ω i) = ∑ i, f (ω i) - n * m := by
      rw [hg]
      simp_rw [sub_eq_add_neg]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp
    rw [Real.sq_sqrt hnR.le, hm]
  calc ∫ ω, (empiricalProcess n (iidSample (S := S) n) ν f ω) ^ 2 ∂(iidMeasure ν n)
      = ∫ ω, ((1 / Real.sqrt n) * ∑ i, g (ω i)) ^ 2 ∂(iidMeasure ν n) := by
        simp_rw [hZ]
    _ = (1 / Real.sqrt n) ^ 2 * ∫ ω, (∑ i, g (ω i)) ^ 2 ∂(iidMeasure ν n) := by
        rw [show (fun ω : Fin n → S => ((1 / Real.sqrt n) * ∑ i, g (ω i)) ^ 2)
            = fun ω => (1 / Real.sqrt n) ^ 2 * (∑ i, g (ω i)) ^ 2 by
          funext ω; ring]
        rw [integral_const_mul]
    _ = (1 / Real.sqrt n) ^ 2 * variance (fun ω : Fin n → S => ∑ i, g (ω i))
          (iidMeasure ν n) := by rw [hS_sq]
    _ = (1 / Real.sqrt n) ^ 2 * ∑ _i : Fin n, variance g ν := by rw [hvar_sum]
    _ = (1 / Real.sqrt n) ^ 2 * (n * variance g ν) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = variance g ν := by
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hsq : (1 / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
          rw [div_pow, one_pow, Real.sq_sqrt hnR.le]
        rw [hsq]
        field_simp
    _ = ∫ s, (f s - ∫ t, f t ∂ν) ^ 2 ∂ν := by
        rw [hvar_g]

/-- **The Chebyshev bound for the normalized empirical process.** The Markov step for the
explicit Giné–Nickl constants: `P(|Z_n(f)| ≥ t) ≤ (∫ (f - ∫f)²) / t²`. -/
theorem measureReal_empiricalProcess_abs_ge_le (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ)
    (hn : 0 < n) (f : S → ℝ) (hf : MemLp f 2 ν) {t : ℝ} (ht : 0 < t) :
    (iidMeasure ν n).real
        {ω : Fin n → S | t ≤ |empiricalProcess n (iidSample (S := S) n) ν f ω|}
      ≤ (∫ s, (f s - ∫ u, f u ∂ν) ^ 2 ∂ν) / t ^ 2 := by
  classical
  set X : (Fin n → S) → ℝ := fun ω => empiricalProcess n (iidSample (S := S) n) ν f ω with hX
  have hmean : ∫ ω, X ω ∂(iidMeasure ν n) = 0 := by
    rw [hX]
    exact (iidSample_isIIDSample ν n).integral_empiricalProcess_eq_zero hn
      (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf)
  have hmem_eval : ∀ i : Fin n,
      MemLp (fun ω : Fin n → S => f (ω i)) 2 (iidMeasure ν n) :=
    fun i => hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hsum_mem : MemLp (fun ω : Fin n → S => ∑ i, f (ω i)) 2 (iidMeasure ν n) :=
    memLp_finsetSum Finset.univ (fun i _ => hmem_eval i)
  have hXmem : MemLp X 2 (iidMeasure ν n) := by
    rw [hX]
    unfold empiricalProcess
    exact ((hsum_mem.const_mul (1 / (n : ℝ))).sub (memLp_const _)).const_mul _
  have hcheb := meas_ge_le_variance_div_sq hXmem ht
  have hset : {ω : Fin n → S | t ≤ |X ω - ∫ x, X x ∂(iidMeasure ν n)|}
      = {ω : Fin n → S | t ≤ |X ω|} := by
    rw [hmean]
    simp
  rw [hset] at hcheb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [ENNReal.toReal_ofReal
    (div_nonneg (variance_nonneg X (iidMeasure ν n)) (sq_nonneg t))] at hreal
  have hvarX : variance X (iidMeasure ν n)
      = ∫ s, (f s - ∫ u, f u ∂ν) ^ 2 ∂ν := by
    have h := integral_empiricalProcess_sq ν n hn f hf
    rw [variance_eq_sub hXmem, hmean]
    simpa [hX] using h
  rwa [hvarX] at hreal

/-- The empirical process of the product-space sample is the standard normalized sum. -/
theorem empiricalProcess_iidSample (ν : Measure S) (n : ℕ) (f : S → ℝ)
    (ω : Fin n → S) :
    empiricalProcess n (iidSample (S := S) n) ν f ω
      = Real.sqrt n * ((1 / (n : ℝ)) * ∑ i, f (ω i) - ∫ s, f s ∂ν) :=
  rfl

/-! ## The off-diagonal covariance identity

`integral_empiricalProcess_sq` computes the second moment `E[Z_n(f)²]`. The same proof
route, run for two functions, gives the full covariance pairing: the cross terms
`i ≠ j` factor by independence and vanish because `Z_n` is centred, leaving only the
diagonal contribution `E[(f − Pf)(g − Pg)]`. This is the finite-sample input for any
covariance-kernel identification of an empirical process. -/

/-- **The empirical covariance identity.** For the product-space i.i.d. sample,
`E[Z_n(f)·Z_n(g)] = ∫ (f − Pf)(g − Pg)`, equivalently `∫ f g − (∫ f)(∫ g)`.

Route: write `Z_n(h) = (1/√n)·Σᵢ (h(Xᵢ) − Ph)` (`hZ` below), expand the double sum
`Σᵢ Σⱼ`, and integrate term by term. The diagonal terms `i = j` give
`∫ (f − Pf)(g − Pg)` by the identical law; the off-diagonal terms factor as
`(∫ (f − Pf))·(∫ (g − Pg)) = 0` by pairwise independence (`iIndepFun.indepFun`) and
centring. -/
theorem integral_empiricalProcess_mul (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ)
    (hn : 0 < n) (f g : S → ℝ) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ ω, empiricalProcess n (iidSample (S := S) n) ν f ω
        * empiricalProcess n (iidSample (S := S) n) ν g ω ∂(iidMeasure ν n)
      = ∫ s, f s * g s ∂ν - (∫ s, f s ∂ν) * (∫ s, g s ∂ν) := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrtne : (Real.sqrt n) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
  have hsqrt : (1 / Real.sqrt n) * (1 / Real.sqrt n) = 1 / (n : ℝ) := by
    rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt hnR.le]
  set mf : ℝ := ∫ s, f s ∂ν with hmf
  set mg : ℝ := ∫ s, g s ∂ν with hmg
  set F : S → ℝ := fun s => f s - mf with hF
  set G : S → ℝ := fun s => g s - mg with hG
  have hif : Integrable f ν := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  have hig : Integrable g ν := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hg
  have hFmem : MemLp F 2 ν := hf.sub (memLp_const mf)
  have hGmem : MemLp G 2 ν := hg.sub (memLp_const mg)
  have hFmean : ∫ s, F s ∂ν = 0 := by
    rw [hF, integral_sub hif (integrable_const mf), hmf]
    simp
  have hGmean : ∫ s, G s ∂ν = 0 := by
    rw [hG, integral_sub hig (integrable_const mg), hmg]
    simp
  -- the standard normal form `Z_n(h) = (1/√n) Σ (h(Xᵢ) − Ph)`
  have hZf : ∀ ω : Fin n → S, empiricalProcess n (iidSample (S := S) n) ν f ω
      = (1 / Real.sqrt n) * ∑ i, F (ω i) := by
    intro ω
    unfold empiricalProcess
    have hsum : ∑ i, F (ω i) = ∑ i, f (ω i) - n * mf := by
      rw [hF]
      simp_rw [sub_eq_add_neg]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp
    rw [Real.sq_sqrt hnR.le, hmf]
  have hZg : ∀ ω : Fin n → S, empiricalProcess n (iidSample (S := S) n) ν g ω
      = (1 / Real.sqrt n) * ∑ i, G (ω i) := by
    intro ω
    unfold empiricalProcess
    have hsum : ∑ i, G (ω i) = ∑ i, g (ω i) - n * mg := by
      rw [hG]
      simp_rw [sub_eq_add_neg]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp
    rw [Real.sq_sqrt hnR.le, hmg]
  -- a single evaluation integral
  have heval : ∀ (h : S → ℝ), Integrable h ν → ∀ i : Fin n,
      ∫ ω : Fin n → S, h (ω i) ∂(iidMeasure ν n) = ∫ s, h s ∂ν := by
    intro h hh i
    have hmap : (iidMeasure ν n).map (fun ω : Fin n → S => ω i) = ν := iidSample_law ν n i
    have hfm : AEStronglyMeasurable h ((iidMeasure ν n).map (fun ω : Fin n → S => ω i)) := by
      rw [hmap]
      exact hh.aestronglyMeasurable
    calc ∫ ω : Fin n → S, h (ω i) ∂(iidMeasure ν n)
        = ∫ s, h s ∂((iidMeasure ν n).map (fun ω : Fin n → S => ω i)) :=
          (integral_map (μ := iidMeasure ν n) (φ := fun ω : Fin n → S => ω i) (f := h)
            (measurable_pi_apply i).aemeasurable hfm).symm
      _ = ∫ s, h s ∂ν := by rw [hmap]
  -- integrability of each summand of the double sum
  have hsummand : ∀ i j : Fin n,
      Integrable (fun ω : Fin n → S => F (ω i) * G (ω j)) (iidMeasure ν n) := by
    intro i j
    exact (hFmem.comp_measurePreserving (measurePreserving_eval _ i)).integrable_mul
      (hGmem.comp_measurePreserving (measurePreserving_eval _ j))
  -- diagonal terms
  have hdiag : ∀ i : Fin n, ∫ ω : Fin n → S, F (ω i) * G (ω i) ∂(iidMeasure ν n)
      = ∫ s, F s * G s ∂ν :=
    fun i => heval (fun s => F s * G s) (hFmem.integrable_mul hGmem) i
  -- off-diagonal terms vanish
  have hoff : ∀ i j : Fin n, i ≠ j →
      ∫ ω : Fin n → S, F (ω i) * G (ω j) ∂(iidMeasure ν n) = 0 := by
    intro i j hij
    have hlaw_i : (iidMeasure ν n).map (iidSample (S := S) n i) = ν := iidSample_law ν n i
    have hlaw_j : (iidMeasure ν n).map (iidSample (S := S) n j) = ν := iidSample_law ν n j
    have hind : IndepFun (iidSample (S := S) n i) (iidSample (S := S) n j) (iidMeasure ν n) :=
      (iidSample_iIndepFun (S := S) ν n).indepFun hij
    have hmul := hind.integral_fun_comp_mul_comp
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
      (by rw [hlaw_i]; exact hFmem.aestronglyMeasurable)
      (by rw [hlaw_j]; exact hGmem.aestronglyMeasurable)
    have hi : ∫ ω : Fin n → S, F (ω i) ∂(iidMeasure ν n) = 0 := by
      rw [heval F (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hFmem) i, hFmean]
    have hj : ∫ ω : Fin n → S, G (ω j) ∂(iidMeasure ν n) = 0 := by
      rw [heval G (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hGmem) j, hGmean]
    rw [show ∫ ω : Fin n → S, F (ω i) * G (ω j) ∂(iidMeasure ν n)
        = (∫ ω : Fin n → S, F (ω i) ∂(iidMeasure ν n))
          * (∫ ω : Fin n → S, G (ω j) ∂(iidMeasure ν n)) from hmul, hi, hj, mul_zero]
  -- pointwise collapse to a double sum
  have hpw : ∀ ω : Fin n → S,
      empiricalProcess n (iidSample (S := S) n) ν f ω
        * empiricalProcess n (iidSample (S := S) n) ν g ω
        = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, F (ω i) * G (ω j) := by
    intro ω
    rw [hZf ω, hZg ω, ← Finset.sum_mul_sum, ← hsqrt]
    ring
  -- the diagonal sum
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, ∫ ω : Fin n → S, F (ω i) * G (ω j) ∂(iidMeasure ν n)
        = ∫ s, F s * G s ∂ν := by
    intro i
    rw [Finset.sum_eq_single i]
    · exact hdiag i
    · intro j _ hji
      exact hoff i j (Ne.symm hji)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  -- the final expansion `∫ (f − mf)(g − mg) = ∫ f g − mf·mg`, via covariance
  have hFG : ∫ s, F s * G s ∂ν = ∫ s, f s * g s ∂ν - mf * mg := by
    have hcovF : cov[F, G; ν] = ∫ s, F s * G s ∂ν := by
      rw [covariance_eq_sub hFmem hGmem, hFmean, hGmean]
      simp
    have hcov : cov[F, G; ν] = cov[f, g; ν] := by
      rw [hF, hG, covariance_sub_const_left hif mf, covariance_sub_const_right hig mg]
    calc ∫ s, F s * G s ∂ν = cov[F, G; ν] := hcovF.symm
      _ = cov[f, g; ν] := hcov
      _ = ∫ s, f s * g s ∂ν - mf * mg := by
          rw [covariance_eq_sub hf hg, ← hmf, ← hmg]
          simp
  calc ∫ ω, empiricalProcess n (iidSample (S := S) n) ν f ω
        * empiricalProcess n (iidSample (S := S) n) ν g ω ∂(iidMeasure ν n)
      = ∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, F (ω i) * G (ω j)
          ∂(iidMeasure ν n) := by
        exact integral_congr_ae (ae_of_all _ hpw)
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
          ∫ ω : Fin n → S, F (ω i) * G (ω j) ∂(iidMeasure ν n) := by
        rw [integral_const_mul]
        congr 1
        rw [integral_finsetSum Finset.univ (fun i _ => ?_)]
        · exact Finset.sum_congr rfl fun i _ =>
            integral_finsetSum Finset.univ (fun j _ => hsummand i j)
        · exact (integrable_finsetSum Finset.univ (fun j _ => hsummand i j))
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∫ s, F s * G s ∂ν := by
        rw [Finset.sum_congr rfl (fun i _ => hinner i)]
    _ = (1 / (n : ℝ)) * ((n : ℝ) * ∫ s, F s * G s ∂ν) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∫ s, F s * G s ∂ν := by
        field_simp
    _ = ∫ s, f s * g s ∂ν - mf * mg := hFG
    _ = ∫ s, f s * g s ∂ν - (∫ s, f s ∂ν) * (∫ s, g s ∂ν) := by
        rw [← hmf, ← hmg]

end SteinGate
