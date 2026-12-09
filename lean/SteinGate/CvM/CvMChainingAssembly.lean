/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The finite-net chaining-sum bound

This file assembles `CvMChainingTelescope.lean`'s telescoping decomposition,
`CvMChainingLinkBound.lean`'s per-level link bound, and `CvMExplicitDyadicNets.lean`'s
explicit cardinality-bounded net into a single genuine, finite-`K` chaining bound: the
expected maximum, **over the finite reference net `dn.nets K`**, of the telescoping sum's
middle term (`CvMChainingTelescope.lean`'s `∑ₖ cvmProcessRel (proj k u) n (proj (k+1) u)`),
is at most the sum of each level's per-link Bernstein bound.

**The key design choice.** `CvMChainingLinkBound.lean`'s `cvmProcessRel_pair_max_bernstein_
radius` is already generic over an *abstract* index type with separate `base`/`target`
functions — nothing requires literal pairs `CvMIndex d × CvMIndex d`. This file exploits
that directly: fixing `ι := CvMIndex d` and `T := dn.nets K` (the *single*, fixed, finest
reference net — the same one the outer supremum ranges over), and taking `base := cvmProj
dn k`, `target := cvmProj dn (k+1)` at each level `k`, gives exactly the per-level bound
needed *without ever forming a product-typed `Finset`*. (An earlier draft of this file did
form `dn.nets k ×ˢ dn.nets (k+1)` directly and hit the same severe elaboration blow-up
`CvMChainingLinkBound.lean`'s header documents for literal pairs — this design avoids it
entirely.)

**Honest scope — what this closes and what it does not.** This is the genuinely
substantive "chaining" content: summing per-level maximal-inequality bounds across a
telescoping decomposition, over a **finite** index set (`dn.nets K`), so no measurability
concerns arise for the supremum (`Finset.sup'` is always well-defined and measurable in
`ω`, unlike `sSup`/`iSup` over the uncountable `CvMIndex d`). It does **not** extend this
to a bound over *all* of `CvMIndex d` (needed for genuine process-level tightness/weak
convergence) — that extension needs a dense-countable-subset argument establishing
measurability of the uncountable supremum first, exactly the apparatus
`SltDudley.lean`'s `denseSeqInTB`/`sup_subtype_eq_iSup_denseSeq`/
`dudley_chaining_bound_core` (∼2500 lines) provides for the classical sub-Gaussian case;
porting that apparatus to this project's local-cgf (non-sub-Gaussian) setting is a
separate, large undertaking, not attempted here. Nor does this file combine the middle-sum
bound with the level-`0` term (bounded via `CvMBernsteinRadius.lean`'s
`cvmProcessRel_max_bernstein_radius` over the finite `dn.nets 0`) and the residual term
(controlled only in `L²`, via `CvMChainingResidual.lean`, not in sup-norm) into a single
master inequality — each piece is available, but assembling all three requires a
sup-norm-vs-`L²` reconciliation (e.g. via Markov's inequality on the residual) not
attempted here either.
-/
import Mathlib
import SteinGate.CvM.CvMChainingTelescope
import SteinGate.CvM.CvMChainingLinkBound
import SteinGate.CvM.CvMExplicitDyadicNets

open SteinGate

namespace SteinGate

open MeasureTheory ProbabilityTheory Real SteinGate
open scoped Classical

/-! ## A general "sup of finite sum ≤ sum of sups" lemma -/

/-- **The sup of a finite sum of functions is at most the sum of the sups.** Standard,
proved by induction on the number of summands. -/
theorem Finset.sup'_sum_le_sum_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty) (K : ℕ)
    (f : ℕ → α → ℝ) :
    s.sup' hs (fun a => ∑ k ∈ Finset.range K, f k a) ≤
      ∑ k ∈ Finset.range K, s.sup' hs (fun a => f k a) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    apply Finset.sup'_le
    intro a ha
    rw [Finset.sum_range_succ]
    have h1 : ∑ k ∈ Finset.range K, f k a ≤ s.sup' hs (fun a => ∑ k ∈ Finset.range K, f k a) :=
      Finset.le_sup' (f := fun a => ∑ k ∈ Finset.range K, f k a) ha
    have h2 : f K a ≤ s.sup' hs (fun a => f K a) :=
      Finset.le_sup' (f := fun a => f K a) ha
    linarith [ih]

/-! ## Nonemptiness -/

theorem cvmCornerNet_nonempty {d : ℕ} (N : ℕ) (hN : 0 < N) (c : Corner d) :
    (cvmCornerNet N hN c).Nonempty := by
  unfold cvmCornerNet
  exact Finset.Nonempty.image Finset.univ_nonempty _

theorem cvmNet_nonempty {d : ℕ} (N : ℕ) (hN : 0 < N) :
    (cvmNet N hN : Finset (CvMIndex d)).Nonempty := by
  unfold cvmNet
  have hCne : (Finset.univ : Finset (Corner d)).Nonempty := Finset.univ_nonempty
  obtain ⟨c, hc⟩ := hCne
  exact Finset.Nonempty.biUnion ⟨c, hc⟩ (fun i _ => cvmCornerNet_nonempty N hN i)

theorem cvmExplicitDyadicNets_nets_nonempty {D : ℝ} (hD : 0 < D) (d k : ℕ) :
    ((cvmExplicitDyadicNets hD d).nets k).Nonempty :=
  cvmNet_nonempty (cvmDyadicNetSize D k d) (cvmDyadicNetSize_pos D k d)

/-! ## The link radius -/

/-- **The link radius at level `k`**: the maximum possible `cvmDist` between consecutive
projections, via `cvmProj_succ_dist_le`. -/
noncomputable def cvmLinkRadius (D : ℝ) (k : ℕ) : ℝ := dyadicScale D k + dyadicScale D (k + 1)

/-! ## The finite-net chaining-sum bound -/

/-- **The finite-net chaining-sum bound.** Over the finite reference net `(dn.nets K)`
(`dn := cvmExplicitDyadicNets hD d`), the expected maximum of the telescoping middle sum
(`CvMChainingTelescope.lean`'s per-`u` chaining increments, summed over levels `0,…,K-1`)
is at most the sum, over those levels, of each level's per-link Bernstein bound —
`CvMChainingLinkBound.lean`'s `cvmProcessRel_pair_max_bernstein_radius`, applied at each
level with index set `T := dn.nets K` itself, `base := cvmProj dn k`, `target :=
cvmProj dn (k+1)`. -/
theorem cvmChainingSum_bound {d : ℕ} {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (hv_pos : ∀ k < K, 0 < ((cvmExplicitDyadicNets hD d).nets K).sup'
      (cvmExplicitDyadicNets_nets_nonempty hD d K)
      (fun u => CvMCov (cvmProj (cvmExplicitDyadicNets hD d) (k + 1) u)
          (cvmProj (cvmExplicitDyadicNets hD d) (k + 1) u)
        - 2 * CvMCov (cvmProj (cvmExplicitDyadicNets hD d) (k + 1) u)
            (cvmProj (cvmExplicitDyadicNets hD d) k u)
        + CvMCov (cvmProj (cvmExplicitDyadicNets hD d) k u) (cvmProj (cvmExplicitDyadicNets hD d) k u)))
    (hcard : 2 ≤ ((cvmExplicitDyadicNets hD d).nets K).card) :
    ∫ ω, ((cvmExplicitDyadicNets hD d).nets K).sup' (cvmExplicitDyadicNets_nets_nonempty hD d K)
        (fun u => ∑ k ∈ Finset.range K,
          cvmProcessRel (cvmProj (cvmExplicitDyadicNets hD d) k u) n
            (cvmProj (cvmExplicitDyadicNets hD d) (k + 1) u) ω)
      ∂(cvmSampleMeasure d n)
      ≤ ∑ k ∈ Finset.range K,
          (2 * cvmLinkRadius D k * Real.sqrt (Real.log ((cvmExplicitDyadicNets hD d).nets K).card)
            + 4 * Real.log ((cvmExplicitDyadicNets hD d).nets K).card) := by
  set dn := cvmExplicitDyadicNets hD d with hdndef
  set netK := dn.nets K with hnetKdef
  have hnetK_ne : netK.Nonempty := cvmExplicitDyadicNets_nets_nonempty hD d K
  -- Step 1: pointwise, sup of the sum ≤ sum of the per-level sups (over netK).
  have hstep1 : ∀ ω, netK.sup' hnetK_ne
      (fun u => ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω)
      ≤ ∑ k ∈ Finset.range K, netK.sup' hnetK_ne
          (fun u => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω) :=
    fun ω => Finset.sup'_sum_le_sum_sup' netK hnetK_ne K
      (fun k u => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω)
  -- Step 2: each level's per-link Bernstein bound, applied directly with T := netK.
  have hlevelbound : ∀ k < K, ∫ ω, netK.sup' hnetK_ne
      (fun u => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω) ∂(cvmSampleMeasure d n)
      ≤ 2 * cvmLinkRadius D k * Real.sqrt (Real.log netK.card) + 4 * Real.log netK.card := by
    intro k hk
    have hr : ∀ u ∈ netK, cvmDist (cvmProj dn (k + 1) u) (cvmProj dn k u) ≤ cvmLinkRadius D k := by
      intro u _
      rw [cvmDist_comm]
      exact cvmProj_succ_dist_le dn k u
    exact cvmProcessRel_pair_max_bernstein_radius hn (cvmProj dn k) (cvmProj dn (k + 1))
      hnetK_ne hcard (hv_pos k hk) hr
  -- Step 3: integrability facts.
  have hLHSeq : (netK.sup' hnetK_ne
        (fun u ω => ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω))
      = (fun ω => netK.sup' hnetK_ne
        (fun u => ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω)) :=
    funext (fun ω => Finset.sup'_apply hnetK_ne _ ω)
  have hLHSmeas : Measurable (fun ω => netK.sup' hnetK_ne
      (fun u => ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω)) := by
    rw [← hLHSeq]
    exact Finset.measurable_sup' hnetK_ne (fun u _ => Finset.measurable_sum (Finset.range K)
      (fun k _ => cvmProcessRel_meas (cvmProj dn k u) n (cvmProj dn (k + 1) u)))
  have hLHSbdd : ∀ ω, |netK.sup' hnetK_ne
      (fun u => ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω)|
      ≤ (K : ℝ) * (2 * (n : ℝ).sqrt) := by
    intro ω
    rw [abs_le]
    set b0 := hnetK_ne.choose with hb0def
    have hb0mem : b0 ∈ netK := hnetK_ne.choose_spec
    constructor
    · have hlow : ∀ k ∈ Finset.range K, -(2 * (n:ℝ).sqrt) ≤
          cvmProcessRel (cvmProj dn k b0) n (cvmProj dn (k+1) b0) ω :=
        fun k _ => (cvmProcessRel_bounded _ n _ ω).1
      have hsum_ge : -((K:ℝ) * (2 * (n:ℝ).sqrt)) ≤
          ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k b0) n (cvmProj dn (k+1) b0) ω := by
        calc -((K:ℝ) * (2 * (n:ℝ).sqrt)) = ∑ _k ∈ Finset.range K, -(2 * (n:ℝ).sqrt) := by
              rw [Finset.sum_const, Finset.card_range]; ring
          _ ≤ ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k b0) n (cvmProj dn (k+1) b0) ω :=
              Finset.sum_le_sum hlow
      have hle_sup : ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k b0) n (cvmProj dn (k+1) b0) ω
          ≤ netK.sup' hnetK_ne
            (fun u => ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k+1) u) ω) :=
        Finset.le_sup' (f := fun u =>
          ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k+1) u) ω) hb0mem
      linarith
    · apply Finset.sup'_le
      intro u _
      have hb : ∀ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k+1) u) ω
          ≤ 2 * (n:ℝ).sqrt := fun k _ => (cvmProcessRel_bounded _ n _ ω).2
      calc ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k+1) u) ω
          ≤ ∑ _k ∈ Finset.range K, 2 * (n:ℝ).sqrt := Finset.sum_le_sum hb
        _ = (K:ℝ) * (2 * (n:ℝ).sqrt) := by rw [Finset.sum_const, Finset.card_range]; ring
  have hLHSint : Integrable (fun ω => netK.sup' hnetK_ne
      (fun u => ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω))
      (cvmSampleMeasure d n) :=
    Integrable.of_mem_Icc _ _ hLHSmeas.aemeasurable
      (Filter.Eventually.of_forall (fun ω => abs_le.mp (hLHSbdd ω)))
  have hRHSint : ∀ k, Integrable (fun ω => netK.sup' hnetK_ne
      (fun u => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω)) (cvmSampleMeasure d n) := by
    intro k
    have hRHSeq : (netK.sup' hnetK_ne (fun u ω => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k+1) u) ω))
        = (fun ω => netK.sup' hnetK_ne (fun u => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k+1) u) ω)) :=
      funext (fun ω => Finset.sup'_apply hnetK_ne _ ω)
    have hmeas : Measurable (fun ω => netK.sup' hnetK_ne
        (fun u => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k+1) u) ω)) := by
      rw [← hRHSeq]
      exact Finset.measurable_sup' hnetK_ne
        (fun u _ => cvmProcessRel_meas (cvmProj dn k u) n (cvmProj dn (k + 1) u))
    apply Integrable.of_mem_Icc (-(2 * (n:ℝ).sqrt)) (2 * (n:ℝ).sqrt) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun ω => ⟨?_, ?_⟩)
    · set u0 := hnetK_ne.choose with hu0def
      have hu0mem : u0 ∈ netK := hnetK_ne.choose_spec
      have hle_sup : cvmProcessRel (cvmProj dn k u0) n (cvmProj dn (k+1) u0) ω
          ≤ netK.sup' hnetK_ne (fun u => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k+1) u) ω) :=
        Finset.le_sup' (f := fun u => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k+1) u) ω) hu0mem
      have := (cvmProcessRel_bounded (cvmProj dn k u0) n (cvmProj dn (k+1) u0) ω).1
      linarith
    · apply Finset.sup'_le
      intro u _
      exact (cvmProcessRel_bounded (cvmProj dn k u) n (cvmProj dn (k+1) u) ω).2
  have hmono : ∫ ω, netK.sup' hnetK_ne
      (fun u => ∑ k ∈ Finset.range K, cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω)
      ∂(cvmSampleMeasure d n)
      ≤ ∫ ω, ∑ k ∈ Finset.range K, netK.sup' hnetK_ne
          (fun u => cvmProcessRel (cvmProj dn k u) n (cvmProj dn (k + 1) u) ω) ∂(cvmSampleMeasure d n) :=
    integral_mono hLHSint (integrable_finsetSum _ (fun k _ => hRHSint k)) hstep1
  refine hmono.trans ?_
  rw [integral_finsetSum _ (fun k _ => hRHSint k)]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_range] at hk
  exact hlevelbound k hk

end SteinGate
