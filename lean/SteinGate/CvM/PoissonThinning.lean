/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Poisson thinning: the CSR ↔ Poisson process bridge (`evidence_map.md`'s "B9" gap)

`preprints/11_multivariate_cvm_csr/evidence_map.md` flags the CSR↔Poisson equivalence for
`ℝ^d` as "confirmed OBSTRUCTED: mathlib has zero spatial point-process infrastructure" — and
that remains true (verified 2026-07-18: no `PointProcess`/configuration-space/random-measure
API anywhere in this mathlib pin). Building a genuine spatial point process from scratch —
random configurations on a Polish space, void-probability functionals, Campbell measures —
is a substantial undertaking with no realistic home in this project's remaining scope.

**What this file supplies instead: the actual mathematical content behind the equivalence,
at the level mathlib already supports.** Van Lieshout (2010), *Spatial Point Process
Theory*, in Gelfand, Diggle, Guttorp & Fuentes (eds.), *Handbook of Spatial Statistics*,
Chapman & Hall/CRC, ISBN 978-1-4200-7287-7, DOI 10.1201/9781420072884, Chapter 16,
pp. 263–283 — **Example 16.2** constructs the homogeneous Poisson process on a bounded
region `D` exactly as this project's own `cvmP d` (`n` iid `Uniform(D)` points) with `n`
itself replaced by an independent `Poisson(λ|D|)`-distributed count, and computes, for a
sub-region `A ⊆ D`,
$$P(N(A) = k) = \sum_{n=k}^\infty e^{-\lambda|D|}\frac{(\lambda|D|)^n}{n!}
  \binom{n}{k}\Bigl(\frac{|A|}{|D|}\Bigr)^k\Bigl(1-\frac{|A|}{|D|}\Bigr)^{n-k}
  = e^{-\lambda|A|}\frac{(\lambda|A|)^k}{k!},$$
i.e. `N(A)` is itself `Poisson(λ|A|)` — **this is exactly the classical "Poisson thinning"
identity**, and is the load-bearing computation that makes "CSR (this project's `n` iid
uniform points) restricted to a sub-region behaves like an independent Poisson process
there" a theorem rather than folklore. It needs no point-process machinery at all: only
mathlib's existing `ProbabilityTheory.poissonMeasure` and the exponential series
`NormedSpace.expSeries_div_hasSum_exp`, both already in place.

**`poisson_thinning_hasSum`/`poisson_thinning`** below prove exactly this identity — with
`μ := λ|D|` (the total rate) and `p := |A|/|D|` (the fraction of `D` occupied by `A`), the
`tsum` displayed above equals `Po(μ·p).real {k}` termwise-and-in-the-limit, matching Example
16.2's formula character-for-character (independently re-derived here via the series
manipulation `μ^n·C(n,k) = μ^k·μ^{n-k}·n!/(k!(n-k)!)`, not transcribed from the source).

**Update (2026-07-18): the independence half is now closed too, for the natural two-part
split.** `poisson_thinning_indep` proves the other sentence of Example 16.2 — "for disjoint
Borel sets `A, B ⊆ D`... `N(A)` and `N(B)` are independent" — for the case `B = D \ A` (the
two parts exhaust `D`, `p + q = 1` with `p = |A|/|D|`, `q = |B|/|D|`). Unlike the marginal
identity, this is a genuinely *simpler* proof: no `tsum`/reindexing is needed at all, since
the joint event `{K = k, N-K = l}` forces `N = k+l` exactly (a single point, not an infinite
sum over the unknown total). The fully general disjoint (not necessarily complementary)
case would need a three-category multinomial-thinning split (`p_A + p_B + p_{rest} = 1`) —
the same technique, genuinely extends, but not attempted here.

**What remains open.** The full construction of the process itself (as opposed to these two
scalar-count identities) is not attempted here — matching the proposal's own B9 pre-flight
framing: "if the equivalence requires heavier infrastructure than the rest of the paper
justifies, drop the Poisson characterization... the fallback — uniform conditional on `n` —
is the default working definition of CSR." That fallback is what `cvmP d` already implements
throughout this codebase; this file supplies the honest mathematical justification for it,
sized to what's actually achievable, rather than leaving the gap as unexamined folklore.
-/
import Mathlib
import Mathlib.Probability.Distributions.Poisson.Basic

namespace SteinGate

open MeasureTheory Real ProbabilityTheory
open scoped NNReal Nat

/-- **Poisson thinning, `HasSum` form.** For `μ, p : ℝ≥0` with `p ≤ 1` and `k : ℕ`, the
series $\sum_n P(N=n)\binom{n}{k}p^k(1-p)^{n-k}$ (the probability that a `Poisson(μ)`-many
collection of independent `p`-marked trials yields exactly `k` "successes") converges to
`Po(μ*p).real {k}` — the marginal Poisson-thinning identity, Example 16.2 of van Lieshout
(2010). Terms with `n < k` vanish automatically (`Nat.choose` is `0` there), so the sum can
range over all `n : ℕ`, not just `n ≥ k`. -/
theorem poisson_thinning_hasSum (μ p : ℝ≥0) (_hp : p ≤ 1) (k : ℕ) :
    HasSum
      (fun n => Po(μ).real {n} * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k))
      (Po(μ * p).real {k}) := by
  simp_rw [poissonMeasure_real_singleton]
  set term : ℕ → ℝ := fun n =>
    exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n ! * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
    with hterm_def
  have hzero : ∀ i, i < k → term i = 0 := by
    intro i hi
    simp only [hterm_def, Nat.choose_eq_zero_of_lt hi]
    push_cast
    ring
  have hsum_range : ∑ i ∈ Finset.range k, term i = 0 :=
    Finset.sum_eq_zero (fun i hi => hzero i (Finset.mem_range.mp hi))
  have hshift : ∀ m : ℕ, term (m + k) =
      (exp (-(μ : ℝ)) * ((μ : ℝ) * p) ^ k / k !) *
        (((μ : ℝ) * (1 - (p : ℝ))) ^ m / m !) := by
    intro m
    have hchoose_pos : (0 : ℝ) < ((m + k).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left k m)
    have hfact : ((m + k).choose k : ℝ) * (k ! : ℝ) * (m ! : ℝ) = ((m + k)! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
      have heq : m + k - k = m := by omega
      rw [heq] at h
      exact_mod_cast h
    have hmk : (m + k) - k = m := by omega
    simp only [hterm_def, hmk]
    rw [show ((m + k)! : ℝ) = ((m + k).choose k : ℝ) * (k ! : ℝ) * (m ! : ℝ) from hfact.symm]
    have hpow : (μ : ℝ) ^ (m + k) = (μ : ℝ) ^ k * (μ : ℝ) ^ m := by ring
    have hpowmul : ((μ : ℝ) * (1 - (p : ℝ))) ^ m = (μ : ℝ) ^ m * (1 - (p : ℝ)) ^ m := mul_pow _ _ m
    rw [hpow, hpowmul]
    field_simp
    ring
  have hexp0 : HasSum (fun m => ((μ : ℝ) * (1 - (p : ℝ))) ^ m / m !)
      (NormedSpace.exp ((μ : ℝ) * (1 - (p : ℝ)))) :=
    NormedSpace.expSeries_div_hasSum_exp ((μ : ℝ) * (1 - (p : ℝ)))
  have hexp : HasSum (fun m => ((μ : ℝ) * (1 - (p : ℝ))) ^ m / m !)
      (Real.exp ((μ : ℝ) * (1 - (p : ℝ)))) := by
    rwa [← Real.exp_eq_exp_ℝ] at hexp0
  have hshift_sum : HasSum (fun m => term (m + k))
      ((exp (-(μ : ℝ)) * ((μ : ℝ) * p) ^ k / k !) * Real.exp ((μ : ℝ) * (1 - (p : ℝ)))) := by
    simp_rw [hshift]
    exact hexp.mul_left (exp (-(μ : ℝ)) * ((μ : ℝ) * p) ^ k / k !)
  rw [hasSum_nat_add_iff k] at hshift_sum
  simp only [hsum_range, add_zero] at hshift_sum
  have hval : (exp (-(μ : ℝ)) * ((μ : ℝ) * p) ^ k / k !) * Real.exp ((μ : ℝ) * (1 - (p : ℝ)))
      = exp (-((μ : ℝ) * p)) * ((μ : ℝ) * p) ^ k / k ! := by
    have hexp_mul : exp (-(μ : ℝ)) * Real.exp ((μ : ℝ) * (1 - (p : ℝ)))
        = exp (-((μ : ℝ) * p)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc exp (-(μ : ℝ)) * ((μ : ℝ) * p) ^ k / k ! * Real.exp ((μ : ℝ) * (1 - (p : ℝ)))
        = (exp (-(μ : ℝ)) * Real.exp ((μ : ℝ) * (1 - (p : ℝ)))) * ((μ : ℝ) * p) ^ k / k ! := by
          ring
      _ = exp (-((μ : ℝ) * p)) * ((μ : ℝ) * p) ^ k / k ! := by rw [hexp_mul]
  rw [hval] at hshift_sum
  have hmulcoe : ((μ * p : ℝ≥0) : ℝ) = (μ : ℝ) * (p : ℝ) := by push_cast; ring
  rw [hmulcoe]
  exact hshift_sum

/-- **Poisson thinning, `tsum` form.** The same identity restated with `tsum`, matching
Example 16.2's displayed equation directly. -/
theorem poisson_thinning (μ p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    ∑' n : ℕ, Po(μ).real {n} * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
      = Po(μ * p).real {k} :=
  (poisson_thinning_hasSum μ p hp k).tsum_eq

/-! ## The independence half: `N(A)` and `N(B) = N(D∖A)` are independent -/

/-- **Poisson thinning, independence form.** For `μ, p, q : ℝ≥0` with `p + q = 1` (the two
"thinning categories" exhaust the total, matching a disjoint split `A, B = D∖A` of `D`) and
`k, l : ℕ`, the joint probability `P(N = k+l,\, K = k)` — where, conditional on `N = n`,
`K` is `Binomial(n, p)` — factors exactly as `P(K=k)·P(N-K=l)`, i.e. `N(A) := K` and
`N(B) := N-K` are independent, each Poisson-distributed with the thinned rates `μp`, `μq`.
This is Example 16.2's second sentence, for the natural two-part split `B = D∖A`. -/
theorem poisson_thinning_indep (μ p q : ℝ≥0) (hpq : p + q = 1) (k l : ℕ) :
    Po(μ).real {k + l} * ((k + l).choose k : ℝ) * (p : ℝ) ^ k * (q : ℝ) ^ l
      = Po(μ * p).real {k} * Po(μ * q).real {l} := by
  simp_rw [poissonMeasure_real_singleton]
  have hchoose_pos : (0 : ℝ) < ((k + l).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right k l)
  have hfact : ((k + l).choose k : ℝ) * (k ! : ℝ) * (l ! : ℝ) = ((k + l)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    have heq : k + l - k = l := by omega
    rw [heq] at h
    exact_mod_cast h
  have hpow : (μ : ℝ) ^ (k + l) = (μ : ℝ) ^ k * (μ : ℝ) ^ l := by ring
  have hmulcoe_p : ((μ * p : ℝ≥0) : ℝ) = (μ : ℝ) * (p : ℝ) := by push_cast; ring
  have hmulcoe_q : ((μ * q : ℝ≥0) : ℝ) = (μ : ℝ) * (q : ℝ) := by push_cast; ring
  rw [hmulcoe_p, hmulcoe_q]
  have hexp_split : exp (-(μ : ℝ)) = exp (-((μ : ℝ) * p)) * exp (-((μ : ℝ) * q)) := by
    rw [← Real.exp_add]
    congr 1
    have : (p : ℝ) + (q : ℝ) = 1 := by exact_mod_cast hpq
    nlinarith
  rw [show ((k + l)! : ℝ) = ((k + l).choose k : ℝ) * (k ! : ℝ) * (l ! : ℝ) from hfact.symm, hpow,
    hexp_split]
  field_simp
  ring

/-! ## The fully general disjoint case: three-category multinomial thinning -/

/-- **Poisson thinning, general trinomial-independence form.** For `μ, p, q, r : ℝ≥0` with
`p + q + r = 1` (three categories: `A`, `B`, and the unmarked "rest" `D∖(A∪B)`, `A, B ⊆ D`
disjoint but not necessarily covering `D`) and `k, l : ℕ`, marginalizing the unknown "rest"
count `m` over all `m : ℕ` — `Σ_m P(N=k+l+m)·C(k+l+m,k)·C(l+m,l)·p^k q^l r^m`, the
multinomial-coefficient decomposition `C(n,k)·C(n-k,l) = n!/(k!l!m!)` at `n=k+l+m` — gives
exactly `P(K=k)·P(L=l)`, closing the fully general disjoint (not necessarily complementary)
case of Example 16.2 flagged as open by `poisson_thinning_indep`. Unlike that theorem, this
one genuinely needs a `tsum` again (marginalizing the "rest" category), combining V1/V2's
reindexing-free structure (no shift needed here: every `m : ℕ` is already a valid term, no
`n < k+l` vanishing case to discard) with V3's factorization technique. -/
theorem poisson_thinning_indep_general (μ p q r : ℝ≥0) (hpqr : p + q + r = 1) (k l : ℕ) :
    HasSum
      (fun m => Po(μ).real {k + l + m} * ((k + l + m).choose k : ℝ) * ((l + m).choose l : ℝ) *
        (p : ℝ) ^ k * (q : ℝ) ^ l * (r : ℝ) ^ m)
      (Po(μ * p).real {k} * Po(μ * q).real {l}) := by
  have hterm_eq : ∀ m : ℕ,
      Po(μ).real {k + l + m} *
          ((k + l + m).choose k : ℝ) * ((l + m).choose l : ℝ) *
          (p : ℝ) ^ k * (q : ℝ) ^ l * (r : ℝ) ^ m
        = (exp (-(μ : ℝ)) * ((μ : ℝ) * p) ^ k / k ! * ((μ : ℝ) * q) ^ l / l !) *
          (((μ : ℝ) * r) ^ m / m !) := by
    intro m
    rw [poissonMeasure_real_singleton]
    have hle1 : k ≤ k + l + m := by omega
    have hle2 : l ≤ l + m := by omega
    have hfact1 : ((k + l + m).choose k : ℝ) * (k ! : ℝ) * ((l + m)! : ℝ)
        = ((k + l + m)! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hle1
      have heq : k + l + m - k = l + m := by omega
      rw [heq] at h
      exact_mod_cast h
    have hfact2 : ((l + m).choose l : ℝ) * (l ! : ℝ) * (m ! : ℝ) = ((l + m)! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hle2
      have heq : l + m - l = m := by omega
      rw [heq] at h
      exact_mod_cast h
    have hpow : (μ : ℝ) ^ (k + l + m) = (μ : ℝ) ^ k * (μ : ℝ) ^ l * (μ : ℝ) ^ m := by ring
    rw [hpow,
      show ((k + l + m)! : ℝ) = ((k + l + m).choose k : ℝ) * (k ! : ℝ) * ((l + m)! : ℝ)
        from hfact1.symm,
      show ((l + m)! : ℝ) = ((l + m).choose l : ℝ) * (l ! : ℝ) * (m ! : ℝ) from hfact2.symm]
    have hkl_pos : (0 : ℝ) < ((k + l + m).choose k : ℝ) := mod_cast Nat.choose_pos hle1
    have hl_pos : (0 : ℝ) < ((l + m).choose l : ℝ) := mod_cast Nat.choose_pos hle2
    field_simp
    ring
  simp_rw [hterm_eq]
  have hexp0 : HasSum (fun m => ((μ : ℝ) * (r : ℝ)) ^ m / m !) (NormedSpace.exp ((μ : ℝ) * r)) :=
    NormedSpace.expSeries_div_hasSum_exp ((μ : ℝ) * (r : ℝ))
  have hexp : HasSum (fun m => ((μ : ℝ) * (r : ℝ)) ^ m / m !) (Real.exp ((μ : ℝ) * r)) := by
    rwa [← Real.exp_eq_exp_ℝ] at hexp0
  have hsum := hexp.mul_left
    (exp (-(μ : ℝ)) * ((μ : ℝ) * p) ^ k / k ! * ((μ : ℝ) * q) ^ l / l !)
  have hval :
      (exp (-(μ : ℝ)) * ((μ : ℝ) * p) ^ k / k ! * ((μ : ℝ) * q) ^ l / l !) *
        Real.exp ((μ : ℝ) * r)
        = Po(μ * p).real {k} * Po(μ * q).real {l} := by
    simp_rw [poissonMeasure_real_singleton]
    have hmulcoe_p : ((μ * p : ℝ≥0) : ℝ) = (μ : ℝ) * (p : ℝ) := by push_cast; ring
    have hmulcoe_q : ((μ * q : ℝ≥0) : ℝ) = (μ : ℝ) * (q : ℝ) := by push_cast; ring
    rw [hmulcoe_p, hmulcoe_q]
    have hexp_split : exp (-(μ : ℝ)) * Real.exp ((μ : ℝ) * r)
        = exp (-((μ : ℝ) * p)) * exp (-((μ : ℝ) * q)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have : (p : ℝ) + (q : ℝ) + (r : ℝ) = 1 := by exact_mod_cast hpqr
      nlinarith
    calc exp (-(μ : ℝ)) * ((μ : ℝ) * p) ^ k / k ! * ((μ : ℝ) * q) ^ l / l ! *
          Real.exp ((μ : ℝ) * r)
        = (exp (-(μ : ℝ)) * Real.exp ((μ : ℝ) * r)) * ((μ : ℝ) * p) ^ k / k ! *
            ((μ : ℝ) * q) ^ l / l ! := by ring
      _ = (exp (-((μ : ℝ) * p)) * exp (-((μ : ℝ) * q))) * ((μ : ℝ) * p) ^ k / k ! *
            ((μ : ℝ) * q) ^ l / l ! := by rw [hexp_split]
      _ = (exp (-((μ : ℝ) * p)) * ((μ : ℝ) * p) ^ k / k !) *
            (exp (-((μ : ℝ) * q)) * ((μ : ℝ) * q) ^ l / l !) := by ring
  rw [← hval]
  exact hsum

end SteinGate
