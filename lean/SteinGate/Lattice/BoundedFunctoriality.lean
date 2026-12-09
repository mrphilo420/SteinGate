/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M3a (CORE-3, SB-H7): Bounded Finite-Range Functoriality for the Spatial Blocking CLT

**Main result.** *A bounded finite-range transform of an α-mixing lattice field inherits
the spatial blocking CLT verbatim, with the mixing rate shifted from $\varphi$ to
$\varphi'(k) = \varphi(k - 2r)$ (range-$r$ functionals are *more* dependent at
separation $k$).*

This is the bounded half of CORE-3 (SB-H7, T1): a one-page lemma that re-frames the
spatial CvM test, Moran's $I$, variogram/Geary, lattice KDE, and finite-range
$M$-estimators as one corollary. The unbounded half (SB-H8, truncation-CLT mechanism) and
the vector-valued half (Tone 2010) are documented in a closing block with full citations
but no formalization claim — closing them requires machinery not in this codebase.

**Keystones.**
- `distInf_balls_le` / `distInf_balls_ge` — the range-$r$ geometric shift.
- `fatten_sep` — separation survives $r$-fattening, shrunk by $2r$.
- `alphaMixCoef_mono_left_general` / `alphaMixCoef_mono_right_general` — $\alpha$-mixing monotonicity.
- `fieldSigma_Y_mixing_transfer` — the σ-algebra + geometry + mixing assembly.
- `bounded_transfer` / `centering_transfer` / `rate_shift_summable` — the analytic side.
- `bounded_finite_range_clt` — the unifying theorem.
- `bounded_finite_range_clt_at_r_zero` — sanity check at $r = 0$.

**Reference.** The unbounded extension below (SB-H8) uses a generic truncation/3ε
characteristic-function mechanism (`lean/SteinGate/MassartDudley/RomanoWolf.lean`) — see that
file's attribution note: an earlier revision of this comment mis-cited J. P. Romano & M.
Wolf's 2000 $m$-dependent-CLT paper (as "1997, unpublished, Theorem 2.1 / Example 3.3");
that paper's actual Theorem 2.1 (a concrete CLT for $m$-dependent triangular arrays) and
Example 3.3 (moving-blocks bootstrap) are not what is formalized here. M. Tone (2010) on
the vector-valued extension; Lebowitz, Pittel, Ruelle, Speer (2016) on the Lee–Yang zero
alternative.
-/
import Mathlib
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.Mixing

namespace SteinGate

open MeasureTheory
open Set
open Finset
open Filter
open Topology
open Real
open SteinGate

/-! ## § Geometric helpers (the range-r shift) -/

/--
**Range-$r$ separation upper bound (geometric helper).** *If $b \in \mathrm{box}(a, r)$
and $d \in \mathrm{box}(c, r)$, then
$\mathrm{dist}_\infty(b, d) \le \mathrm{dist}_\infty(a, c) + 2r$.* Sketch: the
$\ell^\infty$ triangle inequality applied to $(b, a, d)$ and $(a, c, d)$, plus the box
bounds $\mathrm{dist}_\infty(a, b), \mathrm{dist}_\infty(c, d) \le r$.
-/
lemma distInf_balls_le (a c : ℤ × ℤ) (r : ℕ) (b d : ℤ × ℤ)
    (hb : b ∈ box a r) (hd : d ∈ box c r) :
    distInf b d ≤ distInf a c + 2 * r := by
  have hab : distInf a b ≤ r := mem_box.mp hb
  have hcd : distInf c d ≤ r := mem_box.mp hd
  have hsym : distInf c a = distInf a c := by
    unfold distInf
    congr 1 <;> omega
  calc distInf b d
      ≤ distInf b a + distInf a d := distInf_triangle b a d
    _ = distInf a b + distInf a d := by
        unfold distInf
        congr 1
        omega
    _ ≤ distInf a b + (distInf a c + distInf c d) := by
        linarith [distInf_triangle a c d]
    _ = distInf a c + (distInf a b + distInf c d) := by ring
    _ ≤ distInf a c + (r + r) := by linarith
    _ = distInf a c + 2 * r := by ring

/--
**Range-$r$ separation lower bound (geometric helper).** *If
$\mathrm{dist}_\infty(a, c) > k + 2r$, then for all $b \in \mathrm{box}(a, r)$,
$d \in \mathrm{box}(c, r)$ one has $k < \mathrm{dist}_\infty(b, d)$.* Sketch: two
triangle-inequality applications give
$\mathrm{dist}_\infty(a, c) \le 2r + \mathrm{dist}_\infty(b, d)$, hence the claim.
-/
lemma distInf_balls_ge (a c : ℤ × ℤ) (r k : ℕ) (b d : ℤ × ℤ)
    (hb : b ∈ box a r) (hd : d ∈ box c r)
    (hk : distInf a c > k + 2 * r) : k < distInf b d := by
  have h2 : distInf a b ≤ r := mem_box.mp hb
  have h3 : distInf c d ≤ r := mem_box.mp hd
  -- From triangle inequality on (a, b, d): distInf a d ≤ distInf a b + distInf b d
  have h4 : distInf a d ≤ distInf a b + distInf b d := distInf_triangle a b d
  -- From triangle on (a, d, c): distInf a c ≤ distInf a d + distInf d c
  have h5 : distInf a c ≤ distInf a d + distInf d c := distInf_triangle a d c
  -- Combine: distInf a c ≤ distInf a b + distInf b d + distInf d c
  --         ≤ r + distInf b d + r = 2r + distInf b d
  -- i.e. distInf b d ≥ distInf a c − 2r
  have h6 : distInf a c ≤ 2 * r + distInf b d := by
    calc distInf a c ≤ distInf a d + distInf d c := h5
      _ ≤ (distInf a b + distInf b d) + distInf d c := by linarith [h4]
      _ ≤ (r + distInf b d) + r := by linarith [h2, distInf_symm c d]
      _ = 2 * r + distInf b d := by ring
  linarith

/-! ## § σ-algebra / separation transfer (the heart of SB-H7) -/

/--
**$\alpha$-mixing monotonicity in the left slot.** *For measurable spaces
$m_A \le m_{A'}$ (so every $m_A$-event is an $m_{A'}$-event),
$\alpha_{\mu}(m_A, m_B) \le \alpha_{\mu}(m_{A'}, m_B)$.* The $\mathrm{csSup}$ over
indicator covariates is taken over a *smaller* index set when $m_A$ shrinks, hence
cannot exceed the larger $\mathrm{csSup}$.
-/
lemma alphaMixCoef_mono_left_general {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (mA mA' mB : MeasurableSpace Ω) (h : mA ≤ mA') :
    @alphaMixCoef Ω m0 μ mA mB ≤ @alphaMixCoef Ω m0 μ mA' mB := by
  unfold alphaMixCoef
  apply csSup_le_csSup
  · -- the larger σ-algebra's event set is bounded above by 1
    refine ⟨1, ?_⟩
    rintro x ⟨A, B, _, _, rfl⟩
    exact @abs_indicatorCov_le_one Ω m0 μ ‹_› A B
  · -- the smaller σ-algebra's event set is nonempty (∅, ∅)
    exact ⟨_, ∅, ∅, @MeasurableSet.empty Ω mA, @MeasurableSet.empty Ω mB, rfl⟩
  · -- every `mA`-event is an `mA'`-event, so the index set only grows
    rintro x ⟨A, B, hA, hB, rfl⟩
    exact ⟨A, B, h A hA, hB, rfl⟩

/--
**$\alpha$-mixing monotonicity in the right slot.** *Symmetric to
`alphaMixCoef_mono_left_general`: $m_B \le m_{B'}$ implies
$\alpha_{\mu}(m_A, m_B) \le \alpha_{\mu}(m_A, m_{B'})$.* Same argument by
$\mathrm{csSup}$ monotonicity.
-/
lemma alphaMixCoef_mono_right_general {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (mA mB mB' : MeasurableSpace Ω) (h : mB ≤ mB') :
    @alphaMixCoef Ω m0 μ mA mB ≤ @alphaMixCoef Ω m0 μ mA mB' := by
  unfold alphaMixCoef
  apply csSup_le_csSup
  · refine ⟨1, ?_⟩
    rintro x ⟨A, B, _, _, rfl⟩
    exact @abs_indicatorCov_le_one Ω m0 μ ‹_› A B
  · exact ⟨_, ∅, ∅, @MeasurableSet.empty Ω mA, @MeasurableSet.empty Ω mB, rfl⟩
  · rintro x ⟨A, B, hA, hB, rfl⟩
    exact ⟨A, B, hA, h B hB, rfl⟩

/--
**$r$-fattening of a site set.** *The $r$-fattening
$\mathrm{fatten}(P, r) := \{b : \exists\, a \in P,\, \mathrm{dist}_\infty(a, b) \le r\}$
is the union $\bigcup_{a \in P} \mathrm{box}(a, r)$ — every site within
$\ell^\infty$-distance $r$ of some site of $P$.* Used as the $\sigma$-algebra side of
the finite-range transfer: $Y$ restricted to $P$ is measurable over $X$ restricted to
$\mathrm{fatten}(P, r)$.
-/
def fatten (P : Set (ℤ × ℤ)) (r : ℕ) : Set (ℤ × ℤ) :=
  {b | ∃ a ∈ P, distInf a b ≤ r}

/--
**Box contained in fattening.** *If $a \in P$, then
$\mathrm{box}(a, r) \subseteq \mathrm{fatten}(P, r)$.* Direct from the definition: any
$b \in \mathrm{box}(a, r)$ witnesses $\mathrm{fatten}(P, r)$ via the same $a$.
-/
lemma box_subset_fatten {P : Set (ℤ × ℤ)} {a : ℤ × ℤ} (ha : a ∈ P) (r : ℕ) :
    (↑(box a r) : Set (ℤ × ℤ)) ⊆ fatten P r := by
  intro b hb
  rw [Finset.mem_coe] at hb
  exact ⟨a, ha, mem_box.mp hb⟩

/--
**Separation survives fattening, shrunk by $2r$.** *If $P, Q$ are $k$-separated (i.e.
$\mathrm{dist}_\infty(p, q) \ge k$ for all $p \in P, q \in Q$), then $\mathrm{fatten}(P, r)$
and $\mathrm{fatten}(Q, r)$ are $(k - 2r)$-separated.* Sketch:
$\mathrm{dist}_\infty(a, c) \le \mathrm{dist}_\infty(a, p) + \mathrm{dist}_\infty(p, q) +
\mathrm{dist}_\infty(q, c) \le 2r + \mathrm{dist}_\infty(p, q)$, so
$\mathrm{dist}_\infty(p, q) \ge k - 2r$. This is the geometric heart of the range-$r$
rate shift $\varphi(k) \to \varphi(k - 2r)$.
-/
lemma fatten_sep {P Q : Set (ℤ × ℤ)} {r k : ℕ}
    (hsep : ∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) :
    ∀ p ∈ fatten P r, ∀ q ∈ fatten Q r, k - 2 * r ≤ distInf p q := by
  rintro p ⟨a, ha, hap⟩ q ⟨c, hc, hcq⟩
  have hac := hsep a ha c hc
  have ht1 := distInf_triangle a p c
  have ht2 := distInf_triangle p q c
  have hsym : distInf q c = distInf c q := distInf_symm q c
  omega

/-! ## § σ-algebra / separation transfer (the heart of SB-H7)

The whole transfer rests on a single honest interface hypothesis,

  `hYloc : ∀ a, comap (Y a) ≤ fieldSigma X ↑(box a r)`,

which says exactly that `Y_a` is a *measurable finite-range functional* of
`X`: it is `σ(X_b : b ∈ box a r)`-measurable.  Every concrete bounded
finite-range `g` (a polynomial, an indicator, a kernel, …) satisfies this; we
take it as the interface so the result is dimension-clean and reusable, rather
than re-deriving product-space measurability for an abstract `g`.  From
`hYloc` everything else — `Y` measurable, `Y` field-mixing with the shifted
rate — is *genuinely derived* below. -/

/--
**$\sigma$-algebra transfer (the heart of SB-H7).** *Under the finite-range interface
$h_{\mathrm{Yloc}}: \mathrm{comap}(Y_a) \le \sigma(X_{\mathrm{box}(a, r)})$ for all $a$,
the $Y$-field $\sigma$-algebra over $P$ is contained in the $X$-field $\sigma$-algebra
over $\mathrm{fatten}(P, r)$: $\sigma(Y_P) \le \sigma(X_{\mathrm{fatten}(P, r)})$.* This
is a pointwise $\mathrm{comap}$ bound, then a `fieldSigma_mono` bound, then an
$\mathrm{iSup}_2$ of the per-site bounds.
-/
lemma fieldSigma_Y_le_fatten
    {Ω : Type*}
    (X Y : (ℤ × ℤ) → Ω → ℝ) (r : ℕ)
    (hYloc : ∀ a, MeasurableSpace.comap (Y a) inferInstance ≤ fieldSigma X ↑(box a r))
    (P : Set (ℤ × ℤ)) :
    fieldSigma Y P ≤ fieldSigma X (fatten P r) := by
  refine iSup₂_le fun a ha => ?_
  exact le_trans (hYloc a) (fieldSigma_mono X (box_subset_fatten ha r))

/--
**The $\alpha$-mixing transfer (heart of SB-H7), field form.** *Under the finite-range
interface $h_{\mathrm{Yloc}}$, the $Y$ field is $\alpha$-mixing with the shifted rate
$\varphi(k - 2r)$.* That is, for $k$-separated $P, Q$:
$\alpha(\sigma(Y_P), \sigma(Y_Q)) \le \varphi(k - 2r)$. Sketch: `fieldSigma_Y_le_fatten`
(σ-algebra) + `alphaMixCoef_mono_*` (monotonicity) + `fatten_sep` (geometry) + the
underlying `hmix_X` bound, composed in a `calc` chain.
-/
theorem fieldSigma_Y_mixing_transfer
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X Y : (ℤ × ℤ) → Ω → ℝ) (r : ℕ)
    (hYloc : ∀ a, MeasurableSpace.comap (Y a) inferInstance ≤ fieldSigma X ↑(box a r))
    {φ : ℕ → ℝ}
    (hmix_X : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (k : ℕ) (P Q : Set (ℤ × ℤ))
    (hsep : ∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) :
    @alphaMixCoef Ω m0 μ (fieldSigma Y P) (fieldSigma Y Q) ≤ φ (k - 2 * r) := by
  calc @alphaMixCoef Ω m0 μ (fieldSigma Y P) (fieldSigma Y Q)
      ≤ @alphaMixCoef Ω m0 μ (fieldSigma X (fatten P r)) (fieldSigma Y Q) :=
        alphaMixCoef_mono_left_general _ _ _ (fieldSigma_Y_le_fatten X Y r hYloc P)
    _ ≤ @alphaMixCoef Ω m0 μ (fieldSigma X (fatten P r)) (fieldSigma X (fatten Q r)) :=
        alphaMixCoef_mono_right_general _ _ _ (fieldSigma_Y_le_fatten X Y r hYloc Q)
    _ ≤ φ (k - 2 * r) :=
        hmix_X (k - 2 * r) (fatten P r) (fatten Q r) (fatten_sep hsep)


/-! ## § Boundedness + centering + rate shift -/

/--
**Boundedness transfer.** *The centered finite-range functional
$Y_a := g(X_{a+\cdot}) - \mathbb{E}[g(X_{a+\cdot})]$ is bounded by $2 C_g$ when $g$ is
bounded by $C_g$.* Sketch:
$|Y_a| \le |g(X_{a+\cdot})| + |\mathbb{E}[g(X_{a+\cdot})]| \le C_g + C_g = 2 C_g$ by
Jensen.
-/
theorem bounded_transfer
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (g : ((ℤ × ℤ) → ℝ) → ℝ)
    (hg_bounded : ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ f, |g f| ≤ C_g)
    (Y : (ℤ × ℤ) → Ω → ℝ)
    (hY_def : ∀ a ω, Y a ω = g (fun b => X (a + b) ω) - ∫ ω', g (fun b => X (a + b) ω') ∂μ) :
    ∃ C_Y : ℝ, 0 ≤ C_Y ∧ ∀ a ω, |Y a ω| ≤ C_Y := by
  obtain ⟨C_g, hC_g0, hg_bd⟩ := hg_bounded
  refine ⟨2 * C_g, by positivity, fun a ω => ?_⟩
  rw [hY_def a ω]
  -- `|g(X) − ∫ g(X)| ≤ |g(X)| + |∫ g(X)| ≤ C_g + C_g`, the second via Jensen.
  have h2 : |∫ ω', g (fun b => X (a + b) ω') ∂μ| ≤ C_g := by
    calc |∫ ω', g (fun b => X (a + b) ω') ∂μ|
        ≤ ∫ ω', |g (fun b => X (a + b) ω')| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω', C_g ∂μ :=
          integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (.of_forall fun ω' => hg_bd _)
      _ = C_g := by simp
  calc |g (fun b => X (a + b) ω) - ∫ ω', g (fun b => X (a + b) ω') ∂μ|
      ≤ |g (fun b => X (a + b) ω)| + |∫ ω', g (fun b => X (a + b) ω') ∂μ| := abs_sub _ _
    _ ≤ C_g + C_g := add_le_add (hg_bd _) h2
    _ = 2 * C_g := by ring

/--
**Centering transfer.** *The centered
$Y_a := g(X_{a+\cdot}) - \mathbb{E}[g(X_{a+\cdot})]$ is mean-zero: $\mathbb{E}[Y_a] = 0$
for every $a$.* Sketch: whether $g(X_{a+\cdot})$ is integrable or not,
$\int (h - \int h) = 0$ (in the non-integrable case both $\int h$ and
$\int (h - \int h)$ are junk values that cancel to $0$).
-/
theorem centering_transfer
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (g : ((ℤ × ℤ) → ℝ) → ℝ)
    (Y : (ℤ × ℤ) → Ω → ℝ)
    (hY_def : ∀ a ω, Y a ω = g (fun b => X (a + b) ω) - ∫ ω', g (fun b => X (a + b) ω') ∂μ) :
    ∀ a, ∫ ω, Y a ω ∂μ = 0 := by
  intro a
  -- `Y a = h − ∫h`, a constant shift of `h := g(X_{a+·})`.  Whether or not
  -- `h` is integrable, `∫(h − ∫h) = 0`: if integrable it is `∫h − ∫h`; if not,
  -- `∫h = 0` (junk value) so the centering constant is `0` and `∫(h − 0) = ∫h = 0`.
  have hYa : (fun ω => Y a ω)
      = fun ω => g (fun b => X (a + b) ω) - ∫ ω', g (fun b => X (a + b) ω') ∂μ :=
    funext (hY_def a)
  rw [hYa]
  by_cases hint : Integrable (fun ω => g (fun b => X (a + b) ω)) μ
  · rw [integral_sub hint (integrable_const _)]
    simp
  · rw [integral_undef hint]
    simp only [sub_zero]
    exact integral_undef hint

/--
**Shifted rate is summable.** *If $\sum_k k \varphi(k) < \infty$ and $\varphi \ge 0$,
then for any $r \in \mathbb{N}$, $\sum_k k \cdot \varphi(k - 2r) < \infty$.* A range-$r$
functional only *increases* dependence at a given separation (the underlying supports
are $2r$ closer), so the correct $Y$-rate is $\varphi(k - 2r) \ge \varphi(k)$, not
$\varphi(k + 2r)$ — a range-$r$ functional of an $\tilde m$-dependent field is
$(\tilde m + 2r)$-dependent (standard fact about range-$r$ functionals of $m$-dependent
sequences; see `RomanoWolf.lean`'s attribution note on this file's earlier, incorrect
citation of this fact to a specific Romano–Wolf theorem). Sketch: reindex $j = k - 2r$
to get $\sum_j (j + 2r) \varphi(j) = \sum j \varphi(j) + 2r \sum \varphi(j) < \infty$,
exactly `SteinGate.summable_shift_mul`.
-/
theorem rate_shift_summable
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    (r : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) * (φ (k - 2 * r)))) :=
  summable_shift_mul hφ0 hφsum r


/-! ## § Unifying theorem (CORE-3, SB-H7)

This is the load-bearing statement: a bounded finite-range transform of an
α-mixing lattice field inherits the `tendsto_gaussian_of_lattice_mixing`
CLT verbatim, with the same block sequence, field sequence, and variance —
only the mixing rate shifts to `φ'(k) = φ(k − 2r)` (a range-`r` functional is
*more* dependent at separation `k`; see `rate_shift_summable`). -/

/--
**Bounded finite-range functoriality (CORE-3, SB-H7).** *Let
$X : \mathbb{Z}^2 \to \Omega \to \mathbb{R}$ be measurable and $\alpha$-mixing with rate
$\varphi$, $g$ bounded, and
$Y_a := g(X_{a+\cdot}) - \mathbb{E}[g(X_{a+\cdot})]$ (deterministic centering). If every
$Y_a$ is a measurable finite-range functional of $X$ via $h_{\mathrm{Yloc}}$ —
$\mathrm{comap}(Y_a) \le \sigma(X_{\mathrm{box}(a, r)})$, satisfied by every concrete
bounded finite-range $g$ — then $Y$ satisfies all the
$\texttt{tendsto\_gaussian\_of\_lattice\_mixing}$ hypotheses with the same block
sequence $m$, field sequence $F$, and variance, and the shifted rate
$\varphi'(k) = \varphi(k - 2r)$.* Consequently the normalized partial sums
$\sum_{a \in F_n} Y_a / \sigma_n$ converge in distribution to $\mathcal{N}(0, 1)$.
Notably, $X$ need *not* be bounded or centered — only measurable and mixing; $Y$'s
boundedness and centering come from $g$ and the construction. **The CvM test, Moran's
$I$, variogram/Geary, and finite-range $M$-estimators are all corollaries** — specific
choices of $g$ with $r \in \{0, 1, 2\}$. Sketch: $Y$ inherits every lattice-CLT
hypothesis at the shifted rate by `bounded_transfer`, the measurable-`comap` route via
`hYloc`, `centering_transfer`, `fieldSigma_Y_mixing_transfer`, and
`rate_shift_summable`; transport via `tendsto_gaussian_of_lattice_mixing`.
-/
theorem bounded_finite_range_clt
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a))
    (r : ℕ) (g : ((ℤ × ℤ) → ℝ) → ℝ)
    (hg_bounded : ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ f, |g f| ≤ C_g)
    (Y : (ℤ × ℤ) → Ω → ℝ)
    (hY_def : ∀ a ω, Y a ω = g (fun b => X (a + b) ω) - ∫ ω', g (fun b => X (a + b) ω') ∂μ)
    (hYloc : ∀ a, MeasurableSpace.comap (Y a) inferInstance ≤ fieldSigma X ↑(box a r))
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    (hmix_X : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : ℕ → Finset (ℤ × ℤ)) (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, Y a ω) ^ 2 ∂μ = σ n ^ 2)
    (m : ℕ → ℕ)
    (hr3 : Tendsto (fun n => ((F n).card : ℝ) * φ (m n + 1 - 2 * r) / σ n)
      atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 3)
      atTop (𝓝 0))
    (hr1a : Tendsto (fun n => ((F n).card : ℝ) * tailT (fun k => φ (k - 2 * r)) (m n) / σ n ^ 2)
      atTop (𝓝 0))
    (hr1b : Tendsto (fun n => ((F n).card : ℝ)
        * ((2 * m n + 1) ^ 2 / σ n ^ 2) ^ 2
        * (2 * (6 * m n + 3) ^ 2 + 96 * tailT (fun k => φ (k - 2 * r)) (m n))) atTop (𝓝 0))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ)
      = μ.map (fun ω => ∑ a ∈ F n, Y a ω / σ n)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  -- `Y` inherits every lattice-CLT hypothesis at the shifted rate `φ(k − 2r)`:
  obtain ⟨C_Y, hCY0, hYb⟩ := bounded_transfer X g hg_bounded Y hY_def     -- bounded
  have hYm : ∀ a, Measurable (Y a) := fun a =>                            -- measurable
    measurable_iff_comap_le.mpr (le_trans (hYloc a) (fieldSigma_le X hXm _))
  have hYc : ∀ a, ∫ ω, Y a ω ∂μ = 0 := centering_transfer X g Y hY_def    -- centered
  -- transport via the abstract lattice CLT with rate `ψ(k) = φ(k − 2r)`
  exact tendsto_gaussian_of_lattice_mixing (C := C_Y) (φ := fun k => φ (k - 2 * r))
    Y hCY0 hYm hYb hYc (fun _ => hφ0 _) (rate_shift_summable hφ0 hφsum r)
    (fun k P Q hsep => fieldSigma_Y_mixing_transfer X Y r hYloc hmix_X k P Q hsep)
    F σ hσ hvar m hr3 hr2 hr1a hr1b ν hν

/--
**Sanity check at $r = 0$.** *At $r = 0$ the rate shift collapses ($2r = 0$, so
$\varphi'(k) = \varphi(k)$) and the conditions become the plain $\varphi$ conditions;
the theorem reduces to the pointwise-transform CLT.* This is
`bounded_finite_range_clt` at $r = 0$; the rate conditions match definitionally
($m + 1 - 2 \cdot 0 = m + 1$, $\varphi(k - 2 \cdot 0) = \varphi k$).
-/
theorem bounded_finite_range_clt_at_r_zero
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a))
    (g : ((ℤ × ℤ) → ℝ) → ℝ)
    (hg_bounded : ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ f, |g f| ≤ C_g)
    (Y : (ℤ × ℤ) → Ω → ℝ)
    (hY_def : ∀ a ω, Y a ω = g (fun b => X (a + b) ω) - ∫ ω', g (fun b => X (a + b) ω') ∂μ)
    (hYloc : ∀ a, MeasurableSpace.comap (Y a) inferInstance ≤ fieldSigma X ↑(box a 0))
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    (hmix_X : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : ℕ → Finset (ℤ × ℤ)) (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, Y a ω) ^ 2 ∂μ = σ n ^ 2)
    (m : ℕ → ℕ)
    (hr3 : Tendsto (fun n => ((F n).card : ℝ) * φ (m n + 1) / σ n) atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 3) atTop (𝓝 0))
    (hr1a : Tendsto (fun n => ((F n).card : ℝ) * tailT φ (m n) / σ n ^ 2) atTop (𝓝 0))
    (hr1b : Tendsto (fun n => ((F n).card : ℝ)
        * ((2 * m n + 1) ^ 2 / σ n ^ 2) ^ 2
        * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n))) atTop (𝓝 0))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) = μ.map (fun ω => ∑ a ∈ F n, Y a ω / σ n)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  bounded_finite_range_clt X hXm 0 g hg_bounded Y hY_def hYloc hφ0 hφsum hmix_X
    F σ hσ hvar m hr3 hr2 hr1a hr1b ν hν


/-! ## § Documented extensions (research-grade, not formalized)

The bounded-finite-range functoriality above is the *tractable* half
of CORE-3 (SB-H7, T1). Three extensions close the loop to "unbounded
local statistics" but require machinery that is **not in this codebase**:

### SB-H8: Unbounded marginals via truncation

*Citation correction (2026-08-03):* an earlier revision of this block attributed the
m-dependent CLT and a moment bound used here to "J. P. Romano and M. Wolf, unpublished
manuscript (1997), Theorem 2.1 and Corollary A.1", with their "Example 3.3" as a matching
local-statistic CLT. That citation does not hold up: Romano & Wolf's actual, published
m-dependence/truncation work is from 2000, not an unpublished 1997 manuscript; and in that
paper, Theorem 2.1 is a CLT for $m$-dependent triangular arrays while Example 3.3 concerns
the moving-blocks bootstrap — not the truncated-variance/spectral-estimator statement this
block describes. The mathematical content below (splitting a field into a truncated and a
tail part, and transferring a CLT across the split by a 3ε characteristic-function
argument) stands on its own — it is a standard truncation technique in the mixing-CLT
literature, not a citation to a specific numbered theorem.

*Strategy:* Split `X_a = X_a · 𝟙{|X_a| ≤ τ_n} + X_a · 𝟙{|X_a| > τ_n}`.
The truncated field `X^{τ_n}_a` is bounded (apply `bounded_finite_range_clt`
to the trivial range-0 functional `g(f) = f 0`).  The tail field has
variance controlled by `E|X_a|^{2+δ} / τ_n^δ`; choose `τ_n → ∞` slowly.

*Status:* **Mechanism kernel-proved (2026-07-03), instantiation
user-side.**  Both machinery gaps this block originally flagged are now
closed in the kernel: (i) the unbounded-marginal covariance inequality
is `lean/SteinGate/Davydov.lean`'s `abs_cov_le_davydov` (the moment form of
Rio's inequality, `|Cov| ≤ 10·M²·α^{1−2/p}`, via `clamp` truncation and
the four-way covariance split — no layer-cake or symmetrization module
needed for the moment form every consumer here cites); (ii) the
truncation assembly itself is `lean/SteinGate/RomanoWolf.lean`'s
**`tendsto_gaussian_of_truncation_scheme`**: given the per-level CLT
`νT τ · ⇒ N(0, ρ τ)` for the truncated statistics (which
`bounded_finite_range_clt` supplies, the clamped field being bounded),
variance recovery `ρ τ → 1`, and a uniform-in-`n` truncation error
`E|S n − T τ n| ≤ ε τ → 0` (from the `(2+δ)`-moment bound via the
Davydov envelope), the unbounded statistic satisfies `νS · ⇒ N(0,1)`.
The proof is the 3ε characteristic-function argument, with the
perturbation bound `‖φ_S(t) − φ_T(t)‖ ≤ |t|·E|S−T|`
(`RomanoWolf.norm_charFun_map_sub_le`) and Lévy continuity in both
directions.  What remains user-side is only the instantiation for a
concrete field: wiring the clamped field through
`bounded_finite_range_clt` and discharging the two quantitative inputs
from its `(2+δ)`-moment bound — routine hypothesis-interface work, not
new mathematics.  What stays genuinely external is Rio's
*quantile-function* refinement (strictly sharper than the moment form),
which no consumer in this chain needs.  **Corpus note (2026-07-05):**
Rio 1993 ("Covariance inequalities for strongly mixing processes,"
*Ann. Inst. H. Poincaré B* 29(4), 587–597) and Rio's 2013 course notes
(*Inequalities and limit theorems for weakly dependent sequences*, HAL
cel-00867106) are now in the reference corpus — see
`rio_dobrushin_2026_07_05_corpus.md` for the full catalog.  The sharp
quantile inequality `|Cov(X,Y)| ≤ 2∫₀^{2α} Q_X(u)Q_Y(u)du` (Rio 1993,
eq. (1.11); course notes Ch. 1) is available if a future consumer needs
the strict improvement over `abs_cov_le_davydov`.

### Vector-valued extension via Tone (2010)
*Citation:* T. Tone, "On the central limit theorem for vector-valued
random fields on the integer lattice" (2010).

*Strategy:* Cramér–Wold reduction.  A vector-valued CLT for
`(S^{(1)}_n, ..., S^{(m)}_n)` follows from the scalar CLT for
`a · S_n` for every `a ∈ ℝ^m`, plus nonsingularity of the asymptotic
covariance matrix `Σ_{ij} = lim_n Cov(S^{(i)}_n, S^{(j)}_n) / n`.
The scalar CLT for `a · S_n` is `bounded_finite_range_clt` applied to
the bounded functional `f ↦ g_a(f) = Σ_i a_i · f(i)` (range `r = 0`,
bounded by `Σ |a_i| · C_X`).  The covariance-matrix non-singularity
is an additional check, not a new proof.

*Status:* **Assembled and closed (2026-07-03).**  The Cramér–Wold device
and the multivariate-Gaussian identification are formalized in
`lean/SteinGate/CramerWold.lean` (`tendsto_of_forall_map_inner_tendsto`,
`tendsto_multivariateGaussian_of_forall_map_inner`), via mathlib's
inner-product-space Lévy continuity theorem and `multivariateGaussian`.
Nonsingularity of `Σ` is NOT needed (positive semidefinite suffices).
The per-direction variance bookkeeping `σ_n(a)²/n → aᵀΣa` is also
kernel-proved (`CramerWold.tendsto_variance_linear_combination`,
`CramerWold.tendsto_variance_inner`) — it follows from the per-pair
covariance limits `Cov(S_n^{(i)}, S_n^{(j)})/c_n → Σ_{ij}` alone.
The final assembly step — rescaling every direction by a single common
`√(c_n)` (rather than the direction-dependent `√(c_n · aᵀSa)` that the
Cramér–Wold device naturally produces) — is closed by
`CramerWold.tendsto_multivariateGaussian_of_forall_scalar_clt`: given the
scalar CLT along each fixed direction `a` (rescaled by `√(c_n · aᵀSa)`)
and `S` positive definite, it concludes the vector CLT for the field
itself, rescaled by the single sequence `√(c_n)`. The gap between
"per-direction scalar CLT" and "one common rescaling for the vector"
is bridged by `gaussianReal_map_mul_const` (pushing forward the
standard Gaussian by `y ↦ y·√(aᵀSa)`) plus continuity of
`ProbabilityMeasure.map`. Sorry-free, standard axioms only. What
remains user-side is only proving the scalar CLT per direction and the
per-pair covariance limits (the data defining `Σ`) for the concrete
field at hand — routine instantiation, not new formalization.

### Alternative local-statistic CLT via Lebowitz–Pittel–Ruelle–Speer (2016)
*Citation:* Lebowitz, Pittel, Ruelle, Speer (2016), "A central limit
theorem for the number of occupied sites in a lattice gas", with the
Lee–Yang zero engine giving `Var ≫ N^{2/3}` and a CLT/LCLT for
counting functionals `X^{Λ}_a` on finite boxes `Λ ⊂ ℤ^d`.

*Strategy:* Different engine (complex zeros of partition functions),
same target class (bounded-range lattice functionals).  Cited as
motivation / alternative method, not a dependency of
`bounded_finite_range_clt`.  No Lean claim.
-/

end SteinGate
