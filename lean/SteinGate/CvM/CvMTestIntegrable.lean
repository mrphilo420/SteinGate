/- Test file for integrability, log-prod bound, and optimization identity -/
import Mathlib
import SteinGate.CvM.CvMResidualConcentration

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology


/-- **Integrability of `exp(c · z²)` under standard Gaussian** for `0 ≤ c < 1/2`.

Proof. Compute `∫ exp(c·z²) dγ = (1-2c)^(-1/2)` via `integral_gaussianReal_eq_integral_smul`.
Then `∫⁻ exp(c·z²) dγ ≠ ∞` follows from `toReal ≠ 0`, and
`lintegral_ofReal_ne_top_iff_integrable` yields integrability. -/
lemma integrable_exp_mul_sq_gaussian {c : ℝ} (hc : 0 ≤ c) (hc' : c < (1 : ℝ) / 2) :
    Integrable (fun z : ℝ => Real.exp (c * z ^ 2)) (gaussianReal 0 1) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp [Real.exp_zero]
  have h1m : 0 < 1 - 2 * c := by linarith
  -- Step 1: compute the Bochner integral
  have h_integral_c :
      ∫ z : ℝ, Real.exp (c * z ^ 2) ∂(gaussianReal 0 1)
      = (1 - 2 * c) ^ (-(1 : ℝ) / 2) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    simp only [gaussianPDFReal_def, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
    have h_integrand : ∀ x : ℝ,
        (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * rexp (c * x ^ 2)
        = (√(2 * π))⁻¹ * rexp (-((1 - 2 * c) / 2) * x ^ 2) := by
      intro x
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [integral_congr_ae (ae_of_all _ h_integrand)]
    rw [integral_const_mul, integral_gaussian ((1 - 2 * c) / 2)]
    have h_eq : (√(2 * π))⁻¹ * √(π / ((1 - 2 * c) / 2))
        = (1 - 2 * c) ^ (-(1 : ℝ) / 2) := by
      have h1 : √(π / ((1 - 2 * c) / 2)) = √(2 * π / (1 - 2 * c)) := by
        congr 1
        field_simp
      rw [h1]
      have h2 : √(2 * π / (1 - 2 * c)) = √(2 * π) / √(1 - 2 * c) :=
        Real.sqrt_div (by positivity : 0 ≤ 2 * π) (1 - 2 * c)
      rw [h2]
      have h3 : (√(2 * π))⁻¹ * (√(2 * π) / √(1 - 2 * c))
          = 1 / √(1 - 2 * c) := by
        field_simp [Real.sqrt_pos_of_pos (by positivity : 0 < 2 * π)]
      rw [h3]
      have h4 : (1 - 2 * c) ^ (-(1 : ℝ) / 2) = 1 / √(1 - 2 * c) := by
        rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) from by ring,
          Real.rpow_neg h1m.le, Real.sqrt_eq_rpow]
        field_simp [Real.sqrt_pos_of_pos h1m]
      rw [h4]
    exact h_eq
  -- Step 2: lintegral-toReal is nonzero
  have h_nonneg : 0 ≤ᵐ[(gaussianReal 0 1)] (fun z : ℝ => Real.exp (c * z ^ 2)) :=
    ae_of_all _ fun _ => Real.exp_nonneg _
  have h_aemeas : AEStronglyMeasurable (fun z : ℝ => Real.exp (c * z ^ 2)) (gaussianReal 0 1) := by
    fun_prop
  have h_toReal :
      ENNReal.toReal (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (c * z ^ 2)) ∂(gaussianReal 0 1))
      = (1 - 2 * c) ^ (-(1 : ℝ) / 2) := by
    rw [← integral_eq_lintegral_of_nonneg_ae h_nonneg h_aemeas]
    exact h_integral_c
  have h_pos_rpow : 0 < (1 - 2 * c) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos h1m (-(1 : ℝ) / 2)
  have h_ne_top : ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (c * z ^ 2)) ∂(gaussianReal 0 1) ≠ ∞ := by
    intro htop
    have : (0 : ℝ) = (1 - 2 * c) ^ (-(1 : ℝ) / 2) := by
      simpa [htop] using h_toReal
    linarith
  -- Step 3: integrability
  exact (lintegral_ofReal_ne_top_iff_integrable h_aemeas h_nonneg).1 h_ne_top

/-- **Log-prod bound.** For nonnegative `θᵢ ≤ M` and `2λM < 1`:
`∏ᵢ (1−2λθᵢ)^(−1/2) ≤ exp(λ·Σθᵢ + λ²·Σθᵢ²/(1−2λM))`. -/
lemma log_prod_bound {r : ℕ} {θ : Fin r → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {lam M : ℝ} (hlam0 : 0 < lam) (hθM : ∀ i, θ i ≤ M) (hlamM : 2 * lam * M < 1) :
    (∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2))
      ≤ Real.exp (lam * ∑ i : Fin r, θ i
        + lam ^ 2 * (∑ i : Fin r, (θ i) ^ 2) / (1 - 2 * lam * M)) := by
  have hx1 : ∀ i : Fin r, 2 * lam * θ i < 1 := by
    intro i
    calc 2 * lam * θ i ≤ 2 * lam * M :=
        mul_le_mul_of_nonneg_left (hθM i) (mul_nonneg (by positivity) hlam0.le)
      _ < 1 := hlamM
  have hfac_pos : ∀ i : Fin r, 0 < 1 - 2 * lam * θ i := by
    intro i
    linarith [hx1 i]
  -- per-factor log bound
  have hterm : ∀ i : Fin r,
      -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * θ i)
        ≤ lam * θ i + lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * M) := by
    intro i
    have hx0 : 0 ≤ 2 * lam * θ i := by
      exact mul_nonneg (mul_nonneg (by norm_num) hlam0.le) (hθ i)
    have hsh := log_one_sub_le_sharp hx0 (hx1 i)
    have hxeq : (2 * lam * θ i) ^ 2 / (2 * (1 - 2 * lam * θ i))
        = 2 * (lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * θ i)) := by
      field_simp
    have hsh' : -(Real.log (1 - 2 * lam * θ i)) - 2 * lam * θ i
        ≤ 2 * (lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * θ i)) := by
      simpa [hxeq] using hsh
    have hL : -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * θ i)
        ≤ lam * θ i + lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * θ i) := by
      nlinarith [hsh']
    have hmul_sq : lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * θ i)
        ≤ lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * M) :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (sub_pos.mpr hlamM) (by nlinarith [hθM i, hlam0.le])
    calc
      -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * θ i)
          ≤ lam * θ i + lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * θ i) := hL
      _ ≤ lam * θ i + lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * M) := by linarith [hmul_sq]
  -- sum of logs ≤ the RHS logarithm
  have hsum : (∑ i : Fin r, -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * θ i))
      ≤ lam * (∑ i : Fin r, θ i)
        + lam ^ 2 * (∑ i : Fin r, (θ i) ^ 2) / (1 - 2 * lam * M) := by
    calc
      (∑ i : Fin r, -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * θ i))
          ≤ ∑ i : Fin r, (lam * θ i + lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * M)) :=
            Finset.sum_le_sum (fun i _ => hterm i)
      _ = lam * (∑ i : Fin r, θ i) + lam ^ 2 * (∑ i : Fin r, (θ i) ^ 2) / (1 - 2 * lam * M) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · symm
            rw [Finset.mul_sum]
          · have hqs : (∑ i : Fin r, lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * M))
                = lam ^ 2 * (∑ i : Fin r, (θ i) ^ 2) / (1 - 2 * lam * M) := by
              calc
                (∑ i : Fin r, lam ^ 2 * (θ i) ^ 2 / (1 - 2 * lam * M))
                    = ∑ i : Fin r, (lam ^ 2 / (1 - 2 * lam * M)) * (θ i) ^ 2 := by
                        apply Finset.sum_congr rfl
                        intro i hi
                        field_simp
                _ = (lam ^ 2 / (1 - 2 * lam * M)) * (∑ i : Fin r, (θ i) ^ 2) := by
                        rw [← Finset.mul_sum]
                _ = lam ^ 2 * (∑ i : Fin r, (θ i) ^ 2) / (1 - 2 * lam * M) := by
                        ring
            exact hqs
  -- log of product
  have hlog :
      Real.log (∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2))
      = ∑ i : Fin r, -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * θ i) := by
    rw [Real.log_prod (s := (Finset.univ : Finset (Fin r)))
      (f := fun i => (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2))]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Real.log_rpow (hx := by exact hfac_pos i) (-(1 : ℝ) / 2)]
      ring
    · intro i hi
      exact ne_of_gt (Real.rpow_pos_of_pos (hfac_pos i) (-(1 : ℝ) / 2))
  -- exponentiate
  have hprod_pos : (0 : ℝ) < ∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2) :=
    Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hfac_pos i) (-(1 : ℝ) / 2))
  calc
    (∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2))
        = Real.exp (Real.log (∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2))) :=
          (Real.exp_log hprod_pos).symm
    _ ≤ Real.exp (lam * ∑ i : Fin r, θ i
          + lam ^ 2 * (∑ i : Fin r, (θ i) ^ 2) / (1 - 2 * lam * M)) := by
        rw [Real.exp_le_exp]
        rw [hlog]
        exact hsum


/-- **Optimization identity.** For `s = √V`, `u = M`, `w = √t` and the choice
`lam = w/(s+2uw)`:
`-λ·(2√(Vt) + 2·M·t) + λ²·V/(1 − 2λM) = −t`. -/
lemma optimization_identity {V M t lam : ℝ} (V_pos : 0 < V) (M_pos : 0 ≤ M)
    (t_pos : 0 < t) (hlam : lam = Real.sqrt t / (Real.sqrt V + 2 * M * Real.sqrt t)) :
    -lam * (2 * Real.sqrt (V * t) + 2 * M * t)
      + lam ^ 2 * V / (1 - 2 * lam * M) = -t := by
  let s : ℝ := Real.sqrt V
  let w : ℝ := Real.sqrt t
  have hs : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos_of_pos V_pos
  have hw : 0 < w := by
    dsimp [w]
    exact Real.sqrt_pos_of_pos t_pos
  have hV : V = s ^ 2 := by
    dsimp [s]
    exact (Real.sq_sqrt V_pos.le).symm
  have ht : t = w ^ 2 := by
    dsimp [w]
    exact (Real.sq_sqrt t_pos.le).symm
  have hsdef : Real.sqrt V = s := rfl
  have hwdef : Real.sqrt t = w := rfl
  have hvt : Real.sqrt (V * t) = s * w := by
    rw [Real.sqrt_mul (le_of_lt V_pos) t, hsdef, hwdef]
  have hd : s + 2 * M * w ≠ 0 := by
    have h2 : 0 ≤ 2 * M * w := mul_nonneg (mul_nonneg (by norm_num) M_pos) hw.le
    have hpos : 0 < s + 2 * M * w := by nlinarith
    exact ne_of_gt hpos
  rw [hlam, hvt, hV, ht, Real.sqrt_sq hw.le, Real.sqrt_sq hs.le]
  field_simp [hd, hs.ne']
  ring

/-- **Laurent–Massart-type exponential tail for the weighted chi-square.**
For nonnegative weights `θ` and `t = s+2√(Vt)+2Mt`,
`P(Q_θ > S_θ + 2√(V_θ·t) + 2·‖θ‖_op·t) ≤ e^{−t}`.

**Proof.** Chernoff: `P(Q > ε) ≤ exp(−λε)·E exp(λQ)`; bound the MGF by the
product and then by `exp(λS + λ²V/(1−2λM))` (`weightedChiSq_mgf_le` +
`log_prod_bound`); choose `λ` via the optimization identity to collapse the
exponent to `−t`. -/
lemma weightedChiSq_tail_le {r : ℕ} {θ : Fin r → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin r => gaussianReal 0 1)
      {Z : Fin r → ℝ | weightedChiSq θ Z
        > weightTrace θ + 2 * Real.sqrt (weightTraceSq θ * t) + 2 * weightOpNorm θ * t}
      ≤ ENNReal.ofReal (Real.exp (-t)) := by
  let S : ℝ := weightTrace θ
  let V : ℝ := weightTraceSq θ
  let M : ℝ := weightOpNorm θ
  let ε : ℝ := S + 2 * Real.sqrt (V * t) + 2 * M * t
  let lam : ℝ := Real.sqrt t / (Real.sqrt V + 2 * M * Real.sqrt t)
  let μ : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r => gaussianReal 0 1
  by_cases hVpos : 0 < V
  · -- Chernoff route (V > 0 makes the optimizer well-defined)
    have hM_pos : 0 < M := by
      have hsum_ne : (∑ i : Fin r, (θ i) ^ 2) ≠ 0 := by
        intro hsum0
        have : V = 0 := by
          simpa [V, weightTraceSq] using hsum0
        linarith
      obtain ⟨i0, _hi0, hsq_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (s := Finset.univ) (f := fun i : Fin r => (θ i) ^ 2) hsum_ne
      have hθi0_ne : θ i0 ≠ 0 := by
        intro hz
        exact hsq_ne0 (by rw [hz]; ring)
      have hθi0_pos : 0 < θ i0 := lt_of_le_of_ne (hθ i0) (Ne.symm hθi0_ne)
      dsimp [M]
      exact lt_of_lt_of_le hθi0_pos (le_weightOpNorm θ i0)
    have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
    have hden_pos : 0 < Real.sqrt V + 2 * M * Real.sqrt t := by
      have h1 : 0 < Real.sqrt V := Real.sqrt_pos_of_pos hVpos
      have h2 : 0 ≤ 2 * M * Real.sqrt t := by positivity
      nlinarith
    have hden_ne : Real.sqrt V + 2 * M * Real.sqrt t ≠ 0 := ne_of_gt hden_pos
    have hlam_pos : 0 < (Real.sqrt t / (Real.sqrt V + 2 * M * Real.sqrt t)) := by
      exact div_pos (Real.sqrt_pos_of_pos ht) hden_pos
    have hlam_2M : 2 * lam * M < 1 := by
      dsimp [lam]
      calc
        2 * (Real.sqrt t / (Real.sqrt V + 2 * M * Real.sqrt t)) * M
            = (2 * M * Real.sqrt t) / (Real.sqrt V + 2 * M * Real.sqrt t) := by ring
        _ < 1 := by
          rw [div_lt_one hden_pos]
          nlinarith [Real.sqrt_pos_of_pos hVpos]
    have hlam_max : lam < 1 / (2 * M) := by
      have h2M_pos : 0 < 2 * M := by nlinarith [hM_pos]
      rw [lt_div_iff₀' h2M_pos]
      nlinarith [hlam_2M]
    have hθhalf : ∀ i : Fin r, lam * θ i < (1 : ℝ) / 2 := by
      intro i
      have hle : lam * θ i ≤ lam * M := by
        exact mul_le_mul_of_nonneg_left (le_weightOpNorm θ i) hlam_pos.le
      have hhalf : lam * M < (1 : ℝ) / 2 := by nlinarith [hlam_2M]
      nlinarith
    have h_exp_prod : ∀ Z : Fin r → ℝ,
        Real.exp (lam * (weightedChiSq θ Z))
          = ∏ i : Fin r, Real.exp (lam * θ i * (Z i) ^ 2) := by
      intro Z
      unfold weightedChiSq
      rw [Finset.mul_sum, exp_sum]
      exact Finset.prod_congr rfl (fun i _ => congrArg Real.exp (by ring_nf))
    have h_int : Integrable (fun Z : Fin r → ℝ => Real.exp (lam * weightedChiSq θ Z)) μ := by
      rw [show (fun Z : Fin r → ℝ => Real.exp (lam * weightedChiSq θ Z)) =
          fun Z : Fin r → ℝ =>
            ∏ i : Fin r, Real.exp (lam * θ i * (Z i) ^ 2) from
          funext h_exp_prod]
      exact Integrable.fintype_prod (f := fun i z => Real.exp (lam * θ i * z ^ 2))
        (fun i => integrable_exp_mul_sq_gaussian (mul_nonneg hlam_pos.le (hθ i)) (hθhalf i))
    have hmgf : mgf (weightedChiSq θ) μ lam
        ≤ ∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2) := by
      unfold mgf
      exact weightedChiSq_mgf_le hθ hlam_pos hlam_max
    have hprd : (∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2))
        ≤ Real.exp (lam * S + lam ^ 2 * V / (1 - 2 * lam * M)) := by
      convert log_prod_bound hθ hlam_pos (fun i => le_weightOpNorm θ i) hlam_2M using 1;
      simp [S, V, lam, M]
    have hcher :
        μ.real {Z : Fin r → ℝ | ε ≤ weightedChiSq θ Z}
          ≤ Real.exp (-lam * ε) * (∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2)) := by
      calc
        μ.real {Z : Fin r → ℝ | ε ≤ weightedChiSq θ Z}
            ≤ Real.exp (-lam * ε) * mgf (weightedChiSq θ) μ lam :=
              measure_ge_le_exp_mul_mgf (μ := μ) (X := weightedChiSq θ) ε hlam_pos.le h_int
        _ ≤ Real.exp (-lam * ε) * (∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2)) := by
              exact mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    have hopt_col : -lam * ε + (lam * S + lam ^ 2 * V / (1 - 2 * lam * M)) = -t := by
      have hlin : -lam * ε + (lam * S + lam ^ 2 * V / (1 - 2 * lam * M))
          = -lam * (2 * Real.sqrt (V * t) + 2 * M * t)
            + lam ^ 2 * V / (1 - 2 * lam * M) := by
        dsimp [ε]
        ring
      rw [hlin]
      exact optimization_identity hVpos hM_nonneg ht (show lam = _ from rfl)
    have h_exp : Real.exp (-lam * ε)
          * Real.exp (lam * S + lam ^ 2 * V / (1 - 2 * lam * M)) = Real.exp (-t) := by
      rw [← Real.exp_add, hopt_col]
    have hle_main : μ.real {Z : Fin r → ℝ | ε ≤ weightedChiSq θ Z} ≤ Real.exp (-t) := by
      calc
        μ.real {Z : Fin r → ℝ | ε ≤ weightedChiSq θ Z}
            ≤ Real.exp (-lam * ε) * (∏ i : Fin r, (1 - 2 * lam * θ i) ^ (-(1 : ℝ) / 2)) :=
              hcher
        _ ≤ Real.exp (-lam * ε)
              * Real.exp (lam * S + lam ^ 2 * V / (1 - 2 * lam * M)) :=
              mul_le_mul_of_nonneg_left hprd (Real.exp_nonneg _)
        _ = Real.exp (-t) := h_exp
    have hle_strict : μ.real {Z : Fin r → ℝ | ε < weightedChiSq θ Z} ≤ Real.exp (-t) := by
      calc
        μ.real {Z : Fin r → ℝ | ε < weightedChiSq θ Z} ≤ μ.real {Z : Fin r → ℝ | ε ≤ weightedChiSq θ Z} :=
              measureReal_mono (by intro Z hZ; exact le_of_lt (by simpa using hZ))
        _ ≤ Real.exp (-t) := hle_main
    suffices h_suff : μ {Z : Fin r → ℝ | ε < weightedChiSq θ Z} ≤
        ENNReal.ofReal (Real.exp (-t)) by
      simpa [μ, S, V, M, ε] using h_suff
    calc
      μ {Z : Fin r → ℝ | ε < weightedChiSq θ Z}
          = ENNReal.ofReal (μ.real {Z : Fin r → ℝ | ε < weightedChiSq θ Z}) := by
            symm
            exact ofReal_measureReal (μ := μ) (s := {Z : Fin r → ℝ | ε < weightedChiSq θ Z})
      _ ≤ ENNReal.ofReal (Real.exp (-t)) := ENNReal.ofReal_le_ofReal hle_strict
  · -- degenerate: V = 0 forces all weights to vanish, so the set is empty
    have hV0 : V = 0 := by
      have hVnonneg : 0 ≤ V := by
        dsimp [V]
        exact Finset.sum_nonneg (fun i _ => sq_nonneg (θ i))
      linarith
    have hall : ∀ i : Fin r, θ i = 0 := by
      intro i
      have hle : (θ i) ^ 2 ≤ V := by
        dsimp [V]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (θ j)) (Finset.mem_univ i)
      have hsq0 : (θ i) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq0
    have hTr0 : weightTrace θ = 0 := by simp [weightTrace, hall]
    have hTrSq0 : weightTraceSq θ = 0 := by simp [weightTraceSq, hall]
    have hOp0 : weightOpNorm θ = 0 := by
      unfold weightOpNorm
      split_ifs with hr
      · have i0 : Fin r := ⟨0, hr⟩
        apply le_antisymm
        · apply Finset.sup'_le (s := Finset.univ) (f := θ)
          intro b hb
          exact le_of_eq (hall b)
        · exact le_trans (hθ i0) (Finset.le_sup' θ (Finset.mem_univ i0))
      · simp
    have hχ : ∀ Z : Fin r → ℝ, weightedChiSq θ Z = 0 := by
      intro Z
      simp [weightedChiSq, hall]
    have hT0 : weightTrace θ + 2 * Real.sqrt (weightTraceSq θ * t) + 2 * weightOpNorm θ * t = 0 := by
      rw [hTr0, hTrSq0, hOp0]
      simp
    have hset : {Z : Fin r → ℝ | weightedChiSq θ Z
        > weightTrace θ + 2 * Real.sqrt (weightTraceSq θ * t) + 2 * weightOpNorm θ * t}
        = ∅ := by
      ext Z
      change (weightedChiSq θ Z > weightTrace θ + 2 * Real.sqrt (weightTraceSq θ * t)
          + 2 * weightOpNorm θ * t) ↔ False
      rw [hχ Z, hT0]
      constructor
      · intro h
        exact (lt_irrefl 0) h
      · intro h
        cases h
    rw [hset]
    simp

/-! ## Generic certificate theorem -/

/-- **Generic certificate theorem.** Given a `ResidualWeightCertificate`, the Galerkin
residual's weighted chi-square exceeds its certified trace + deviation + tail by at most
`exp(-t)`.

The certificate's precomputed stats dominate the true statistics (trace equality,
sqNorm upper bound, opNorm upper bound), so the certificate threshold is at least
as large as the tail theorem's threshold. The certificate set is therefore a subset,
and `measure_mono` closes the bound. -/
theorem galerkinResidual_tail_le_of_cert {r : ℕ} (cert : ResidualWeightCertificate r)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin r => gaussianReal 0 1)
      {Z : Fin r → ℝ | weightedChiSq cert.weight Z
        > cert.trace + 2 * Real.sqrt (cert.sqNorm * t) + 2 * cert.opNorm * t}
      ≤ ENNReal.ofReal (Real.exp (-t)) := by
  by_cases hr : 0 < r
  · -- Main case: r > 0
    have htail := weightedChiSq_tail_le cert.nonneg ht
    have htrace : weightTrace cert.weight = cert.trace := cert.sum_eq
    have hsqnorm : weightTraceSq cert.weight ≤ cert.sqNorm := cert.sum_sq_le
    have hopnorm : weightOpNorm cert.weight ≤ cert.opNorm := by
      unfold weightOpNorm
      rw [dite_eq_left hr]
      exact (Finset.sup'_le_iff _ _).mpr (fun i _ => cert.weight_le i)
    have hsqrt : Real.sqrt (weightTraceSq cert.weight * t) ≤ Real.sqrt (cert.sqNorm * t) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_right hsqnorm (le_of_lt ht)
    have hthresh :
        weightTrace cert.weight + 2 * Real.sqrt (weightTraceSq cert.weight * t)
          + 2 * weightOpNorm cert.weight * t
        ≤ cert.trace + 2 * Real.sqrt (cert.sqNorm * t) + 2 * cert.opNorm * t := by
      rw [htrace]
      nlinarith [Real.sqrt_nonneg (weightTraceSq cert.weight * t)]
    have hsubset :
        {Z : Fin r → ℝ | weightedChiSq cert.weight Z
            > cert.trace + 2 * Real.sqrt (cert.sqNorm * t) + 2 * cert.opNorm * t}
        ⊆ {Z : Fin r → ℝ | weightedChiSq cert.weight Z
            > weightTrace cert.weight + 2 * Real.sqrt (weightTraceSq cert.weight * t)
              + 2 * weightOpNorm cert.weight * t} := by
      intro Z hZ
      have hZ' := Set.mem_ofPred.mp hZ
      exact lt_of_le_of_lt hthresh hZ'
    exact le_trans (measure_mono hsubset) htail
  · -- Degenerate: r = 0, the space is a singleton, weightedChiSq = 0
    have hr0 : r = 0 := by omega
    subst hr0
    -- The unique Z : Fin 0 → ℝ gives weightedChiSq = 0 (empty sum)
    -- The certificate threshold is ≥ 0 (sum of nonneg quantities)
    have hthresh_nonneg : 0 ≤ cert.trace + 2 * Real.sqrt (cert.sqNorm * t) + 2 * cert.opNorm * t := by
      nlinarith [cert.nonneg_trace, cert.nonneg_sqNorm, cert.nonneg_opNorm, Real.sqrt_nonneg (cert.sqNorm * t)]
    -- The set {Z | 0 > threshold} is empty when threshold ≥ 0
    have hset : {Z : Fin 0 → ℝ | weightedChiSq cert.weight Z
        > cert.trace + 2 * Real.sqrt (cert.sqNorm * t) + 2 * cert.opNorm * t} = ∅ := by
      ext Z
      simp only [weightedChiSq]
      exact iff_false_intro (not_lt.mpr hthresh_nonneg)
    rw [hset]
    simp

end SteinGate
