import AsianOption.FiniteTailProjection
import AsianOption.SlowTailCoefficients
import AsianOption.TailRegions

open Filter MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators NNReal PowerSeries Topology

namespace AsianOption

private noncomputable def tailNormalization {n : ℕ} (p : Parameters n) : ℝ :=
  (√(2 * Real.pi * (incrementVariance p 0 : ℝ)))⁻¹ / (√(2 * Real.pi * terminalVariance p))⁻¹

private theorem tailNormalization_pos {n : ℕ} (p : Parameters n) : 0 < tailNormalization p := by
  have hu : 0 < (incrementVariance p 0 : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have := terminalVariance_pos p
  unfold tailNormalization
  positivity

private theorem tailNormalization_mul_mass {n : ℕ} (p : Parameters n) :
    tailNormalization p * (√(incrementVariance p 0 : ℝ) / √(terminalVariance p)) = 1 := by
  let u : ℝ := incrementVariance p 0
  let V := terminalVariance p
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hV : 0 < V := terminalVariance_pos p
  have hπ : 0 < 2 * Real.pi := by positivity
  change (√(2 * Real.pi * u))⁻¹ / (√(2 * Real.pi * V))⁻¹ * (√u / √V) = 1
  rw [Real.sqrt_mul hπ.le, Real.sqrt_mul hπ.le]
  field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hV).ne', (Real.sqrt_pos.mpr hπ).ne']

private noncomputable def normalizedTailPolynomial {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) : Polynomial ℂ :=
  C ((tailNormalization p * (Nat.multinomial Finset.univ k : ℝ) *
    Real.exp ((∑ i, (k i : ℝ) * fixingLogRatioAtDrift p i) +
      tailMonomialQuadraticExponent p k) : ℝ) : ℂ) * integratedTailPolynomial p j k

/-- The order-`M` polynomial-exponential approximation for the normalized
density. Multiplication and differentiation are those of finite tails. -/
noncomputable def normalizedFiniteTail {n : ℕ} (p : Parameters n) (M : ℕ) : FiniteTail :=
  ∑ j ∈ Finset.range (M + 1),
    ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) j,
      AddMonoidAlgebra.single (Real.toNNReal (tailMonomialRate p k)) (normalizedTailPolynomial p j k)

private theorem normalizedTailPolynomial_coeff_above {n : ℕ} (p : Parameters n) {j d : ℕ}
    (k : Fin (n + 1) → ℕ) (hd : j < d) : (normalizedTailPolynomial p j k).coeff d = 0 := by
  simp only [normalizedTailPolynomial, coeff_C_mul, integratedTailPolynomial, finsetSum_coeff,
    coeff_monomial, Finsupp.single_apply, mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro l hl
  have h : l ≠ d := Nat.ne_of_lt ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans_lt hd)
  simp [h]

private theorem hRate_nonneg {n : ℕ} (p : Parameters n) {j : ℕ} {k : Fin (n + 1) → ℕ}
    (hk : k ∈ Finset.piAntidiag Finset.univ j) : 0 ≤ tailMonomialRate p k :=
  (mul_nonneg (slowRate_pos p).le (Nat.cast_nonneg _)).trans (slowRate_mul_order_le_tailMonomialRate p k hk)

theorem normalizedFiniteTail_degreeBound {n : ℕ} (p : Parameters n) (M : ℕ) :
    FiniteTailDegreeBound (Real.toNNReal (slowRate p)) (normalizedFiniteTail p M) := by
  classical
  intro r d hr
  simp only [normalizedFiniteTail, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k hk
  by_cases he : Real.toNNReal (tailMonomialRate p k) = r
  · rw [ite_eq_left he]
    have hr' : tailMonomialRate p k < slowRate p * d := by
      have hh := NNReal.coe_lt_coe.mpr (he.symm ▸ hr)
      simpa only [Real.coe_toNNReal _ (hRate_nonneg p hk), NNReal.coe_mul,
        Real.coe_toNNReal _ (slowRate_pos p).le, NNReal.coe_natCast] using hh
    exact normalizedTailPolynomial_coeff_above p k (by
      have h := (slowRate_mul_order_le_tailMonomialRate p k hk).trans_lt hr'
      exact_mod_cast (lt_of_mul_lt_mul_left h (slowRate_pos p).le))
  · simp [he]

private theorem single_last_mem_piAntidiag {n : ℕ} (j : ℕ) :
    Pi.single (Fin.last n) j ∈ Finset.piAntidiag Finset.univ j := by
  classical
  rw [Finset.mem_piAntidiag]
  refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro l _ hl
    simp [Pi.single_apply, hl]
  · simp

private theorem multinomial_single_last {n : ℕ} (j : ℕ) :
    Nat.multinomial Finset.univ (Pi.single (Fin.last n) j) = 1 := by
  classical
  have hsum := (Finset.mem_piAntidiag.mp (single_last_mem_piAntidiag (n := n) j)).1
  rw [Nat.multinomial, hsum, Finset.prod_eq_single (Fin.last n)]
  · simp [Nat.div_self (Nat.factorial_pos j)]
  · intro l _ hl
    simp [Pi.single_apply, hl]
  · simp

private theorem normalizedTailPolynomial_top_single {n : ℕ} (p : Parameters n) (j : ℕ) :
    (normalizedTailPolynomial p j (Pi.single (Fin.last n) j)).coeff j =
      (gaussianTerm (linearExponent p) (halfGapVariance p) j : ℂ) := by
  have hV := terminalVariance_pos p
  rw [normalizedTailPolynomial, coeff_C_mul, integratedTailPolynomial_coeff_top,
    multinomial_single_last, Nat.cast_one, mul_one, tailMonomialExponent_single_last]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_pow]
  rw [Complex.ofReal_inj]
  have hVpow : ((terminalVariance p)⁻¹)^j = Real.exp (-(Real.log (terminalVariance p) * j)) := by
    rw [mul_comm (Real.log (terminalVariance p)), Real.exp_neg, Real.exp_nat_mul, Real.exp_log hV, inv_pow]
  rw [show tailNormalization p * Real.exp (-(meanGap p * (j : ℝ)) + halfGapVariance p * (j : ℝ)^2) *
      (√(incrementVariance p 0 : ℝ) / √(terminalVariance p) *
        ((j.factorial : ℝ)⁻¹ * (terminalVariance p)⁻¹ ^ j)) =
    (tailNormalization p * (√(incrementVariance p 0 : ℝ) / √(terminalVariance p))) *
      (Real.exp (-(meanGap p * (j : ℝ)) + halfGapVariance p * (j : ℝ)^2) *
        (terminalVariance p)⁻¹ ^ j) * (j.factorial : ℝ)⁻¹ by ring,
    tailNormalization_mul_mass, one_mul, hVpow, ← Real.exp_add, gaussianTerm, linearExponent,
    div_eq_mul_inv]
  congr 2
  ring

theorem normalizedFiniteTail_slowCoeff {n : ℕ} (p : Parameters n) (M d : ℕ) (hd : d ≤ M) :
    PowerSeries.coeff d (finiteSlowPart (Real.toNNReal (slowRate p)) (normalizedFiniteTail p M)) =
      PowerSeries.coeff d (slowSeries p) := by
  classical
  let r := Real.toNNReal (slowRate p) * (d : ℝ≥0)
  have hr : (r : ℝ) = slowRate p * d := by
    simp only [r, NNReal.coe_mul, Real.coe_toNNReal _ (slowRate_pos p).le, NNReal.coe_natCast]
  rw [coeff_finiteSlowPart]
  change ((normalizedFiniteTail p M).coeff r).coeff d = _
  simp only [normalizedFiniteTail, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hd' : d ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hd)
  rw [Finset.sum_eq_single_of_mem d hd']
  · let k₀ : Fin (n + 1) → ℕ := Pi.single (Fin.last n) d
    have hk₀ := single_last_mem_piAntidiag (n := n) d
    rw [Finset.sum_eq_single_of_mem k₀ hk₀]
    · have hRateEq := (tailMonomialRate_eq_slow_iff p k₀ hk₀).mpr rfl
      have he : Real.toNNReal (tailMonomialRate p k₀) = r := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (hRate_nonneg p hk₀), hr, hRateEq]
      rw [ite_eq_left he]
      simpa only [slowSeries, PowerSeries.coeff_mk, k₀] using normalizedTailPolynomial_top_single p d
    · intro k hk hne
      have hRateEq : Real.toNNReal (tailMonomialRate p k) ≠ r := by
        intro he
        have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
        rw [Real.coe_toNNReal _ (hRate_nonneg p hk), hr] at h
        exact hne ((tailMonomialRate_eq_slow_iff p k hk).mp h)
      simp [hRateEq]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k hk
    by_cases he : Real.toNNReal (tailMonomialRate p k) = r
    · rw [ite_eq_left he]
      have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
      rw [Real.coe_toNNReal _ (hRate_nonneg p hk), hr] at h
      have hb := slowRate_mul_order_le_tailMonomialRate p k hk
      rw [h] at hb
      have hjd : j ≤ d := by exact_mod_cast (le_of_mul_le_mul_left hb (slowRate_pos p))
      exact normalizedTailPolynomial_coeff_above p k (lt_of_le_of_ne hjd hj)
    · simp [he]

theorem normalizedDensity_eq_shiftedLogAverageKernel_integral {n : ℕ}
    (p : Parameters n) (z : ℂ) :
    normalizedDensity p z = (tailNormalization p : ℂ) * ∫ y, shiftedLogAverageKernel p z y := by
  rw [normalizedDensity_eq_tailFactor_integral p z z.re]
  simp only [tailNormalization, shiftedLogAverageKernel, Complex.ofReal_div]
  ring

theorem normalizedFiniteTailEval_eq {n : ℕ} (p : Parameters n) (M : ℕ) (z : ℂ) :
    finiteTailEval z (normalizedFiniteTail p M) =
      (tailNormalization p : ℂ) * ∑ j ∈ Finset.range (M + 1), ∫ y, shiftedTaylorTerm p j z y := by
  classical
  simp only [normalizedFiniteTail, map_sum, finiteTailEval_single, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_shiftedTaylorTerm_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [normalizedTailPolynomial, eval_mul, eval_C, Complex.ofReal_mul, Complex.ofReal_natCast,
    Real.coe_toNNReal _ (hRate_nonneg p hk)]
  ring

theorem eventually_normalizedFiniteTail_error {n : ℕ} (p : Parameters n) (M : ℕ) (T : ℝ) :
    ∃ C ≥ 0, ∀ᶠ a : ℝ in atTop, ∀ z : ℂ, z.re = a → |z.im| ≤ T →
      ‖normalizedDensity p z - finiteTailEval z (normalizedFiniteTail p M)‖ ≤
        C * (1 + a)^(M + 1) * Real.exp (-(slowRate p * a) * (M + 1)) := by
  obtain ⟨C, hC, h⟩ := norm_integral_shifted_sub_taylor_le p M T
  have hn := (tailNormalization_pos p).le
  refine ⟨tailNormalization p * C, mul_nonneg hn hC, ?_⟩
  filter_upwards [h] with a ha z hz hT
  rw [normalizedDensity_eq_shiftedLogAverageKernel_integral, normalizedFiniteTailEval_eq,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (ha z hz hT) hn).trans_eq (by ring)

end AsianOption
