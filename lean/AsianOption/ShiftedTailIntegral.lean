import AsianOption.GaussianShift

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace AsianOption

/-- Express the normalized density using the centered later increments,
before tilting by the terminal displacement. -/
theorem normalizedDensity_eq_centeredKernel_integral {n : ℕ} (p : Parameters n) (z : ℂ) :
    let u : ℝ := incrementVariance p 0
    let V := terminalVariance p
    normalizedDensity p z =
      (((√(2 * Real.pi * u))⁻¹ : ℝ) *
        ∫ y, centeredLogAverageKernel p z y) / ((√(2 * Real.pi * V))⁻¹ : ℝ) := by
  intro u V
  let μ (i : Fin (n + 1)) := p.logDrift * gap p i.succ
  have hterm : terminalGaussian p z =
      (((√(2 * Real.pi * V))⁻¹ : ℝ) : ℂ) / Complex.exp (z^2 / (2 * (V : ℂ))) := by
    simp only [terminalGaussian, gaussianKernel, Complex.ofReal_zero, sub_zero, div_eq_mul_inv,
      Complex.exp_neg, neg_mul, V]
  rw [normalizedDensity, complexLogAverageDensity, integral_laterIncrements_eq_volume,
    ← integral_add_right_eq_self _ μ, hterm, div_div_eq_mul_div, mul_assoc,
    mul_comm _ (Complex.exp (z^2 / (2 * (V : ℂ)))), ← integral_const_mul]
  apply congrArg (fun I : ℂ => ((√(2 * Real.pi * u))⁻¹ : ℝ) * I / ((√(2 * Real.pi * V))⁻¹ : ℝ))
  apply integral_congr_ae
  filter_upwards [] with y
  have hshift : y + μ = fun i => μ i + y i := by
    funext i
    exact add_comm _ _
  rw [hshift]
  simp only [centeredLogAverageKernel, gaussianPDFReal, μ, add_sub_cancel_left, sub_zero, V, u]
  ring

/-- Pointwise version of the shift by the conditional means of the later
increments. It also identifies the same kernel on restricted regions. -/
theorem centeredLogAverageKernel_eq_shifted {n : ℕ} (p : Parameters n) (z : ℂ) (a : ℝ)
    (y : Fin (n + 1) → ℝ) :
    let u : ℝ := incrementVariance p 0
    let V := terminalVariance p
    let v (i : Fin (n + 1)) := incrementVariance p i.succ
    let δ (i : Fin (n + 1)) := (v i : ℝ) * (a / V)
    let w (i : Fin (n + 1)) := p.logDrift * gap p i.succ + (y i + δ i)
    centeredLogAverageKernel p z (y + δ) =
      centeredGaussianKernel u V v (z - (a : ℂ)) y *
        Complex.exp (((z - (a : ℂ) + ((u * (a / V) : ℝ) : ℂ) - ∑ i, (y i : ℂ)) *
          (logRatioCorrection p w : ℂ) - (logRatioCorrection p w : ℂ)^2 / 2) / (u : ℂ)) := by
  intro u V v δ w
  have hu : u ≠ 0 := (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)).ne'
  have hv (i : Fin (n + 1)) : v i ≠ 0 :=
    NNReal.coe_ne_zero.mp (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)).ne'
  have hV : V ≠ 0 := (terminalVariance_pos p).ne'
  have hvar : u + ∑ i, (v i : ℝ) = V := incrementVariance_sum_eq_terminalVariance p
  let shift (i : Fin (n + 1)) := y i + δ i
  have hmean : conditionalTerminalMean p w = terminalMean p + ∑ i, shift i :=
    conditionalTerminalMean_centered p shift
  have harg : z + (terminalMean p : ℂ) - (conditionalTerminalMean p w : ℂ) =
      z - (∑ i, (shift i : ℂ)) := by
    rw [hmean, Complex.ofReal_add, Complex.ofReal_sum]
    ring
  have hk : gaussianKernel u (conditionalTerminalMean p w) (z + (terminalMean p : ℂ)) =
      gaussianKernel u (∑ i, shift i) z := by
    rw [gaussianKernel, gaussianKernel, harg, Complex.ofReal_sum]
  have hshift : z - ∑ i, (shift i : ℂ) =
      z - (a : ℂ) + ((u * (a / V) : ℝ) : ℂ) - ∑ i, (y i : ℂ) := by
    have hs : ∑ i, (v i : ℝ) = V - u := by linarith
    simp only [shift, δ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_sub]
    field_simp [Complex.ofReal_ne_zero.mpr hV]
    ring
  change Complex.exp (z^2 / (2 * (V : ℂ))) *
      gaussianKernel u (logAverageMean p w) (z + (terminalMean p : ℂ)) *
      ((∏ i, gaussianPDFReal 0 (v i) (shift i) : ℝ) : ℂ) = _
  rw [logAverageMean_eq_final_add_log_ratios, gaussianKernel_add_mean hu, harg, hk, hshift,
    ← centeredGaussianKernel_translate u V v z a y hu hV hv hvar]
  unfold centeredGaussianKernel
  ring

/-- Translate each centered later increment by its share of a terminal
displacement. The unperturbed kernel then depends only on the log strike
minus the displacement. -/
theorem normalizedDensity_eq_shiftedIntegral {n : ℕ} (p : Parameters n) (z : ℂ) (a : ℝ) :
    let u : ℝ := incrementVariance p 0
    let V := terminalVariance p
    let v (i : Fin (n + 1)) := incrementVariance p i.succ
    let shift (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := y i + (v i : ℝ) * (a / V)
    let w (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := p.logDrift * gap p i.succ + shift y i
    normalizedDensity p z =
      (((√(2 * Real.pi * u))⁻¹ : ℝ) *
        ∫ y : Fin (n + 1) → ℝ, centeredGaussianKernel u V v (z - (a : ℂ)) y *
          Complex.exp (((z - (a : ℂ) + ((u * (a / V) : ℝ) : ℂ) - ∑ i, (y i : ℂ)) *
            (logRatioCorrection p (w y) : ℂ) - (logRatioCorrection p (w y) : ℂ)^2 / 2) / (u : ℂ))) /
        ((√(2 * Real.pi * V))⁻¹ : ℝ) := by
  intro u V v shift w
  let δ (i : Fin (n + 1)) := (v i : ℝ) * (a / V)
  rw [normalizedDensity_eq_centeredKernel_integral p z, ← integral_add_right_eq_self _ δ]
  apply congrArg (fun I : ℂ => ((√(2 * Real.pi * u))⁻¹ : ℝ) * I / ((√(2 * Real.pi * V))⁻¹ : ℝ))
  apply integral_congr_ae
  exact ae_of_all _ (centeredLogAverageKernel_eq_shifted p z a)

/-- The exponential rate of the ratio of fixing `i` to the final one is the
remaining variance after `i`, divided by the total variance. -/
noncomputable def fixingRate {n : ℕ} (p : Parameters n) (i : Fin (n + 1)) : ℝ :=
  (∑ j : Fin (n + 1) with i.castSucc < j.succ, (incrementVariance p j.succ : ℝ)) /
    terminalVariance p

theorem fixingRate_pos {n : ℕ} (p : Parameters n) (i : Fin (n + 1)) :
    0 < fixingRate p i := by
  apply div_pos _ (terminalVariance_pos p)
  apply Finset.sum_pos
  · intro j _
    exact mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p j.succ)
  · refine ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [Fin.succ_last] using i.castSucc_lt_last

/-- Each ratio in the shifted integral separates into a factor at zero
displacement and a pure exponential in the displacement. -/
theorem earlierRatios_translate {n : ℕ} (p : Parameters n) (a : ℝ) (y : Fin (n + 1) → ℝ) :
    let w (i : Fin (n + 1)) := p.logDrift * gap p i.succ + y i
    let w' (i : Fin (n + 1)) := w i + (incrementVariance p i.succ : ℝ) * (a / terminalVariance p)
    earlierRatios p (Fin.cons 0 w') =
      ∑ i : Fin (n + 1),
        Real.exp (logFixing p (Fin.cons 0 w) i.castSucc -
          logFixing p (Fin.cons 0 w) (Fin.last (n + 1))) * Real.exp (-(fixingRate p i * a)) := by
  intro w w'
  let V := terminalVariance p
  let v (j : Fin (n + 1)) : ℝ := incrementVariance p j.succ
  have hfix (k : Fin (n + 2)) : logFixing p (Fin.cons 0 w') k =
      logFixing p (Fin.cons 0 w) k + (∑ j : Fin (n + 1) with j.succ ≤ k, v j) * (a / V) := by
    have hsum (x : Fin (n + 1) → ℝ) :
        (∑ j with j ≤ k, Fin.cons (α := fun _ => ℝ) 0 x j) =
          ∑ j : Fin (n + 1) with j.succ ≤ k, x j := by
      rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.zero_le, ite_true, zero_add]
    rw [logFixing, logFixing, hsum, hsum]
    simp only [w', Finset.sum_add_distrib, Finset.sum_mul, V, v]
    ring
  unfold earlierRatios
  apply Finset.sum_congr rfl
  intro i _
  rw [hfix, hfix, ← Real.exp_add]
  congr 1
  have hs : (∑ j : Fin (n + 1) with j.succ ≤ i.castSucc, v j) +
      (∑ j : Fin (n + 1) with i.castSucc < j.succ, v j) = ∑ j, v j := by
    simpa only [not_le] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (n + 1) => j.succ ≤ i.castSucc) v
  have hend : (∑ j : Fin (n + 1) with j.succ ≤ Fin.last (n + 1), v j) = ∑ j, v j := by
    simp only [Finset.filter_true_of_mem (fun (j : Fin (n + 1)) _ => Fin.le_last j.succ)]
  rw [hend, ← hs]
  change _ = _ + -(((∑ j : Fin (n + 1) with i.castSucc < j.succ, v j) / V) * a)
  ring

/-- The rates strictly decrease with the fixing dates. -/
theorem fixingRate_strictAnti {n : ℕ} (p : Parameters n) : StrictAnti (fixingRate p) := by
  intro i j hij
  apply div_lt_div_of_pos_right _ (terminalVariance_pos p)
  apply Finset.sum_lt_sum_of_subset (i := i)
  · intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (Fin.castSucc_lt_castSucc_iff.mpr hij).trans (Finset.mem_filter.mp hk).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.castSucc_lt_succ⟩
  · intro hi
    have hh := (Finset.mem_filter.mp hi).2
    change j.val < i.val + 1 at hh
    change i.val < j.val at hij
    omega
  · exact mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)
  · intro k _ _
    exact (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p k.succ)).le

/-- The last ratio has the rate used by the formal slow Euler series. -/
theorem fixingRate_last {n : ℕ} (p : Parameters n) :
    fixingRate p (Fin.last n) = slowRate p := by
  have he : (Finset.univ.filter (fun j : Fin (n + 1) => (Fin.last n).castSucc < j.succ)) =
      {Fin.last n} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    change n < j.val + 1 ↔ j.val = n
    omega
  rw [fixingRate, he, Finset.sum_singleton]
  change p.volatility ^ 2 * gap p (Fin.last n).succ / terminalVariance p = slowRate p
  have hg : gap p (Fin.last n).succ =
      p.times (Fin.last (n + 1)) - p.times (Fin.last n).castSucc := by
    unfold gap
    rw [dite_eq_right (show ((Fin.last n).succ : ℕ) ≠ 0 from Nat.succ_ne_zero _)]
    rfl
  rw [hg]
  unfold terminalVariance slowRate
  change p.volatility ^ 2 * (p.times (Fin.last (n + 1)) - p.times (Fin.last n).castSucc) /
      (p.volatility ^ 2 * p.times (Fin.last (n + 1))) =
    1 - p.times (Fin.last n).castSucc / p.times (Fin.last (n + 1))
  field_simp [p.positiveVolatility.ne', (p.positiveTimes (Fin.last (n + 1))).ne']

end AsianOption
