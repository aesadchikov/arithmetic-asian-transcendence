import AsianOption.NormalizedDensity

open MeasureTheory
open scoped BigOperators

namespace AsianOption

/-- The log of a single weighted fixing as a function of the increments. -/
noncomputable def logFixing {n : ℕ} (p : Parameters n) (z : Fin (n + 2) → ℝ)
    (i : Fin (n + 2)) : ℝ :=
  Real.log (p.weights i * p.spot) + ∑ j with j ≤ i, z j

theorem continuous_logFixing {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) :
    Continuous (fun z => logFixing p z i) := by
  have hs : Continuous (fun z : Fin (n + 2) → ℝ => ∑ j with j ≤ i, z j) :=
    continuous_finsetSum _ (fun j _ => continuous_apply j)
  exact continuous_const.add hs

theorem logFixing_sub_last {n : ℕ} (p : Parameters n) (w : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    logFixing p (Fin.cons 0 w) i.castSucc - logFixing p (Fin.cons 0 w) (Fin.last (n + 1)) =
      Real.log (p.weights i.castSucc * p.spot) -
        Real.log (p.weights (Fin.last (n + 1)) * p.spot) -
        ∑ j : Fin (n + 1) with i.castSucc < j.succ, w j := by
  have hsum (k : Fin (n + 2)) :
      (∑ j with j ≤ k, Fin.cons (α := fun _ => ℝ) 0 w j) =
        ∑ j : Fin (n + 1) with j.succ ≤ k, w j := by
    rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.zero_le, ite_true, zero_add]
  rw [logFixing, logFixing, hsum, hsum]
  simp only [Finset.filter_true_of_mem (fun (j : Fin (n + 1)) _ => Fin.le_last j.succ)]
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (n + 1) => j.succ ≤ i.castSucc) w
  simp only [not_le] at hs
  rw [← hs]
  ring

/-- Ratios of the earlier weighted fixings to the final one. -/
noncomputable def earlierRatios {n : ℕ} (p : Parameters n)
    (z : Fin (n + 2) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), Real.exp (logFixing p z i.castSucc - logFixing p z (Fin.last (n + 1)))

theorem log_average_eq_logFixing_add_log_ratios {n : ℕ} (p : Parameters n)
    (z : Fin (n + 2) → ℝ) :
    Real.log (average p z) =
      logFixing p z (Fin.last (n + 1)) + Real.log (1 + earlierRatios p z) := by
  let L := logFixing p z (Fin.last (n + 1))
  have hsum : average p z = ∑ i, Real.exp (logFixing p z i) := by
    unfold average
    apply Finset.sum_congr rfl
    intro i _
    rw [logFixing, Real.exp_add, Real.exp_log (mul_pos (p.positiveWeights i) p.positiveSpot)]
  have hratio : Real.exp L * earlierRatios p z =
      ∑ i : Fin (n + 1), Real.exp (logFixing p z i.castSucc) := by
    rw [earlierRatios, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Real.exp_add]
    congr 1
    change L + (logFixing p z i.castSucc - L) = _
    ring
  have hpos : 0 < 1 + earlierRatios p z := by
    have hn : 0 ≤ earlierRatios p z := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    linarith
  rw [hsum, Fin.sum_univ_castSucc]
  change Real.log (_ + Real.exp L) = L + Real.log (1 + earlierRatios p z)
  rw [show (∑ i : Fin (n + 1), Real.exp (logFixing p z i.castSucc)) + Real.exp L =
      Real.exp L * (1 + earlierRatios p z) by rw [mul_add, mul_one, hratio, add_comm],
    Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp]

/-- The first increment cancels in each ratio, so the log correction is fixed
when conditioning on the later increments. -/
theorem earlierRatios_cons {n : ℕ} (p : Parameters n) (x : ℝ) (z : Fin (n + 1) → ℝ) :
    earlierRatios p (Fin.cons x z) = earlierRatios p (Fin.cons 0 z) := by
  have hshift (i : Fin (n + 2)) :
      logFixing p (Fin.cons x z) i = x + logFixing p (Fin.cons 0 z) i := by
    unfold logFixing
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.zero_le, if_true, zero_add]
    ring
  unfold earlierRatios
  apply Finset.sum_congr rfl
  intro i _
  rw [hshift, hshift, add_sub_add_left_eq_sub]

/-- The conditional mean of the final log fixing given the later increments. -/
noncomputable def conditionalTerminalMean {n : ℕ} (p : Parameters n)
    (w : Fin (n + 1) → ℝ) : ℝ :=
  p.logDrift * gap p 0 + logFixing p (Fin.cons 0 w) (Fin.last (n + 1))

/-- The log correction from adding the earlier fixings. -/
noncomputable def logRatioCorrection {n : ℕ} (p : Parameters n)
    (w : Fin (n + 1) → ℝ) : ℝ :=
  Real.log (1 + earlierRatios p (Fin.cons 0 w))

theorem logAverageMean_eq_final_add_log_ratios {n : ℕ} (p : Parameters n)
    (w : Fin (n + 1) → ℝ) :
    logAverageMean p w = conditionalTerminalMean p w + logRatioCorrection p w := by
  rw [logAverageMean, log_average_eq_logFixing_add_log_ratios,
    conditionalTerminalMean, logRatioCorrection, add_assoc]

/-- The shifted Gaussian in the conditional mixture factors into the original
kernel and the correction from the log ratio. -/
theorem gaussianKernel_add_mean {v : ℝ} (hv : v ≠ 0) (m u : ℝ) (z : ℂ) :
    gaussianKernel v (m + u) z = gaussianKernel v m z *
      Complex.exp (((z - (m : ℂ)) * (u : ℂ) - (u : ℂ)^2 / 2) / (v : ℂ)) := by
  rw [gaussianKernel, gaussianKernel, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hv]
  ring

/-- The exact conditional integral written as the final-fixing kernel times
the correction from the earlier fixings. -/
theorem complexLogAverageDensity_eq_terminalMixture {n : ℕ} (p : Parameters n) (z : ℂ) :
    complexLogAverageDensity p z =
      ((√(2 * Real.pi * (incrementVariance p 0 : ℝ)))⁻¹ : ℝ) *
        ∫ w, gaussianKernel (incrementVariance p 0) (conditionalTerminalMean p w) z *
          Complex.exp (((z - (conditionalTerminalMean p w : ℂ)) * (logRatioCorrection p w : ℂ) -
            (logRatioCorrection p w : ℂ)^2 / 2) / ((incrementVariance p 0 : ℝ) : ℂ))
          ∂(laterIncrements p) := by
  have hv : (incrementVariance p 0 : ℝ) ≠ 0 :=
    (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)).ne'
  unfold complexLogAverageDensity
  congr 1
  apply integral_congr_ae
  filter_upwards [] with w
  rw [logAverageMean_eq_final_add_log_ratios, gaussianKernel_add_mean hv]

end AsianOption
