import AsianOption.ShiftedTailIntegral
import AsianOption.TailTaylor

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace AsianOption

/-- The sum of the earlier ratios after centering and translating the later
increments. -/
noncomputable def shiftedRatioSum {n : ℕ} (p : Parameters n) (a : ℝ)
    (y : Fin (n + 1) → ℝ) : ℝ :=
  earlierRatios p (Fin.cons 0 (fun i => p.logDrift * gap p i.succ +
    (y i + (incrementVariance p i.succ : ℝ) * (a / terminalVariance p))))

theorem shiftedRatioSum_nonneg {n : ℕ} (p : Parameters n) (a : ℝ) (y : Fin (n + 1) → ℝ) :
    0 ≤ shiftedRatioSum p a y := by
  unfold shiftedRatioSum earlierRatios
  exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

noncomputable def tailLinearCoefficient {n : ℕ} (p : Parameters n) (z : ℂ) (a : ℝ)
    (y : Fin (n + 1) → ℝ) : ℂ :=
  let u : ℝ := incrementVariance p 0
  (z - (a : ℂ) + ((u * (a / terminalVariance p) : ℝ) : ℂ) - ∑ i, (y i : ℂ)) / (u : ℂ)

private theorem tailFactor_ofReal_logShift {u : ℝ} (hu : 0 < u) (s : ℂ)
    {r : ℝ} (hr : 0 ≤ r) :
    tailFactor u (s / (u : ℂ)) (r : ℂ) =
      Complex.exp ((s * (Real.log (1 + r) : ℂ) - (Real.log (1 + r) : ℂ)^2 / 2) / (u : ℂ)) := by
  have hlog : (Real.log (1 + r) : ℂ) = Complex.log (1 + (r : ℂ)) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using
      Complex.ofReal_log (by linarith : 0 ≤ 1 + r)
  rw [tailFactor, ← hlog]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hu.ne']

/-- The full density integrand after centering at the conditional means
for the real part of the log strike. -/
noncomputable def shiftedLogAverageKernel {n : ℕ} (p : Parameters n) (z : ℂ)
    (y : Fin (n + 1) → ℝ) : ℂ :=
  centeredGaussianKernel (incrementVariance p 0) (terminalVariance p)
    (fun i => incrementVariance p i.succ) (z - (z.re : ℂ)) y *
      tailFactor (incrementVariance p 0) (tailLinearCoefficient p z z.re y) (shiftedRatioSum p z.re y : ℂ)

theorem shiftedLogAverageKernel_eq_centered {n : ℕ} (p : Parameters n) (z : ℂ)
    (y : Fin (n + 1) → ℝ) :
    let δ (i : Fin (n + 1)) := (incrementVariance p i.succ : ℝ) * (z.re / terminalVariance p)
    shiftedLogAverageKernel p z y = centeredLogAverageKernel p z (y + δ) := by
  intro δ
  have hu : 0 < (incrementVariance p 0 : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  rw [centeredLogAverageKernel_eq_shifted p z z.re y]
  unfold shiftedLogAverageKernel
  rw [tailLinearCoefficient, tailFactor_ofReal_logShift hu _ (shiftedRatioSum_nonneg p _ _)]
  rfl

/-- The shifted integral in the form to which the uniform Taylor bound
applies pointwise. -/
theorem normalizedDensity_eq_tailFactor_integral {n : ℕ} (p : Parameters n) (z : ℂ) (a : ℝ) :
    let u : ℝ := incrementVariance p 0
    let V := terminalVariance p
    let v (i : Fin (n + 1)) := incrementVariance p i.succ
    normalizedDensity p z =
      (((√(2 * Real.pi * u))⁻¹ : ℝ) *
        ∫ y : Fin (n + 1) → ℝ, centeredGaussianKernel u V v (z - (a : ℂ)) y *
          tailFactor u (tailLinearCoefficient p z a y) (shiftedRatioSum p a y : ℂ)) /
        ((√(2 * Real.pi * V))⁻¹ : ℝ) := by
  intro u V v
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  let w (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := p.logDrift * gap p i.succ +
    (y i + (v i : ℝ) * (a / V))
  have hfactor (y : Fin (n + 1) → ℝ) :
      Complex.exp (((z - (a : ℂ) + ((u * (a / V) : ℝ) : ℂ) - ∑ i, (y i : ℂ)) *
        (logRatioCorrection p (w y) : ℂ) - (logRatioCorrection p (w y) : ℂ)^2 / 2) / (u : ℂ)) =
        tailFactor u (tailLinearCoefficient p z a y) (shiftedRatioSum p a y : ℂ) :=
    (tailFactor_ofReal_logShift hu _ (shiftedRatioSum_nonneg p a y)).symm
  calc
    normalizedDensity p z =
      (((√(2 * Real.pi * u))⁻¹ : ℝ) *
        ∫ y : Fin (n + 1) → ℝ, centeredGaussianKernel u V v (z - (a : ℂ)) y *
          Complex.exp (((z - (a : ℂ) + ((u * (a / V) : ℝ) : ℂ) - ∑ i, (y i : ℂ)) *
            (logRatioCorrection p (w y) : ℂ) - (logRatioCorrection p (w y) : ℂ)^2 / 2) / (u : ℂ))) /
        ((√(2 * Real.pi * V))⁻¹ : ℝ) := normalizedDensity_eq_shiftedIntegral p z a
    _ = _ := by simp only [hfactor]

/-- On the region where the earlier ratios fit inside the Taylor radius,
the full integrand remainder is bounded by the Gaussian product density
times the uniform Taylor error. -/
theorem norm_shifted_integrand_remainder_le {n : ℕ} (p : Parameters n) (M : ℕ)
    (z : ℂ) (y : Fin (n + 1) → ℝ) {T : ℝ} (hT : |z.im| ≤ T)
    (hsmall : shiftedRatioSum p z.re y ≤ tailTaylorRadius (tailLinearCoefficient p z z.re y)) :
    let u : ℝ := incrementVariance p 0
    let v (i : Fin (n + 1)) := incrementVariance p i.succ
    let B := tailLinearCoefficient p z z.re y
    let x := shiftedRatioSum p z.re y
    ‖centeredGaussianKernel u (terminalVariance p) v (z - (z.re : ℂ)) y *
      (tailFactor u B (x : ℂ) -
        ∑ j ∈ Finset.range (M + 1), tailTaylorCoeff u B j * (x : ℂ)^j)‖ ≤
      (Real.exp (T^2 / (2 * u)) * ∏ i, gaussianPDFReal 0 (v i) (y i)) *
        (((M + 1 : ℝ) * Real.exp (1 + 1 / (2 * u))) * (x / tailTaylorRadius B)^(M + 1)) := by
  intro u v B x
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  rw [norm_mul]
  apply mul_le_mul
  · exact norm_centeredGaussianKernel_le hu (terminalVariance_pos p) v
      (by simp) (by simpa using hT) y
  · exact norm_tailFactor_sub_taylor_le hu B M ⟨shiftedRatioSum_nonneg p _ _, hsmall⟩
  · exact norm_nonneg _
  · exact mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)

end AsianOption
