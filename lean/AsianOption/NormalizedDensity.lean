import AsianOption.Assembly
import AsianOption.LogDensity
import Mathlib.Analysis.Complex.CauchyIntegral

open ProbabilityTheory
open scoped NNReal

namespace AsianOption

/-- Mean of the log of the final weighted fixing. -/
noncomputable def terminalMean {n : ℕ} (p : Parameters n) : ℝ :=
  Real.log (p.weights (Fin.last (n + 1)) * p.spot) +
    p.logDrift * p.times (Fin.last (n + 1))

/-- The final fixing's centered Gaussian density, extended to complex log strike. -/
noncomputable def terminalGaussian {n : ℕ} (p : Parameters n) (z : ℂ) : ℂ :=
  ((√(2 * Real.pi * terminalVariance p))⁻¹ : ℝ) *
    gaussianKernel (terminalVariance p) 0 z

theorem terminalGaussian_ne_zero {n : ℕ} (p : Parameters n) (z : ℂ) :
    terminalGaussian p z ≠ 0 := by
  have hv := terminalVariance_pos p
  have h : 0 < (√(2 * Real.pi * terminalVariance p))⁻¹ := by positivity
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') (Complex.exp_ne_zero _)

theorem differentiable_terminalGaussian {n : ℕ} (p : Parameters n) :
    Differentiable ℂ (terminalGaussian p) := by
  unfold terminalGaussian gaussianKernel
  fun_prop

@[simp] theorem terminalGaussian_ofReal {n : ℕ} (p : Parameters n) (t : ℝ) :
    terminalGaussian p (t : ℂ) =
      (gaussianPDFReal 0 ⟨terminalVariance p, (terminalVariance_pos p).le⟩ t : ℂ) := by
  rw [terminalGaussian, gaussianKernel_ofReal, ← Complex.ofReal_mul]
  rfl

/-- The complex extension of the log average density divided by the density
of the final fixing, both at the same centered log strike. -/
noncomputable def normalizedDensity {n : ℕ} (p : Parameters n) (z : ℂ) : ℂ :=
  complexLogAverageDensity p (z + (terminalMean p : ℂ)) / terminalGaussian p z

theorem differentiable_normalizedDensity {n : ℕ} (p : Parameters n) :
    Differentiable ℂ (normalizedDensity p) :=
  ((differentiable_complexLogAverageDensity p).comp (differentiable_id.add_const _)).div
    (differentiable_terminalGaussian p) (terminalGaussian_ne_zero p)

theorem analyticAt_normalizedDensity {n : ℕ} (p : Parameters n) (z : ℂ) :
    AnalyticAt ℂ (normalizedDensity p) z :=
  (differentiable_normalizedDensity p).analyticAt z

@[simp] theorem normalizedDensity_ofReal {n : ℕ} (p : Parameters n) (t : ℝ) :
    normalizedDensity p (t : ℂ) =
      ((logAverageDensity p (t + terminalMean p) /
        gaussianPDFReal 0 ⟨terminalVariance p, (terminalVariance_pos p).le⟩ t : ℝ) : ℂ) := by
  rw [normalizedDensity, ← Complex.ofReal_add, complexLogAverageDensity_ofReal,
    terminalGaussian_ofReal, Complex.ofReal_div]

theorem normalizedDensity_from_strikeDensity {n : ℕ} (p : Parameters n) (t : ℝ) :
    normalizedDensity p (t : ℂ) =
      ((Real.exp (t + terminalMean p) * averageDensity p (Real.exp (t + terminalMean p)) /
        gaussianPDFReal 0 ⟨terminalVariance p, (terminalVariance_pos p).le⟩ t : ℝ) : ℂ) := by
  rw [normalizedDensity_ofReal, averageDensity, if_pos (Real.exp_pos _), Real.log_exp,
    mul_div_cancel₀ _ (Real.exp_ne_zero _)]

end AsianOption
