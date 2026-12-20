import AsianOption.FiniteTailAssembly
import AsianOption.NormalizedFiniteTail

open Filter Polynomial
open scoped BigOperators NNReal PowerSeries Topology

namespace AsianOption

theorem hasDensityTailApproximation {n : ℕ} (p : Parameters n) (m : ℕ) :
    HasDensityTailApproximation p m := by
  let R := slowRate p * (m + 1 : ℝ)
  let cutoff := slowRate p * ((m : ℝ) + 1 / 2)
  have hr := slowRate_pos p
  have hr0 : 0 ≤ R := by positivity
  have hcut : slowRate p * m < cutoff := by dsimp only [cutoff]; nlinarith
  have hcut' : 0 < R - cutoff := by dsimp only [R, cutoff]; nlinarith
  obtain ⟨C, hC, h⟩ := eventually_normalizedFiniteTail_error p m 1
  obtain ⟨A, hA⟩ := eventually_atTop.mp h
  let D := C * Real.exp R
  let B (t : ℝ) := D * (2 + t)^(m + 1) * Real.exp (-((R - cutoff) * t))
  have hB : Tendsto B atTop (𝓝 0) := by
    have hu := polynomial_mul_exp_decay (Polynomial.C D * (Polynomial.C 2 + Polynomial.X)^(m + 1)) hcut'
    simpa only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X] using hu
  refine ⟨normalizedFiniteTail p m, cutoff, B, normalizedFiniteTail_degreeBound p m,
    fun d hd => normalizedFiniteTail_slowCoeff p m d hd, hcut, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (A + 1), eventually_ge_atTop (1 : ℝ)] with t ht ht1 w hw
  have hnorm : ‖w - (t : ℂ)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm] using hw
  have him : |w.im| ≤ 1 := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, hnorm] using Complex.abs_im_le_norm (w - (t : ℂ))
  have hre : |w.re - t| ≤ 1 := by
    simpa only [Complex.sub_re, Complex.ofReal_re, hnorm] using Complex.abs_re_le_norm (w - (t : ℂ))
  have hre' := abs_le.mp hre
  have h1 : A ≤ w.re := by linarith
  have h2 : 0 ≤ 1 + w.re := by linarith
  have h3 : 1 + w.re ≤ 2 + t := by linarith
  have hpow : (1 + w.re)^(m + 1) ≤ (2 + t)^(m + 1) := pow_le_pow_left₀ h2 h3 _
  have hExp : Real.exp (-(slowRate p * w.re) * (m + 1)) ≤ Real.exp (R - R * t) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (show t - 1 ≤ w.re by linarith) hr0
    dsimp only [R] at h ⊢
    nlinarith only [h]
  refine (mul_le_mul_of_nonneg_right (hA w.re h1 w rfl him) (Real.exp_pos _).le).trans ?_
  calc
    _ ≤ C * (2 + t)^(m + 1) * Real.exp (R - R * t) * Real.exp (cutoff * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hExp
        (Real.exp_pos _).le (mul_nonneg hC (by positivity))) (Real.exp_pos _).le
    _ = _ := by
      dsimp only [B, D]
      rw [mul_assoc (C * (2 + t)^(m + 1)), ← Real.exp_add]
      rw [show R - R * t + cutoff * t = R + -((R - cutoff) * t) by ring, Real.exp_add]
      ring

/-- All discrete weighted arithmetic Asian call and put prices under
Black–Scholes are differentially transcendental in strike on every open
positive-strike interval, for grids with at least two future fixings. -/
theorem discreteAsian : DiscreteAsianTheorem :=
  discreteAsian_of_finiteTailApproximation fun _ => hasDensityTailApproximation

end AsianOption
