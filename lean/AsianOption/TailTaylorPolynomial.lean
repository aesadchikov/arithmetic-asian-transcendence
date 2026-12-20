import AsianOption.TailTaylor
import Mathlib.Analysis.Analytic.Binomial

open Filter Polynomial
open scoped BigOperators Topology

namespace AsianOption

private theorem iteratedDeriv_one_add_cpow_zero (B : ℂ) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ => (1 + z) ^ B) 0 = (descPochhammer ℂ j).eval B := by
  let hb := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := B)).hasFPowerSeriesAt
  have he := hb.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hb
  have hj := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff j) he
  simp only [binomialSeries, FormalMultilinearSeries.coeff_ofScalars] at hj
  have hEval (k : ℕ) : (descPochhammer ℤ k).smeval B =
      (descPochhammer ℂ k).eval B := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.eval_mul]
      simp [ih, Polynomial.smeval_sub, Polynomial.smeval_natCast]
  rw [← hEval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, ← hj]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]

/-- The order-`j` Taylor coefficient as a polynomial in the linear
log coefficient. The binomial coefficients carry all the dependence on it. -/
noncomputable def tailCoeffPolynomial (u : ℝ) (j : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (j + 1),
    C ((j.choose i : ℂ) * iteratedDeriv (j - i) (tailFactor u 0) 0 / (j.factorial : ℂ)) *
      descPochhammer ℂ i

theorem eval_tailCoeffPolynomial (u : ℝ) (j : ℕ) (B : ℂ) :
    (tailCoeffPolynomial u j).eval B = tailTaylorCoeff u B j := by
  have ht : tailFactor u B =ᶠ[𝓝 0] fun z => (1 + z) ^ B * tailFactor u 0 z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hn := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hz)
    simp only [tailFactor, zero_mul, zero_add, Complex.cpow_def_of_ne_zero hn,
      ← Complex.exp_add, sub_eq_add_neg, mul_comm B (Complex.log (1 + z))]
  have hB := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := B)).analyticAt
  have h0 := analyticAt_tailFactor u 0 (z := 0) (by simp)
  rw [tailTaylorCoeff, ht.iteratedDeriv_eq j,
    iteratedDeriv_fun_mul hB.contDiffAt h0.contDiffAt]
  simp only [tailCoeffPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, iteratedDeriv_one_add_cpow_zero, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tailCoeffPolynomial_coeff_above {u : ℝ} {j k : ℕ} (h : j < k) :
    (tailCoeffPolynomial u j).coeff k = 0 := by
  simp only [tailCoeffPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
    rw [descPochhammer_natDegree]
    exact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt h), mul_zero]

theorem tailCoeffPolynomial_coeff_top (u : ℝ) (j : ℕ) :
    (tailCoeffPolynomial u j).coeff j = (j.factorial : ℂ)⁻¹ := by
  simp only [tailCoeffPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  rw [Finset.sum_eq_single j]
  · have hm := monic_descPochhammer (R := ℂ) j
    have hc : (descPochhammer ℂ j).coeff j = 1 := by
      change (descPochhammer ℂ j).leadingCoeff = 1 at hm
      simpa only [Polynomial.leadingCoeff, descPochhammer_natDegree] using hm
    simp [hc, tailFactor, one_div]
  · intro i hi hne
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [descPochhammer_natDegree]
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne), mul_zero]
  · simp

end AsianOption
