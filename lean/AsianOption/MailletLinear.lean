import AsianOption.FormalSeries
import AsianOption.PolynomialRealPart
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

open Filter
open scoped PowerSeries Topology

namespace AsianOption

/-- The coefficient of the unknown term in the linearized Euler equation,
as a polynomial in the coefficient index. -/
noncomputable def indicialPolynomial {q : ℕ} (rate : ℝ) (a : Fin (q + 1) → ℂ) :
    Polynomial ℂ :=
  ∑ j, Polynomial.monomial j.val (a j * (-(rate : ℂ))^j.val)

theorem indicialPolynomial_coeff {q : ℕ} (rate : ℝ) (a : Fin (q + 1) → ℂ) (j : Fin (q + 1)) :
    (indicialPolynomial rate a).coeff j.val = a j * (-(rate : ℂ))^j.val := by
  classical
  rw [indicialPolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [Polynomial.coeff_monomial, show j'.val ≠ j.val from fun h => hne (Fin.ext h)]
  · simp

theorem indicialPolynomial_ne_zero {q : ℕ} {rate : ℝ} (hr : rate ≠ 0)
    {a : Fin (q + 1) → ℂ} (ha : ∃ j, a j ≠ 0) : indicialPolynomial rate a ≠ 0 := by
  obtain ⟨j, hj⟩ := ha
  intro h
  have hc := indicialPolynomial_coeff rate a j
  rw [h, Polynomial.coeff_zero] at hc
  exact mul_ne_zero hj (pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr))) hc.symm

theorem indicialPolynomial_eval {q : ℕ} (rate : ℝ) (a : Fin (q + 1) → ℂ) (k : ℕ) :
    (indicialPolynomial rate a).eval (k : ℂ) =
      ∑ j, a j * (-(rate : ℂ) * (k : ℂ))^j.val := by
  rw [indicialPolynomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_monomial, mul_pow, mul_assoc]

/-- A nonzero complex polynomial evaluated at real integers stays bounded
away from zero for all sufficiently large integers. -/
theorem eventually_norm_eval_nat_ge {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c ≤ ‖P.eval (n : ℂ)‖ := by
  have hpart : ∃ L : ℂ →ₗ[ℝ] ℝ, (∀ z, |L z| ≤ ‖z‖) ∧ realPolynomialPart L P ≠ 0 := by
    have hc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    by_cases hr : P.leadingCoeff.re = 0
    · refine ⟨Complex.imCLM.toLinearMap, Complex.abs_im_le_norm, ?_⟩
      intro hq
      have h := realPolynomialPart_coeff Complex.imCLM.toLinearMap P P.natDegree
      rw [hq, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at h
      exact hc (Complex.ext hr h.symm)
    · refine ⟨Complex.reCLM.toLinearMap, Complex.abs_re_le_norm, ?_⟩
      intro hq
      have h := realPolynomialPart_coeff Complex.reCLM.toLinearMap P P.natDegree
      rw [hq, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at h
      exact hr h.symm
  obtain ⟨L, hL, hQ⟩ := hpart
  let Q : Polynomial ℝ := realPolynomialPart L P
  change Q ≠ 0 at hQ
  have he (n : ℕ) : |Q.eval (n : ℝ)| ≤ ‖P.eval (n : ℂ)‖ := by
    rw [realPolynomialPart_eval]
    push_cast
    exact hL _
  by_cases hd : Q.degree ≤ 0
  · have hq := Polynomial.eq_C_of_degree_le_zero hd
    have hv : Q.coeff 0 ≠ 0 := by
      intro h
      exact hQ (by rw [hq, h, map_zero])
    refine ⟨|Q.coeff 0|, abs_pos.mpr hv, 0, fun n _ => ?_⟩
    have hval : Q.eval (n : ℝ) = Q.coeff 0 := by conv_lhs => rw [hq, Polynomial.eval_C]
    exact hval ▸ he n
  · have h := ((Polynomial.abs_tendsto_atTop (P := Q) (lt_of_not_ge hd)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (1 : ℝ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    exact ⟨1, zero_lt_one, N, fun n hn => (hN n hn).trans (he n)⟩

end AsianOption
