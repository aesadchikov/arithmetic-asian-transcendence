import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic

namespace AsianOption

/-- Apply a real linear functional to each coefficient. -/
noncomputable def realPolynomialPart (L : ℂ →ₗ[ℝ] ℝ) (P : Polynomial ℂ) :
    Polynomial ℝ :=
  ∑ j ∈ P.support, Polynomial.monomial j (L (P.coeff j))

theorem realPolynomialPart_coeff (L : ℂ →ₗ[ℝ] ℝ) (P : Polynomial ℂ) (k : ℕ) :
    (realPolynomialPart L P).coeff k = L (P.coeff k) := by
  classical
  rw [realPolynomialPart, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hne
    simp [Polynomial.coeff_monomial, hne]
  · intro h
    simp [Polynomial.notMem_support_iff.mp h]

theorem realPolynomialPart_eval (L : ℂ →ₗ[ℝ] ℝ) (P : Polynomial ℂ) (x : ℝ) :
    (realPolynomialPart L P).eval x = L (P.eval (x : ℂ)) := by
  rw [realPolynomialPart, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_monomial, mul_comm]
  change _ = L (P.coeff j * (x : ℂ)^j)
  rw [← Complex.ofReal_pow, mul_comm (P.coeff j)]
  change x ^ j * L (P.coeff j) = L (x ^ j • P.coeff j)
  rw [LinearMap.map_smul]
  rfl

end AsianOption
