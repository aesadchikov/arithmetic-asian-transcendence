import AmericanPut.Formal.MinimalEquation
import AsianOption.FormalSeries
import AsianOption.PolynomialTaylor
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.PowerSeries.Trunc

open MvPolynomial
open scoped PowerSeries

namespace AsianOption

/-- A minimal polynomial relation has a nonzero evaluated partial derivative. -/
theorem exists_regular_polynomial_relation {ι : Type*} {A : Type*} [CommRing A] [Algebra ℂ A]
    [Nontrivial A] (Y : ι → A) (P : MvPolynomial ι ℂ) (hP : P ≠ 0) (hY : aeval Y P = 0) :
    ∃ Q : MvPolynomial ι ℂ, aeval Y Q = 0 ∧ ∃ i, aeval Y (pderiv i Q) ≠ 0 := by
  obtain ⟨Q, hQ, hQY, i, hi⟩ := AmericanPut.Formal.exists_relation_with_nonzero_partial
    (algebraMap ℂ A) (FaithfulSMul.algebraMap_injective ℂ A) Y ⟨P, hP, hY⟩
  exact ⟨Q, hQY, i, hi⟩

private theorem coeff_mul_congr_below {F F' G G' : ℂ⟦X⟧} {m : ℕ}
    (hF : ∀ i < m, PowerSeries.coeff i F = PowerSeries.coeff i F')
    (hG : ∀ i < m, PowerSeries.coeff i G = PowerSeries.coeff i G') (j : ℕ) (hj : j < m) :
    PowerSeries.coeff j (F * G) = PowerSeries.coeff j (F' * G') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have heq : i.1 + i.2 = j := Finset.mem_antidiagonal.mp hi
  rw [hF _ (by omega), hG _ (by omega)]

theorem coeff_aeval_congr_below {ι : Type*} (P : MvPolynomial ι ℂ) {m : ℕ}
    {Y Z : ι → ℂ⟦X⟧} (h : ∀ a i, i < m → PowerSeries.coeff i (Y a) = PowerSeries.coeff i (Z a)) :
    ∀ i < m, PowerSeries.coeff i (aeval Y P) = PowerSeries.coeff i (aeval Z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => intro i hi; simp
  | add P Q hP hQ => intro i hi; simp [hP i hi, hQ i hi]
  | mul_X P a hP =>
      intro i hi
      simp only [map_mul, aeval_X]
      exact coeff_mul_congr_below hP (h a) i hi

/-- Linearized coefficients obtained at the truncation agree with those at
the full solution through the last retained order. -/
theorem coeff_truncated_partial {ι : Type*} (P : MvPolynomial ι ℂ) (i : ι)
    (Y : ι → ℂ⟦X⟧) (m k : ℕ) (hk : k < m) :
    ((translatedPolynomial Polynomial.C (fun a => PowerSeries.trunc m (Y a)) P).coeff
      (Finsupp.single i 1)).coeff k =
    PowerSeries.coeff k (aeval Y (pderiv i P)) := by
  rw [coeff_single_translatedPolynomial, ← Polynomial.coeff_coe]
  let f : Polynomial ℂ →+* ℂ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  change PowerSeries.coeff k (f (eval₂ Polynomial.C (fun a => PowerSeries.trunc m (Y a))
    (pderiv i P))) = _
  rw [eval₂_comp_left f]
  have hf : f.comp Polynomial.C = algebraMap ℂ ℂ⟦X⟧ := by
    ext z
    simp [f]
  rw [hf]
  exact coeff_aeval_congr_below _ (fun a j hj => PowerSeries.coeff_coe_trunc_of_lt hj) k hk

end AsianOption
