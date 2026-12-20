import AsianOption.MailletConvolution
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open MvPolynomial
open scoped PowerSeries

namespace AsianOption

private noncomputable def factorIndices {ι : Type*} (d : ι →₀ ℕ) :
    Finset (Σ i, Fin (d i)) :=
  d.support.sigma (fun _ => Finset.univ)

private theorem factorIndices_card {ι : Type*} (d : ι →₀ ℕ) :
    (factorIndices d).card = d.sum (fun _ x => x) := by
  simp [factorIndices, Finset.card_sigma, Finsupp.sum]

private theorem factorIndices_prod {ι A : Type*} [CommMonoid A] (Y : ι → A) (d : ι →₀ ℕ) :
    (∏ i ∈ factorIndices d, Y i.1) = d.prod (fun i a => Y i ^ a) := by
  simp [factorIndices, Finset.prod_sigma, Finsupp.prod]

/-- Fixed polynomial coefficients and the finite support of the nonlinear
Taylor part contribute only a polynomial factor in the coefficient index. -/
theorem maillet_nonlinear_remainder {ι : Type*} (T : MvPolynomial ι (Polynomial ℂ))
    (hT : ∀ d ∈ T.support, 2 ≤ d.sum (fun _ a => a)) {m k q : ℕ} (hm : k + 1 < m)
    (Y : ι → ℂ⟦X⟧) (hzero : ∀ i j, j < m → PowerSeries.coeff j (Y i) = 0)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ (A : ℝ), 1 ≤ A → ∀ n > m, ∀ p : ℕ,
      (∀ i j, m ≤ j → j < n →
        ‖PowerSeries.coeff j (Y i)‖ ≤ (B * (n : ℝ)^q) * mailletWeight m p A j) →
      ‖PowerSeries.coeff (n + k) (eval₂ Polynomial.coeToPowerSeries.ringHom Y T)‖ ≤
        C * (n : ℝ)^e * mailletWeight m p A (n - 1) := by
  classical
  let e := (q + 1) * T.support.sup (fun d => d.sum fun _ a => a)
  let C := ∑ d ∈ T.support, ∑ j ∈ (T.coeff d).support,
    ‖(T.coeff d).coeff j‖ * (((k : ℝ) + 2) * B) ^ (factorIndices d).card
  refine ⟨C, by dsimp [C]; positivity, e, fun A hA n hn p hY => ?_⟩
  let W := mailletWeight m p A (n - 1)
  have hW : 0 ≤ W := mailletWeight_nonneg (by linarith)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  conv_lhs => rw [T.as_sum]
  change ‖PowerSeries.coeff (n + k) (eval₂Hom Polynomial.coeToPowerSeries.ringHom Y
    (∑ d ∈ T.support, monomial d (T.coeff d)))‖ ≤ _
  rw [map_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  unfold C
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  rw [coe_eval₂Hom, eval₂_monomial, ← factorIndices_prod]
  conv_lhs => rw [(T.coeff d).as_sum_support_C_mul_X_pow]
  rw [map_sum, Finset.sum_mul, map_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  simp only [Polynomial.coeToPowerSeries.ringHom.map_mul,
    Polynomial.coeToPowerSeries.ringHom.map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul]
  by_cases hjn : j ≤ n + k
  · rw [PowerSeries.coeff_X_pow_mul', if_pos hjn, norm_mul]
    have hcard : 2 ≤ (factorIndices d).card := factorIndices_card d ▸ hT d hd
    have hc := maillet_coeff_prod_bound (factorIndices d) hm hn
      (Nat.sub_le (n + k) j) hcard (fun (i : Σ i, Fin (d i)) => Y i.1)
      hA (show 0 ≤ B * (n : ℝ)^q by positivity)
      (fun i _ r hr => hzero i.1 r hr) (fun i _ r => hY i.1 r)
    have hdeg : ((n + k - j : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 2) * n := by
      have := (show ((n + k - j : ℕ) : ℝ) ≤ (n : ℝ) + k by exact_mod_cast Nat.sub_le (n+k) j)
      nlinarith
    have hG : ((((n + k - j : ℕ) : ℝ) + 1) ^ (factorIndices d).card) *
        (B * (n : ℝ)^q) ^ (factorIndices d).card ≤
        (((k : ℝ) + 2) * B) ^ (factorIndices d).card * (n : ℝ)^e := by
      rw [← mul_pow]
      calc
        _ ≤ ((((k : ℝ) + 2) * n) * (B * (n : ℝ)^q)) ^ (factorIndices d).card := by
          gcongr
        _ = (((k : ℝ) + 2) * B) ^ (factorIndices d).card *
            (n : ℝ)^((q + 1) * (factorIndices d).card) := by
          rw [show (((k : ℝ) + 2) * n) * (B * (n : ℝ)^q) =
              (((k : ℝ) + 2) * B) * (n : ℝ)^(q + 1) by rw [pow_succ]; ring,
            mul_pow, pow_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_right₀ hn1
          exact Nat.mul_le_mul_left _ (by
            rw [factorIndices_card]
            exact Finset.le_sup (f := fun d => d.sum fun _ a => a) hd)
    refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hG hW))
      (norm_nonneg _)).trans_eq ?_
    ring
  · rw [PowerSeries.coeff_X_pow_mul', if_neg hjn, mul_zero, norm_zero]
    positivity

end AsianOption
