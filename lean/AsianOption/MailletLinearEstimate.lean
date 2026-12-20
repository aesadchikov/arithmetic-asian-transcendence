import AsianOption.MailletMajorant
import AsianOption.MailletLinear

open scoped PowerSeries

namespace AsianOption

private theorem coeff_poly_mul_series (P : Polynomial ℂ) (V : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((P : ℂ⟦X⟧) * V) =
      ∑ i ∈ P.support, P.coeff i * if i ≤ n then PowerSeries.coeff (n - i) V else 0 := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  change PowerSeries.coeff n
    (Polynomial.coeToPowerSeries.ringHom
      (∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ i) * V) = _
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.coeToPowerSeries.ringHom.map_mul,
    Polynomial.coeToPowerSeries.ringHom.map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']

/-- The order-`k` terms of the linearization supply the indicial
polynomial. All other terms are bounded using earlier coefficients. -/
theorem maillet_linear_remainder {q : ℕ} (P : Fin (q + 1) → Polynomial ℂ)
    {m k : ℕ} (rate : ℝ) (u : ℕ → ℝ) (V : Fin (q + 1) → ℂ⟦X⟧)
    (hcoeff : ∀ i j, PowerSeries.coeff j (V i) =
      if j < m then 0 else (-(rate : ℂ) * j)^i.val * (u j : ℂ))
    (hlow : ∀ i j, j < k → (P i).coeff j = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hjet : ∀ (i : Fin (q + 1)) (n j : ℕ), 1 ≤ n → j ≤ n → ‖(-(rate : ℂ) * j)^i.val‖ ≤ B * (n : ℝ)^q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 1 ≤ A → ∀ n > m, ∀ p : ℕ,
      (∀ j, m ≤ j → j < n → |u j| ≤ mailletWeight m p A j) →
      ‖PowerSeries.coeff (n + k) (∑ i, ((P i : Polynomial ℂ) : ℂ⟦X⟧) * V i) -
          (indicialPolynomial rate (fun i => (P i).coeff k)).eval (n : ℂ) * (u n : ℂ)‖ ≤
        C * (n : ℝ)^q * mailletWeight m p A (n - 1) := by
  classical
  let C := ∑ i, ∑ j ∈ (P i).support.erase k, ‖(P i).coeff j‖ * B
  refine ⟨C, by dsimp [C]; positivity, fun A hA n hn p hu => ?_⟩
  let W := mailletWeight m p A (n - 1)
  have hW : 0 ≤ W := mailletWeight_nonneg (by linarith)
  have hnk : k ≤ n + k := by omega
  have hn1 : 1 ≤ n := by omega
  let F (i : Fin (q + 1)) (j : ℕ) : ℂ := (P i).coeff j *
    if j ≤ n + k then PowerSeries.coeff (n + k - j) (V i) else 0
  have hex (i : Fin (q + 1)) : (∑ j ∈ (P i).support, F i j) =
      (P i).coeff k * (-(rate : ℂ) * n)^i.val * (u n : ℂ) +
        ∑ j ∈ (P i).support.erase k, F i j := by
    have hk : F i k = (P i).coeff k * (-(rate : ℂ) * n)^i.val * (u n : ℂ) := by
      simp only [F, if_pos hnk, Nat.add_sub_cancel, hcoeff, if_neg (by omega : ¬ n < m)]
      ring
    by_cases hmem : k ∈ (P i).support
    · rw [← hk, Finset.add_sum_erase _ _ hmem]
    · have hzero := Polynomial.notMem_support_iff.mp hmem
      simp [hzero]
  simp only [map_sum, coeff_poly_mul_series]
  change ‖(∑ i, ∑ j ∈ (P i).support, F i j) -
    (indicialPolynomial rate (fun i => (P i).coeff k)).eval (n : ℂ) * (u n : ℂ)‖ ≤ _
  simp_rw [hex, Finset.sum_add_distrib, indicialPolynomial_eval, Finset.sum_mul,
    add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  unfold C
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  by_cases hlt : j < k
  · simp [F, hlow i j hlt]
  by_cases hjn : j ≤ n + k
  · let r := n + k - j
    have hr : r < n := by dsimp [r]; omega
    by_cases hrm : r < m
    · simp [F, hjn, r, hcoeff, hrm]
      positivity
    · have hjcoeff : F i j = (P i).coeff j * ((-(rate : ℂ) * r)^i.val * (u r : ℂ)) := by
        have hrr : ¬n + k - j < m := hrm
        simp [F, hjn, hcoeff, hrr, r]
      rw [hjcoeff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ ‖(P i).coeff j‖ * ((B * (n : ℝ)^q) * W) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hjet i n r hn1 hr.le)
            ((hu r (by omega) hr).trans (mailletWeight_mono hA (by omega)))
            (abs_nonneg _) (by positivity)) (norm_nonneg _)
        _ = _ := by dsimp [W]; ring
  · simp [F, hjn]
    positivity

end AsianOption
