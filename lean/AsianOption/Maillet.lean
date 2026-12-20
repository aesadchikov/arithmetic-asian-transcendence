import AsianOption.MailletAlgebra
import AsianOption.MailletLinearEstimate
import AsianOption.MailletRemainder
import Mathlib.RingTheory.PowerSeries.Order

open MvPolynomial
open scoped PowerSeries

namespace AsianOption

private theorem translated_tail_evaluation {ι : Type*} (P : MvPolynomial ι ℂ)
    (Y : ι → ℂ⟦X⟧) (m : ℕ) :
    eval₂ Polynomial.coeToPowerSeries.ringHom
      (fun i => Y i - (↑(PowerSeries.trunc m (Y i)) : ℂ⟦X⟧))
      (translatedPolynomial Polynomial.C (fun i => PowerSeries.trunc m (Y i)) P) =
        aeval Y P := by
  let ψ := eval₂Hom Polynomial.coeToPowerSeries.ringHom
    (fun i => Y i - (↑(PowerSeries.trunc m (Y i)) : ℂ⟦X⟧))
  change ψ (eval₂ (C.comp Polynomial.C) (fun i => C (PowerSeries.trunc m (Y i)) + X i) P) = _
  rw [eval₂_comp_left ψ, aeval_def]
  congr 1
  · ext a
    simp [ψ]
  · funext i
    simp [ψ, add_sub_cancel]

private theorem euler_multiplier_bound {q : ℕ} (rate : ℝ) (i : Fin (q + 1))
    (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n) :
    ‖(-(rate : ℂ) * j)^i.val‖ ≤ (max 1 |rate|)^q * (n : ℝ)^q := by
  simp only [norm_pow, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  rw [← mul_pow]
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hjr : (j : ℝ) ≤ n := by exact_mod_cast hj
  refine (pow_le_pow_left₀ (by positivity) (show |rate| * (j : ℝ) ≤
    max 1 |rate| * n from mul_le_mul (le_max_right _ _) hjr (by positivity)
    (le_trans zero_le_one (le_max_left _ _))) _).trans ?_
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hnr) (by omega)

/-- Maillet's Gevrey bound for autonomous polynomial equations in Euler jets.
The proof uses the first nonzero linearized coefficient and a rising
factorial majorant for the recursion. -/
theorem eulerMaillet : EulerMaillet := by
  intro rate u q P hr hP hrel
  let S : ℂ⟦X⟧ := PowerSeries.mk (fun n => (u n : ℂ))
  let Y (i : Fin (q + 1)) := (euler rate)^[i.val] S
  obtain ⟨Q, hQ, i, hi⟩ := exists_regular_polynomial_relation Y P hP hrel
  let cond (k : ℕ) := ∃ i, PowerSeries.coeff k (aeval Y (pderiv i Q)) ≠ 0
  have hcond : ∃ k, cond k := by
    obtain ⟨k, hk⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.mpr hi
    exact ⟨k, i, hk⟩
  let k := Nat.find hcond
  let m := k + 2
  have hkm : k + 1 < m := by dsimp [m]; omega
  have hk : cond k := Nat.find_spec hcond
  have hlt (j : ℕ) (hj : j < k) (i : Fin (q + 1)) :
      PowerSeries.coeff j (aeval Y (pderiv i Q)) = 0 := by
    by_contra hn
    exact Nat.find_min hcond hj ⟨i, hn⟩
  let V (i : Fin (q + 1)) := Y i - (↑(PowerSeries.trunc m (Y i)) : ℂ⟦X⟧)
  let T := translatedPolynomial Polynomial.C (fun i => PowerSeries.trunc m (Y i)) Q
  let J (i : Fin (q + 1)) : Polynomial ℂ := T.coeff (Finsupp.single i 1)
  have hzero (i : Fin (q + 1)) (j : ℕ) (hj : j < m) : PowerSeries.coeff j (V i) = 0 := by
    dsimp only [V]
    rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hj, sub_self]
  have hV (i : Fin (q + 1)) (j : ℕ) :
      PowerSeries.coeff j (V i) =
        if j < m then 0 else (-(rate : ℂ) * j)^i.val * (u j : ℂ) := by
    split_ifs with h
    · exact hzero i j h
    · dsimp only [V]
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_neg h, sub_zero]
      simpa only [Y, S, PowerSeries.coeff_mk] using coeff_iterate_euler rate S i.val j
  have hlow (i : Fin (q + 1)) (j : ℕ) (hj : j < k) : (J i).coeff j = 0 := by
    dsimp only [J, T]
    rw [coeff_truncated_partial _ _ _ _ _ (by omega)]
    exact hlt j hj i
  have hJ : ∃ i, (J i).coeff k ≠ 0 := by
    obtain ⟨i, hi⟩ := hk
    exact ⟨i, by
      dsimp only [J, T]
      rw [coeff_truncated_partial _ _ _ _ _ (by omega)]
      exact hi⟩
  let L := indicialPolynomial rate (fun i => (J i).coeff k)
  obtain ⟨c, hc, N₀, hL⟩ := eventually_norm_eval_nat_ge (indicialPolynomial_ne_zero hr hJ)
  let B := (max 1 |rate|)^q
  have hB : 0 ≤ B := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  obtain ⟨C₁, hC₁, hlinear⟩ := maillet_linear_remainder J rate u V hV hlow B hB
    (euler_multiplier_bound rate)
  obtain ⟨C₂, hC₂, e, hnonlinear⟩ := maillet_nonlinear_remainder (nonlinearPart T)
    (nonlinearPart_degree T) (q := q) hkm V hzero B hB
  have hEq : eval₂ Polynomial.coeToPowerSeries.ringHom V T = 0 :=
    (translated_tail_evaluation Q Y m).trans hQ
  let N := max N₀ (max (m + 1) ((T.coeff 0).natDegree + 1))
  have hmN : m < N := by dsimp [N]; omega
  have hdegree : (T.coeff 0).natDegree < N := by dsimp [N]; omega
  let s := max q e
  apply hasGevreyBound_of_maillet_step u (m := m) (N := N) (s := s) hmN
    ((C₁ + C₂) / c) (div_nonneg (add_nonneg hC₁ hC₂) hc.le)
  intro A hA n hn hu
  let W := mailletWeight m s A (n - 1)
  have hW : 0 ≤ W := mailletWeight_nonneg (by linarith)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let lin := PowerSeries.coeff (n + k) (∑ i, ((J i : Polynomial ℂ) : ℂ⟦X⟧) * V i)
  let nonlin := PowerSeries.coeff (n + k)
    (eval₂ Polynomial.coeToPowerSeries.ringHom V (nonlinearPart T))
  have hlin : ‖lin - L.eval (n : ℂ) * (u n : ℂ)‖ ≤ C₁ * (n : ℝ)^q * W :=
    hlinear A hA n (by omega) s hu
  have hnlin : ‖nonlin‖ ≤ C₂ * (n : ℝ)^e * W := by
    apply hnonlinear A hA n (by omega) s
    intro i j hjm hjn
    rw [hV, if_neg (by omega), norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (euler_multiplier_bound rate i n j (by omega) hjn.le)
      (hu j hjm hjn) (abs_nonneg _) (by positivity)
  have hsum : lin + nonlin = 0 := by
    have hh := congrArg (PowerSeries.coeff (n + k)) hEq
    conv at hh => lhs; arg 2; rw [eq_constant_add_linear_add_nonlinear T]
    simp only [eval₂_add, eval₂_C, Polynomial.coeToPowerSeries.ringHom_apply,
      map_add, Polynomial.coeff_coe, map_zero] at hh
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (T.coeff 0).natDegree < n + k),
      zero_add] at hh
    change PowerSeries.coeff (n + k) (eval₂Hom Polynomial.coeToPowerSeries.ringHom V
      (∑ i, monomial (Finsupp.single i 1) (J i))) + nonlin = 0 at hh
    simpa [eval₂_monomial, Finsupp.prod_single_index, lin] using hh
  have hmain : L.eval (n : ℂ) * (u n : ℂ) =
      -(lin - L.eval (n : ℂ) * (u n : ℂ)) - nonlin := by
    linear_combination hsum
  have hlower : c ≤ ‖L.eval (n : ℂ)‖ := hL _ (le_trans (le_max_left _ _) hn)
  have hbound : c * |u n| ≤ (C₁ + C₂) * (n : ℝ)^s * W := by
    calc
      _ ≤ ‖L.eval (n : ℂ) * (u n : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hlower (abs_nonneg _)
      _ ≤ ‖lin - L.eval (n : ℂ) * (u n : ℂ)‖ + ‖nonlin‖ := by
        conv_lhs => rw [hmain]
        simpa only [norm_neg] using norm_sub_le (-(lin - L.eval (n : ℂ) * (u n : ℂ))) nonlin
      _ ≤ _ := by
        refine (add_le_add hlin hnlin).trans ?_
        rw [add_mul, add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hn1 (le_max_left _ _)) hC₁) hW)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hn1 (le_max_right _ _)) hC₂) hW)
  exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hbound) |>.trans_eq (by ring)

end AsianOption
