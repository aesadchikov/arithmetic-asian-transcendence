import AsianOption.FormalSeries
import AsianOption.MailletWeights

open scoped BigOperators

namespace AsianOption

/-- Gevrey majorant for the coefficients of a tail starting at index `m`. -/
noncomputable def mailletWeight (m s : ℕ) (A : ℝ) (n : ℕ) : ℝ :=
  A ^ (n - m + 1) * ((m + 1).ascFactorial (n - m) : ℝ)^s

theorem mailletWeight_succ {m n s : ℕ} (hm : m ≤ n) (A : ℝ) :
    mailletWeight m s A (n + 1) = A * (↑(n + 1) : ℝ)^s * mailletWeight m s A n := by
  unfold mailletWeight
  rw [show n + 1 - m = n - m + 1 by omega, pow_succ, Nat.ascFactorial_succ]
  push_cast
  rw [Nat.cast_sub hm, show (m : ℝ) + 1 + ((n : ℝ) - m) = (n : ℝ) + 1 by ring, mul_pow]
  ring

theorem mailletWeight_nonneg {m s n : ℕ} {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ mailletWeight m s A n := by
  unfold mailletWeight
  positivity

theorem mailletWeight_le {m s n : ℕ} {A : ℝ} (hA : 1 ≤ A) (hn : m ≤ n) :
    mailletWeight m s A n ≤ A * A^n * (n.factorial : ℝ)^s := by
  have hf : (m + 1).ascFactorial (n - m) ≤ n.factorial := by
    calc
      _ = 1 * (m + 1).ascFactorial (n - m) := (one_mul _).symm
      _ ≤ m.factorial * (m + 1).ascFactorial (n - m) :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos m)
      _ = n.factorial := by rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hn]
  rw [mailletWeight, mul_comm A (A^n), ← pow_succ]
  gcongr
  exact Nat.sub_le _ _

theorem mailletWeight_mono {m s i j : ℕ} {A : ℝ} (hA : 1 ≤ A) (hij : i ≤ j) :
    mailletWeight m s A i ≤ mailletWeight m s A j := by
  unfold mailletWeight
  have hf : ((m + 1).ascFactorial (i - m) : ℝ) ≤ ((m + 1).ascFactorial (j - m) : ℝ) := by
    exact_mod_cast (ascFactorial_mono_index (show 0 < m + 1 by omega)
      (show i - m ≤ j - m by omega))
  exact mul_le_mul (pow_le_pow_right₀ hA (by omega))
    (pow_le_pow_left₀ (by positivity) hf _) (by positivity) (by positivity)

/-- The coefficient recursion supplies this induction step once the
constant in its estimate is below `A`. Finitely many initial coefficients
can be absorbed by enlarging `A`. -/
theorem hasGevreyBound_of_maillet_step (u : ℕ → ℝ) {m s N : ℕ}
    (hmN : m < N) (C : ℝ) (hC : 0 ≤ C)
    (hstep : ∀ A ≥ 1, ∀ n ≥ N,
      (∀ j, m ≤ j → j < n → |u j| ≤ mailletWeight m s A j) →
      |u n| ≤ C * (n : ℝ)^s * mailletWeight m s A (n - 1)) :
    HasGevreyBound u := by
  let A := 1 + C + ∑ j ∈ Finset.range N, |u j|
  have hA : 1 ≤ A := by dsimp [A]; linarith [Finset.sum_nonneg (fun j _ => abs_nonneg (u j)) (s := Finset.range N)]
  have hCA : C ≤ A := by dsimp [A]; linarith [Finset.sum_nonneg (fun j _ => abs_nonneg (u j)) (s := Finset.range N)]
  have hu0 (n : ℕ) (hn : n < N) : |u n| ≤ A := by
    have hb := Finset.single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg (u j))
      (Finset.mem_range.mpr hn)
    dsimp [A]
    linarith
  have hu (n : ℕ) : m ≤ n → |u n| ≤ mailletWeight m s A n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hmn
      by_cases hn : n < N
      · refine (hu0 n hn).trans ?_
        unfold mailletWeight
        have hpow : A ≤ A^(n - m + 1) := by
          simpa using pow_le_pow_right₀ hA (show 1 ≤ n - m + 1 by omega)
        have hfac : (1 : ℝ) ≤ ((m + 1).ascFactorial (n - m) : ℝ)^s := by
          apply one_le_pow₀
          exact_mod_cast (Nat.pow_succ_le_ascFactorial (m + 1) (n - m)).trans'
            (Nat.one_le_pow _ _ (by omega))
        simpa using mul_le_mul hpow hfac zero_le_one (by positivity)
      · have hb := hstep A hA n (by omega) (fun j hjm hjn => ih j hjn hjm)
        have hn' : n - 1 + 1 = n := by omega
        have hw := mailletWeight_succ (m := m) (s := s) (n := n - 1) (by omega) A
        rw [hn'] at hw
        rw [hw]
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCA (by positivity))
          (mailletWeight_nonneg (by linarith)))
  refine ⟨A, A, by linarith, by linarith, s, fun n => ?_⟩
  by_cases hn : m ≤ n
  · exact (hu n hn).trans (mailletWeight_le hA hn)
  · refine (hu0 n (by omega)).trans ?_
    have hpow : 1 ≤ A^n := one_le_pow₀ hA
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ)^s := by
      exact one_le_pow₀ (by exact_mod_cast Nat.factorial_pos n)
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left hpow (show 0 ≤ A by linarith))
      hfac zero_le_one (by positivity)

end AsianOption
