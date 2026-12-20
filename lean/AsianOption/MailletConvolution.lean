import AsianOption.MailletMajorant

open scoped PowerSeries
open Finset

namespace AsianOption

private theorem card_finsuppAntidiag_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : ℕ) :
    (finsuppAntidiag s D).card ≤ (D + 1)^s.card := by
  classical
  let f (u : ι →₀ ℕ) (i : s) : Fin (D + 1) := ⟨min (u i) D, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hb (u : ι →₀ ℕ) (hu : u ∈ finsuppAntidiag s D) (i : s) : u i ≤ D := by
    have hu' := (mem_finsuppAntidiag.mp hu).1
    rw [← hu']
    exact single_le_sum (f := u) (fun _ _ => Nat.zero_le _) i.property
  have hinj : (↑(finsuppAntidiag s D) : Set (ι →₀ ℕ)).InjOn f := by
    intro u hu v hv he
    apply Finsupp.ext
    intro i
    by_cases hi : i ∈ s
    · have h := congrArg Fin.val (congrFun he ⟨i, hi⟩)
      simpa [f, min_eq_left (hb u hu ⟨i, hi⟩), min_eq_left (hb v hv ⟨i, hi⟩)] using h
    · have hzero (w : ι →₀ ℕ) (hw : w ∈ finsuppAntidiag s D) : w i = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => hi ((mem_finsuppAntidiag.mp hw).2 h))
      exact (hzero u hu).trans (hzero v hv).symm
  have h := card_le_card_of_injOn f (t := (univ : Finset (s → Fin (D + 1))))
    (by intro u _; exact mem_univ _) hinj
  simpa using h

/-- In a nonlinear term, each nonzero convolution summand uses only
earlier coefficients. The bound preserves one factor of the Gevrey weight
for the next step of the induction. -/
theorem maillet_coeff_prod_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {m n k D p : ℕ} (hm : k + 1 < m) (hmn : m < n) (hD : D ≤ n + k)
    (hs : 2 ≤ s.card) (Y : ι → ℂ⟦X⟧) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hzero : ∀ i ∈ s, ∀ j < m, PowerSeries.coeff j (Y i) = 0)
    (hbound : ∀ i ∈ s, ∀ j, m ≤ j → j < n →
      ‖PowerSeries.coeff j (Y i)‖ ≤ B * mailletWeight m p A j) :
    ‖PowerSeries.coeff D (∏ i ∈ s, Y i)‖ ≤
      (D + 1 : ℝ)^s.card * B^s.card * mailletWeight m p A (n - 1) := by
  rw [PowerSeries.coeff_prod]
  refine (norm_sum_le _ _).trans ?_
  have hW : 0 ≤ mailletWeight m p A (n - 1) := mailletWeight_nonneg (by linarith)
  have hterm (f : ι →₀ ℕ) (hf : f ∈ finsuppAntidiag s D) :
      ‖∏ i ∈ s, PowerSeries.coeff (f i) (Y i)‖ ≤
        B ^ s.card * mailletWeight m p A (n - 1) := by
    by_cases h : ∀ i ∈ s, m ≤ f i
    · have hsum : ∑ i ∈ s, f i = D := (mem_finsuppAntidiag.mp hf).1
      have hsmall (i : ι) (hi : i ∈ s) : f i < n := by
        have hnempty : (s.erase i).Nonempty := by
          apply card_pos.mp
          rw [card_erase_of_mem hi]
          omega
        obtain ⟨j, hj⟩ := hnempty
        have hj' := (mem_erase.mp hj).2
        have hle : f j ≤ ∑ j ∈ s.erase i, f j := single_le_sum (fun _ _ => Nat.zero_le _) hj
        have heq := (add_sum_erase s f hi).trans hsum
        have hge := h j hj'
        omega
      rw [Complex.norm_prod]
      refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i hi => hbound i hi (f i) (h i hi) (hsmall i hi))).trans ?_
      unfold mailletWeight
      simp only [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
      have hpow : A ^ (∑ i ∈ s, (f i - m + 1)) ≤ A ^ (n - 1 - m + 1) := by
        apply pow_le_pow_right₀ hA
        have hidx : (∑ i ∈ s, (f i - m + 1)) ≤ n - m :=
          maillet_tail_index_bound s hm hs (fun i => f i) h (hsum ▸ hD)
        omega
      have hfact := maillet_tail_factorial_bound s hm hs (fun i => f i) h (hsum ▸ hD)
      have hbound' : (↑(∏ i ∈ s, (m + 1).ascFactorial (f i - m)) : ℝ) ≤
          ((m + 1).ascFactorial (n - 1 - m) : ℝ) := by
        rw [show n - 1 - m = n - m - 1 by omega]
        exact_mod_cast hfact
      rw [Finset.prod_pow, ← Nat.cast_prod]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hpow
        (pow_le_pow_left₀ (by positivity) hbound' _) (by positivity)
        (by positivity)) (pow_nonneg hB _)
    · push_neg at h
      obtain ⟨i, hi, hlt⟩ := h
      rw [prod_eq_zero hi (hzero i hi _ hlt), norm_zero]
      exact mul_nonneg (pow_nonneg hB _) hW
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  have hc : ((finsuppAntidiag s D).card : ℝ) ≤ (D + 1 : ℝ)^s.card := by
    exact_mod_cast card_finsuppAntidiag_le s D
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hB _)) hW

end AsianOption
