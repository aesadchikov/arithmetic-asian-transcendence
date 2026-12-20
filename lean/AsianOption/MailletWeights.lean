import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

open scoped BigOperators

namespace AsianOption

private theorem ascFactorial_mono_base {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.ascFactorial k ≤ b.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
      exact Nat.mul_le_mul (Nat.add_le_add_right h _) ih

theorem ascFactorial_mono_index {a i j : ℕ} (ha : 0 < a) (h : i ≤ j) :
    a.ascFactorial i ≤ a.ascFactorial j := by
  apply monotone_nat_of_le_succ (fun k => ?_) h
  rw [Nat.ascFactorial_succ]
  calc
    _ = 1 * a.ascFactorial k := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem prod_ascFactorial_le {ι : Type*} (s : Finset ι) (m : ℕ) (u : ι → ℕ) :
    (∏ i ∈ s, m.ascFactorial (u i)) ≤ m.ascFactorial (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ← Nat.ascFactorial_mul_ascFactorial]
      exact Nat.mul_le_mul_left _ (ih.trans (ascFactorial_mono_base (Nat.le_add_right _ _) _))

/-- Subtracting the starting order of each tail factor from a convolution
gives the index available for the rising factorial weight. -/
theorem maillet_tail_index_bound {ι : Type*} (s : Finset ι) {m n k : ℕ}
    (hm : k + 1 < m) (hs : 2 ≤ s.card) (u : ι → ℕ)
    (hu : ∀ i ∈ s, m ≤ u i) (hsum : (∑ i ∈ s, u i) ≤ n + k) :
    (∑ i ∈ s, (u i - m + 1)) ≤ n - m := by
  have heq : (∑ i ∈ s, u i) = (∑ i ∈ s, (u i - m + 1)) + s.card * (m - 1) := by
    calc
      _ = ∑ i ∈ s, ((u i - m + 1) + (m - 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have := hu i hi
        omega
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul]
  have hc : 2 * (m - 1) ≤ s.card * (m - 1) := Nat.mul_le_mul_right _ hs
  omega

/-- The Gevrey weights of at least two factors from a tail starting at
`m` fit below the weight for index `n`. The polynomial coefficient
shifts the convolution by a nonnegative amount. -/
theorem maillet_tail_factorial_bound {ι : Type*} (s : Finset ι) {m n k : ℕ}
    (hm : k + 1 < m) (hs : 2 ≤ s.card) (u : ι → ℕ)
    (hu : ∀ i ∈ s, m ≤ u i) (hsum : (∑ i ∈ s, u i) ≤ n + k) :
    (∏ i ∈ s, (m + 1).ascFactorial (u i - m)) ≤ (m + 1).ascFactorial (n - m - 1) := by
  refine (prod_ascFactorial_le s (m + 1) (fun i => u i - m)).trans
    (ascFactorial_mono_index (by omega) ?_)
  have hidx := maillet_tail_index_bound s hm hs u hu hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at hidx
  omega

end AsianOption
