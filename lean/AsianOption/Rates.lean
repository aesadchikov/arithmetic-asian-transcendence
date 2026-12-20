import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

open scoped BigOperators

namespace AsianOption

/-- At fixed exponential rate, equality in the degree bound forces every
occupied index to have the minimum gap rate. -/
theorem sum_gap_eq_iff {ι : Type*} [Fintype ι] (k : ι → ℕ) (κ : ι → ℝ)
    (rate : ℝ) (hmin : ∀ i, rate ≤ κ i) :
    (∑ i, (k i : ℝ) * κ i) = rate * (∑ i, (k i : ℝ)) ↔
      ∀ i, k i ≠ 0 → κ i = rate := by
  classical
  have hn : ∀ i, 0 ≤ (k i : ℝ) * (κ i - rate) :=
    fun i => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hmin i))
  have hs : (∑ i, (k i : ℝ) * (κ i - rate)) =
      (∑ i, (k i : ℝ) * κ i) - rate * (∑ i, (k i : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm _ rate, Finset.mul_sum]
  constructor
  · intro h i hi
    have hz : (∑ j, (k j : ℝ) * (κ j - rate)) = 0 := by rw [hs, h, sub_self]
    have hle : (k i : ℝ) * (κ i - rate) ≤ ∑ j, (k j : ℝ) * (κ j - rate) :=
      Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    rw [hz] at hle
    have hz' := le_antisymm hle (hn i)
    have hki : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left hki)
  · intro h
    have hz : (∑ i, (k i : ℝ) * (κ i - rate)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : k i = 0
      · simp [hi]
      · simp [h i hi]
    rw [hs] at hz
    exact sub_eq_zero.mp hz

end AsianOption
