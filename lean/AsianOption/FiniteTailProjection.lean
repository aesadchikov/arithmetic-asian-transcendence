import AsianOption.FiniteTail
import AsianOption.FormalSeries

open Filter
open scoped BigOperators NNReal PowerSeries Topology

namespace AsianOption

/-- At each rate, every nonzero polynomial coefficient has degree at most
the rate divided by the slowest rate. -/
def FiniteTailDegreeBound (κ : ℝ≥0) (F : FiniteTail) : Prop :=
  ∀ (r : ℝ≥0) (d : ℕ), r < κ * d → (F.coeff r).coeff d = 0

/-- Retain equality in the rate/degree bound as an ordinary power series. -/
noncomputable def finiteSlowPart (κ : ℝ≥0) : FiniteTail →+ PowerSeries ℂ where
  toFun F := PowerSeries.mk fun d => (F.coeff (κ * d)).coeff d
  map_zero' := by ext d; simp
  map_add' F G := by ext d; simp

@[simp] theorem coeff_finiteSlowPart (κ : ℝ≥0) (F : FiniteTail) (d : ℕ) :
    (PowerSeries.coeff d) (finiteSlowPart κ F) = (F.coeff (κ * d)).coeff d := by
  simp [finiteSlowPart]

private theorem coeff_single_finiteTail (r s : ℝ≥0) (P : Polynomial ℂ) (d : ℕ) :
    ((AddMonoidAlgebra.single r P : FiniteTail).coeff s).coeff d =
      if r = s then P.coeff d else 0 := by
  classical
  by_cases h : r = s <;> simp [h]

private theorem degreeBound_single_mul (κ r s : ℝ≥0) (P Q : Polynomial ℂ)
    (hP : ∀ d : ℕ, r < κ * d → P.coeff d = 0)
    (hQ : ∀ d : ℕ, s < κ * d → Q.coeff d = 0) :
    FiniteTailDegreeBound κ (AddMonoidAlgebra.single (r + s) (P * Q)) := by
  intro t d ht
  rw [coeff_single_finiteTail]
  split_ifs with he
  swap
  · rfl
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hd : (κ * (ij.1 : ℝ≥0)) + κ * (ij.2 : ℝ≥0) = κ * d := by
    rw [← mul_add, ← Nat.cast_add, Finset.mem_antidiagonal.mp hij]
  by_cases hp : r < κ * ij.1
  · rw [hP _ hp, zero_mul]
  · have hq : s < κ * ij.2 := by
      by_contra! h
      have hh := add_le_add (le_of_not_gt hp) h
      rw [hd, he] at hh
      exact ht.not_ge hh
    rw [hQ _ hq, mul_zero]

private theorem finiteSlowPart_single_mul (κ r s : ℝ≥0) (P Q : Polynomial ℂ)
    (hP : ∀ d : ℕ, r < κ * d → P.coeff d = 0)
    (hQ : ∀ d : ℕ, s < κ * d → Q.coeff d = 0) :
    finiteSlowPart κ (AddMonoidAlgebra.single (r + s) (P * Q)) =
      finiteSlowPart κ (AddMonoidAlgebra.single r P) *
        finiteSlowPart κ (AddMonoidAlgebra.single s Q) := by
  classical
  ext d
  rw [coeff_finiteSlowPart, coeff_single_finiteTail, PowerSeries.coeff_mul, Polynomial.coeff_mul]
  simp only [coeff_finiteSlowPart, coeff_single_finiteTail]
  have hsum : (if r + s = κ * d then ∑ ij ∈ Finset.antidiagonal d, P.coeff ij.1 * Q.coeff ij.2
        else 0) = ∑ ij ∈ Finset.antidiagonal d,
      if r + s = κ * d then P.coeff ij.1 * Q.coeff ij.2 else 0 := by split_ifs <;> simp
  rw [hsum]
  apply Finset.sum_congr rfl
  intro ij hij
  have hd : (κ * (ij.1 : ℝ≥0)) + κ * (ij.2 : ℝ≥0) = κ * d := by
    rw [← mul_add, ← Nat.cast_add, Finset.mem_antidiagonal.mp hij]
  by_cases h : r + s = κ * d
  · by_cases hr : r = κ * ij.1
    · have hs : s = κ * ij.2 := add_left_cancel (by simpa only [hr] using h.trans hd.symm)
      simp [hr, hs, hd]
    · rcases lt_or_gt_of_ne hr with hlt | hgt
      · simp [h, hr, hP _ hlt]
      · have hs : s < κ * ij.2 := by
          by_contra! hbad
          have hlt := add_lt_add_of_lt_of_le hgt hbad
          rw [hd, h] at hlt
          exact lt_irrefl _ hlt
        simp [h, hr, hQ _ hs]
  · by_cases hr : r = κ * ij.1
    · have hs : s ≠ κ * ij.2 := fun hs => h (by rw [hr, hs, hd])
      rw [if_neg h, if_pos hr, if_neg hs, mul_zero]
    · simp [h, hr]

/-- The degree bound is preserved by products of finite tail expansions. -/
theorem finiteTailDegreeBound_mul {κ : ℝ≥0} {F G : FiniteTail}
    (hF : FiniteTailDegreeBound κ F) (hG : FiniteTailDegreeBound κ G) :
    FiniteTailDegreeBound κ (F * G) := by
  intro r d hr
  rw [AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro t _
  exact degreeBound_single_mul κ s t (F.coeff s) (G.coeff t) (hF s) (hG t) r d hr

/-- The equality part of the degree bound is multiplicative. -/
theorem finiteSlowPart_mul {κ : ℝ≥0} {F G : FiniteTail}
    (hF : FiniteTailDegreeBound κ F) (hG : FiniteTailDegreeBound κ G) :
    finiteSlowPart κ (F * G) = finiteSlowPart κ F * finiteSlowPart κ G := by
  conv_lhs => rw [AddMonoidAlgebra.mul_def]
  conv_rhs =>
    rw [← AddMonoidAlgebra.sum_coeff_single F, ← AddMonoidAlgebra.sum_coeff_single G]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => finiteSlowPart_single_mul κ r s _ _ (hF r) (hG s)

theorem finiteTailDegreeBound_deriv {κ : ℝ≥0} {F : FiniteTail}
    (hF : FiniteTailDegreeBound κ F) : FiniteTailDegreeBound κ (finiteTailDeriv F) := by
  intro r d hr
  rw [finiteTailDeriv_coeff, Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
  have h : r < κ * (d + 1 : ℕ) := hr.trans_le
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ d) (show 0 ≤ κ from zero_le))
  simp [hF _ _ hr, hF _ _ h]

theorem finiteSlowPart_deriv {κ : ℝ≥0} (hκ : 0 < κ) {F : FiniteTail}
    (hF : FiniteTailDegreeBound κ F) :
    finiteSlowPart κ (finiteTailDeriv F) = euler (κ : ℝ) (finiteSlowPart κ F) := by
  ext d
  rw [coeff_finiteSlowPart, coeff_euler, coeff_finiteSlowPart, finiteTailDeriv_coeff,
    Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
  have h : κ * (d : ℝ≥0) < κ * (d + 1 : ℕ) :=
    mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self d) hκ
  have hz : (F.coeff (κ * d)).coeff (d + 1) = 0 := hF _ _ h
  simp only [hz, zero_mul, zero_sub, NNReal.coe_mul, NNReal.coe_natCast,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private theorem finiteTailDegreeBound_C {κ : ℝ≥0} (c : ℂ) :
    FiniteTailDegreeBound κ (algebraMap ℂ FiniteTail c) := by
  intro r d hr
  change ((AddMonoidAlgebra.single 0 (Polynomial.C c) : FiniteTail).coeff r).coeff d = 0
  rw [coeff_single_finiteTail]
  have hd : d ≠ 0 := by
    intro h
    subst d
    simpa using hr
  simp [Polynomial.coeff_C, hd]

theorem finiteTailDegreeBound_aeval {ι : Type*} {κ : ℝ≥0} {F : ι → FiniteTail}
    (hF : ∀ i, FiniteTailDegreeBound κ (F i)) (P : MvPolynomial ι ℂ) :
    FiniteTailDegreeBound κ (P.aeval F) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C] using finiteTailDegreeBound_C (κ := κ) c
  | add P Q hp hq =>
    intro r d hr
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add,
      hp r d hr, hq r d hr, add_zero]
  | mul_X P i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact finiteTailDegreeBound_mul hp (hF i)

private theorem finiteSlowPart_C (κ : ℝ≥0) (c : ℂ) :
    finiteSlowPart κ (algebraMap ℂ FiniteTail c) = PowerSeries.C c := by
  ext d
  rw [coeff_finiteSlowPart]
  change ((AddMonoidAlgebra.single 0 (Polynomial.C c) : FiniteTail).coeff (κ * d)).coeff d = _
  rw [coeff_single_finiteTail]
  cases d with
  | zero => simp
  | succ d => simp

theorem finiteSlowPart_aeval {ι : Type*} {κ : ℝ≥0} {F : ι → FiniteTail}
    (hF : ∀ i, FiniteTailDegreeBound κ (F i)) (P : MvPolynomial ι ℂ) :
    finiteSlowPart κ (P.aeval F) = P.aeval (fun i => finiteSlowPart κ (F i)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact finiteSlowPart_C κ c
  | add P Q hp hq => simp [hp, hq]
  | mul_X P i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [finiteSlowPart_mul (finiteTailDegreeBound_aeval hF P) (hF i), hp]

theorem finiteTailDegreeBound_iterate_deriv {κ : ℝ≥0} {F : FiniteTail}
    (hF : FiniteTailDegreeBound κ F) (j : ℕ) :
    FiniteTailDegreeBound κ (finiteTailDeriv^[j] F) := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact finiteTailDegreeBound_deriv ih

theorem finiteSlowPart_iterate_deriv {κ : ℝ≥0} (hκ : 0 < κ) {F : FiniteTail}
    (hF : FiniteTailDegreeBound κ F) (j : ℕ) :
    finiteSlowPart κ (finiteTailDeriv^[j] F) = (euler (κ : ℝ))^[j] (finiteSlowPart κ F) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      finiteSlowPart_deriv hκ (finiteTailDegreeBound_iterate_deriv hF j), ih]

theorem tendsto_finiteTailEval {κ : ℝ≥0} (hκ : 0 < κ) {F : FiniteTail}
    (hF : FiniteTailDegreeBound κ F) :
    ∃ b : ℂ, Tendsto (fun t : ℝ => finiteTailEval (t : ℂ) F) atTop (𝓝 b) := by
  let value (r : ℝ≥0) : ℂ := if r = 0 then (F.coeff 0).coeff 0 else 0
  refine ⟨∑ r ∈ F.coeff.support, value r, ?_⟩
  simp only [finiteTailEval_eq_sum]
  apply tendsto_finsetSum
  intro r _
  by_cases hr : r = 0
  · subst r
    have hd : (F.coeff 0).natDegree < 1 := by
      apply Nat.lt_succ_iff.mpr
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
      exact hF 0 d (mul_pos hκ (by exact_mod_cast hd))
    simp only [Polynomial.eval_eq_sum_range' hd, Finset.sum_range_one, pow_zero, mul_one,
      NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, value, ite_true]
    exact tendsto_const_nhds
  · have hr' : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
    simp only [value, if_neg hr, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    rw [← Finset.sum_const_zero]
    apply tendsto_finsetSum
    intro d _
    have hs := (isLittleO_pow_exp_pos_mul_atTop d hr').tendsto_div_nhds_zero
    have h := tendsto_const_nhds (x := (F.coeff r).coeff d) |>.mul
      ((Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hs)
    simpa only [Complex.ofReal_zero, mul_zero, Function.comp_apply, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_mul, Complex.exp_neg, div_eq_mul_inv,
      Complex.ofReal_inv,
      neg_mul, mul_assoc] using h

end AsianOption
