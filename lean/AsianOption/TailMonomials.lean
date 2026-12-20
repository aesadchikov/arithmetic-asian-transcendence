import AsianOption.TailExpansionInput
import Mathlib.Data.Nat.Choose.Multinomial

open MeasureTheory
open scoped BigOperators NNReal

namespace AsianOption

/-- The constant part of the log ratio before shifting the centered increments. -/
noncomputable def fixingLogRatioAtDrift {n : ℕ} (p : Parameters n) (i : Fin (n + 1)) : ℝ :=
  let w (j : Fin (n + 1)) := p.logDrift * gap p j.succ
  logFixing p (Fin.cons 0 w) i.castSucc - logFixing p (Fin.cons 0 w) (Fin.last (n + 1))

/-- The decay rate of a product of earlier-fixing ratios. -/
noncomputable def tailMonomialRate {n : ℕ} (p : Parameters n) (k : Fin (n + 1) → ℕ) : ℝ :=
  ∑ i, (k i : ℝ) * fixingRate p i

/-- The Gaussian tilt in coordinate `j` counts the factors whose fixing
predates that increment. -/
noncomputable def tailMonomialTilt {n : ℕ} (k : Fin (n + 1) → ℕ) (j : Fin (n + 1)) : ℝ :=
  -(∑ i : Fin (n + 1) with i.castSucc < j.succ, (k i : ℝ))

theorem logFixing_sub_last_at_drift_add {n : ℕ} (p : Parameters n)
    (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    let w (j : Fin (n + 1)) := p.logDrift * gap p j.succ + y j
    logFixing p (Fin.cons 0 w) i.castSucc - logFixing p (Fin.cons 0 w) (Fin.last (n + 1)) =
      fixingLogRatioAtDrift p i - ∑ j : Fin (n + 1) with i.castSucc < j.succ, y j := by
  intro w
  rw [logFixing_sub_last, fixingLogRatioAtDrift, logFixing_sub_last]
  dsimp only [w]
  rw [Finset.sum_add_distrib]
  ring

private theorem sum_tilt_mul {n : ℕ} (k : Fin (n + 1) → ℕ) (y : Fin (n + 1) → ℝ) :
    (∑ j, tailMonomialTilt k j * y j) =
      -(∑ i : Fin (n + 1), (k i : ℝ) * ∑ j with i.castSucc < j.succ, y j) := by
  simp only [tailMonomialTilt, neg_mul, Finset.sum_neg_distrib]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, mul_zero, zero_mul]
  exact Finset.sum_comm

/-- The linear tilt accounts for the complete exponential rate in the
Gaussian shift. -/
theorem sum_variance_mul_tailMonomialTilt {n : ℕ} (p : Parameters n) (k : Fin (n + 1) → ℕ) :
    (∑ j, (incrementVariance p j.succ : ℝ) * tailMonomialTilt k j) / terminalVariance p =
      -tailMonomialRate p k := by
  have h : (∑ j, (incrementVariance p j.succ : ℝ) * tailMonomialTilt k j) =
      ∑ j, tailMonomialTilt k j * (incrementVariance p j.succ : ℝ) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h, sum_tilt_mul, neg_div, Finset.sum_div]
  simp only [mul_div_assoc, fixingRate, tailMonomialRate]

/-- A multinomial term splits into a constant, an exponential in strike,
and a linear tilt of the centered Gaussian. -/
theorem prod_tailMonomial_eq {n : ℕ} (p : Parameters n) (k : Fin (n + 1) → ℕ) (a : ℝ)
    (y : Fin (n + 1) → ℝ) :
    (∏ i, (Real.exp (fixingLogRatioAtDrift p i -
        (∑ j : Fin (n + 1) with i.castSucc < j.succ, y j) - fixingRate p i * a))^(k i)) =
      Real.exp (∑ i, (k i : ℝ) * fixingLogRatioAtDrift p i) *
        Real.exp (-(tailMonomialRate p k * a)) * Real.exp (∑ j, tailMonomialTilt k j * y j) := by
  simp only [← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [sum_tilt_mul, tailMonomialRate, Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  ring

theorem shiftedRatioSum_pow_eq_multinomial {n : ℕ} (p : Parameters n) (a : ℝ)
    (y : Fin (n + 1) → ℝ) (j : ℕ) :
    shiftedRatioSum p a y ^ j =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) j,
        (Nat.multinomial Finset.univ k : ℝ) *
          (Real.exp (∑ i, (k i : ℝ) * fixingLogRatioAtDrift p i) *
            Real.exp (-(tailMonomialRate p k * a)) * Real.exp (∑ i, tailMonomialTilt k i * y i)) := by
  classical
  let w (i : Fin (n + 1)) := p.logDrift * gap p i.succ + y i
  have ht : shiftedRatioSum p a y =
      ∑ i : Fin (n + 1), Real.exp (logFixing p (Fin.cons 0 w) i.castSucc -
        logFixing p (Fin.cons 0 w) (Fin.last (n + 1))) * Real.exp (-(fixingRate p i * a)) := by
    unfold shiftedRatioSum
    simpa only [add_assoc, w] using earlierRatios_translate p a y
  have h : shiftedRatioSum p a y =
      ∑ i, Real.exp (fixingLogRatioAtDrift p i -
        (∑ l : Fin (n + 1) with i.castSucc < l.succ, y l) - fixingRate p i * a) := by
    rw [ht]
    apply Finset.sum_congr rfl
    intro i _
    rw [show logFixing p (Fin.cons 0 w) i.castSucc - logFixing p (Fin.cons 0 w) (Fin.last (n + 1)) =
      fixingLogRatioAtDrift p i - ∑ l : Fin (n + 1) with i.castSucc < l.succ, y l from
        logFixing_sub_last_at_drift_add p y i, ← Real.exp_add]
    simp only [sub_eq_add_neg]
  rw [h, Finset.sum_pow_eq_sum_piAntidiag]
  apply Finset.sum_congr rfl
  intro k _
  rw [prod_tailMonomial_eq]

/-- Translation of the later increments induced by a multinomial term. -/
noncomputable def tailMonomialTranslation {n : ℕ} (p : Parameters n) (k : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) : ℝ :=
  (incrementVariance p i.succ : ℝ) * (tailMonomialTilt k i + tailMonomialRate p k)

/-- The Gaussian contribution to the constant in a multinomial term. -/
noncomputable def tailMonomialQuadraticExponent {n : ℕ} (p : Parameters n)
    (k : Fin (n + 1) → ℕ) : ℝ :=
  (∑ i, tailMonomialTilt k i * tailMonomialTranslation p k i) / 2

theorem integral_tailMonomialTilt {n : ℕ} (p : Parameters n) (k : Fin (n + 1) → ℕ)
    (z : ℂ) (f : (Fin (n + 1) → ℝ) → ℂ) :
    let u : ℝ := incrementVariance p 0
    let V := terminalVariance p
    let v (i : Fin (n + 1)) := incrementVariance p i.succ
    (∫ y, centeredGaussianKernel u V v z y * Complex.exp (∑ i, (tailMonomialTilt k i : ℂ) * (y i : ℂ)) *
      f y) =
      Complex.exp (-((tailMonomialRate p k : ℝ) : ℂ) * z) *
        (Real.exp (tailMonomialQuadraticExponent p k) : ℂ) *
          ∫ y, centeredGaussianKernel u V v z y * f (y + tailMonomialTranslation p k) := by
  intro u V v
  let c := tailMonomialTilt k
  let C := ∑ i, (v i : ℝ) * c i
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hv (i : Fin (n + 1)) : v i ≠ 0 :=
    NNReal.coe_ne_zero.mp (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)).ne'
  have hV : 0 < V := terminalVariance_pos p
  have hr : C / V = -tailMonomialRate p k := sum_variance_mul_tailMonomialTilt p k
  have h := integral_centeredGaussianKernel_tilt u V v c z hu.ne' hV.ne' hv
    (incrementVariance_sum_eq_terminalVariance p) f
  change _ = Complex.exp (z * (C : ℂ) / (V : ℂ) +
    ((∑ i, c i * ((v i : ℝ) * (c i - C / V)) : ℝ) : ℂ) / 2) *
      ∫ y, centeredGaussianKernel u V v z y * f (y + fun i => (v i : ℝ) * (c i - C / V)) at h
  have he : z * (C : ℂ) / (V : ℂ) = -((tailMonomialRate p k : ℝ) : ℂ) * z := by
    rw [mul_div_assoc, ← Complex.ofReal_div, hr, Complex.ofReal_neg, mul_comm]
  rw [h, he, hr, Complex.exp_add, ← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_div, ← Complex.ofReal_exp]
  simp only [tailMonomialQuadraticExponent, tailMonomialTranslation, sub_neg_eq_add, c, v]
  rfl

end AsianOption
