import AsianOption.TailCoefficients
import AsianOption.Rates

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators NNReal

namespace AsianOption

private theorem fixingRate_ge_slowRate {n : ℕ} (p : Parameters n) (i : Fin (n + 1)) :
    slowRate p ≤ fixingRate p i := by
  rw [← fixingRate_last]
  exact (fixingRate_strictAnti p).antitone (Fin.le_last i)

theorem slowRate_mul_order_le_tailMonomialRate {n : ℕ} (p : Parameters n)
    (k : Fin (n + 1) → ℕ) {j : ℕ} (hk : k ∈ Finset.piAntidiag Finset.univ j) :
    slowRate p * j ≤ tailMonomialRate p k := by
  have hsum : (∑ i, (k i : ℝ)) = j := by
    exact_mod_cast (Finset.mem_piAntidiag.mp hk).1
  unfold tailMonomialRate
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm (slowRate p)]
    exact mul_le_mul_of_nonneg_left (fixingRate_ge_slowRate p i) (Nat.cast_nonneg _)

theorem tailMonomialRate_eq_slow_iff {n : ℕ} (p : Parameters n)
    (k : Fin (n + 1) → ℕ) {j : ℕ} (hk : k ∈ Finset.piAntidiag Finset.univ j) :
    tailMonomialRate p k = slowRate p * j ↔ k = Pi.single (Fin.last n) j := by
  classical
  have hsum := (Finset.mem_piAntidiag.mp hk).1
  have hsumR : (∑ i, (k i : ℝ)) = j := by exact_mod_cast hsum
  rw [← hsumR, tailMonomialRate, sum_gap_eq_iff k (fixingRate p) (slowRate p) (fixingRate_ge_slowRate p)]
  constructor
  · intro h
    have hz (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : k i = 0 := by
      by_contra hn
      exact ((fixingRate_strictAnti p) ((Fin.le_last i).lt_of_ne hi)).ne
        ((h i hn).trans (fixingRate_last p).symm).symm
    have hj : k (Fin.last n) = j := by
      rw [← hsum, Finset.sum_eq_single (Fin.last n) (fun i _ hi => hz i hi) (by simp)]
    funext i
    by_cases hi : i = Fin.last n
    · subst i; simpa using hj
    · simpa [Pi.single_apply, hi] using hz i hi
  · rintro rfl i hi
    have h : i = Fin.last n := by
      by_contra hn
      exact hi (by simp [hn])
    subst i
    exact fixingRate_last p

private theorem last_succ_filter {n : ℕ} :
    (Finset.univ.filter (fun j : Fin (n + 1) => (Fin.last n).castSucc < j.succ)) =
      {Fin.last n} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  change n < j.val + 1 ↔ j.val = n
  omega

private theorem fixingLogRatioAtDrift_last {n : ℕ} (p : Parameters n) :
    fixingLogRatioAtDrift p (Fin.last n) = -meanGap p := by
  unfold fixingLogRatioAtDrift
  rw [logFixing_sub_last, last_succ_filter, Finset.sum_singleton, meanGap,
    Real.log_mul (p.positiveWeights _).ne' p.positiveSpot.ne',
    Real.log_mul (p.positiveWeights _).ne' p.positiveSpot.ne']
  have hg : gap p (Fin.last n).succ = p.times (Fin.last (n + 1)) - p.times (Fin.last n).castSucc := by
    unfold gap
    rw [dite_eq_right (show ((Fin.last n).succ : ℕ) ≠ 0 from Nat.succ_ne_zero _)]
    rfl
  rw [hg]
  change Real.log (p.weights (Fin.last n).castSucc) + Real.log p.spot -
      (Real.log (p.weights (Fin.last (n + 1))) + Real.log p.spot) -
      p.logDrift * (p.times (Fin.last (n + 1)) - p.times (Fin.last n).castSucc) =
    -(Real.log (p.weights (Fin.last (n + 1))) - Real.log (p.weights (Fin.last n).castSucc) +
      p.logDrift * (p.times (Fin.last (n + 1)) - p.times (Fin.last n).castSucc))
  ring

private theorem tailMonomialTilt_single_last {n : ℕ} (j : ℕ) (i : Fin (n + 1)) :
    tailMonomialTilt (Pi.single (Fin.last n) j) i = if i = Fin.last n then -(j : ℝ) else 0 := by
  classical
  rw [tailMonomialTilt, Finset.sum_filter, Finset.sum_eq_single (Fin.last n)]
  · have hi : ((Fin.last n).castSucc < i.succ) ↔ i = Fin.last n := by
      rw [Fin.ext_iff]
      change n < i.val + 1 ↔ i.val = n
      omega
    by_cases h : i = Fin.last n <;> simp [h, hi]
  · intro l _ hl
    simp [hl]
  · simp

private theorem last_variance_mul_one_sub_rate {n : ℕ} (p : Parameters n) :
    (incrementVariance p (Fin.last n).succ : ℝ) * (1 - slowRate p) / 2 =
      halfGapVariance p := by
  have hg : gap p (Fin.last n).succ = p.times (Fin.last (n + 1)) - p.times (Fin.last n).castSucc := by
    unfold gap
    rw [dite_eq_right (show ((Fin.last n).succ : ℕ) ≠ 0 from Nat.succ_ne_zero _)]
    rfl
  change p.volatility^2 * gap p (Fin.last n).succ * (1 - slowRate p) / 2 = halfGapVariance p
  rw [hg]
  let t := p.times (Fin.last n).castSucc
  let T := p.times (Fin.last (n + 1))
  have hT : T ≠ 0 := (p.positiveTimes (Fin.last (n + 1))).ne'
  change p.volatility^2 * (T - t) * (1 - (1 - t / T)) / 2 =
    p.volatility^2 * t * (1 - t / T) / 2
  field_simp [hT]
  ring

theorem tailMonomialQuadraticExponent_single_last {n : ℕ} (p : Parameters n) (j : ℕ) :
    tailMonomialQuadraticExponent p (Pi.single (Fin.last n) j) = halfGapVariance p * (j : ℝ)^2 := by
  classical
  have hRate : tailMonomialRate p (Pi.single (Fin.last n) j) = slowRate p * j := by
    unfold tailMonomialRate
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [fixingRate_last, mul_comm]
    · intro i _ hi
      simp [hi]
    · simp
  unfold tailMonomialQuadraticExponent
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp only [tailMonomialTranslation, hRate, tailMonomialTilt_single_last, ite_true]
    rw [← last_variance_mul_one_sub_rate p]
    ring
  · intro i _ hi
    simp [tailMonomialTilt_single_last, hi]
  · simp

theorem tailMonomialExponent_single_last {n : ℕ} (p : Parameters n) (j : ℕ) :
    (∑ i, ((Pi.single (Fin.last n) j : Fin (n + 1) → ℕ) i : ℝ) * fixingLogRatioAtDrift p i) +
      tailMonomialQuadraticExponent p (Pi.single (Fin.last n) j) =
      -(meanGap p * (j : ℝ)) + halfGapVariance p * (j : ℝ)^2 := by
  classical
  rw [tailMonomialQuadraticExponent_single_last, Finset.sum_eq_single (Fin.last n)]
  · simp [fixingLogRatioAtDrift_last, mul_comm]
  · intro i _ hi
    simp [hi]
  · simp

end AsianOption
