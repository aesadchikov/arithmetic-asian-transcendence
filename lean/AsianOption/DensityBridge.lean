import Mathlib.Probability.Distributions.Gaussian.Real
import AsianOption.Model
import AsianOption.DensityPrice
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Set ProbabilityTheory

namespace AsianOption

theorem continuous_average {n : ℕ} (p : Parameters n) : Continuous (average p) := by
  unfold average
  fun_prop

theorem average_pos {n : ℕ} (p : Parameters n) (z : Fin (n + 2) → ℝ) :
    0 < average p z := by
  unfold average
  exact Finset.sum_pos
    (fun i _ => mul_pos (mul_pos (p.positiveWeights i) p.positiveSpot) (Real.exp_pos _))
    Finset.univ_nonempty

theorem put_eq_densityPut {n : ℕ} (p : Parameters n) {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hzero : ∀ x ≤ 0, f x = 0)
    (hLaw : Measure.map (average p) (incrementLaw p) =
      volume.withDensity (fun x => ENNReal.ofReal (f x))) {K : ℝ} (hK : 0 < K) :
    put p K = densityPut f p.discount K := by
  have hpayoff : Continuous (fun x : ℝ => max (K - x) 0) := by fun_prop
  unfold put densityPut
  congr 1
  rw [← integral_map_of_stronglyMeasurable (continuous_average p).measurable
    hpayoff.stronglyMeasurable, hLaw]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x => max (K - x) 0)]
  have hid : (fun x : ℝ => (ENNReal.ofReal (f x)).toReal • max (K - x) 0) =
      (Ioc 0 K).indicator (fun x => K * f x - x * f x) := by
    funext x
    rw [ENNReal.toReal_ofReal (hn x), smul_eq_mul]
    by_cases h : x ∈ Ioc 0 K
    · rw [indicator_of_mem h, max_eq_left (sub_nonneg.mpr h.2)]
      ring
    · rw [indicator_of_notMem h]
      by_cases hx : x ≤ 0
      · rw [hzero x hx, zero_mul]
      · have hkx : K ≤ x := le_of_lt (lt_of_not_ge (fun hxK => h ⟨lt_of_not_ge hx, hxK⟩))
        rw [max_eq_right (sub_nonpos.mpr hkx), mul_zero]
  rw [hid, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hK.le,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · exact (continuous_const.mul hf).intervalIntegrable _ _
  · exact (continuous_id.mul hf).intervalIntegrable _ _


instance {n : ℕ} (p : Parameters n) : IsProbabilityMeasure (incrementLaw p) := by
  letI : ∀ i : Fin (n + 2), IsProbabilityMeasure (gaussianReal
      (p.logDrift * gap p i) (NNReal.mk (p.volatility ^ 2 * gap p i) (mul_nonneg (sq_nonneg _) (gap_pos p i).le))) := fun _ => inferInstance
  unfold incrementLaw
  infer_instance

theorem integrable_average {n : ℕ} (p : Parameters n) :
    Integrable (average p) (incrementLaw p) := by
  letI : ∀ i : Fin (n + 2), IsProbabilityMeasure (gaussianReal
      (p.logDrift * gap p i) (NNReal.mk (p.volatility ^ 2 * gap p i) (mul_nonneg (sq_nonneg _) (gap_pos p i).le))) := fun _ => inferInstance
  have hexp (i : Fin (n + 2)) : Integrable
      (fun z : Fin (n + 2) → ℝ => Real.exp (∑ j with j ≤ i, z j)) (incrementLaw p) := by
    let s (j : Fin (n + 2)) : ℝ := if j ≤ i then 1 else 0
    have hfun : (fun z : Fin (n + 2) → ℝ => Real.exp (∑ j with j ≤ i, z j)) =
        fun z => ∏ j, Real.exp (s j * z j) := by
      funext z
      rw [← Real.exp_sum, Finset.sum_filter]
      simp [s, ite_mul]
    rw [hfun]
    by_contra h
    have hzero := integral_undef h
    unfold incrementLaw at hzero
    rw [integral_fintype_prod_eq_prod (fun j (x : ℝ) => Real.exp (s j * x))
      (μ := fun j => gaussianReal (p.logDrift * gap p j)
        (NNReal.mk (p.volatility ^ 2 * gap p j) (mul_nonneg (sq_nonneg _) (gap_pos p j).le)))] at hzero
    have hm (j : Fin (n + 2)) : 0 < ∫ x, Real.exp (s j * x) ∂(gaussianReal
        (p.logDrift * gap p j) (NNReal.mk (p.volatility ^ 2 * gap p j) (mul_nonneg (sq_nonneg _) (gap_pos p j).le))) := by
      change 0 < mgf id _ (s j)
      rw [mgf_id_gaussianReal]
      exact Real.exp_pos _
    exact (ne_of_gt (Finset.prod_pos fun i _ => hm i)) hzero
  unfold average
  exact integrable_finsetSum _ (fun i _ => (hexp i).const_mul (p.weights i * p.spot))

theorem call_eq_put_add {n : ℕ} (p : Parameters n) (K : ℝ) :
    call p K = put p K + p.discount * ((∫ z, average p z ∂(incrementLaw p)) - K) := by
  have ha := integrable_average p
  have hsub : Integrable (fun z => K - average p z) (incrementLaw p) :=
    (integrable_const K).sub ha
  have hput : Integrable (fun z => max (K - average p z) 0) (incrementLaw p) := by
    have h : (fun z => max (K - average p z) 0) =
        fun z => (K - average p z + |K - average p z|) / 2 := by
      funext z
      rcases le_total (K - average p z) 0 with hz | hz
      · rw [max_eq_right hz, abs_of_nonpos hz]
        ring
      · rw [max_eq_left hz, abs_of_nonneg hz]
        ring
    rw [h]
    exact (hsub.add hsub.abs).div_const 2
  have hd : Integrable (fun z => average p z - K) (incrementLaw p) :=
    ha.sub (integrable_const K)
  unfold call put
  have hpoint : (fun z => max (average p z - K) 0) =
      fun z => max (K - average p z) 0 + (average p z - K) := by
    funext z
    rcases le_total (average p z) K with hz | hz
    · rw [max_eq_right (sub_nonpos.mpr hz), max_eq_left (sub_nonneg.mpr hz)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hz), max_eq_right (sub_nonpos.mpr hz)]
      ring
  rw [hpoint, integral_add hput hd, integral_sub ha (integrable_const K), integral_const]
  simp [Measure.real, mul_add]

theorem call_eq_densityCall {n : ℕ} (p : Parameters n) {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hzero : ∀ x ≤ 0, f x = 0)
    (hLaw : Measure.map (average p) (incrementLaw p) =
      volume.withDensity (fun x => ENNReal.ofReal (f x))) {K : ℝ} (hK : 0 < K) :
    call p K = densityCall f p.discount (∫ z, average p z ∂(incrementLaw p)) K := by
  rw [call_eq_put_add, put_eq_densityPut p hf hn hzero hLaw hK, densityCall]

theorem price_secondDeriv_of_density {n : ℕ} (p : Parameters n) {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hzero : ∀ x ≤ 0, f x = 0)
    (hLaw : Measure.map (average p) (incrementLaw p) =
      volume.withDensity (fun x => ENNReal.ofReal (f x))) {K : ℝ} (hK : 0 < K) :
    deriv (deriv (call p)) K = p.discount * f K ∧
    deriv (deriv (put p)) K = p.discount * f K := by
  have hc : call p =ᶠ[nhds K]
      densityCall f p.discount (∫ z, average p z ∂(incrementLaw p)) :=
    Filter.mem_of_superset (Ioi_mem_nhds hK) (fun _ hx => call_eq_densityCall p hf hn hzero hLaw hx)
  have hp : put p =ᶠ[nhds K] densityPut f p.discount :=
    Filter.mem_of_superset (Ioi_mem_nhds hK) (fun _ hx => put_eq_densityPut p hf hn hzero hLaw hx)
  exact ⟨hc.deriv.deriv_eq.trans (densityCall_secondDeriv hf _ _ _),
    hp.deriv.deriv_eq.trans (densityPut_secondDeriv hf _ _)⟩

end AsianOption
