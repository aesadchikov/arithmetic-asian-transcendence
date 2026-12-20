import AsianOption.DensityBridge
import AsianOption.GaussianAnalytic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped NNReal ENNReal

namespace AsianOption

noncomputable def incrementVariance {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) : ℝ≥0 :=
  NNReal.mk (p.volatility ^ 2 * gap p i) (mul_nonneg (sq_nonneg _) (gap_pos p i).le)

private noncomputable def coordinateLaw {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) : Measure ℝ :=
  gaussianReal (p.logDrift * gap p i) (incrementVariance p i)

private instance {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) :
    IsProbabilityMeasure (coordinateLaw p i) := by
  unfold coordinateLaw
  infer_instance

noncomputable def laterIncrements {n : ℕ} (p : Parameters n) :
    Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun i => coordinateLaw p i.succ

private instance {n : ℕ} (p : Parameters n) : IsProbabilityMeasure (laterIncrements p) := by
  unfold laterIncrements
  infer_instance

/-- Adding `x` to the first increment multiplies all the weighted fixings by
`exp x`. -/
theorem average_cons {n : ℕ} (p : Parameters n) (x : ℝ) (z : Fin (n + 1) → ℝ) :
    average p (Fin.cons x z) = Real.exp x * average p (Fin.cons 0 z) := by
  unfold average
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsum (a : ℝ) : ∑ j with j ≤ i, (Fin.cons a z) j =
      a + ∑ j : Fin (n + 1), if j.succ ≤ i then z j else 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp
  rw [hsum, hsum, zero_add, Real.exp_add]
  ring

/-- Conditional mean of log average when all increments after the first are fixed. -/
noncomputable def logAverageMean {n : ℕ} (p : Parameters n) (z : Fin (n + 1) → ℝ) : ℝ :=
  p.logDrift * gap p 0 + Real.log (average p (Fin.cons 0 z))

private theorem continuous_log_laterAverage {n : ℕ} (p : Parameters n) :
    Continuous (fun z : Fin (n + 1) → ℝ => Real.log (average p (Fin.cons 0 z))) := by
  apply Continuous.log ((continuous_average p).comp _)
  · intro z
    exact (average_pos p _).ne'
  · apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using continuous_const
    · simpa only [Fin.cons_succ] using continuous_apply j

theorem continuous_logAverageMean {n : ℕ} (p : Parameters n) :
    Continuous (logAverageMean p) :=
  continuous_const.add (continuous_log_laterAverage p)

noncomputable def logAverageDensity {n : ℕ} (p : Parameters n) (t : ℝ) : ℝ :=
  ∫ z, gaussianPDFReal (logAverageMean p z) (incrementVariance p 0) t ∂(laterIncrements p)

theorem logAverageDensity_nonneg {n : ℕ} (p : Parameters n) (t : ℝ) :
    0 ≤ logAverageDensity p t :=
  integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _

private theorem logAverageDensity_bound {n : ℕ} (p : Parameters n) (t : ℝ)
    (z : Fin (n + 1) → ℝ) :
    ‖gaussianPDFReal (logAverageMean p z) (incrementVariance p 0) t‖ ≤
      (√(2 * Real.pi * (incrementVariance p 0 : ℝ)))⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private theorem measurable_density_integrand {n : ℕ} (p : Parameters n) :
    Measurable (fun zt : (Fin (n + 1) → ℝ) × ℝ =>
      gaussianPDFReal (logAverageMean p zt.1) (incrementVariance p 0) zt.2) := by
  unfold gaussianPDFReal
  have := (continuous_logAverageMean p).measurable
  fun_prop

theorem continuous_logAverageDensity {n : ℕ} (p : Parameters n) :
    Continuous (logAverageDensity p) := by
  unfold logAverageDensity
  apply continuous_of_dominated (bound := fun _ => (√(2 * Real.pi * (incrementVariance p 0 : ℝ)))⁻¹)
  · intro t
    exact ((measurable_density_integrand p).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · intro t
    exact ae_of_all _ (logAverageDensity_bound p t)
  · exact integrable_const _
  · exact ae_of_all _ (fun z => (by
      unfold gaussianPDFReal
      fun_prop : Continuous fun t => gaussianPDFReal (logAverageMean p z) (incrementVariance p 0) t))

private theorem map_logAverage_product {n : ℕ} (p : Parameters n) :
    Measure.map (fun z => Real.log (average p z)) (incrementLaw p) =
      Measure.map (fun xz : ℝ × (Fin (n + 1) → ℝ) =>
        xz.1 + Real.log (average p (Fin.cons 0 xz.2)))
        ((coordinateLaw p 0).prod (laterIncrements p)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
  have he : Measure.map e (incrementLaw p) = (coordinateLaw p 0).prod (laterIncrements p) :=
    by
      change Measure.map e (Measure.pi (coordinateLaw p)) = _
      simpa [e, laterIncrements] using
        (measurePreserving_piFinSuccAbove (coordinateLaw p) 0).map_eq
  have hshift : Measurable (fun xz : ℝ × (Fin (n + 1) → ℝ) =>
      xz.1 + Real.log (average p (Fin.cons 0 xz.2))) :=
    measurable_fst.add ((continuous_log_laterAverage p).measurable.comp measurable_snd)
  rw [← he, Measure.map_map hshift e.measurable]
  congr 1
  funext z
  have hz : Fin.cons (z 0) (fun j : Fin (n + 1) => z j.succ) = z := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp
  have h := average_cons p (z 0) (fun j => z j.succ)
  rw [hz] at h
  have hlog := Real.log_mul (Real.exp_ne_zero (z 0)) (average_pos p (Fin.cons 0 fun j => z j.succ)).ne'
  change Real.log (average p z) = z 0 + Real.log (average p (Fin.cons 0 fun j => z j.succ))
  rw [h, hlog, Real.log_exp]


private theorem lintegral_logAverageDensity {n : ℕ} (p : Parameters n) (t : ℝ) :
    ENNReal.ofReal (logAverageDensity p t) =
      ∫⁻ z, gaussianPDF (logAverageMean p z) (incrementVariance p 0) t ∂(laterIncrements p) := by
  unfold logAverageDensity gaussianPDF
  refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ => gaussianPDFReal_nonneg _ _ _)
  exact (integrable_const (√(2 * Real.pi * (incrementVariance p 0 : ℝ)))⁻¹).mono'
    (((measurable_density_integrand p).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (ae_of_all _ (logAverageDensity_bound p t))

/-- The actual log average has the density obtained by integrating out the
first Gaussian increment conditionally on the later increments. -/
theorem logAverage_density_law {n : ℕ} (p : Parameters n) :
    Measure.map (fun z => Real.log (average p z)) (incrementLaw p) =
      volume.withDensity (fun t => ENNReal.ofReal (logAverageDensity p t)) := by
  let L (z : Fin (n + 1) → ℝ) := Real.log (average p (Fin.cons 0 z))
  have hL : Measurable L := (continuous_log_laterAverage p).measurable
  have hm : Measurable (fun xz : ℝ × (Fin (n + 1) → ℝ) => xz.1 + L xz.2) :=
    measurable_fst.add (hL.comp measurable_snd)
  have hv : incrementVariance p 0 ≠ 0 := by
    intro he
    have hh : (incrementVariance p 0 : ℝ) > 0 :=
      mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
    rw [he, NNReal.coe_zero] at hh
    exact (lt_irrefl 0) hh
  ext s hs
  rw [map_logAverage_product, Measure.map_apply hm hs, withDensity_apply _ hs]
  let F : (Fin (n + 1) → ℝ) × ℝ → ℝ≥0∞ :=
    fun zt => s.indicator (gaussianPDF (logAverageMean p zt.1) (incrementVariance p 0)) zt.2
  have hF : Measurable F := by
    have h := (measurable_density_integrand p).ennreal_ofReal
    change Measurable (fun zt : (Fin (n + 1) → ℝ) × ℝ =>
      (Prod.snd ⁻¹' s).indicator
        (fun zt => gaussianPDF (logAverageMean p zt.1) (incrementVariance p 0) zt.2) zt)
    exact h.indicator (measurable_snd hs)
  let G : ℝ × (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    ((fun xz => xz.1 + L xz.2) ⁻¹' s).indicator 1
  have hG : Measurable G := measurable_const.indicator (hm hs)
  rw [← lintegral_indicator_one (μ := (coordinateLaw p 0).prod (laterIncrements p)) (hm hs),
    lintegral_prod_symm' G hG]
  calc
    _ = ∫⁻ z, ∫⁻ t, F (z, t) ∂volume ∂(laterIncrements p) := by
      apply lintegral_congr
      intro z
      have hmap := gaussianReal_map_add_const (μ := p.logDrift * gap p 0)
        (v := incrementVariance p 0) (L z)
      have hsmap := congrArg (fun (μ : Measure ℝ) => μ s) hmap
      change (Measure.map (fun x : ℝ => x + L z) (coordinateLaw p 0)) s =
        gaussianReal (logAverageMean p z) (incrementVariance p 0) s at hsmap
      have hshift : Measurable (fun x : ℝ => x + L z) := measurable_id.add_const (L z)
      rw [Measure.map_apply hshift hs, gaussianReal_apply _ hv s] at hsmap
      change (∫⁻ x, ((fun x : ℝ => x + L z) ⁻¹' s).indicator 1 x ∂(coordinateLaw p 0)) =
        ∫⁻ t, s.indicator (gaussianPDF (logAverageMean p z) (incrementVariance p 0)) t
      rw [lintegral_indicator hs, lintegral_indicator_one (hshift hs)]
      exact hsmap
    _ = ∫⁻ t in s, ENNReal.ofReal (logAverageDensity p t) := by
      rw [lintegral_lintegral_swap hF.aemeasurable, ← lintegral_indicator hs]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ s
      · simp only [F, ht, indicator_of_mem, lintegral_logAverageDensity]
      · simp [F, ht]


/-- Density of the arithmetic average, obtained by changing variables from log strike. -/
noncomputable def averageDensity {n : ℕ} (p : Parameters n) (K : ℝ) : ℝ :=
  if 0 < K then logAverageDensity p (Real.log K) / K else 0

theorem averageDensity_nonneg {n : ℕ} (p : Parameters n) (K : ℝ) : 0 ≤ averageDensity p K := by
  unfold averageDensity
  split
  · exact div_nonneg (logAverageDensity_nonneg p _) (by linarith)
  · rfl

theorem averageDensity_zero_of_nonpos {n : ℕ} (p : Parameters n) {K : ℝ} (hK : K ≤ 0) :
    averageDensity p K = 0 := by simp [averageDensity, not_lt.mpr hK]

theorem continuousOn_averageDensity {n : ℕ} (p : Parameters n) :
    ContinuousOn (averageDensity p) (Ioi 0) := by
  refine (((continuous_logAverageDensity p).comp_continuousOn Real.continuousOn_log
    ).mono (fun x hx => (show 0 < x from hx).ne')).div continuousOn_id
      (fun x hx => (show 0 < x from hx).ne') |>.congr ?_
  intro x hx
  simp [averageDensity, show 0 < x from hx]

/-- The arithmetic average in the payoff model has the stated density. -/
theorem average_density_law {n : ℕ} (p : Parameters n) :
    Measure.map (average p) (incrementLaw p) =
      volume.withDensity (fun K => ENNReal.ofReal (averageDensity p K)) := by
  let L : (Fin (n + 2) → ℝ) → ℝ := fun z => Real.log (average p z)
  have hL : Measurable L := Real.measurable_log.comp (continuous_average p).measurable
  have he : Real.exp ∘ L = average p := funext fun z => Real.exp_log (average_pos p z)
  rw [← he, ← Measure.map_map Real.measurable_exp hL, logAverage_density_law]
  ext s hs
  rw [Measure.map_apply Real.measurable_exp hs, withDensity_apply _ (Real.measurable_exp hs),
    withDensity_apply _ hs]
  let T := Real.exp ⁻¹' s
  have himage : Real.exp '' T = s ∩ Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, Real.exp_pos t⟩
    · rintro ⟨hx, hpos⟩
      refine ⟨Real.log x, ?_, Real.exp_log hpos⟩
      change Real.exp (Real.log x) ∈ s
      simpa [Real.exp_log hpos]
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := Real.exp) (f' := Real.exp) (Real.measurable_exp hs)
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn
    (fun K => ENNReal.ofReal (averageDensity p K))
  rw [show (Real.exp '' (Real.exp ⁻¹' s)) = s ∩ Ioi 0 from himage] at hcov
  have hpoint (t : ℝ) : ENNReal.ofReal |Real.exp t| *
      ENNReal.ofReal (averageDensity p (Real.exp t)) = ENNReal.ofReal (logAverageDensity p t) := by
    rw [abs_of_pos (Real.exp_pos t), averageDensity, if_pos (Real.exp_pos t), Real.log_exp,
      ← ENNReal.ofReal_mul (Real.exp_pos t).le, mul_div_cancel₀ _ (Real.exp_ne_zero t)]
  simp_rw [hpoint] at hcov
  rw [← hcov]
  rw [← lintegral_indicator (hs.inter measurableSet_Ioi), ← lintegral_indicator hs]
  apply lintegral_congr
  intro K
  by_cases hk : 0 < K
  · have hmem : K ∈ s ∩ Ioi 0 ↔ K ∈ s := by simp only [mem_inter_iff, mem_Ioi, hk, and_true]
    by_cases hKs : K ∈ s
    · rw [indicator_of_mem (hmem.mpr hKs), indicator_of_mem hKs]
    · rw [indicator_of_notMem (fun h => hKs (hmem.mp h)), indicator_of_notMem hKs]
  · simp [Set.indicator, hk, averageDensity]


private theorem logAverageMean_lower_bound {n : ℕ} (p : Parameters n) (z : Fin (n + 1) → ℝ) :
    p.logDrift * gap p 0 + Real.log (p.weights 0 * p.spot) ≤ logAverageMean p z := by
  unfold logAverageMean
  apply add_le_add_right
  apply Real.log_le_log (mul_pos (p.positiveWeights 0) p.positiveSpot)
  unfold average
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (n + 2))))
    (f := fun i => p.weights i * p.spot * Real.exp (∑ j : Fin (n + 2) with j ≤ i, (Fin.cons (α := fun _ : Fin (n + 2) => ℝ) 0 z) j))
    (fun i _ => mul_nonneg (mul_pos (p.positiveWeights i) p.positiveSpot).le
      (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin (n + 2)))
  have hsum : (∑ j : Fin (n + 2) with j ≤ 0, (Fin.cons (α := fun _ => ℝ) 0 z) j) = 0 := by
    classical
    rw [Finset.sum_filter]
    simp [Finset.sum_ite_eq']
  rwa [hsum, Real.exp_zero, mul_one] at h

private theorem averageDensity_small_strike {n : ℕ} (p : Parameters n) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ K, 0 < K → K < ε → averageDensity p K ≤ C * K := by
  let v : ℝ := incrementVariance p 0
  let b := p.logDrift * gap p 0 + Real.log (p.weights 0 * p.spot)
  let C := (√(2 * Real.pi * v))⁻¹
  have hv : 0 < v := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, Real.exp (min (2 * b) (-16 * v)), hC, Real.exp_pos _, ?_⟩
  intro K hK hsmall
  let t := Real.log K
  have ht : t < min (2 * b) (-16 * v) := by
    change Real.log K < _
    exact (Real.log_lt_iff_lt_exp hK).mpr hsmall
  have htb := ht.trans_le (min_le_left _ _)
  have htv := ht.trans_le (min_le_right _ _)
  have htneg : t < 0 := by linarith
  have hb (z : Fin (n + 1) → ℝ) : t - logAverageMean p z ≤ t / 2 := by
    have := logAverageMean_lower_bound p z
    change b ≤ logAverageMean p z at this
    linarith
  have hgauss (z : Fin (n + 1) → ℝ) :
      gaussianPDFReal (logAverageMean p z) (incrementVariance p 0) t ≤ C * Real.exp (2 * t) := by
    unfold gaussianPDFReal
    change C * Real.exp (-(t - logAverageMean p z)^2 / (2 * v)) ≤ _
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    have hsq : (t / 2)^2 ≤ (t - logAverageMean p z)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hb z))
        (show 0 ≤ -(t / 2) - (t - logAverageMean p z) by linarith [hb z])]
    nlinarith [mul_nonneg (sub_nonneg.mpr htv.le) (neg_nonneg.mpr htneg.le)]
  have hint : Integrable
      (fun z => gaussianPDFReal (logAverageMean p z) (incrementVariance p 0) t)
      (laterIncrements p) :=
    (integrable_const C).mono' (((measurable_density_integrand p).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ (logAverageDensity_bound p t))
  have hg : logAverageDensity p t ≤ C * Real.exp (2 * t) := by
    have h := integral_mono hint (integrable_const _) hgauss
    simpa [logAverageDensity] using h
  have he : Real.exp (2 * t) = K^2 := by
    rw [two_mul, Real.exp_add, show Real.exp t = K by exact Real.exp_log hK, pow_two]
  rw [he] at hg
  rw [averageDensity, if_pos hK, div_le_iff₀ hK]
  exact hg.trans_eq (by ring)

theorem continuous_averageDensity {n : ℕ} (p : Parameters n) : Continuous (averageDensity p) := by
  rw [continuous_iff_continuousAt]
  intro K
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · have he : averageDensity p =ᶠ[𝓝 K] fun _ => 0 :=
      mem_of_superset (Iio_mem_nhds hK) (fun x hx => averageDensity_zero_of_nonpos p (le_of_lt hx))
    exact continuousAt_const.congr he.symm
  · obtain ⟨C, ε, hC, hε, hb⟩ := averageDensity_small_strike p
    have hz : averageDensity p 0 = 0 := averageDensity_zero_of_nonpos p le_rfl
    change Tendsto (averageDensity p) (𝓝 0) (𝓝 (averageDensity p 0))
    rw [hz]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun x : ℝ => C * |x|) (𝓝 0) (𝓝 0) by
        have h : ContinuousAt (fun x : ℝ => C * |x|) 0 :=
          continuousAt_const.mul continuousAt_id.abs
        simpa only [ContinuousAt, abs_zero, mul_zero] using h)
    · exact Eventually.of_forall (averageDensity_nonneg p)
    · filter_upwards [Iio_mem_nhds hε] with x hx
      by_cases hp : 0 < x
      · simpa [abs_of_pos hp] using hb x hp hx
      · rw [averageDensity_zero_of_nonpos p (le_of_not_gt hp)]
        positivity
  · exact (continuousOn_averageDensity p).continuousAt (Ioi_mem_nhds hK)

/-- The payoff curvature identifies the density for the actual option expectations. -/
theorem price_secondDeriv {n : ℕ} (p : Parameters n) {K : ℝ} (hK : 0 < K) :
    deriv (deriv (call p)) K = p.discount * averageDensity p K ∧
    deriv (deriv (put p)) K = p.discount * averageDensity p K :=
  price_secondDeriv_of_density p (continuous_averageDensity p) (averageDensity_nonneg p)
    (fun _ hx => averageDensity_zero_of_nonpos p hx) (average_density_law p) hK


/-- Entire extension of the log average density obtained from the same
conditional Gaussian integral. -/
noncomputable def complexLogAverageDensity {n : ℕ} (p : Parameters n) (z : ℂ) : ℂ :=
  ((√(2 * Real.pi * (incrementVariance p 0 : ℝ)))⁻¹ : ℝ) *
    ∫ w, gaussianKernel (incrementVariance p 0) (logAverageMean p w) z ∂(laterIncrements p)

theorem differentiable_complexLogAverageDensity {n : ℕ} (p : Parameters n) :
    Differentiable ℂ (complexLogAverageDensity p) := by
  apply Differentiable.const_mul
  exact differentiable_gaussianMixture (laterIncrements p)
    (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0))
    (logAverageMean p) (continuous_logAverageMean p).measurable

@[simp] theorem complexLogAverageDensity_ofReal {n : ℕ} (p : Parameters n) (t : ℝ) :
    complexLogAverageDensity p (t : ℂ) = (logAverageDensity p t : ℂ) := by
  rw [complexLogAverageDensity, gaussianMixture_ofReal, ← Complex.ofReal_mul]
  congr 1
  unfold logAverageDensity gaussianPDFReal
  exact (integral_const_mul _ _).symm

end AsianOption
