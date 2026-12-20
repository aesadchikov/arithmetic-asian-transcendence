import AsianOption.TailIntegral

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace AsianOption

/-- Translating each later increment by its share of a terminal displacement
moves the first Gaussian kernel by the remaining share. Completing the squares
cancels the displacement in the normalized product. -/
theorem gaussian_shift_exponent {ι : Type*} [Fintype ι] (u V : ℂ)
    (v y : ι → ℂ) (z a : ℂ) (hu : u ≠ 0) (hV : V ≠ 0)
    (hv : ∀ i, v i ≠ 0) (hvar : u + ∑ i, v i = V) :
    z^2 / (2 * V) - (z - ∑ i, (y i + v i * (a / V)))^2 / (2 * u) -
        ∑ i, (y i + v i * (a / V))^2 / (2 * v i) =
      (z - a)^2 / (2 * V) - (z - a - ∑ i, y i)^2 / (2 * u) -
        ∑ i, (y i)^2 / (2 * v i) := by
  have hsum : ∑ i, v i = V - u := by linear_combination hvar
  have hexpand (i : ι) :
      (y i + v i * (a / V))^2 / (2 * v i) =
        (y i)^2 / (2 * v i) + y i * (a / V) + v i * ((a / V)^2 / 2) := by
    field_simp [hv i, hV]
    ring
  have hquad :
      (∑ i, (y i + v i * (a / V))^2 / (2 * v i)) =
        (∑ i, (y i)^2 / (2 * v i)) +
          (∑ i, y i) * (a / V) + (V - u) * ((a / V)^2 / 2) := by
    simp only [hexpand, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
  rw [hquad, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
  field_simp [hu, hV]
  ring

/-- The sampling gaps telescope to the last fixing time. -/
theorem sum_gap_eq_last {n : ℕ} (p : Parameters n) :
    ∑ i, gap p i = p.times (Fin.last (n + 1)) := by
  have hgap (i : Fin (n + 1)) :
      gap p i.succ = p.times i.succ - p.times i.castSucc := by
    unfold gap
    rw [dite_eq_right (show (i.succ : ℕ) ≠ 0 from Nat.succ_ne_zero _)]
    rfl
  rw [Fin.sum_univ_succ, show gap p 0 = p.times 0 by simp [gap]]
  simp_rw [hgap, Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ p.times, Fin.sum_univ_castSucc p.times]

theorem incrementVariance_sum_eq_terminalVariance {n : ℕ} (p : Parameters n) :
    (incrementVariance p 0 : ℝ) + ∑ i : Fin (n + 1), (incrementVariance p i.succ : ℝ) =
      terminalVariance p := by
  change p.volatility ^ 2 * gap p 0 + (∑ i : Fin (n + 1), p.volatility ^ 2 * gap p i.succ) =
    terminalVariance p
  rw [← Finset.mul_sum, ← mul_add, ← Fin.sum_univ_succ, sum_gap_eq_last]
  rfl

theorem conditionalTerminalMean_centered {n : ℕ} (p : Parameters n) (y : Fin (n + 1) → ℝ) :
    conditionalTerminalMean p (fun i => p.logDrift * gap p i.succ + y i) =
      terminalMean p + ∑ i, y i := by
  simp only [conditionalTerminalMean, logFixing, terminalMean,
    Finset.filter_true_of_mem (fun i _ => Fin.le_last i)]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum := sum_gap_eq_last p
  rw [Fin.sum_univ_succ] at hsum
  rw [← hsum]
  ring

/-- The density of independent Gaussian coordinates is the product of the
one-dimensional densities. -/
theorem pi_gaussianReal_eq_withDensity {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i => gaussianReal (m i) (v i)) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun y => ENNReal.ofReal (∏ i, gaussianPDFReal (m i) (v i) (y i))) := by
  classical
  let f (i : ι) := gaussianPDFReal (m i) (v i)
  have hnonneg (i : ι) (x : ℝ) : 0 ≤ f i x := gaussianPDFReal_nonneg _ _ _
  have hint : Integrable (fun y : ι → ℝ => ∏ i, f i (y i)) volume :=
    Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (m i) (v i))
  refine Measure.pi_eq fun s hs => ?_
  have hrect : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have heq : ∫ y in Set.univ.pi s, ∏ i, f i (y i) =
      ∏ i, ∫ x in s i, f i x := by
    have hind : (Set.univ.pi s).indicator (fun y : ι → ℝ => ∏ i, f i (y i)) =
        fun y => ∏ i, (s i).indicator (f i) (y i) := by
      funext y
      by_cases hy : y ∈ Set.univ.pi s
      · rw [indicator_of_mem hy]
        apply Finset.prod_congr rfl
        intro i _
        rw [indicator_of_mem (Set.mem_univ_pi.mp hy i)]
      · rw [indicator_of_notMem hy]
        obtain ⟨i, hi⟩ : ∃ i, y i ∉ s i := not_forall.mp (Set.mem_univ_pi.not.mp hy)
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    rw [← integral_indicator hrect, hind, integral_fintype_prod_volume_eq_prod]
    congr 1
    funext i
    exact integral_indicator (hs i)
  rw [withDensity_apply _ hrect, ← ofReal_integral_eq_lintegral_ofReal hint.restrict
    (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => hnonneg i (y i)), heq,
    ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg_of_ae (ae_of_all _ (hnonneg i))]
  simp only [gaussianReal_apply_eq_integral _ (hv _), f]

/-- The factor left by the unperturbed conditional Gaussian integral after
division by the terminal Gaussian exponential. -/
noncomputable def centeredGaussianKernel {ι : Type*} [Fintype ι]
    (u V : ℝ) (v : ι → ℝ≥0) (z : ℂ) (y : ι → ℝ) : ℂ :=
  Complex.exp (z^2 / (2 * (V : ℂ))) * gaussianKernel u (∑ i, y i) z *
    ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ)

private theorem centeredGaussianKernel_exp {ι : Type*} [Fintype ι]
    (u V : ℝ) (v : ι → ℝ≥0) (z : ℂ) (y : ι → ℝ) :
    centeredGaussianKernel u V v z y =
      ((∏ i, (√(2 * Real.pi * (v i : ℝ)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (z^2 / (2 * (V : ℂ)) - (z - (∑ i, (y i : ℂ)))^2 / (2 * (u : ℂ)) -
          ∑ i, (y i : ℂ)^2 / (2 * ((v i : ℝ) : ℂ))) := by
  simp only [centeredGaussianKernel, gaussianKernel, gaussianPDFReal, sub_zero,
    Finset.prod_mul_distrib, ← Real.exp_sum, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat, neg_div, Finset.sum_neg_distrib]
  rw [← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  congr 2

/-- After translating the later increments by their variance shares, the
normalized Gaussian kernel depends on the centered argument alone. -/
theorem centeredGaussianKernel_translate {ι : Type*} [Fintype ι]
    (u V : ℝ) (v : ι → ℝ≥0) (z : ℂ) (a : ℝ) (y : ι → ℝ)
    (hu : u ≠ 0) (hV : V ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hvar : u + ∑ i, (v i : ℝ) = V) :
    centeredGaussianKernel u V v z (fun i => y i + (v i : ℝ) * (a / V)) =
      centeredGaussianKernel u V v (z - (a : ℂ)) y := by
  rw [centeredGaussianKernel_exp, centeredGaussianKernel_exp]
  have hvar' : (u : ℂ) + ∑ i, ((v i : ℝ) : ℂ) = (V : ℂ) := by
    exact_mod_cast hvar
  have hv' (i : ι) : (((v i : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (hv i))
  have he := gaussian_shift_exponent (u : ℂ) (V : ℂ) (fun i => ((v i : ℝ) : ℂ))
    (fun i => (y i : ℂ)) z (a : ℂ) (Complex.ofReal_ne_zero.mpr hu)
    (Complex.ofReal_ne_zero.mpr hV) hv' hvar'
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
  rw [he]

/-- Completing the square for a linear tilt of the centered Gaussian kernel.
The shift accounts for the covariance induced by conditioning on the terminal
increment sum. -/
theorem gaussian_tilt_exponent {ι : Type*} [Fintype ι]
    (u V : ℂ) (v c y : ι → ℂ) (z : ℂ) (hu : u ≠ 0) (hV : V ≠ 0)
    (hv : ∀ i, v i ≠ 0) (hvar : u + ∑ i, v i = V) :
    let C := ∑ i, v i * c i
    let d (i : ι) := v i * (c i - C / V)
    (-(z - ∑ i, (y i + d i))^2 / (2 * u)) - (∑ i, (y i + d i)^2 / (2 * v i)) +
        (∑ i, c i * (y i + d i)) =
      -(z - ∑ i, y i)^2 / (2 * u) - (∑ i, (y i)^2 / (2 * v i)) +
        (z * C / V + (∑ i, c i * d i) / 2) := by
  intro C d
  have hd : ∑ i, d i = u * (C / V) := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change C - (∑ i, v i) * (C / V) = _
    rw [show ∑ i, v i = V - u by linear_combination hvar]
    field_simp [hV]
    ring
  have hcoord (i : ι) :
      (y i + d i)^2 / (2 * v i) =
        (y i)^2 / (2 * v i) + (y i + d i / 2) * (c i - C / V) := by
    dsimp only [d]
    field_simp [hv i, hV]
    ring
  have hsum : (∑ i, (y i + d i)^2 / (2 * v i)) =
      (∑ i, (y i)^2 / (2 * v i)) + (∑ i, c i * y i) + (∑ i, c i * d i) / 2 -
        ((∑ i, y i) + (∑ i, d i) / 2) * (C / V) := by
    simp only [add_mul, Finset.sum_mul, div_mul_eq_mul_div, Finset.sum_div]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoord]
    ring
  simp only [hsum, Finset.sum_add_distrib, mul_add, hd]
  field_simp [hu, hV]
  ring

/-- Linear Gaussian tilting as a change of variables under the integral. The
test function is shifted by the conditional covariance applied to the tilt. -/
theorem integral_centeredGaussianKernel_tilt {ι : Type*} [Fintype ι]
    (u V : ℝ) (v : ι → ℝ≥0) (c : ι → ℝ) (z : ℂ)
    (hu : u ≠ 0) (hV : V ≠ 0) (hv : ∀ i, v i ≠ 0) (hvar : u + ∑ i, (v i : ℝ) = V)
    (f : (ι → ℝ) → ℂ) :
    let C : ℝ := ∑ i, (v i : ℝ) * c i
    let d (i : ι) := (v i : ℝ) * (c i - C / V)
    (∫ y, centeredGaussianKernel u V v z y * Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) * f y) =
      Complex.exp (z * (C : ℂ) / (V : ℂ) + ((∑ i, c i * d i : ℝ) : ℂ) / 2) *
        ∫ y, centeredGaussianKernel u V v z y * f (y + d) := by
  intro C d
  rw [← integral_add_right_eq_self _ d, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  have hvar' : (u : ℂ) + ∑ i, ((v i : ℝ) : ℂ) = (V : ℂ) := by exact_mod_cast hvar
  have hv' (i : ι) : (((v i : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (hv i))
  have he := gaussian_tilt_exponent (u : ℂ) (V : ℂ) (fun i => ((v i : ℝ) : ℂ))
    (fun i => (c i : ℂ)) (fun i => (y i : ℂ)) z
    (Complex.ofReal_ne_zero.mpr hu) (Complex.ofReal_ne_zero.mpr hV) hv' hvar'
  dsimp only at he
  simp only [centeredGaussianKernel_exp, Pi.add_apply, Complex.ofReal_add]
  have hcastC : (C : ℂ) = ∑ i, ((v i : ℝ) : ℂ) * (c i : ℂ) := by
    simp only [C, Complex.ofReal_sum, Complex.ofReal_mul]
  have hcastD (i : ι) : (d i : ℂ) =
      ((v i : ℝ) : ℂ) * ((c i : ℂ) - (C : ℂ) / (V : ℂ)) := by
    simp only [d, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div]
  simp only [hcastC, hcastD, Complex.ofReal_sum, Complex.ofReal_mul]
  have hexp (a b c d K F : ℂ) (h : a + b = c + d) :
      K * Complex.exp a * Complex.exp b * F = Complex.exp c * (K * Complex.exp d * F) := by
    calc
      _ = K * Complex.exp (a + b) * F := by rw [Complex.exp_add]; ac_rfl
      _ = K * Complex.exp (c + d) * F := by rw [h]
      _ = _ := by rw [Complex.exp_add]; ac_rfl
  apply hexp
  linear_combination he

/-- Integrating over the later increments can be written as integration
against their joint density. -/
theorem integral_laterIncrements_eq_volume {n : ℕ} (p : Parameters n) (f : (Fin (n + 1) → ℝ) → ℂ) :
    ∫ w, f w ∂(laterIncrements p) =
      ∫ w, ((∏ i : Fin (n + 1),
        gaussianPDFReal (p.logDrift * gap p i.succ) (incrementVariance p i.succ) (w i) : ℝ) : ℂ) *
        f w := by
  let m (i : Fin (n + 1)) := p.logDrift * gap p i.succ
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  have hv (i : Fin (n + 1)) : v i ≠ 0 :=
    NNReal.coe_ne_zero.mp (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)).ne'
  let d (w : Fin (n + 1) → ℝ) := ∏ i, gaussianPDFReal (m i) (v i) (w i)
  have hd : Measurable (fun w => ENNReal.ofReal (d w)) := by
    unfold d
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_prod
    intro i _
    unfold gaussianPDFReal
    fun_prop
  change ∫ w, f w ∂(Measure.pi fun i => gaussianReal (m i) (v i)) = ∫ w, (d w : ℂ) * f w
  rw [pi_gaussianReal_eq_withDensity m v hv, integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext w
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    Complex.real_smul]

/-- The density kernel in the original centered later increments, after
division by the terminal Gaussian exponential. -/
noncomputable def centeredLogAverageKernel {n : ℕ} (p : Parameters n) (z : ℂ)
    (y : Fin (n + 1) → ℝ) : ℂ :=
  let w (j : Fin (n + 1)) := p.logDrift * gap p j.succ + y j
  Complex.exp (z^2 / (2 * (terminalVariance p : ℂ))) *
    gaussianKernel (incrementVariance p 0) (logAverageMean p w) (z + (terminalMean p : ℂ)) *
    ((∏ j, gaussianPDFReal 0 (incrementVariance p j.succ) (y j) : ℝ) : ℂ)

/-- On a bounded imaginary segment, the centered kernel is dominated by
a constant times the product of the original Gaussian densities. -/
theorem norm_centeredGaussianKernel_le {ι : Type*} [Fintype ι]
    {u V T : ℝ} (hu : 0 < u) (hV : 0 < V) (v : ι → ℝ≥0)
    {z : ℂ} (hre : z.re = 0) (him : |z.im| ≤ T) (y : ι → ℝ) :
    ‖centeredGaussianKernel u V v z y‖ ≤
      Real.exp (T^2 / (2 * u)) * ∏ i, gaussianPDFReal 0 (v i) (y i) := by
  have hp : 0 ≤ ∏ i, gaussianPDFReal 0 (v i) (y i) :=
    Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  rw [centeredGaussianKernel, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
    gaussianKernel, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ hp
  apply Real.exp_le_exp.mpr
  have hcast (r : ℝ) : (2 : ℂ) * (r : ℂ) = ((2 * r : ℝ) : ℂ) := by push_cast; ring
  rw [hcast V, hcast u]
  simp only [Complex.div_ofReal_re, Complex.neg_re, pow_two, Complex.mul_re, hre,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul,
    zero_sub]
  have hs : z.im * z.im ≤ T * T := by
    rw [← sq, ← sq, ← sq_abs z.im]
    gcongr
  have h1 : -(z.im * z.im) / (2 * V) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg _)) (by positivity)
  have h2 : -((-(∑ i, y i)) * (-(∑ i, y i)) - z.im * z.im) / (2 * u) ≤
      T * T / (2 * u) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_self_nonneg (∑ i, y i)]
  linarith

end AsianOption
