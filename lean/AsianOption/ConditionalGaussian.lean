import AsianOption.GaussianShift

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace AsianOption

/-- Adding the independent centered coordinates adds their variances. -/
theorem map_sum_pi_gaussianReal {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) :
    (Measure.pi (fun i => gaussianReal 0 (v i))).map (fun y : ι → ℝ => ∑ i, y i) =
      gaussianReal 0 (∑ i, v i) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun _ (x : ℝ) => Complex.exp ((t : ℂ) * x * Complex.I))]
  have hcf (w : ℝ≥0) : charFun (gaussianReal 0 w) t =
      Complex.exp (((w : ℝ) : ℂ) * (Complex.I * (t : ℂ))^2 / 2) := by
    rw [charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, mul_pow, Complex.I_sq]
    ring
  simp_rw [← charFun_apply_real, hcf]
  rw [← Complex.exp_sum]
  congr 1
  simp only [NNReal.coe_sum, Complex.ofReal_sum, Finset.sum_div, Finset.sum_mul]

/-- At zero displacement, the centered kernel has the mass needed to
normalize the conditional Gaussian to a probability measure. -/
theorem integral_centeredGaussianKernel_zero {ι : Type*} [Fintype ι]
    {u V : ℝ} (v : ι → ℝ≥0) (hu : 0 < u) (hv : ∀ i, v i ≠ 0)
    (hw : 0 < ((∑ i, v i : ℝ≥0) : ℝ)) (hvar : u + ∑ i, (v i : ℝ) = V) :
    (∫ y, centeredGaussianKernel u V v 0 y) = (√u / √V : ℝ) := by
  let w : ℝ≥0 := ∑ i, v i
  have hw' : w ≠ 0 := NNReal.coe_ne_zero.mp hw.ne'
  have hvar' : u + (w : ℝ) = V := by simpa only [w, NNReal.coe_sum] using hvar
  have hV : 0 < V := by linarith
  let f (x : ℝ) : ℂ := Complex.exp ((-(x^2) / (2 * u) : ℝ) : ℂ)
  have hvol :
      (∫ y, centeredGaussianKernel u V v 0 y) =
        ∫ y : ι → ℝ, f (∑ i, y i) ∂(Measure.pi (fun i => gaussianReal 0 (v i))) := by
    rw [pi_gaussianReal_eq_withDensity (fun _ => 0) v hv,
      integral_withDensity_eq_integral_toReal_smul (by unfold gaussianPDFReal; fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _),
      Complex.real_smul, centeredGaussianKernel, gaussianKernel]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, Complex.exp_zero, one_mul, zero_sub,
      neg_sq, f, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg,
      Complex.ofReal_pow, mul_comm]
  rw [hvol, ← integral_map (f := f) (by fun_prop) (by unfold f; fun_prop),
    map_sum_pi_gaussianReal, integral_gaussianReal_eq_integral_smul hw']
  have hreal (x : ℝ) : gaussianPDFReal 0 w x • f x =
      ((gaussianPDFReal 0 w x * Real.exp (-(x^2) / (2 * u)) : ℝ) : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp]
  change (∫ x, gaussianPDFReal 0 w x • f x) = _
  simp only [hreal, integral_complex_ofReal]
  apply congrArg Complex.ofReal
  simp only [gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add]
  let b := (2 * u)⁻¹ + (2 * (w : ℝ))⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  have he (x : ℝ) : -(x ^ 2) / (2 * (w : ℝ)) + -(x ^ 2) / (2 * u) = -b * x^2 := by
    dsimp only [b]
    ring
  simp_rw [he, integral_const_mul, integral_gaussian]
  have harg : Real.pi / b = (2 * Real.pi * (w : ℝ)) * u / V := by
    have hb' : b = V / (2 * u * (w : ℝ)) := by
      dsimp only [b]
      field_simp [hu.ne', hw.ne']
      linarith
    rw [hb']
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hroot : √((2 * Real.pi * (w : ℝ)) * u) = √(2 * Real.pi * (w : ℝ)) * √u :=
    Real.sqrt_mul (by positivity) u
  rw [harg, Real.sqrt_div (by positivity), hroot]
  have hs : √(2 * Real.pi * (w : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs, (Real.sqrt_pos.mpr hV).ne']

end AsianOption
