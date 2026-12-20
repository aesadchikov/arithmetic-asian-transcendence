import AsianOption.TailRemainder

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace AsianOption

/-- Gaussian products absorb exponential tilts and every fixed power of an
affine function of the sum of the increments. -/
theorem integrable_gaussian_product_weight {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (hv : ∀ i, 0 < (v i : ℝ)) (c : ι → ℝ) (b d : ℂ) (l : ℕ) :
    Integrable (fun y : ι → ℝ =>
      ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
        Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) *
          (b + d * ∑ i, (y i : ℂ))^l) := by
  let L : ℝ := ∑ i, |c i|
  let R : ℝ := ‖b‖ + ‖d‖
  let s (y : ι → ℝ) := ∑ i, |y i|
  let g (y : ι → ℝ) := (∏ i, gaussianPDFReal 0 (v i) (y i)) * Real.exp ((L + l) * s y)
  have hg : Integrable g := integrable_gaussian_product_mul_exp_sum_abs v hv _
  have hpdf : Continuous (fun y : ι → ℝ => ∏ i, gaussianPDFReal 0 (v i) (y i)) := by
    apply continuous_finsetProd
    intro i _
    unfold gaussianPDFReal
    fun_prop
  have hsum : Continuous (fun y : ι → ℝ => ∑ i, (y i : ℂ)) :=
    continuous_finsetSum _ (fun i _ => Complex.continuous_ofReal.comp (continuous_apply i))
  have hlin : Continuous (fun y : ι → ℝ => ∑ i, (c i : ℂ) * (y i : ℂ)) :=
    continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))
  refine (hg.const_mul (R^l)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  have hg0 : 0 ≤ ∏ i, gaussianPDFReal 0 (v i) (y i) :=
    Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  have hy (i : ι) : |y i| ≤ s y :=
    Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
  have hs : s y + 1 ≤ Real.exp (s y) := Real.add_one_le_exp _
  have hs0 : 0 ≤ s y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha : ‖b + d * ∑ i, (y i : ℂ)‖ ≤ R * Real.exp (s y) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hsum' : ‖∑ i, (y i : ℂ)‖ ≤ s y :=
      (norm_sum_le _ _).trans_eq (by simp [s, Real.norm_eq_abs])
    have h₁ : 1 ≤ Real.exp (s y) := by linarith
    have h₂ : s y ≤ Real.exp (s y) := by linarith
    rw [show R * Real.exp (s y) = ‖b‖ * Real.exp (s y) + ‖d‖ * Real.exp (s y) by
      exact add_mul _ _ _]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) h₁)
      (mul_le_mul_of_nonneg_left (hsum'.trans h₂) (norm_nonneg _))
  have he : ‖Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ))‖ ≤ Real.exp (L * s y) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re, L, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      (le_abs_self (c i * y i)).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _))
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hg0]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left he hg0)
    (pow_le_pow_left₀ (norm_nonneg _) ha l) (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg hg0 (Real.exp_pos _).le)
  refine h.trans_eq ?_
  dsimp only [g]
  simp only [mul_pow, ← Real.exp_nat_mul, add_mul, Real.exp_add]
  ring

theorem integrable_gaussianKernel_mul_weight {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u : ℝ} (hu : 0 < u) (μ : α → ℝ) (hμ : Measurable μ)
    {g : α → ℂ} (hg : Integrable g ν) (z : ℂ) :
    Integrable (fun y => g y * gaussianKernel u (μ y) z) ν := by
  refine (hg.norm.mul_const (Real.exp (z.im^2 / (2 * u)))).mono' ?_ (ae_of_all _ fun y => ?_)
  · apply hg.aestronglyMeasurable.mul
    unfold gaussianKernel
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · rw [norm_mul, norm_gaussianKernel]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- A polynomial evaluated at an affine function of the argument and
integrated against the Gaussian mixture remains entire. -/
theorem differentiable_gaussian_product_polynomial_pow {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (hv : ∀ i, 0 < (v i : ℝ)) (c : ι → ℝ) {u : ℝ} (hu : 0 < u)
    (a b d : ℂ) (j : ℕ) :
    Differentiable ℂ (fun z =>
      ∫ y : ι → ℝ, ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
        Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) *
        gaussianKernel u (∑ i, y i) z * (a * z + (b + d * ∑ i, (y i : ℂ)))^j) := by
  let G (l : ℕ) (y : ι → ℝ) : ℂ :=
    ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
      Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) * (b + d * ∑ i, (y i : ℂ))^l
  have hG (l : ℕ) : Integrable (G l) := integrable_gaussian_product_weight v hv c b d l
  let H (l : ℕ) (z : ℂ) := ∫ y, G l y * gaussianKernel u (∑ i, y i) z
  have hH (l : ℕ) : Differentiable ℂ (H l) :=
    differentiable_gaussianMixture_weighted volume hu _ (Finset.measurable_sum _ fun i _ =>
      measurable_pi_apply i) (hG l)
  have hterm (z : ℂ) (l : ℕ) :
      Integrable (fun y => (G (j - l) y * gaussianKernel u (∑ i, y i) z) *
        ((a * z)^l * (j.choose l : ℂ))) := by
    exact (integrable_gaussianKernel_mul_weight hu _ (Finset.measurable_sum _ fun i _ =>
      measurable_pi_apply i) (hG (j - l)) z).mul_const _
  have he (z : ℂ) : (∫ y : ι → ℝ, ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
        Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) * gaussianKernel u (∑ i, y i) z *
        (a * z + (b + d * ∑ i, (y i : ℂ)))^j) =
      ∑ l ∈ Finset.range (j + 1), H (j - l) z * ((a * z)^l * (j.choose l : ℂ)) := by
    simp only [H, ← integral_mul_const, ← integral_finsetSum _ (fun l _ => hterm z l)]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    rw [add_pow (a * z) (b + d * ∑ i, (y i : ℂ)) j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [G]
    ring
  simp_rw [he]
  apply Differentiable.fun_sum
  intro l _
  fun_prop

theorem integrable_gaussian_product_polynomial_pow {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (hv : ∀ i, 0 < (v i : ℝ)) (c : ι → ℝ) {u : ℝ} (hu : 0 < u)
    (b d : ℂ) (j : ℕ) (z : ℂ) :
    Integrable (fun y : ι → ℝ =>
      ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
        Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) *
        gaussianKernel u (∑ i, y i) z * (b + d * ∑ i, (y i : ℂ))^j) := by
  have h := integrable_gaussianKernel_mul_weight hu (fun y : ι → ℝ => ∑ i, y i)
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    (integrable_gaussian_product_weight v hv c b d j) z
  refine h.congr (ae_of_all _ fun y => ?_)
  ring

theorem integrable_gaussian_product_polynomial {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (hv : ∀ i, 0 < (v i : ℝ)) (c : ι → ℝ) {u : ℝ} (hu : 0 < u)
    (b d : ℂ) (P : Polynomial ℂ) (z : ℂ) :
    Integrable (fun y : ι → ℝ =>
      ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
        Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) *
          gaussianKernel u (∑ i, y i) z * P.eval (b + d * ∑ i, (y i : ℂ))) := by
  simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  apply integrable_finsetSum
  intro l _
  refine ((integrable_gaussian_product_polynomial_pow v hv c hu b d l z).mul_const
    (P.coeff l)).congr (ae_of_all _ fun y => ?_)
  simp only [Finset.mul_sum]
  ring

theorem differentiable_gaussian_product_polynomial {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (hv : ∀ i, 0 < (v i : ℝ)) (c : ι → ℝ) {u : ℝ} (hu : 0 < u)
    (a b d : ℂ) (P : Polynomial ℂ) :
    Differentiable ℂ (fun z =>
      ∫ y : ι → ℝ, ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
        Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) *
        gaussianKernel u (∑ i, y i) z * P.eval (a * z + (b + d * ∑ i, (y i : ℂ)))) := by
  let f (z : ℂ) (y : ι → ℝ) :=
    ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
      Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) * gaussianKernel u (∑ i, y i) z
  let g (z : ℂ) (y : ι → ℝ) := a * z + (b + d * ∑ i, (y i : ℂ))
  have hi (z : ℂ) (l : ℕ) : Integrable (fun y => f z y * (g z y)^l * P.coeff l) := by
    refine ((integrable_gaussian_product_polynomial_pow v hv c hu (a * z + b) d l z).mul_const
      (P.coeff l)).congr (ae_of_all _ fun y => ?_)
    dsimp only [f, g]
    ring
  change Differentiable ℂ (fun z => ∫ y, f z y * P.eval (g z y))
  have he (z : ℂ) : (∫ y, f z y * P.eval (g z y)) =
      ∑ l ∈ Finset.range (P.natDegree + 1), (∫ y, f z y * (g z y)^l) * P.coeff l := by
    simp only [← integral_mul_const, ← integral_finsetSum _ (fun l _ => hi z l),
      Polynomial.eval_eq_sum_range, Finset.mul_sum]
    apply integral_congr_ae
    refine ae_of_all _ fun y => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [he]
  apply Differentiable.fun_sum
  intro l _
  exact (differentiable_gaussian_product_polynomial_pow v hv c hu a b d l).mul_const (P.coeff l)

end AsianOption
