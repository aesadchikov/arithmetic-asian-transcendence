import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Metric Filter
open scoped Topology

namespace AsianOption

noncomputable def gaussianKernel (v μ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z - (μ : ℂ))^2 / (2 * (v : ℂ)))

noncomputable def gaussianKernelDeriv (v μ : ℝ) (z : ℂ) : ℂ :=
  (-(z - (μ : ℂ)) / (v : ℂ)) * gaussianKernel v μ z

theorem hasDerivAt_gaussianKernel {v : ℝ} (hv : 0 < v) (μ : ℝ) (z : ℂ) :
    HasDerivAt (gaussianKernel v μ) (gaussianKernelDeriv v μ z) z := by
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have h : HasDerivAt (fun w : ℂ => -(w - (μ : ℂ))^2 / (2 * (v : ℂ)))
      (-(z - (μ : ℂ)) / (v : ℂ)) z := by
    convert (((hasDerivAt_id z).sub_const (μ : ℂ)).pow 2).neg.div_const (2 * (v : ℂ)) using 1
    all_goals simp only [id_eq, Nat.cast_ofNat, mul_one, Pi.neg_apply, Pi.pow_apply, Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
    all_goals try (ext w; simp only [id_eq, Pi.neg_apply, Pi.pow_apply, Pi.sub_apply, Pi.div_apply, Pi.mul_apply]; field_simp; ring)
    all_goals field_simp
    all_goals ring
  unfold gaussianKernelDeriv gaussianKernel
  rw [mul_comm (-(z - (μ : ℂ)) / (v : ℂ))]
  exact h.cexp

theorem norm_gaussianKernel (v μ : ℝ) (z : ℂ) :
    ‖gaussianKernel v μ z‖ =
      Real.exp (-(z.re - μ)^2 / (2 * v)) * Real.exp (z.im^2 / (2 * v)) := by
  rw [gaussianKernel, Complex.norm_exp, ← Real.exp_add]
  congr 1
  rw [show (2 : ℂ) * (v : ℂ) = ((2 * v : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.div_ofReal_re, Complex.neg_re, pow_two, Complex.mul_re,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

private theorem gaussianKernel_strip_bound {v T : ℝ} (hv : 0 < v) (μ : ℝ) {z : ℂ}
    (hT : |z.im| ≤ T) : ‖gaussianKernel v μ z‖ ≤ Real.exp (T^2 / (2 * v)) := by
  have ht0 : 0 ≤ T := (abs_nonneg _).trans hT
  rw [norm_gaussianKernel]
  have hsq : z.im^2 ≤ T^2 := by
    rw [← sq_abs z.im]
    gcongr
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    (Real.exp_pos _).le).trans (by rw [one_mul]; gcongr)

private theorem gaussianKernelDeriv_strip_bound {v T : ℝ} (hv : 0 < v) (μ : ℝ) {z : ℂ}
    (hT : |z.im| ≤ T) :
    ‖gaussianKernelDeriv v μ z‖ ≤ (1 + 2 * v + T) / v * Real.exp (T^2 / (2 * v)) := by
  let a := z.re - μ
  let τ := Real.exp (-a^2 / (2 * v))
  have ht0 : 0 ≤ T := (abs_nonneg _).trans hT
  have hτ : τ ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have ha : |a| ≤ 1 + a^2 := by
    nlinarith [sq_abs a, sq_nonneg (|a| - 1 / 2)]
  have he : a^2 * τ ≤ 2 * v := by
    have hh := Real.add_one_le_exp (a^2 / (2 * v))
    have hh' : a^2 / (2 * v) ≤ Real.exp (a^2 / (2 * v)) := by linarith
    have heq : τ = (Real.exp (a^2 / (2 * v)))⁻¹ := by
      rw [← Real.exp_neg]
      exact congrArg Real.exp (neg_div _ _)
    rw [heq, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := (div_le_iff₀ (show 0 < 2 * v by positivity)).mp hh'
    nlinarith
  have hab : |a| * τ ≤ 1 + 2 * v := by
    have h := mul_le_mul_of_nonneg_right ha (show 0 ≤ τ from (Real.exp_pos _).le)
    rw [add_mul, one_mul] at h
    linarith
  have hxy : (|a| + |z.im|) * τ ≤ 1 + 2 * v + T := by
    rw [add_mul]
    exact add_le_add hab ((mul_le_mul_of_nonneg_left hτ (abs_nonneg _)).trans (by simpa using hT))
  have hnorm : ‖z - (μ : ℂ)‖ ≤ |a| + |z.im| := by
    simpa [a] using Complex.norm_le_abs_re_add_abs_im (z - (μ : ℂ))
  have hex : Real.exp (z.im^2 / (2 * v)) ≤ Real.exp (T^2 / (2 * v)) := by
    have hsq : z.im^2 ≤ T^2 := by rw [← sq_abs z.im]; gcongr
    gcongr
  rw [gaussianKernelDeriv, norm_mul, norm_div, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hv, norm_gaussianKernel]
  change ‖z - (μ : ℂ)‖ / v * (τ * Real.exp _) ≤ _
  rw [← mul_assoc, div_mul_eq_mul_div]
  refine mul_le_mul ?_ hex (Real.exp_pos _).le (by positivity)
  have := mul_le_mul_of_nonneg_right hnorm (show 0 ≤ τ from (Real.exp_pos _).le)
  exact div_le_div_of_nonneg_right (this.trans hxy) hv.le

/-- An integrable, possibly complex weight can be included in an entire
mixture of fixed-variance Gaussian kernels. -/
theorem differentiable_gaussianMixture_weighted {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {v : ℝ} (hv : 0 < v) (μ : α → ℝ) (hμ : Measurable μ)
    {g : α → ℂ} (hg : Integrable g ν) :
    Differentiable ℂ (fun z => ∫ a, g a * gaussianKernel v (μ a) z ∂ν) := by
  intro z
  let T := |z.im| + 1
  have ht (w : ℂ) (hw : w ∈ ball z 1) : |w.im| ≤ T := by
    have h := Complex.abs_im_le_norm (w - z)
    rw [mem_ball, dist_eq_norm] at hw
    have h' := (abs_add_le (w.im - z.im) z.im)
    rw [sub_add_cancel] at h'
    simp only [Complex.sub_im] at h
    dsimp [T]
    linarith
  have hm (w : ℂ) : AEStronglyMeasurable (fun a => g a * gaussianKernel v (μ a) w) ν := by
    apply hg.aestronglyMeasurable.mul
    unfold gaussianKernel
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  have hmd : AEStronglyMeasurable (fun a => g a * gaussianKernelDeriv v (μ a) z) ν := by
    apply hg.aestronglyMeasurable.mul
    unfold gaussianKernelDeriv gaussianKernel
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  have hI : Integrable (fun a => g a * gaussianKernel v (μ a) z) ν :=
    (hg.norm.mul_const (Real.exp (T^2 / (2 * v)))).mono' (hm z)
      (ae_of_all _ (fun a => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (gaussianKernel_strip_bound hv (μ a) (by dsimp [T]; linarith))
          (norm_nonneg _)))
  let C := (1 + 2 * v + T) / v * Real.exp (T^2 / (2 * v))
  have hb : ∀ᵐ a ∂ν, ∀ w ∈ ball z 1, ‖g a * gaussianKernelDeriv v (μ a) w‖ ≤ ‖g a‖ * C :=
    ae_of_all _ (fun a w hw => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (gaussianKernelDeriv_strip_bound hv (μ a) (ht w hw)) (norm_nonneg _))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall hm) hI hmd hb (hg.norm.mul_const C)
    (ae_of_all _ fun a w _ => (hasDerivAt_gaussianKernel hv (μ a) w).const_mul (g a))).2.differentiableAt

/-- A mixture of fixed-variance Gaussian kernels against a finite measure
extends to an entire function, for an arbitrary measurable mean. -/
theorem differentiable_gaussianMixture {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {v : ℝ} (hv : 0 < v) (μ : α → ℝ) (hμ : Measurable μ) :
    Differentiable ℂ (fun z => ∫ a, gaussianKernel v (μ a) z ∂ν) := by
  simpa only [one_mul] using differentiable_gaussianMixture_weighted ν hv μ hμ
    (integrable_const (1 : ℂ))

@[simp] theorem gaussianKernel_ofReal (v μ t : ℝ) :
    gaussianKernel v μ (t : ℂ) = (Real.exp (-(t - μ)^2 / (2 * v)) : ℂ) := by
  simp [gaussianKernel, Complex.ofReal_exp]

theorem gaussianMixture_ofReal {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (v : ℝ) (μ : α → ℝ) (t : ℝ) :
    (∫ a, gaussianKernel v (μ a) (t : ℂ) ∂ν) =
      (((∫ a, Real.exp (-(t - μ a)^2 / (2 * v)) ∂ν) : ℝ) : ℂ) := by
  simp only [gaussianKernel_ofReal, integral_complex_ofReal]

end AsianOption
