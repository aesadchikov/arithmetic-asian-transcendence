import Mathlib.Analysis.Complex.Liouville

open Filter
open scoped Topology

namespace AsianOption

/-- A tail remainder on unit circles controls every fixed derivative at the
centers with the same exponential cutoff. -/
theorem tendsto_exp_mul_iteratedDeriv_of_circle_bound {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {cutoff : ℝ} {bound : ℝ → ℝ}
    (hbound : Tendsto bound atTop (𝓝 0))
    (hcircle : ∀ᶠ t : ℝ in atTop, ∀ w ∈ Metric.sphere (t : ℂ) 1,
      ‖f w‖ * Real.exp (cutoff * t) ≤ bound t) (j : ℕ) :
    Tendsto (fun t : ℝ => iteratedDeriv j f (t : ℂ) * (Real.exp (cutoff * t) : ℂ))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hb : Tendsto (fun t => (j.factorial : ℝ) * bound t) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hbound
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hb
  filter_upwards [hcircle] with t ht
  have hexp := Real.exp_pos (cutoff * t)
  have hc : ‖iteratedDeriv j f (t : ℂ)‖ ≤ (j.factorial : ℝ) * (bound t / Real.exp (cutoff * t)) := by
    simpa only [one_pow, div_one] using
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j zero_lt_one hf.diffContOnCl
        (fun w hw => (le_div_iff₀ hexp).mpr (ht w hw))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp.le]
  calc
    _ ≤ ((j.factorial : ℝ) * (bound t / Real.exp (cutoff * t))) * Real.exp (cutoff * t) :=
      mul_le_mul_of_nonneg_right hc hexp.le
    _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hexp.ne']

end AsianOption
