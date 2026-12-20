import AsianOption.LogDensity
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Filter MeasureTheory Metric Set
open scoped Topology

namespace AsianOption

/-- The arithmetic-average density in a neighborhood of a positive strike. -/
noncomputable def complexStrikeDensity {n : ℕ} (p : Parameters n) (z : ℂ) : ℂ :=
  complexLogAverageDensity p (Complex.log z) / z

theorem analyticAt_complexStrikeDensity {n : ℕ} (p : Parameters n) {K : ℝ} (hK : 0 < K) :
    AnalyticAt ℂ (complexStrikeDensity p) (K : ℂ) := by
  exact ((differentiable_complexLogAverageDensity p).analyticAt _).comp
    (analyticAt_clog (Complex.ofReal_mem_slitPlane.mpr hK)) |>.div
      analyticAt_id (Complex.ofReal_ne_zero.mpr hK.ne')

theorem complexStrikeDensity_ofReal {n : ℕ} (p : Parameters n) {K : ℝ} (hK : 0 < K) :
    complexStrikeDensity p (K : ℂ) = (averageDensity p K : ℂ) := by
  rw [complexStrikeDensity, ← Complex.ofReal_log hK.le, complexLogAverageDensity_ofReal,
    averageDensity, if_pos hK, Complex.ofReal_div]

/-- A complex extension of a derivative gives a complex extension of its
real primitive. Match the constant at the center of the disk. -/
private theorem extend_primitive {f : ℝ → ℝ} {G : ℂ → ℂ} {K : ℝ}
    (hG : AnalyticAt ℂ G (K : ℂ))
    (hf : ∀ᶠ x : ℝ in 𝓝 K, HasDerivAt (fun y : ℝ => (f y : ℂ)) (G (x : ℂ)) x) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (K : ℂ) ∧
      (fun x : ℝ => F (x : ℂ)) =ᶠ[𝓝 K] fun x => (f x : ℂ) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hG.eventually_analyticAt :
    {z | AnalyticAt ℂ G z} ∈ 𝓝 (K : ℂ))
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.mp hf
  let ρ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hGan : DifferentiableOn ℂ G (ball (K : ℂ) ρ) := by
    intro z hz
    exact (hball (ball_subset_ball (min_le_left r s) hz)).differentiableAt.differentiableWithinAt
  obtain ⟨F₀, hF₀⟩ := hGan.isExactOn_ball
  let F (z : ℂ) := F₀ z + ((f K : ℂ) - F₀ (K : ℂ))
  have hF (z : ℂ) (hz : z ∈ ball (K : ℂ) ρ) : HasDerivAt F (G z) z :=
    (hF₀ z hz).add_const _
  have hx (x : ℝ) (hx : x ∈ ball K ρ) : (x : ℂ) ∈ ball (K : ℂ) ρ := by
    simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub] using hx
  have hder (x : ℝ) (hx' : x ∈ ball K ρ) :
      HasDerivAt (fun y : ℝ => F (y : ℂ)) (G (x : ℂ)) x :=
    (hF _ (hx x hx')).comp_ofReal
  have hderf (x : ℝ) (hx' : x ∈ ball K ρ) :
      HasDerivAt (fun y : ℝ => (f y : ℂ)) (G (x : ℂ)) x :=
    hsball (ball_subset_ball (min_le_right r s) hx')
  refine ⟨F, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ F (ball (K : ℂ) ρ) :=
      fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
    exact hd.analyticAt (ball_mem_nhds _ hρ)
  · have he := (isOpen_ball (x := K) (ε := ρ)).eqOn_of_deriv_eq
      (convex_ball K ρ).isPreconnected
      (fun x hx' => (hder x hx').differentiableAt.differentiableWithinAt)
      (fun x hx' => (hderf x hx').differentiableAt.differentiableWithinAt)
      (fun x hx' => (hder x hx').deriv.trans (hderf x hx').deriv.symm)
      (mem_ball_self hρ) (show F (K : ℂ) = (f K : ℂ) by simp [F])
    exact mem_of_superset (ball_mem_nhds K hρ) he

/-- A real integral with an analytic integrand near its moving endpoint has a
holomorphic extension there. -/
private theorem extend_integral {f : ℝ → ℝ} {G : ℂ → ℂ} {K : ℝ}
    (hG : AnalyticAt ℂ G (K : ℂ)) (hf : Continuous f)
    (he : (fun x : ℝ => G (x : ℂ)) =ᶠ[𝓝 K] fun x => (f x : ℂ)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (K : ℂ) ∧
      (fun x : ℝ => F (x : ℂ)) =ᶠ[𝓝 K] fun x => ((∫ t in (0 : ℝ)..x, f t) : ℝ) := by
  apply extend_primitive hG
  filter_upwards [he] with x hx
  rw [hx]
  exact (hf.integral_hasStrictDerivAt 0 x).hasDerivAt.ofReal_comp

/-- Both payoff prices extend holomorphically around every positive strike. -/
theorem holomorphic_price_extensions {n : ℕ} (p : Parameters n) {K : ℝ} (hK : 0 < K) :
    ∃ C P : ℂ → ℂ, AnalyticAt ℂ C (K : ℂ) ∧ AnalyticAt ℂ P (K : ℂ) ∧
      ((fun x : ℝ => C (x : ℂ)) =ᶠ[𝓝 K] fun x => (call p x : ℂ)) ∧
      ((fun x : ℝ => P (x : ℂ)) =ᶠ[𝓝 K] fun x => (put p x : ℂ)) := by
  have hG := analyticAt_complexStrikeDensity p hK
  have he : (fun x : ℝ => complexStrikeDensity p (x : ℂ)) =ᶠ[𝓝 K]
      fun x => (averageDensity p x : ℂ) :=
    mem_of_superset (Ioi_mem_nhds hK) (fun _ hx => complexStrikeDensity_ofReal p hx)
  obtain ⟨F, hF, hFe⟩ := extend_integral hG (continuous_averageDensity p) he
  obtain ⟨G, hGa, hGe⟩ := extend_integral (analyticAt_id.fun_mul hG)
    (continuous_id.mul (continuous_averageDensity p)) (by
      filter_upwards [he] with x hx
      simp only [hx, Pi.mul_apply, id_eq, Complex.ofReal_mul])
  let P (z : ℂ) := (p.discount : ℂ) * (z * F z - G z)
  let m := ∫ z, average p z ∂(incrementLaw p)
  let C (z : ℂ) := P z + (p.discount : ℂ) * ((m : ℂ) - z)
  have hPa : AnalyticAt ℂ P (K : ℂ) :=
    analyticAt_const.fun_mul ((analyticAt_id.fun_mul hF).fun_sub hGa)
  have hPe : (fun x : ℝ => P (x : ℂ)) =ᶠ[𝓝 K] fun x => (put p x : ℂ) := by
    filter_upwards [hFe, hGe, Ioi_mem_nhds hK] with x hFx hGx hx
    rw [put_eq_densityPut p (continuous_averageDensity p) (averageDensity_nonneg p)
      (fun _ hy => averageDensity_zero_of_nonpos p hy) (average_density_law p) hx]
    simp [P, densityPut, hFx, hGx]
  refine ⟨C, P, hPa.fun_add (analyticAt_const.fun_mul (analyticAt_const.fun_sub analyticAt_id)),
    hPa, ?_, hPe⟩
  filter_upwards [hPe] with x hx
  rw [call_eq_put_add]
  simp [C, m, hx]

end AsianOption
