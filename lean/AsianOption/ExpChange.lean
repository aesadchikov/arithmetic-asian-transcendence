import AsianOption.PriceGerm
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Filter Set AmericanPut.Analysis
open AmericanPut.DifferentialAlgebra
open scoped Topology Differential

namespace AsianOption

open MeromorphicGerm

private theorem exp_shift_punctured (t m : ℝ) :
    Tendsto (fun z : ℂ => Complex.exp (z + m)) (𝓝[≠] (t : ℂ))
      (𝓝[≠] Complex.exp ((t : ℂ) + m)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact ((Complex.continuous_exp.comp (continuous_id.add continuous_const)).tendsto _).mono_left nhdsWithin_le_nhds
  · have him : ∀ᶠ z : ℂ in 𝓝 (t : ℂ), -Real.pi < (z + m).im ∧ (z + m).im ≤ Real.pi := by
      have hh : ∀ᶠ z : ℂ in 𝓝 (t : ℂ), z.im ∈ Ioo (-Real.pi) Real.pi := by
        have hmem : Ioo (-Real.pi) Real.pi ∈ 𝓝 ((t : ℂ).im) := by
          simpa using Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
        exact Complex.continuous_im.continuousAt.eventually hmem
      filter_upwards [hh] with z hz
      simpa using ⟨hz.1, hz.2.le⟩
    filter_upwards [him.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
    simp only [mem_compl_iff, mem_singleton_iff] at hne ⊢
    intro he
    have hh := congrArg Complex.log he
    rw [Complex.log_exp hz.1 hz.2,
      Complex.log_exp (by simpa using neg_lt_zero.mpr Real.pi_pos)
        (by simpa using Real.pi_pos.le)] at hh
    exact hne (add_right_cancel hh)

/-- Pulling a price ODE through the log-strike change gives a
differentially algebraic germ of the price's second derivative. -/
theorem isDA_priceCurvature_exp {f : ℝ → ℝ} {F : ℂ → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (t m : ℝ) (hK : Real.exp (t + m) ∈ I)
    (hF : AnalyticAt ℂ F (Real.exp (t + m) : ℂ))
    (hlocal : (fun x : ℝ => F (x : ℂ)) =ᶠ[𝓝 (Real.exp (t + m))] fun x => (f x : ℂ))
    (hODE : HasODEOn f I) :
    ∃ (hf : MeromorphicAt
      ((iteratedDeriv 2 F) ∘ (fun z : ℂ => Complex.exp (z + m))) (t : ℂ)),
      IsDA ℂ (ofFunction _ hf) := by
  let g (z : ℂ) := Complex.exp (z + m)
  have hg : AnalyticAt ℂ g (t : ℂ) := by fun_prop
  have hgval : g t = (Real.exp (t + m) : ℂ) := by
    change Complex.exp ((t : ℂ) + m) = _
    rw [← Complex.ofReal_add, Complex.ofReal_exp]
  have hpun : Tendsto g (𝓝[≠] (t : ℂ)) (𝓝[≠] g t) := exp_shift_punctured t m
  have hd : (ofFunction g hg.meromorphicAt)′ = ofFunction g hg.meromorphicAt := by
    rw [diff_ofFunction]
    apply ofFunction_eq_iff.mpr
    filter_upwards [] with z
    simp [g]
  have hF' : AnalyticAt ℂ F (g t) := hgval.symm ▸ hF
  have hPrice : IsDA (rationalField (g t)) (ofFunction F hF'.meromorphicAt) := by
    have hh : ∀ h : AnalyticAt ℂ F (Real.exp (t + m) : ℂ),
        IsDA (rationalField (Real.exp (t + m) : ℂ)) (ofFunction F h.meromorphicAt) :=
      fun h => isDA_priceGerm hI hK h hlocal hODE
    exact (hgval.symm ▸ hh) hF'
  have hPrice2 := hPrice.deriv.deriv
  simp only [diff_ofFunction] at hPrice2
  have hcomp := isDA_compose_exp_change hg hpun hd hPrice2
  rw [composeGerm_ofFunction] at hcomp
  refine ⟨?_, ?_⟩
  · simpa only [iteratedDeriv_eq_iterate] using
      (hF'.iterated_deriv 2).meromorphicAt.comp_analyticAt hg
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hcomp

end AsianOption
