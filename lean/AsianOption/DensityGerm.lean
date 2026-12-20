import AsianOption.ExpChange
import AsianOption.NormalizedDensity

open Filter Set AmericanPut.Analysis
open AmericanPut.DifferentialAlgebra
open scoped Topology Differential

namespace AsianOption

open MeromorphicGerm

private noncomputable instance : Differential ℂ := ⟨0⟩

private instance (z : ℂ) : DifferentialAlgebra ℂ (MeromorphicGerm z) :=
  ⟨fun c => by
    change (constHom z c)′ = algebraMap ℂ (MeromorphicGerm z) 0
    rw [diff_const, map_zero]⟩

private theorem coordinate_isDA (z : ℂ) : IsDA ℂ (coordinate z) := by
  apply IsDA.primitive
  rw [diff_coordinate]
  simpa using IsDA.algebraMap (L := MeromorphicGerm z) (1 : ℂ)

private theorem gaussian_isDA {n : ℕ} (p : Parameters n) (z : ℂ) :
    IsDA ℂ (ofFunction (terminalGaussian p) ((differentiable_terminalGaussian p).analyticAt z).meromorphicAt) := by
  let G := ofFunction (terminalGaussian p) ((differentiable_terminalGaussian p).analyticAt z).meromorphicAt
  have hc : IsDA ℂ (constHom z (-(terminalVariance p : ℂ)⁻¹)) := by
    simpa only [← algebraMap_eq_constHom] using
      IsDA.algebraMap (L := MeromorphicGerm z) (-(terminalVariance p : ℂ)⁻¹)
  have ha : IsDA ℂ (constHom z (-(terminalVariance p : ℂ)⁻¹) * coordinate z) :=
    hc.mul (coordinate_isDA z)
  apply IsDA.of_deriv_eq_mul ha
  change G′ = _ * G
  rw [diff_ofFunction]
  apply Subtype.ext
  change (↑(_root_.deriv (terminalGaussian p)) : Germ (𝓝[≠] z) ℂ) =
    ↑(fun w : ℂ => (-(terminalVariance p : ℂ)⁻¹) * w * terminalGaussian p w)
  apply Germ.coe_eq.mpr
  filter_upwards [] with w
  let c : ℂ := ((√(2 * Real.pi * terminalVariance p))⁻¹ : ℝ)
  have hd := ((hasDerivAt_gaussianKernel (terminalVariance_pos p) 0 w).const_mul c).deriv
  unfold terminalGaussian
  change _ = _ * w * (c * gaussianKernel (terminalVariance p) 0 w)
  rw [hd]
  simp only [gaussianKernelDeriv, Complex.ofReal_zero, sub_zero, div_eq_mul_inv]
  ring

/-- On real strikes near the center, the second derivative of the holomorphic
extension is the complexification of the price curvature. -/
private theorem eventually_complex_curvature {f : ℝ → ℝ} {F : ℂ → ℂ} {K : ℝ}
    (hF : AnalyticAt ℂ F (K : ℂ))
    (hlocal : (fun x : ℝ => F (x : ℂ)) =ᶠ[𝓝 K] fun x => (f x : ℂ)) :
    (fun x : ℝ => iteratedDeriv 2 F (x : ℂ)) =ᶠ[𝓝 K]
      fun x => ((deriv (deriv f) x : ℝ) : ℂ) := by
  have han : AnalyticAt ℝ f K := by
    apply hF.re_ofReal.congr
    filter_upwards [hlocal] with x hx
    simpa using congrArg Complex.re hx
  have ht := Complex.continuous_ofReal.tendsto K
  filter_upwards [ht.eventually hF.eventually_analyticAt, han.eventually_analyticAt,
    eventually_iteratedDeriv_eq hlocal 2] with x hx hxa he
  rw [← iteratedDeriv_real_restriction hx 2, he, iteratedDeriv_ofReal_at hxa]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

private theorem eventually_normalizedDensity_mul {n : ℕ} (p : Parameters n)
    {f : ℝ → ℝ} {F : ℂ → ℂ} {t : ℝ}
    (hF : AnalyticAt ℂ F (Real.exp (t + terminalMean p) : ℂ))
    (hlocal : (fun x : ℝ => F (x : ℂ)) =ᶠ[𝓝 (Real.exp (t + terminalMean p))] fun x => (f x : ℂ))
    (hcurv : ∀ x > 0, deriv (deriv f) x = p.discount * averageDensity p x)
    (hg : MeromorphicAt (fun w : ℂ => Complex.exp (w + terminalMean p)) (t : ℂ))
    (hD : MeromorphicAt (fun w : ℂ => (p.discount : ℂ) * terminalGaussian p w) (t : ℂ))
    (hH : MeromorphicAt (iteratedDeriv 2 F ∘ (fun w : ℂ => Complex.exp (w + terminalMean p))) (t : ℂ)) :
    (fun w => normalizedDensity p w * ((p.discount : ℂ) * terminalGaussian p w)) =ᶠ[𝓝[≠] (t : ℂ)]
      fun w => Complex.exp (w + terminalMean p) * iteratedDeriv 2 F (Complex.exp (w + terminalMean p)) := by
  let z : ℂ := t
  let g (w : ℂ) := Complex.exp (w + terminalMean p)
  let H := iteratedDeriv 2 F ∘ g
  have hm := ((analyticAt_normalizedDensity p z).meromorphicAt.mul hD).sub (hg.mul hH)
  have hzero := (eventually_zero_iff_real_restriction (t := t) hm).mpr
  simp only [Pi.sub_apply, sub_eq_zero] at hzero
  apply hzero
  have ht : Tendsto (fun x : ℝ => Real.exp (x + terminalMean p))
      (𝓝 t) (𝓝 (Real.exp (t + terminalMean p))) :=
    (Real.continuous_exp.comp (continuous_id.add continuous_const)).tendsto t
  filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_complex_curvature hF hlocal))]
    with x hx
  have hxpos : 0 < Real.exp (x + terminalMean p) := Real.exp_pos _
  have hgx : g (x : ℂ) = (Real.exp (x + terminalMean p) : ℂ) := by
    simp only [g, Complex.ofReal_exp, Complex.ofReal_add]
  have hNx : normalizedDensity p (x : ℂ) * terminalGaussian p (x : ℂ) =
      g (x : ℂ) * (averageDensity p (Real.exp (x + terminalMean p)) : ℂ) := by
    rw [normalizedDensity_from_strikeDensity, Complex.ofReal_div, Complex.ofReal_mul,
      hgx, ← terminalGaussian_ofReal, div_mul_cancel₀ _ (terminalGaussian_ne_zero p _)]
  have hHx : H (x : ℂ) = ((p.discount * averageDensity p (Real.exp (x + terminalMean p)) : ℝ) : ℂ) := by
    change iteratedDeriv 2 F (g (x : ℂ)) = _
    rw [hgx, hx, hcurv _ hxpos]
  change normalizedDensity p (x : ℂ) *
    ((p.discount : ℂ) * terminalGaussian p (x : ℂ)) = g (x : ℂ) * H (x : ℂ)
  calc
    _ = (p.discount : ℂ) * (normalizedDensity p (x : ℂ) * terminalGaussian p (x : ℂ)) := by ring
    _ = _ := by rw [hNx, hHx, Complex.ofReal_mul]; ring

private theorem exp_shift_isDA (m : ℝ) (z : ℂ)
    (hg : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w + m)) z) :
    IsDA ℂ (ofFunction _ hg.meromorphicAt) := by
  apply IsDA.of_deriv_eq_mul (IsDA.algebraMap (L := MeromorphicGerm z) (1 : ℂ))
  rw [map_one, one_mul, diff_ofFunction]
  apply ofFunction_eq_iff.mpr
  filter_upwards [] with w
  simp

private theorem ofFunction_ne_zero {z : ℂ} {f : ℂ → ℂ}
    (hf : MeromorphicAt f z) (hn : ∀ w, f w ≠ 0) : ofFunction f hf ≠ 0 := by
  intro he
  change ofFunction f hf = ofFunction (fun _ => 0) (MeromorphicAt.const 0 z) at he
  obtain ⟨w, hw⟩ := (ofFunction_eq_iff.mp he).exists
  exact hn w hw

private theorem ofFunction_mul {z : ℂ} {f g : ℂ → ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) :
    ofFunction f hf * ofFunction g hg = ofFunction (f * g) (hf.mul hg) := rfl

/-- A price ODE implies differential algebraicity of the normalized density
at the corresponding centered log strike. -/
theorem normalizedDensity_isDA_of_priceODE {n : ℕ} (p : Parameters n)
    {f : ℝ → ℝ} {F : ℂ → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (t : ℝ) (hK : Real.exp (t + terminalMean p) ∈ I)
    (hF : AnalyticAt ℂ F (Real.exp (t + terminalMean p) : ℂ))
    (hlocal : (fun x : ℝ => F (x : ℂ)) =ᶠ[𝓝 (Real.exp (t + terminalMean p))] fun x => (f x : ℂ))
    (hODE : HasODEOn f I)
    (hcurv : ∀ x > 0, deriv (deriv f) x = p.discount * averageDensity p x) :
    IsDA ℂ (ofFunction (normalizedDensity p) (analyticAt_normalizedDensity p t).meromorphicAt) := by
  let z : ℂ := t
  let g (w : ℂ) := Complex.exp (w + terminalMean p)
  let H := iteratedDeriv 2 F ∘ g
  let D : ℂ → ℂ := (fun _ => (p.discount : ℂ)) * terminalGaussian p
  have hg : AnalyticAt ℂ g z := by fun_prop
  have hγ := (differentiable_terminalGaussian p).analyticAt z
  have hD : AnalyticAt ℂ D z := analyticAt_const.mul hγ
  have hN := analyticAt_normalizedDensity p z
  obtain ⟨hH, hHda⟩ : ∃ hH : MeromorphicAt H z, IsDA ℂ (ofFunction H hH) :=
    isDA_priceCurvature_exp hI t (terminalMean p) hK hF hlocal hODE
  have hgda := exp_shift_isDA (terminalMean p) z hg
  have hDda : IsDA ℂ (ofFunction D hD.meromorphicAt) := by
    have hc : IsDA ℂ (ofFunction (fun _ => (p.discount : ℂ)) (MeromorphicAt.const _ z)) :=
      IsDA.algebraMap (L := MeromorphicGerm z) (p.discount : ℂ)
    simpa only [D, ofFunction_mul] using hc.mul (gaussian_isDA p z)
  have hDne := ofFunction_ne_zero hD.meromorphicAt (fun w =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr p.positiveDiscount.ne') (terminalGaussian_ne_zero p w))
  have heq : ofFunction (normalizedDensity p) hN.meromorphicAt * ofFunction D hD.meromorphicAt =
      ofFunction g hg.meromorphicAt * ofFunction H hH := by
    rw [ofFunction_mul, ofFunction_mul, ofFunction_eq_iff]
    exact eventually_normalizedDensity_mul p hF hlocal hcurv hg.meromorphicAt hD.meromorphicAt hH
  exact ((eq_div_iff hDne).mpr heq).symm ▸ (hgda.mul hHda).div hDda

end AsianOption
