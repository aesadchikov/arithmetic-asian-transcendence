import AsianOption.DensityGerm
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial

open Filter Set AmericanPut.Analysis
open AmericanPut.DifferentialAlgebra
open scoped Topology

namespace AsianOption

open MeromorphicGerm

private theorem entire_relation_of_isDA {f : ℂ → ℂ} {z : ℂ}
    (hf : Differentiable ℂ f) (h : IsDA ℂ (ofFunction f (hf.analyticAt z).meromorphicAt)) :
    ∃ (m : ℕ) (R : MvPolynomial (Fin m) ℂ), R ≠ 0 ∧
      ∀ w : ℂ, R.eval (fun i => iteratedDeriv i.val f w) = 0 := by
  obtain ⟨m, R, hR, he⟩ := h
  let v (i : Fin m) := iteratedDeriv i.val f
  let W (w : ℂ) := R.eval (fun i => v i w)
  have han (i : Fin m) (w : ℂ) : AnalyticAt ℂ (v i) w := by
    simpa only [v, iteratedDeriv_eq_iterate] using (hf.analyticAt w).iterated_deriv i.val
  have hW : AnalyticOnNhd ℂ W univ := by
    intro w _
    exact AnalyticAt.aeval_mvPolynomial (fun i => han i w) R
  let incl : MeromorphicGerm z →+* Germ (𝓝[≠] z) ℂ :=
    { toFun := Subtype.val
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let coe := Germ.coeRingHom (R := ℂ) (𝓝[≠] z)
  let c : ℂ →+* (ℂ → ℂ) := Pi.constRingHom ℂ ℂ
  have hc : incl.comp (algebraMap ℂ (MeromorphicGerm z)) = coe.comp c := by
    ext a
    rfl
  have hv (i : Fin m) : incl (jet (ofFunction f (hf.analyticAt z).meromorphicAt) i.val) =
      coe (v i) := by
    rw [jet_ofFunction]
    rfl
  have hpoint : R.eval₂ c v = W := by
    funext w
    change Pi.evalRingHom (fun _ : ℂ => ℂ) w (R.eval₂ c v) = _
    rw [MvPolynomial.hom_eval₂]
    rfl
  have he' := congrArg incl he
  rw [map_zero, MvPolynomial.hom_eval₂, hc] at he'
  simp only [hv, ← MvPolynomial.hom_eval₂ R c coe v, hpoint] at he'
  have hzero : W =ᶠ[𝓝[≠] z] (fun _ => 0) := Germ.coe_eq.mp he'
  have hall := hW.eq_of_frequently_eq analyticOnNhd_const hzero.frequently
  exact ⟨m, R, hR, congrFun hall⟩

/-- An ODE for either actual option price on a nonempty interval of positive
strikes gives a nonzero autonomous ODE for the entire normalized density. -/
theorem normalizedDensity_relation_of_priceODE {n : ℕ} (p : Parameters n) {I : Set ℝ}
    (hI : IsOpen I) (hne : I.Nonempty) (hpos : I ⊆ Ioi 0)
    (hODE : HasODEOn (call p) I ∨ HasODEOn (put p) I) :
    ∃ (m : ℕ) (R : MvPolynomial (Fin m) ℂ), R ≠ 0 ∧
      ∀ w : ℂ, R.eval (fun i => iteratedDeriv i.val (normalizedDensity p) w) = 0 := by
  obtain ⟨K, hKI⟩ := hne
  have hK : 0 < K := hpos hKI
  let t := Real.log K - terminalMean p
  have ht : Real.exp (t + terminalMean p) = K := by
    rw [show t + terminalMean p = Real.log K from sub_add_cancel _ _, Real.exp_log hK]
  obtain ⟨C, P, hC, hP, hClocal, hPlocal⟩ := holomorphic_price_extensions p hK
  have transport {f : ℝ → ℝ} {F : ℂ → ℂ} (ha : AnalyticAt ℂ F (K : ℂ))
      (hl : (fun x : ℝ => F (x : ℂ)) =ᶠ[𝓝 K] fun x => (f x : ℂ))
      (ho : HasODEOn f I)
      (hc : ∀ x > 0, deriv (deriv f) x = p.discount * averageDensity p x) :=
    normalizedDensity_isDA_of_priceODE p hI t (ht.symm ▸ hKI)
      (ht.symm ▸ ha) (ht.symm ▸ hl) ho hc
  apply entire_relation_of_isDA (z := (t : ℂ)) (differentiable_normalizedDensity p)
  rcases hODE with hc | hp
  · exact transport hC hClocal hc (fun _ hy => (price_secondDeriv p hy).1)
  · exact transport hP hPlocal hp (fun _ hy => (price_secondDeriv p hy).2)

end AsianOption
