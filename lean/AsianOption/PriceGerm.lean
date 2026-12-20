import AsianOption.PriceAnalytic
import AsianOption.GermComposition
import AsianOption.PolynomialSplit

open Filter Set AmericanPut.Analysis
open AmericanPut.DifferentialAlgebra
open scoped Topology Differential

namespace AsianOption

theorem eventually_iteratedDeriv_eq {f g : ℝ → ℂ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) : iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact hy.iteratedDeriv_eq n

theorem iteratedDeriv_ofReal_at {f : ℝ → ℝ} {t : ℝ}
    (hf : AnalyticAt ℝ f t) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ (f x : ℂ)) t = Complex.ofReal (iteratedDeriv n f t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun x : ℝ ↦ (f x : ℂ)) =ᶠ[𝓝 t]
        fun x ↦ Complex.ofReal (iteratedDeriv n f x) := by
      filter_upwards [hf.eventually_analyticAt] with x hx
      exact ih hx
    rw [heq.deriv_eq]
    have hd : DifferentiableAt ℝ (iteratedDeriv n f) t := by
      rw [iteratedDeriv_eq_iterate]
      exact (hf.iterated_deriv n).differentiableAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

/-- An ODE for a real price gives an ODE for its local holomorphic germ. -/
theorem isDA_priceGerm {f : ℝ → ℝ} {F : ℂ → ℂ} {K : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hK : K ∈ I) (hF : AnalyticAt ℂ F (K : ℂ))
    (hlocal : (fun x : ℝ => F (x : ℂ)) =ᶠ[𝓝 K] fun x => (f x : ℂ))
    (hODE : HasODEOn f I) :
    IsDA (MeromorphicGerm.rationalField (K : ℂ))
      (MeromorphicGerm.ofFunction F hF.meromorphicAt) := by
  obtain ⟨q, R, hR, hEq⟩ := hODE
  let Q := splitTime (q + 1) R
  have hQ : Q ≠ 0 := by
    simpa [Q] using (splitTime (q + 1)).injective.ne hR
  have han : AnalyticAt ℝ f K := by
    have := hF.re_ofReal
    apply this.congr
    filter_upwards [hlocal] with x hx
    simpa using congrArg Complex.re hx
  have hjets : ∀ i : Fin (q + 1),
      iteratedDeriv i.val (fun x : ℝ => F (x : ℂ)) =ᶠ[𝓝 K]
        fun x => Complex.ofReal (iteratedDeriv i.val f x) := by
    intro i
    filter_upwards [eventually_iteratedDeriv_eq hlocal i.val, han.eventually_analyticAt] with x hxe hxa
    exact hxe.trans (iteratedDeriv_ofReal_at hxa i.val)
  apply MeromorphicGerm.isDA_of_real_polynomial_relation hF hQ
  have hK' : ∀ᶠ x in 𝓝[≠] K, x ∈ I := nhdsWithin_le_nhds (hI.mem_nhds hK)
  have hJ := (eventually_all.mpr hjets).filter_mono (show 𝓝[≠] K ≤ 𝓝 K from nhdsWithin_le_nhds)
  filter_upwards [hK', hJ] with x hx hxe
  rw [show Q.eval₂ (Polynomial.evalRingHom (x : ℂ)) _ =
      R.eval (Fin.cons (x : ℂ) (fun i => Complex.ofReal (iteratedDeriv i.val f x))) by
    dsimp only [Q]
    rw [eval_splitTime]
    have hv : (fun i : Fin (q + 1) => iteratedDeriv i.val (fun y : ℝ => F (y : ℂ)) x) =
        (fun i => Complex.ofReal (iteratedDeriv i.val f x)) := funext hxe
    rw [hv]]
  exact hEq hx

end AsianOption
