import AsianOption.TailSubstitution
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter
open scoped BigOperators NNReal Topology

namespace AsianOption

/-- Finite polynomial-exponential sums with nonnegative decay rates.
Multiplication adds rates and multiplies their polynomial coefficients. -/
abbrev FiniteTail := AddMonoidAlgebra (Polynomial ℂ) ℝ≥0

private noncomputable def decayAt (z : ℂ) : Multiplicative ℝ≥0 →* ℂ where
  toFun r := Complex.exp (-((r.toAdd : ℝ) : ℂ) * z)
  map_one' := by simp
  map_mul' r s := by
    change Complex.exp (-(((r.toAdd + s.toAdd : ℝ≥0) : ℝ) : ℂ) * z) = _
    rw [← Complex.exp_add]
    simp only [NNReal.coe_add, Complex.ofReal_add]
    congr 1
    ring

/-- Evaluation of a finite tail at a complex centered log strike. -/
noncomputable def finiteTailEval (z : ℂ) : FiniteTail →ₐ[ℂ] ℂ where
  toRingHom := AddMonoidAlgebra.liftNCRingHom (Polynomial.evalRingHom z) (decayAt z)
    (fun _ _ => Commute.all _ _)
  commutes' c := by
    change AddMonoidAlgebra.liftNCRingHom (Polynomial.evalRingHom z) (decayAt z)
      (fun _ _ => Commute.all _ _) (AddMonoidAlgebra.single 0 (Polynomial.C c)) = c
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    simp [decayAt]

@[simp] theorem finiteTailEval_single (z : ℂ) (r : ℝ≥0) (P : Polynomial ℂ) :
    finiteTailEval z (AddMonoidAlgebra.single r P) =
      P.eval z * Complex.exp (-((r : ℝ) : ℂ) * z) := by
  exact AddMonoidAlgebra.liftNCRingHom_single _ _ (fun _ _ => Commute.all _ _) _ _

theorem finiteTailEval_eq_sum (z : ℂ) (F : FiniteTail) :
    finiteTailEval z F =
      ∑ r ∈ F.coeff.support, (F.coeff r).eval z * Complex.exp (-((r : ℝ) : ℂ) * z) := by
  calc
    _ = finiteTailEval z (F.coeff.sum AddMonoidAlgebra.single) :=
      congrArg _ (AddMonoidAlgebra.sum_coeff_single F).symm
    _ = _ := by simp only [Finsupp.sum, map_sum, finiteTailEval_single]

/-- If the evaluated sum is smaller than the cutoff exponential, all
coefficients strictly below the cutoff vanish. -/
theorem finiteTail_coeff_eq_zero {F : FiniteTail} {cutoff : ℝ}
    (h : Tendsto (fun t : ℝ => finiteTailEval (t : ℂ) F * (Real.exp (cutoff * t) : ℂ))
      atTop (𝓝 0)) {r : ℝ≥0} (hr : (r : ℝ) < cutoff) : F.coeff r = 0 := by
  by_cases hs : r ∈ F.coeff.support
  · refine finite_tail_coefficients_eq_zero F.coeff.support F.coeff (fun a : ℝ≥0 => (a : ℝ)) cutoff
      (fun _ _ _ _ he => NNReal.eq he) _ h ?_ r hs hr
    filter_upwards with t
    simp only [finiteTailEval_eq_sum, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, neg_mul]
  · exact Finsupp.notMem_support_iff.mp hs

/-- Differentiation preserves the rates and applies
`P ↦ P' - r * P` to the polynomial at rate `r`. -/
noncomputable def finiteTailDeriv (F : FiniteTail) : FiniteTail :=
  ∑ r ∈ F.coeff.support, AddMonoidAlgebra.single r
    ((F.coeff r).derivative - Polynomial.C ((r : ℝ) : ℂ) * F.coeff r)

theorem finiteTailDeriv_coeff (F : FiniteTail) (r : ℝ≥0) :
    (finiteTailDeriv F).coeff r =
      (F.coeff r).derivative - Polynomial.C ((r : ℝ) : ℂ) * F.coeff r := by
  classical
  by_cases hr : r ∈ F.coeff.support
  · simp only [finiteTailDeriv, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem r hr]
    · simp
    · intro s _ hsr
      simp [hsr.symm]
  · have h := Finsupp.notMem_support_iff.mp hr
    simp only [finiteTailDeriv, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, h,
      Polynomial.derivative_zero, mul_zero, sub_zero]
    apply Finset.sum_eq_zero
    intro s hs
    have hsr : r ≠ s := fun h => hr (h ▸ hs)
    simp [hsr]

theorem hasDerivAt_finiteTailEval (F : FiniteTail) (z : ℂ) :
    HasDerivAt (fun w => finiteTailEval w F) (finiteTailEval z (finiteTailDeriv F)) z := by
  simp only [finiteTailDeriv, map_sum, finiteTailEval_single]
  rw [show (fun w => finiteTailEval w F) = fun w =>
    ∑ r ∈ F.coeff.support, (F.coeff r).eval w * Complex.exp (-((r : ℝ) : ℂ) * w) from
      funext fun w => finiteTailEval_eq_sum w F]
  apply HasDerivAt.fun_sum
  intro r _
  have he := ((hasDerivAt_id z).const_mul (-((r : ℝ) : ℂ))).cexp
  convert ((F.coeff r).hasDerivAt z).mul he using 1
  · rfl
  · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, id_eq, mul_one]
    ring

theorem iteratedDeriv_finiteTailEval (F : FiniteTail) (j : ℕ) :
    iteratedDeriv j (fun z => finiteTailEval z F) =
      fun z => finiteTailEval z (finiteTailDeriv^[j] F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun z => (hasDerivAt_finiteTailEval _ z).deriv

/-- The ODE evaluated on finite tail truncations has zero coefficients at
every rate below the cutoff where the jet errors are exponentially small. -/
theorem finiteTail_ode_coeff_eq_zero {ι : Type*} (P : MvPolynomial ι ℂ)
    {f : ι → ℝ → ℂ} (F : ι → FiniteTail) {a b : ι → ℂ} {cutoff : ℝ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (a i)))
    (hg : ∀ i, Tendsto (fun t : ℝ => finiteTailEval (t : ℂ) (F i)) atTop (𝓝 (b i)))
    (he : ∀ i, Tendsto
      (fun t : ℝ => (f i t - finiteTailEval (t : ℂ) (F i)) * (Real.exp (cutoff * t) : ℂ))
        atTop (𝓝 0))
    (hODE : ∀ᶠ t : ℝ in atTop, P.eval (fun i => f i t) = 0)
    {r : ℝ≥0} (hr : (r : ℝ) < cutoff) : (P.aeval F).coeff r = 0 := by
  apply finiteTail_coeff_eq_zero ?_ hr
  have h := tendsto_scaled_eval_of_relation P (fun t => (Real.exp (cutoff * t) : ℂ)) hf hg he hODE
  convert h using 1
  funext t
  rw [MvPolynomial.comp_aeval_apply]
  rfl

end AsianOption
