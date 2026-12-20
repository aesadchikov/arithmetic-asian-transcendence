import AsianOption.DensityODE
import AsianOption.FiniteTailProjection
import AsianOption.TailDerivative
import AsianOption.MailletAlgebra

open Filter
open scoped NNReal PowerSeries Topology

namespace AsianOption

/-- Enough analytic approximation to determine the ODE coefficient of
any given order in the series at the slowest rate. -/
def HasDensityTailApproximation {n : ℕ} (p : Parameters n) (m : ℕ) : Prop :=
  let κ := Real.toNNReal (slowRate p)
  ∃ (F : FiniteTail) (cutoff : ℝ) (bound : ℝ → ℝ),
    FiniteTailDegreeBound κ F ∧
    (∀ d ≤ m, PowerSeries.coeff d (finiteSlowPart κ F) = PowerSeries.coeff d (slowSeries p)) ∧
    slowRate p * m < cutoff ∧ Tendsto bound atTop (𝓝 0) ∧
    (∀ᶠ t : ℝ in atTop, ∀ w ∈ Metric.sphere (t : ℂ) 1,
      ‖normalizedDensity p w - finiteTailEval w F‖ * Real.exp (cutoff * t) ≤ bound t)

private theorem coeff_iterate_euler_congr (r : ℝ) {F G : PowerSeries ℂ} {d : ℕ}
    (h : PowerSeries.coeff d F = PowerSeries.coeff d G) (j : ℕ) :
    PowerSeries.coeff d ((euler r)^[j] F) = PowerSeries.coeff d ((euler r)^[j] G) := by
  induction j with
  | zero => exact h
  | succ j ih => simp only [Function.iterate_succ_apply', coeff_euler, ih]

open MvPolynomial in
/-- Each slow Euler coefficient vanishes whenever the corresponding finite
tail approximation exists and the density satisfies the asserted ODE. -/
theorem slowSeries_ode_coeff_eq_zero {n : ℕ} (p : Parameters n) {ι : Type*}
    (P : MvPolynomial ι ℂ) (order : ι → ℕ)
    (hODE : ∀ z, P.eval (fun i => iteratedDeriv (order i) (normalizedDensity p) z) = 0)
    {m : ℕ} (happrox : HasDensityTailApproximation p m) :
    PowerSeries.coeff m (P.aeval (fun i => (euler (slowRate p))^[order i] (slowSeries p))) = 0 := by
  let κ := Real.toNNReal (slowRate p)
  have hc : (κ : ℝ) = slowRate p := Real.coe_toNNReal _ (slowRate_pos p).le
  have hκ : 0 < κ := NNReal.coe_pos.mp (by rw [hc]; exact slowRate_pos p)
  obtain ⟨F, cutoff, bound, hF, hslow, hcut, hbound, hcircle⟩ := happrox
  have hcut0 : 0 < cutoff := (mul_nonneg (slowRate_pos p).le (Nat.cast_nonneg _)).trans_lt hcut
  let f (i : ι) (t : ℝ) := iteratedDeriv (order i) (normalizedDensity p) (t : ℂ)
  let G (i : ι) := finiteTailDeriv^[order i] F
  have hG (i : ι) : FiniteTailDegreeBound κ (G i) := finiteTailDegreeBound_iterate_deriv hF _
  have hd : Differentiable ℂ (fun z => finiteTailEval z F) :=
    fun z => (hasDerivAt_finiteTailEval F z).differentiableAt
  have hdiff : Differentiable ℂ (fun z => normalizedDensity p z - finiteTailEval z F) :=
    (differentiable_normalizedDensity p).sub hd
  have he (i : ι) :
      Tendsto (fun t : ℝ => (f i t - finiteTailEval (t : ℂ) (G i)) *
        (Real.exp (cutoff * t) : ℂ)) atTop (𝓝 0) := by
    refine (tendsto_exp_mul_iteratedDeriv_of_circle_bound hdiff hbound hcircle (order i)).congr' ?_
    filter_upwards with t
    change iteratedDeriv (order i) (normalizedDensity p - fun z => finiteTailEval z F)
      (t : ℂ) * (Real.exp (cutoff * t) : ℂ) = _
    rw [iteratedDeriv_sub ((differentiable_normalizedDensity p).analyticAt _).contDiffAt
      (hd.analyticAt _).contDiffAt, iteratedDeriv_finiteTailEval]
  choose b hb using fun i : ι => tendsto_finiteTailEval hκ (hG i)
  have hf (i : ι) : Tendsto (f i) atTop (𝓝 (b i)) := by
    have hx : Tendsto (fun t : ℝ => (Real.exp (-(cutoff * t)) : ℂ)) atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hcut0))
    have hdiff0 : Tendsto (fun t : ℝ => f i t - finiteTailEval (t : ℂ) (G i)) atTop (𝓝 0) := by
      have hh := (he i).mul hx
      simp only [zero_mul] at hh
      refine hh.congr' ?_
      filter_upwards with t
      rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, mul_one]
    simpa only [zero_add, sub_add_cancel] using hdiff0.add (hb i)
  have hm : ((κ * (m : ℝ≥0) : ℝ≥0) : ℝ) < cutoff := by simpa only [NNReal.coe_mul,
    NNReal.coe_natCast, hc] using hcut
  have hz := finiteTail_ode_coeff_eq_zero P G hf hb he (Eventually.of_forall fun t => hODE t) hm
  have hs : PowerSeries.coeff m (P.aeval (fun i => finiteSlowPart κ (G i))) = 0 := by
    rw [← finiteSlowPart_aeval hG, coeff_finiteSlowPart, hz, Polynomial.coeff_zero]
  have hmatch (i : ι) (d : ℕ) (hd : d < m + 1) :
      PowerSeries.coeff d (finiteSlowPart κ (G i)) =
        PowerSeries.coeff d ((euler (slowRate p))^[order i] (slowSeries p)) := by
    rw [finiteSlowPart_iterate_deriv hκ hF, hc]
    exact coeff_iterate_euler_congr _ (hslow d (Nat.le_of_lt_succ hd)) _
  exact (coeff_aeval_congr_below P hmatch m (Nat.lt_succ_self m)).symm.trans hs

/-- A complete family of finite tail approximations implies the desired
price theorem. The remaining analytic input is stated in
`HasDensityTailApproximation`. -/
theorem discreteAsian_of_finiteTailApproximation
    (happrox : ∀ (n : ℕ) (p : Parameters n) (m : ℕ), HasDensityTailApproximation p m) :
    DiscreteAsianTheorem := by
  intro n p I hI hne hpos
  have h : ¬ (HasODEOn (call p) I ∨ HasODEOn (put p) I) := by
    intro hODE
    obtain ⟨q, P, hP, hrel⟩ := normalizedDensity_relation_of_priceODE p hI hne hpos hODE
    let Q := MvPolynomial.rename (Fin.castSucc : Fin q → Fin (q + 1)) P
    have hQ : Q ≠ 0 := by
      intro h
      apply hP
      apply MvPolynomial.rename_injective _ (Fin.castSucc_injective q)
      simpa only [map_zero, Q] using h
    have hrelQ (z : ℂ) : Q.eval (fun i => iteratedDeriv i.val (normalizedDensity p) z) = 0 := by
      rw [show Q = MvPolynomial.rename Fin.castSucc P from rfl, MvPolynomial.eval_rename]
      exact hrel z
    have hz : Q.aeval (fun j => (euler (slowRate p))^[j.val] (slowSeries p)) = 0 := by
      ext m
      simpa only [map_zero] using
        slowSeries_ode_coeff_eq_zero p Q Fin.val hrelQ (happrox n p m)
    exact slowSeries_noODE eulerMaillet p hQ hz
  exact ⟨fun hcall => h (Or.inl hcall), fun hput => h (Or.inr hput)⟩

end AsianOption
