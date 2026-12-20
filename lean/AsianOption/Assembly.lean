import AsianOption.TailAlgebra
import AsianOption.Model
import AsianOption.Maillet

namespace AsianOption

/-- Section 3's leading coefficient on the slowest ray for a
Black–Scholes grid. The last two fixing dates determine the variance. -/
noncomputable def slowRate {n : ℕ} (p : Parameters n) : ℝ :=
  1 - p.times ⟨n, by omega⟩ / p.times ⟨n + 1, by omega⟩

noncomputable def halfGapVariance {n : ℕ} (p : Parameters n) : ℝ :=
  p.volatility ^ 2 * p.times ⟨n, by omega⟩ * slowRate p / 2

theorem slowRate_pos {n : ℕ} (p : Parameters n) : 0 < slowRate p := by
  have h : p.times ⟨n, by omega⟩ < p.times ⟨n + 1, by omega⟩ :=
    p.increasingTimes (show (⟨n, by omega⟩ : Fin (n + 2)) < ⟨n + 1, by omega⟩ by
      exact Nat.lt_succ_self n)
  exact sub_pos.mpr ((div_lt_one (p.positiveTimes _)).mpr h)

theorem halfGapVariance_pos {n : ℕ} (p : Parameters n) :
    0 < halfGapVariance p := by
  have ht := p.positiveTimes ⟨n, by omega⟩
  have hv := p.positiveVolatility
  have hr := slowRate_pos p
  unfold halfGapVariance
  positivity

/-- The expected gap between the last two weighted log prices. -/
noncomputable def meanGap {n : ℕ} (p : Parameters n) : ℝ :=
  Real.log (p.weights ⟨n + 1, by omega⟩) - Real.log (p.weights ⟨n, by omega⟩) +
    p.logDrift * (p.times ⟨n + 1, by omega⟩ - p.times ⟨n, by omega⟩)

noncomputable def terminalVariance {n : ℕ} (p : Parameters n) : ℝ :=
  p.volatility ^ 2 * p.times ⟨n + 1, by omega⟩

theorem terminalVariance_pos {n : ℕ} (p : Parameters n) : 0 < terminalVariance p :=
  mul_pos (pow_pos p.positiveVolatility 2) (p.positiveTimes _)

/-- The linear exponent in the extracted coefficient. -/
noncomputable def linearExponent {n : ℕ} (p : Parameters n) : ℝ :=
  -meanGap p - Real.log (terminalVariance p)

/-- The coefficient formula for the slowest rate follows by inserting the
conditional Gaussian moment into the leading term of the expansion. -/
theorem gaussianTerm_eq_gapMoment {n : ℕ} (p : Parameters n) (j : ℕ) :
    gaussianTerm (linearExponent p) (halfGapVariance p) j =
      ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal (meanGap p)
        (NNReal.mk (2 * halfGapVariance p) (mul_nonneg (by norm_num) (halfGapVariance_pos p).le)))
          (-(j : ℝ)) / ((terminalVariance p)^j * (j.factorial : ℝ)) := by
  rw [ProbabilityTheory.mgf_id_gaussianReal]
  unfold gaussianTerm linearExponent
  rw [show (-meanGap p - Real.log (terminalVariance p)) * (j : ℝ) +
    halfGapVariance p * (j : ℝ)^2 =
       (meanGap p * (-(j : ℝ)) + (2 * halfGapVariance p) * (-(j : ℝ))^2 / 2) +
         (-(Real.log (terminalVariance p) * (j : ℝ))) by ring]
  rw [Real.exp_add, Real.exp_neg, mul_comm (Real.log (terminalVariance p)) (j : ℝ),
    ← Real.log_pow, Real.exp_log (pow_pos (terminalVariance_pos p) _)]
  simp only [div_eq_mul_inv, mul_inv_rev, NNReal.coe_mk]
  ring

noncomputable def slowSeries {n : ℕ} (p : Parameters n) : PowerSeries ℂ :=
  PowerSeries.mk fun j => (gaussianTerm (linearExponent p) (halfGapVariance p) j : ℂ)

theorem slowSeries_noODE (maillet : EulerMaillet) {n : ℕ}
    (p : Parameters n) {q : ℕ} {R : MvPolynomial (Fin (q + 1)) ℂ} (hR : R ≠ 0) :
    R.aeval (fun j => (euler (slowRate p))^[j.val] (slowSeries p)) ≠ 0 :=
  no_euler_ode_of_gaussian maillet (slowRate_pos p).ne'
    (halfGapVariance_pos p) (fun _ => le_rfl) hR

/-- Remaining analytic obligation. A price ODE produces a nonzero
Euler ODE for the explicit slow series. This includes the price-to-density
closure, the strip estimates, and the extraction from mixed rates. -/
def PriceODEExtraction : Prop :=
  ∀ (n : ℕ) (p : Parameters n) (I : Set ℝ), IsOpen I → I.Nonempty →
    I ⊆ Set.Ioi 0 → (HasODEOn (call p) I ∨ HasODEOn (put p) I) →
    ∃ (q : ℕ) (R : MvPolynomial (Fin (q + 1)) ℂ), R ≠ 0 ∧
      R.aeval (fun j => (euler (slowRate p))^[j.val] (slowSeries p)) = 0

/-- Assembly with both remaining dependencies explicit in the theorem type. -/
theorem discreteAsian_of_maillet_of_extraction
    (maillet : EulerMaillet) (extraction : PriceODEExtraction) :
    DiscreteAsianTheorem := by
  intro n p I hI hne hpos
  have h : ¬ (HasODEOn (call p) I ∨ HasODEOn (put p) I) := by
    intro hODE
    obtain ⟨q, R, hR, hEq⟩ := extraction n p I hI hne hpos hODE
    exact slowSeries_noODE maillet p hR hEq
  exact ⟨fun hc => h (Or.inl hc), fun hp => h (Or.inr hp)⟩


/-- Analytic input upstream of the Hahn-series coefficient extraction.
A price ODE supplies the reversed polynomial and the tail series of its jets. -/
def PriceODETailIdentity : Prop :=
  ∀ (n : ℕ) (p : Parameters n) (I : Set ℝ), IsOpen I → I.Nonempty →
    I ⊆ Set.Ioi 0 → (HasODEOn (call p) I ∨ HasODEOn (put p) I) →
    ∃ (q : ℕ) (R : MvPolynomial (Fin (q + 2)) ℂ)
      (jets : Fin (q + 1) → TailSeries), R ≠ 0 ∧
        (∀ j, zeroSlack (jets j) = (euler (slowRate p))^[j.val] (slowSeries p)) ∧
        paddedEvaluation (reverseODE R) jets = 0

theorem priceODEExtraction_of_tailIdentity (h : PriceODETailIdentity) :
    PriceODEExtraction := by
  intro n p I hI hne hpos hODE
  obtain ⟨q, R, jets, hR, hJets, hz⟩ := h n p I hI hne hpos hODE
  exact ⟨q, (reverseODE R).coeff 0, reverseODE_coeff_zero_ne hR, extract_euler_ode hJets hz⟩

theorem discreteAsian_of_maillet_of_tailIdentity
    (maillet : EulerMaillet) (tailIdentity : PriceODETailIdentity) :
    DiscreteAsianTheorem :=
  discreteAsian_of_maillet_of_extraction maillet
    (priceODEExtraction_of_tailIdentity tailIdentity)


/-- The Gevrey bound is proved in `Maillet.lean`. The remaining input is
the analytic passage from a price ODE to the tail identity. -/
theorem discreteAsian_of_tailIdentity (tailIdentity : PriceODETailIdentity) :
    DiscreteAsianTheorem :=
  discreteAsian_of_maillet_of_tailIdentity eulerMaillet tailIdentity

end AsianOption
