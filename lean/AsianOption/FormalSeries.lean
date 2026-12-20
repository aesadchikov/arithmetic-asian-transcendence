import AsianOption.Growth
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval

open scoped PowerSeries

namespace AsianOption

/-- The diagonal action of minus the slowest rate times the Euler derivation. -/
noncomputable def euler (rate : ℝ) (S : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.C (-(rate : ℂ)) * (PowerSeries.X * PowerSeries.derivative ℂ S)

theorem coeff_euler (rate : ℝ) (S : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (euler rate S) =
      (-(rate : ℂ) * n) * PowerSeries.coeff n S := by
  cases n with
  | zero => simp [euler]
  | succ n =>
    rw [euler, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative]
    push_cast
    ring

theorem coeff_iterate_euler (rate : ℝ) (S : ℂ⟦X⟧) (j n : ℕ) :
    PowerSeries.coeff n ((euler rate)^[j] S) =
      (-(rate : ℂ) * n)^j * PowerSeries.coeff n S := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_euler, ih, pow_succ']
    ring

/-- The Euler-operator form of Maillet's theorem used by the paper.
This proposition is an explicit dependency of the conditional result below. -/
def EulerMaillet : Prop :=
  ∀ (rate : ℝ) (u : ℕ → ℝ) (q : ℕ) (R : MvPolynomial (Fin (q + 1)) ℂ),
    rate ≠ 0 → R ≠ 0 →
    R.aeval (fun j => (euler rate)^[j.val]
      (PowerSeries.mk fun n => (u n : ℂ))) = 0 →
    HasGevreyBound u

theorem no_euler_ode_of_gaussian (maillet : EulerMaillet)
    {rate a c : ℝ} (hr : rate ≠ 0) (hc : 0 < c)
    {u : ℕ → ℝ} (hu : ∀ n, gaussianTerm a c n ≤ u n)
    {q : ℕ} {R : MvPolynomial (Fin (q + 1)) ℂ} (hR : R ≠ 0) :
    R.aeval (fun j => (euler rate)^[j.val]
      (PowerSeries.mk fun n => (u n : ℂ))) ≠ 0 := by
  intro h
  exact noGevreyBound_of_gaussian hc hu (maillet rate u q R hr hR h)

end AsianOption
