/-
The differential-polynomial evaluator adapts AmericanPut/Boundary.lean from
Alex Reddel, Anthony Sukkar, and Zachariah Shublaq's American put project.
Source revision 3fe4ef4f0ac3061a2a77cc2017bfff03df907c5a, under Apache-2.0.
The adaptation uses strike and the discrete Asian price. See THIRD_PARTY.md.
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.MvPolynomial.Eval

open MeasureTheory Set
open scoped BigOperators

namespace AsianOption

/-- A grid of `n+2` future dates and the fixed Black–Scholes inputs.
The drift is the log-price drift under the pricing measure. -/
structure Parameters (n : ℕ) where
  times : Fin (n + 2) → ℝ
  positiveTimes : ∀ i, 0 < times i
  increasingTimes : StrictMono times
  weights : Fin (n + 2) → ℝ
  positiveWeights : ∀ i, 0 < weights i
  spot : ℝ
  positiveSpot : 0 < spot
  volatility : ℝ
  positiveVolatility : 0 < volatility
  logDrift : ℝ
  discount : ℝ
  positiveDiscount : 0 < discount

noncomputable def gap {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) : ℝ :=
  p.times i - if h : i.val = 0 then 0 else
    p.times ⟨i.val - 1, by omega⟩

theorem gap_pos {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) : 0 < gap p i := by
  unfold gap
  split
  · simpa using p.positiveTimes i
  · apply sub_pos.mpr
    apply p.increasingTimes
    change i.val - 1 < i.val
    omega

/-- Independent log-price increments on the sampling grid. -/
noncomputable def incrementLaw {n : ℕ} (p : Parameters n) :
    Measure (Fin (n + 2) → ℝ) :=
  Measure.pi fun i => ProbabilityTheory.gaussianReal (p.logDrift * gap p i)
    ⟨p.volatility ^ 2 * gap p i, mul_nonneg (sq_nonneg _) (gap_pos p i).le⟩

noncomputable def average {n : ℕ} (p : Parameters n) (z : Fin (n + 2) → ℝ) : ℝ :=
  ∑ i, p.weights i * p.spot * Real.exp (∑ j with j ≤ i, z j)

noncomputable def call {n : ℕ} (p : Parameters n) (K : ℝ) : ℝ :=
  p.discount * ∫ z, max (average p z - K) 0 ∂(incrementLaw p)

noncomputable def put {n : ℕ} (p : Parameters n) (K : ℝ) : ℝ :=
  p.discount * ∫ z, max (K - average p z) 0 ∂(incrementLaw p)

/-- The polynomial notation follows Reddel–Sukkar–Shublaq's
AmericanPut.Boundary file. Slot zero is strike, and slot one is the price. -/
noncomputable def evalODE {q : ℕ} (R : MvPolynomial (Fin (q + 2)) ℂ)
    (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  R.eval (Fin.cases (x : ℂ) fun i : Fin (q + 1) => Complex.ofReal (iteratedDeriv i.val f x))

def HasODEOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ (q : ℕ) (R : MvPolynomial (Fin (q + 2)) ℂ),
    R ≠ 0 ∧ EqOn (evalODE R f) 0 I

/-- The full strike theorem for the actual discounted expectations. -/
def DiscreteAsianTheorem : Prop :=
  ∀ (n : ℕ) (p : Parameters n) (I : Set ℝ), IsOpen I → I.Nonempty → I ⊆ Ioi 0 →
    ¬ HasODEOn (call p) I ∧ ¬ HasODEOn (put p) I

end AsianOption
