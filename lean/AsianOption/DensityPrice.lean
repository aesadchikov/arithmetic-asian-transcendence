import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open MeasureTheory

namespace AsianOption

/-- Discounted put written in terms of a density on the positive half-line. -/
noncomputable def densityPut (f : ℝ → ℝ) (b K : ℝ) : ℝ :=
  b * (K * (∫ x in (0 : ℝ)..K, f x) - ∫ x in (0 : ℝ)..K, x * f x)

/-- Discounted call from put–call parity, where `m` is the mean of the average. -/
noncomputable def densityCall (f : ℝ → ℝ) (b m K : ℝ) : ℝ :=
  densityPut f b K + b * (m - K)

theorem hasDerivAt_densityPut {f : ℝ → ℝ} (hf : Continuous f) (b K : ℝ) :
    HasDerivAt (densityPut f b) (b * ∫ x in (0 : ℝ)..K, f x) K := by
  have hxf : Continuous (fun x : ℝ => x * f x) := continuous_id.mul hf
  have h₀ := (hf.integral_hasStrictDerivAt 0 K).hasDerivAt
  have h₁ := (hxf.integral_hasStrictDerivAt 0 K).hasDerivAt
  convert (((hasDerivAt_id K).mul h₀).sub h₁).const_mul b using 1
  all_goals try funext y
  all_goals simp only [densityPut, Pi.sub_apply, Pi.mul_apply, id_eq] <;> ring

theorem hasDerivAt_densityCall {f : ℝ → ℝ} (hf : Continuous f) (b m K : ℝ) :
    HasDerivAt (densityCall f b m) (b * (∫ x in (0 : ℝ)..K, f x) - b) K := by
  convert (hasDerivAt_densityPut hf b K).add
    (((hasDerivAt_const K m).sub (hasDerivAt_id K)).const_mul b) using 1
  all_goals try funext y
  all_goals (try simp only [densityCall, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]) <;> ring

theorem densityPut_secondDeriv {f : ℝ → ℝ} (hf : Continuous f) (b K : ℝ) :
    deriv (deriv (densityPut f b)) K = b * f K := by
  have h₀ := (hf.integral_hasStrictDerivAt 0 K).hasDerivAt
  rw [show deriv (densityPut f b) = (fun x => b * ∫ t in (0 : ℝ)..x, f t) from
    funext fun x => (hasDerivAt_densityPut hf b x).deriv]
  exact (h₀.const_mul b).deriv

theorem densityCall_secondDeriv {f : ℝ → ℝ} (hf : Continuous f) (b m K : ℝ) :
    deriv (deriv (densityCall f b m)) K = b * f K := by
  have h₀ := (hf.integral_hasStrictDerivAt 0 K).hasDerivAt
  rw [show deriv (densityCall f b m) =
      (fun x => b * (∫ t in (0 : ℝ)..x, f t) - b) from
    funext fun x => (hasDerivAt_densityCall hf b m x).deriv]
  exact ((h₀.const_mul b).sub_const b).deriv

end AsianOption
