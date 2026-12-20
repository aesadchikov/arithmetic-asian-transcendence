import AmericanPut.Analysis.MeromorphicGerm
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Set Metric
open scoped BigOperators
open AmericanPut.Analysis.MeromorphicGerm

namespace AsianOption

/-- The factor left by the log-ratio shift of the conditional Gaussian. -/
noncomputable def tailFactor (u : ℝ) (B z : ℂ) : ℂ :=
  Complex.exp (B * Complex.log (1 + z) - Complex.log (1 + z)^2 / (2 * (u : ℂ)))

noncomputable def tailTaylorCoeff (u : ℝ) (B : ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j (tailFactor u B) 0 / (j.factorial : ℂ)

theorem analyticAt_tailFactor (u : ℝ) (B : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (tailFactor u B) z := by
  have hlog : AnalyticAt ℂ (fun w : ℂ => Complex.log (1 + w)) z :=
    (analyticAt_const.fun_add analyticAt_id).clog (Complex.mem_slitPlane_of_norm_lt_one hz)
  exact ((analyticAt_const.fun_mul hlog).fun_sub (hlog.fun_pow 2).div_const).cexp

/-- Radius proportional to the reciprocal of the linear log coefficient. -/
noncomputable def tailTaylorRadius (B : ℂ) : ℝ := 1 / (8 * (1 + ‖B‖))

private theorem tailTaylorRadius_pos (B : ℂ) : 0 < tailTaylorRadius B := by
  unfold tailTaylorRadius
  positivity

private theorem tailTaylorRadius_le (B : ℂ) : tailTaylorRadius B ≤ 1 / 8 := by
  unfold tailTaylorRadius
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [norm_nonneg B]

private theorem norm_tailFactor_le {u : ℝ} (hu : 0 < u) (B : ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ 2 * tailTaylorRadius B) :
    ‖tailFactor u B z‖ ≤ Real.exp (1 + 1 / (2 * u)) := by
  have hz' : ‖z‖ ≤ 1 / 2 := by linarith [tailTaylorRadius_le B]
  let L := Complex.log (1 + z)
  have hL : ‖L‖ ≤ 2 * ‖z‖ :=
    (Complex.norm_log_one_add_half_le_self hz').trans (by linarith [norm_nonneg z])
  have hL1 : ‖L‖ ≤ 1 := by linarith
  have hBr : ‖B‖ * (4 * tailTaylorRadius B) ≤ 1 := by
    have hden : 0 < 8 * (1 + ‖B‖) := by positivity
    calc
      _ = (4 * ‖B‖) / (8 * (1 + ‖B‖)) := by unfold tailTaylorRadius; ring
      _ ≤ 1 := (div_le_one hden).mpr (by linarith [norm_nonneg B])
  have hBL : ‖B‖ * ‖L‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show ‖L‖ ≤ 4 * tailTaylorRadius B by linarith)
      (norm_nonneg B)).trans hBr
  have hsq : ‖L‖^2 ≤ 1 := by nlinarith [norm_nonneg L]
  rw [tailFactor, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  change (B * L - L^2 / (2 * (u : ℂ))).re ≤ _
  refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hu.le]
  exact add_le_add hBL (div_le_div_of_nonneg_right hsq (by positivity))

private theorem norm_iteratedDeriv_tailFactor_le {u : ℝ} (hu : 0 < u) (B : ℂ)
    {x : ℝ} (hx : x ∈ Icc 0 (tailTaylorRadius B)) (j : ℕ) :
    ‖iteratedDeriv j (tailFactor u B) (x : ℂ)‖ ≤
      (j.factorial : ℝ) * Real.exp (1 + 1 / (2 * u)) / (tailTaylorRadius B)^j := by
  let r := tailTaylorRadius B
  have hr : 0 < r := tailTaylorRadius_pos B
  have hball (z : ℂ) (hz : z ∈ closedBall (x : ℂ) r) : ‖z‖ ≤ 2 * r := by
    have hn : ‖z - (x : ℂ)‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    calc
      ‖z‖ = ‖z - (x : ℂ) + (x : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * r := by
        rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
        linarith [hx.2]
  have hd : DifferentiableOn ℂ (tailFactor u B) (closure (ball (x : ℂ) r)) := by
    intro z hz
    apply (analyticAt_tailFactor u B ?_).differentiableAt.differentiableWithinAt
    have hh := hball z (closure_ball_subset_closedBall hz)
    linarith [tailTaylorRadius_le B]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hd.diffContOnCl
    (fun z hz => norm_tailFactor_le hu B (hball z (sphere_subset_closedBall hz)))

/-- Cauchy's bound for the Taylor coefficients with the scaled radius. -/
theorem norm_tailTaylorCoeff_le {u : ℝ} (hu : 0 < u) (B : ℂ) (j : ℕ) :
    ‖tailTaylorCoeff u B j‖ ≤ Real.exp (1 + 1 / (2 * u)) / (tailTaylorRadius B)^j := by
  have hj : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h := norm_iteratedDeriv_tailFactor_le hu B (x := 0)
    ⟨le_rfl, (tailTaylorRadius_pos B).le⟩ j
  rw [tailTaylorCoeff, norm_div]
  have hnorm : ‖(j.factorial : ℂ)‖ = (j.factorial : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg hj.le]
  rw [hnorm, div_le_iff₀ hj]
  rw [Complex.ofReal_zero] at h
  convert h using 1
  ring

/-- The Taylor remainder is uniform in the linear log coefficient once the
radius is scaled by its size. -/
theorem norm_tailFactor_sub_taylor_le {u : ℝ} (hu : 0 < u) (B : ℂ) (M : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 (tailTaylorRadius B)) :
    ‖tailFactor u B (x : ℂ) - ∑ j ∈ Finset.range (M + 1), tailTaylorCoeff u B j * (x : ℂ)^j‖ ≤
      ((M + 1 : ℝ) * Real.exp (1 + 1 / (2 * u))) * (x / tailTaylorRadius B)^(M + 1) := by
  let r := tailTaylorRadius B
  let f (t : ℝ) := tailFactor u B (t : ℂ)
  have hr : 0 < r := tailTaylorRadius_pos B
  have huDiff : UniqueDiffOn ℝ (Icc 0 r) := uniqueDiffOn_Icc hr
  have han (y : ℝ) (hy : y ∈ Icc 0 r) : AnalyticAt ℂ (tailFactor u B) (y : ℂ) := by
    apply analyticAt_tailFactor
    rw [Complex.norm_real, Real.norm_of_nonneg hy.1]
    exact hy.2.trans_lt (lt_of_le_of_lt (tailTaylorRadius_le B) (by norm_num))
  have hcd (j : ℕ) (y : ℝ) (hy : y ∈ Icc 0 r) : ContDiffAt ℝ j f y := by
    have hreal : AnalyticAt ℝ (tailFactor u B) (y : ℂ) := (han y hy).restrictScalars
    exact hreal.contDiffAt.comp y Complex.ofRealCLM.contDiff.contDiffAt
  have hder (j : ℕ) (y : ℝ) (hy : y ∈ Icc 0 r) :
      iteratedDerivWithin j f (Icc 0 r) y = iteratedDeriv j (tailFactor u B) (y : ℂ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huDiff (hcd j y hy) hy]
    exact iteratedDeriv_real_restriction (han y hy) j
  have htay : taylorWithinEval f M (Icc 0 r) 0 x =
      ∑ j ∈ Finset.range (M + 1), tailTaylorCoeff u B j * (x : ℂ)^j := by
    unfold taylorWithinEval taylorWithin
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [PolynomialModule.comp_eval]
    simp [taylorCoeffWithin, hder j 0 ⟨le_rfl, hr.le⟩, tailTaylorCoeff, Complex.real_smul,
      Complex.ofReal_inv, div_eq_mul_inv, mul_comm, mul_assoc]
  have hc : ContDiffOn ℝ ((M : ℕ∞) + 1) f (Icc 0 r) := by
    intro y hy
    exact (hcd (M + 1) y hy).contDiffWithinAt
  have hrem := taylor_mean_remainder_bound hc hx (fun y hy => by
    rw [hder (M + 1) y hy]
    exact norm_iteratedDeriv_tailFactor_le hu B hy (M + 1))
  rw [htay, sub_zero] at hrem
  refine hrem.trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_pow]
  field_simp [hr.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)]

end AsianOption
