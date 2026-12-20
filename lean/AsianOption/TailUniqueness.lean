import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Asymptotics
open scoped Topology BigOperators

namespace AsianOption

private theorem polynomial_mul_exp_decay (P : Polynomial ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => P.eval t * Real.exp (-(a * t))) atTop (𝓝 0) := by
  have hb : P.eval =O[atTop] (fun t : ℝ => t ^ P.natDegree) := by
    simpa using
      (Polynomial.isBigO_atTop_of_degree_le (P := P) (Q := Polynomial.X ^ P.natDegree)
        (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_le_natDegree))
  have hl := hb.trans_isLittleO (isLittleO_pow_exp_pos_mul_atTop P.natDegree ha)
  simpa only [Real.exp_neg, div_eq_mul_inv] using hl.tendsto_div_nhds_zero

/-- After dividing by the slowest exponential, faster polynomial-exponential
terms and a vanishing remainder cannot cancel its polynomial coefficient. -/
theorem leading_tail_polynomial_eq_zero {ι : Type*} (s : Finset ι) (P : Polynomial ℝ)
    (Q : ι → Polynomial ℝ) (rate : ι → ℝ) (hr : ∀ i ∈ s, 0 < rate i)
    (rest : ℝ → ℝ) (hrest : Tendsto rest atTop (𝓝 0))
    (hzero : ∀ᶠ t : ℝ in atTop,
      P.eval t + (∑ i ∈ s, (Q i).eval t * Real.exp (-(rate i * t))) = rest t) :
    P = 0 := by
  have hsum : Tendsto (fun t : ℝ => ∑ i ∈ s, (Q i).eval t * Real.exp (-(rate i * t)))
      atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum s (fun i hi => polynomial_mul_exp_decay (Q i) (hr i hi)))
  have hp : Tendsto P.eval atTop (𝓝 0) := by
    apply (show Tendsto (fun t => rest t - ∑ i ∈ s,
      (Q i).eval t * Real.exp (-(rate i * t))) atTop (𝓝 0) by simpa using hrest.sub hsum).congr'
    filter_upwards [hzero] with t ht
    rw [← ht, add_sub_cancel_right]
  by_cases hd : P.degree ≤ 0
  · have hP := Polynomial.eq_C_of_degree_le_zero hd
    have hc : Tendsto (fun _ : ℝ => P.coeff 0) atTop (𝓝 0) := by
      convert hp using 1
      ext t
      conv_rhs => rw [hP]
      simp
    have hconst : Tendsto (fun _ : ℝ => P.coeff 0) atTop (𝓝 (P.coeff 0)) :=
      tendsto_const_nhds
    have heq : P.coeff 0 = 0 := tendsto_nhds_unique hconst hc
    rw [hP, heq, map_zero]
  · have hlarge := (Polynomial.abs_tendsto_atTop_iff (P := P)).mpr (lt_of_not_ge hd)
    have hsmall : Tendsto (fun t => |P.eval t|) atTop (𝓝 (0 : ℝ)) := by
      simpa using hp.abs
    have hlo := hlarge.eventually (eventually_ge_atTop (1 : ℝ))
    have hhi := hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨_, hl, hh⟩ := (hlo.and hhi).exists
    exact (not_lt_of_ge hl hh).elim

end AsianOption
