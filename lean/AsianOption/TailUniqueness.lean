import AsianOption.PolynomialRealPart
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Asymptotics
open scoped Topology BigOperators

namespace AsianOption

theorem polynomial_mul_exp_decay (P : Polynomial ℝ) {a : ℝ} (ha : 0 < a) :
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
    simpa using (tendsto_finsetSum s (fun i hi => polynomial_mul_exp_decay (Q i) (hr i hi)))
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


/-- The uniqueness argument applies to the complex coefficients of an ODE. -/
theorem leading_tail_polynomial_eq_zero_complex {ι : Type*} (s : Finset ι)
    (P : Polynomial ℂ) (Q : ι → Polynomial ℂ) (rate : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < rate i) (rest : ℝ → ℂ) (hrest : Tendsto rest atTop (𝓝 0))
    (hzero : ∀ᶠ t : ℝ in atTop,
      P.eval (t : ℂ) + (∑ i ∈ s, (Q i).eval (t : ℂ) * (Real.exp (-(rate i * t)) : ℂ)) =
        rest t) : P = 0 := by
  have hpart (L : ℂ →L[ℝ] ℝ) : realPolynomialPart L.toLinearMap P = 0 := by
    have hl := (L.continuous.tendsto 0).comp hrest
    apply leading_tail_polynomial_eq_zero s (realPolynomialPart L.toLinearMap P)
      (fun i => realPolynomialPart L.toLinearMap (Q i)) rate hr (fun t => L (rest t))
      (by convert hl using 1 <;> simp [Function.comp_def])
    filter_upwards [hzero] with t ht
    simp only [realPolynomialPart_eval]
    have he := congrArg L.toLinearMap ht
    rw [map_add, map_sum] at he
    convert he using 2
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm ((Q i).eval (t : ℂ)), mul_comm (L.toLinearMap ((Q i).eval (t : ℂ)))]
    change _ = L.toLinearMap ((Real.exp (-(rate i * t)) : ℂ) * (Q i).eval (t : ℂ))
    change _ = L.toLinearMap ((Real.exp (-(rate i * t))) • (Q i).eval (t : ℂ))
    exact (LinearMap.map_smul L.toLinearMap _ _).symm
  ext j
  have hrj := realPolynomialPart_coeff Complex.reCLM.toLinearMap P j
  have hij := realPolynomialPart_coeff Complex.imCLM.toLinearMap P j
  rw [hpart Complex.reCLM, Polynomial.coeff_zero] at hrj
  rw [hpart Complex.imCLM, Polynomial.coeff_zero] at hij
  simpa only [Polynomial.coeff_zero] using Complex.ext hrj.symm hij.symm


/-- Every coefficient at a rate below the cutoff vanishes if the finite sum
decays faster than that cutoff. Terms at higher rates may remain. -/
theorem finite_tail_coefficients_eq_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Polynomial ℂ) (rate : ι → ℝ) (cutoff : ℝ)
    (hinj : Set.InjOn rate s)
    (rest : ℝ → ℂ) (hrest : Tendsto (fun t => rest t * (Real.exp (cutoff * t) : ℂ)) atTop (𝓝 0))
    (hzero : ∀ᶠ t : ℝ in atTop,
      (∑ i ∈ s, (P i).eval (t : ℂ) * (Real.exp (-(rate i * t)) : ℂ)) = rest t) :
    ∀ i ∈ s, rate i < cutoff → P i = 0 := by
  classical
  intro i hi hcut
  by_contra hPi
  let active := s.filter (fun i => P i ≠ 0)
  have hi' : i ∈ active := Finset.mem_filter.mpr ⟨hi, hPi⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image active rate ⟨i, hi'⟩
  have hjcut : rate j < cutoff := (hjmin i hi').trans_lt hcut
  have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
  have hjP : P j ≠ 0 := (Finset.mem_filter.mp hj).2
  let faster := active.erase j
  have hf (i : ι) (hi : i ∈ faster) : 0 < rate i - rate j := by
    have hi' := Finset.mem_erase.mp hi
    have hle := hjmin i hi'.2
    have hne : rate j ≠ rate i := fun he => hi'.1 ((hinj hjs (Finset.mem_filter.mp hi'.2).1 he).symm)
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hdecay : Tendsto (fun t : ℝ => (Real.exp (-((cutoff - rate j) * t)) : ℂ)) atTop (𝓝 0) := by
    have hc : 0 < cutoff - rate j := sub_pos.mpr hjcut
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)))
  have hscaled : Tendsto (fun t : ℝ => rest t * (Real.exp (rate j * t) : ℂ)) atTop (𝓝 0) := by
    have hh := hrest.mul hdecay
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards with t
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1
    ring
  apply hjP
  apply leading_tail_polynomial_eq_zero_complex faster (P j) P (fun i => rate i - rate j)
    hf _ hscaled
  filter_upwards [hzero] with t ht
  have hsum : (∑ i ∈ s, (P i).eval (t : ℂ) * (Real.exp (-(rate i * t)) : ℂ)) =
      ∑ i ∈ active, (P i).eval (t : ℂ) * (Real.exp (-(rate i * t)) : ℂ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hz : P i = 0 := by simpa [active, hi] using hnot
    simp [hz]
  rw [hsum, ← Finset.add_sum_erase active _ hj] at ht
  have ht' := congrArg (fun z : ℂ => z * (Real.exp (rate j * t) : ℂ)) ht
  simp only [add_mul, Finset.sum_mul] at ht'
  have he (i : ι) : (P i).eval (t : ℂ) * (Real.exp (-(rate i * t)) : ℂ) *
      (Real.exp (rate j * t) : ℂ) =
      (P i).eval (t : ℂ) * (Real.exp (-((rate i - rate j) * t)) : ℂ) := by
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1
    ring
  simp only [he, sub_self, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one] at ht'
  exact ht'

end AsianOption
