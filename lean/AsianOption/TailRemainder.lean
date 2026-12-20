import AsianOption.TailExpansionInput
import AsianOption.TailTaylorPolynomial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace AsianOption

private theorem integrable_gaussianPDFReal_mul_exp_linear {v : ℝ≥0}
    (hv : 0 < (v : ℝ)) (c : ℝ) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 v x * Real.exp (c * x)) := by
  let b := (2 * (v : ℝ))⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have h := (integrable_cexp_quadratic (b := (b : ℂ)) (by simpa using hb) (c : ℂ) 0).norm
  have he (x : ℝ) :
      ‖Complex.exp (-(b : ℂ) * (x : ℂ)^2 + (c : ℂ) * (x : ℂ) + 0)‖ =
        Real.exp (-(x^2) / (2 * (v : ℝ)) + c * x) := by
    rw [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, add_zero, Complex.ofReal_re]
    dsimp [b]
    ring_nf
  simp_rw [he] at h
  convert h.const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹ using 1
  funext x
  rw [gaussianPDFReal, sub_zero, Real.exp_add, mul_assoc]

/-- Every exponential moment of the sum of absolute centered increments
is finite under the product Gaussian density. -/
theorem integrable_gaussian_product_mul_exp_sum_abs {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (hv : ∀ i, 0 < (v i : ℝ)) (c : ℝ) :
    Integrable (fun y : ι → ℝ =>
      (∏ i, gaussianPDFReal 0 (v i) (y i)) * Real.exp (c * ∑ i, |y i|)) := by
  have hint (i : ι) : Integrable (fun x : ℝ => gaussianPDFReal 0 (v i) x * Real.exp (c * |x|)) := by
    refine ((integrable_gaussianPDFReal_mul_exp_linear (hv i) c).add
      (integrable_gaussianPDFReal_mul_exp_linear (hv i) (-c))).mono' (by
        unfold gaussianPDFReal; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)]
    change _ ≤ gaussianPDFReal 0 (v i) x * Real.exp (c * x) +
      gaussianPDFReal 0 (v i) x * Real.exp (-c * x)
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
    · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
  simpa only [MeasureTheory.volume_pi, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] using
    (Integrable.fintype_prod hint)

private noncomputable def ratioConstant {n : ℕ} (p : Parameters n) : ℝ :=
  shiftedRatioSum p 0 0

private theorem shiftedRatioSum_le {n : ℕ} (p : Parameters n)
    {a : ℝ} (ha : 0 ≤ a) (y : Fin (n + 1) → ℝ) :
    shiftedRatioSum p a y ≤
      ratioConstant p * Real.exp (∑ i, |y i|) * Real.exp (-(slowRate p * a)) := by
  have ht (a : ℝ) (y : Fin (n + 1) → ℝ) :
      shiftedRatioSum p a y =
        ∑ i : Fin (n + 1), Real.exp
          (logFixing p (Fin.cons 0 (fun j => p.logDrift * gap p j.succ + y j)) i.castSucc -
            logFixing p (Fin.cons 0 (fun j => p.logDrift * gap p j.succ + y j)) (Fin.last (n + 1))) *
          Real.exp (-(fixingRate p i * a)) := by
    unfold shiftedRatioSum
    simpa only [add_assoc] using earlierRatios_translate p a y
  rw [ht, ratioConstant, ht]
  simp only [Pi.zero_apply, add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul _ _ (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [logFixing_sub_last, logFixing_sub_last, Finset.sum_add_distrib]
    have hsum : -(∑ j with i.castSucc < j.succ, y j) ≤ ∑ j, |y j| :=
      (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _))
    linarith
  · apply Real.exp_le_exp.mpr
    rw [← fixingRate_last]
    exact neg_le_neg (mul_le_mul_of_nonneg_right ((fixingRate_strictAnti p).antitone (Fin.le_last i)) ha)

private theorem norm_tailLinearCoefficient_le {n : ℕ} (p : Parameters n)
    {z : ℂ} {T : ℝ} (ha : 0 ≤ z.re) (hT : |z.im| ≤ T) (y : Fin (n + 1) → ℝ) :
    let u : ℝ := incrementVariance p 0
    ‖tailLinearCoefficient p z z.re y‖ ≤
      (T + u * (z.re / terminalVariance p) + ∑ i, |y i|) / u := by
  intro u
  let V := terminalVariance p
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hV : 0 < V := terminalVariance_pos p
  have hz : ‖z - (z.re : ℂ)‖ = |z.im| := by
    rw [show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  unfold tailLinearCoefficient
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le]
  apply div_le_div_of_nonneg_right _ hu.le
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans ?_
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact add_le_add hT le_rfl
  · exact (norm_sum_le _ _).trans_eq (by simp [Real.norm_eq_abs])

private theorem one_add_norm_tailLinearCoefficient_le {n : ℕ} (p : Parameters n)
    {z : ℂ} {T : ℝ} (ha : 0 ≤ z.re) (hT : |z.im| ≤ T) (y : Fin (n + 1) → ℝ) :
    let u : ℝ := incrementVariance p 0
    (1 + ‖tailLinearCoefficient p z z.re y‖) ≤
      (1 + T / u + (terminalVariance p)⁻¹ + u⁻¹) *
        (1 + z.re) * Real.exp (∑ i, |y i|) := by
  intro u
  let V := terminalVariance p
  let s := ∑ i, |y i|
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hV : 0 < V := terminalVariance_pos p
  have hT' : 0 ≤ T := (abs_nonneg _).trans hT
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnorm := norm_tailLinearCoefficient_le p ha hT y
  have he : 1 + s ≤ Real.exp s := by simpa only [add_comm 1 s] using Real.add_one_le_exp s
  calc
    _ ≤ 1 + (T + u * (z.re / V) + s) / u := add_le_add le_rfl hnorm
    _ = 1 + T / u + V⁻¹ * z.re + u⁻¹ * s := by
      field_simp [hu.ne', hV.ne']
      ring
    _ ≤ (1 + T / u + V⁻¹ + u⁻¹) * (1 + z.re) * Real.exp s := by
      have hA : 1 + T / u + V⁻¹ + u⁻¹ ≥ 0 := by positivity
      have hB : 1 + T / u + V⁻¹ * z.re + u⁻¹ * s ≤
          (1 + T / u + V⁻¹ + u⁻¹) * (1 + z.re) * (1 + s) := by
        have h1 := mul_nonneg (div_nonneg hT' hu.le) ha
        have h2 := mul_nonneg (inv_nonneg.mpr hV.le) hs
        have h3 := mul_nonneg (inv_nonneg.mpr hu.le) ha
        have h4 := mul_nonneg (show 0 ≤ (1 + T / u + V⁻¹ + u⁻¹) * (1 + z.re) - u⁻¹ by
          calc
            _ = 1 + T / u + V⁻¹ + (1 + T / u + V⁻¹ + u⁻¹) * z.re := by ring
            _ ≥ 0 := by positivity) hs
        nlinarith [inv_nonneg.mpr hV.le, inv_nonneg.mpr hu.le, h1, h4]
      exact hB.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hA (by positivity)))

private theorem shiftedRatioSum_div_radius_le {n : ℕ} (p : Parameters n)
    {z : ℂ} {T : ℝ} (ha : 0 ≤ z.re) (hT : |z.im| ≤ T) (y : Fin (n + 1) → ℝ) :
    let u : ℝ := incrementVariance p 0
    let B := tailLinearCoefficient p z z.re y
    let x := shiftedRatioSum p z.re y
    let L := 8 * ratioConstant p * (1 + |T| / u + (terminalVariance p)⁻¹ + u⁻¹)
    x / tailTaylorRadius B ≤
      L * (1 + z.re) * Real.exp (2 * ∑ i, |y i|) * Real.exp (-(slowRate p * z.re)) := by
  intro u B x L
  let s := ∑ i, |y i|
  let E := Real.exp (-(slowRate p * z.re))
  let D := 1 + |T| / u + (terminalVariance p)⁻¹ + u⁻¹
  have hx : x ≤ ratioConstant p * Real.exp s * E := shiftedRatioSum_le p ha y
  have hB : 1 + ‖B‖ ≤ D * (1 + z.re) * Real.exp s :=
    one_add_norm_tailLinearCoefficient_le p ha (hT.trans (le_abs_self T)) y
  simp only [tailTaylorRadius, div_div_eq_mul_div, div_one]
  calc
    _ = 8 * (x * (1 + ‖B‖)) := by ring
    _ ≤ 8 * ((ratioConstant p * Real.exp s * E) * (D * (1 + z.re) * Real.exp s)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hx hB (by positivity)
        (mul_nonneg (mul_nonneg (shiftedRatioSum_nonneg p 0 0) (Real.exp_pos _).le)
          (Real.exp_pos _).le)) (by norm_num)
    _ = _ := by
      change _ = L * (1 + z.re) * Real.exp (2 * s) * E
      rw [two_mul s, Real.exp_add]
      dsimp only [L, D]
      ring

/-- The order-`M` Taylor error, integrated on any measurable region where
the Taylor bound applies, decays at the rate of the first omitted power
of the slowest ratio. -/
theorem norm_integral_shifted_remainder_le {n : ℕ} (p : Parameters n) (M : ℕ) {T : ℝ} :
    ∃ C ≥ 0, ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ T →
      ∀ S : Set (Fin (n + 1) → ℝ),
        MeasurableSet S →
        (∀ y ∈ S, shiftedRatioSum p z.re y ≤
          tailTaylorRadius (tailLinearCoefficient p z z.re y)) →
        let u : ℝ := incrementVariance p 0
        let v (i : Fin (n + 1)) := incrementVariance p i.succ
        ‖∫ y in S, centeredGaussianKernel u (terminalVariance p) v (z - (z.re : ℂ)) y *
          (tailFactor u (tailLinearCoefficient p z z.re y) (shiftedRatioSum p z.re y : ℂ) -
            ∑ j ∈ Finset.range (M + 1), tailTaylorCoeff u (tailLinearCoefficient p z z.re y) j *
              (shiftedRatioSum p z.re y : ℂ)^j)‖ ≤
          C * (1 + z.re)^(M + 1) * Real.exp (-(slowRate p * z.re) * (M + 1)) := by
  let u : ℝ := incrementVariance p 0
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  let V := terminalVariance p
  let s (y : Fin (n + 1) → ℝ) := ∑ i, |y i|
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hV : 0 < V := terminalVariance_pos p
  let L := 8 * ratioConstant p * (1 + |T| / u + V⁻¹ + u⁻¹)
  have hL : 0 ≤ L := by
    have := shiftedRatioSum_nonneg p 0 0
    exact mul_nonneg (mul_nonneg (by norm_num) this) (by positivity)
  let A := Real.exp (T^2 / (2 * u)) * ((M + 1 : ℝ) * Real.exp (1 + 1 / (2 * u))) * L^(M+1)
  have hA : 0 ≤ A := by positivity
  let g (y : Fin (n + 1) → ℝ) :=
    (∏ i, gaussianPDFReal 0 (v i) (y i)) * Real.exp ((2 * (M + 1 : ℝ)) * s y)
  have hg : Integrable g :=
    integrable_gaussian_product_mul_exp_sum_abs v
      (fun i => mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)) _
  have hg0 (y : Fin (n + 1) → ℝ) : 0 ≤ g y :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
  refine ⟨A * (∫ y, g y), mul_nonneg hA (integral_nonneg hg0), ?_⟩
  intro z ha hT S hS hsmall
  let scale := A * (1 + z.re)^(M + 1) * Real.exp (-(slowRate p * z.re) * (M + 1))
  have hs0 : 0 ≤ scale := by positivity
  apply le_trans (norm_integral_le_of_norm_le (g := fun y => scale * g y)
    (hg.const_mul scale).restrict ?_)
  · rw [integral_const_mul]
    have hi : ∫ y in S, g y ≤ ∫ y, g y :=
      setIntegral_le_integral hg (ae_of_all _ hg0)
    refine (mul_le_mul_of_nonneg_left hi hs0).trans_eq ?_
    dsimp only [scale]
    ring
  · filter_upwards [ae_restrict_mem hS] with y hy
    · have h := norm_shifted_integrand_remainder_le p M z y hT (hsmall y hy)
      refine h.trans ?_
      let B := tailLinearCoefficient p z z.re y
      let x := shiftedRatioSum p z.re y
      let E := Real.exp (-(slowRate p * z.re))
      have hx : 0 ≤ x := shiftedRatioSum_nonneg p _ _
      have hdiv : x / tailTaylorRadius B ≤ L * (1 + z.re) * Real.exp (2 * s y) * E :=
        shiftedRatioSum_div_radius_le p ha hT y
      have hp := pow_le_pow_left₀ (show 0 ≤ x / tailTaylorRadius B by
        exact div_nonneg hx (by unfold tailTaylorRadius; positivity)) hdiv (M + 1)
      have hnorm :
          (Real.exp (T^2 / (2 * u)) * ∏ i, gaussianPDFReal 0 (v i) (y i)) *
            ((M + 1 : ℝ) * Real.exp (1 + 1 / (2 * u)) * (x / tailTaylorRadius B)^(M + 1)) ≤
          (Real.exp (T^2 / (2 * u)) * ∏ i, gaussianPDFReal 0 (v i) (y i)) *
            ((M + 1 : ℝ) * Real.exp (1 + 1 / (2 * u)) *
              (L * (1 + z.re) * Real.exp (2 * s y) * E)^(M + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity))
          (mul_nonneg (Real.exp_pos _).le
            (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _))
      refine hnorm.trans_eq ?_
      · dsimp only [scale, A, E, g]
        simp only [mul_pow, ← Real.exp_nat_mul]
        push_cast
        rw [show (M + 1 : ℝ) * (2 * s y) = (2 * (M + 1 : ℝ)) * s y by ring,
          mul_comm (M + 1 : ℝ) (-(slowRate p * z.re))]
        ring

/-- On the region where the sum of absolute centered increments is at
most a quarter of the slowest rate times the real strike parameter,
the Taylor radius condition holds uniformly for large strike in a strip. -/
theorem eventually_shiftedRatioSum_le_tailTaylorRadius {n : ℕ} (p : Parameters n) (T : ℝ) :
    ∀ᶠ a : ℝ in atTop, ∀ z : ℂ, z.re = a → |z.im| ≤ T →
      ∀ y : Fin (n + 1) → ℝ, (∑ i, |y i|) ≤ slowRate p / 4 * a →
        shiftedRatioSum p a y ≤ tailTaylorRadius (tailLinearCoefficient p z a y) := by
  let u : ℝ := incrementVariance p 0
  let L := 8 * ratioConstant p * (1 + |T| / u + (terminalVariance p)⁻¹ + u⁻¹)
  have hc : 0 < slowRate p / 2 := half_pos (slowRate_pos p)
  have hV := terminalVariance_pos p
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hL : 0 ≤ L := by
    exact mul_nonneg (mul_nonneg (by norm_num) (shiftedRatioSum_nonneg p 0 0)) (by positivity)
  have hExp : Tendsto (fun a : ℝ => Real.exp (-(slowRate p / 2 * a))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have hPow := (isLittleO_pow_exp_pos_mul_atTop 1 hc).tendsto_div_nhds_zero
  have h := tendsto_const_nhds (x := L) |>.mul (hExp.add (by
    simpa only [Real.exp_neg, div_eq_mul_inv, pow_one] using hPow :
      Tendsto (fun a : ℝ => a * Real.exp (-(slowRate p / 2 * a))) atTop (𝓝 0)))
  simp only [add_zero, mul_zero] at h
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with a ha hsmall z hz hT y hy
  subst a
  apply (div_le_one (show 0 < tailTaylorRadius (tailLinearCoefficient p z z.re y) by
    unfold tailTaylorRadius; positivity)).mp
  refine (shiftedRatioSum_div_radius_le p ha hT y).trans ?_
  have hle : Real.exp (2 * ∑ i, |y i|) ≤ Real.exp (slowRate p / 2 * z.re) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ L * (1 + z.re) * Real.exp (slowRate p / 2 * z.re) *
        Real.exp (-(slowRate p * z.re)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (Real.exp_pos _).le
    _ = L * (1 + z.re) * Real.exp (-(slowRate p / 2 * z.re)) := by
      rw [mul_assoc (L * (1 + z.re)), ← Real.exp_add]
      congr 2
      ring
    _ ≤ 1 := by
      change L * (Real.exp (-(slowRate p / 2 * z.re)) +
        z.re * Real.exp (-(slowRate p / 2 * z.re))) < 1 at hsmall
      rw [mul_assoc, add_mul, one_mul]
      exact hsmall.le

/-- An exponential moment with a larger tilt controls the integral over any
measurable region separated from zero by the sum of the absolute increments. -/
theorem gaussian_product_exp_tail_le {ι : Type*} [Fintype ι] (v : ι → ℝ≥0)
    (hv : ∀ i, 0 < (v i : ℝ)) (c : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ∃ C ≥ 0, ∀ (b : ℝ) (S : Set (ι → ℝ)), MeasurableSet S →
      (∀ y ∈ S, b ≤ ∑ i, |y i|) →
        (∫ y in S, (∏ i, gaussianPDFReal 0 (v i) (y i)) * Real.exp (c * ∑ i, |y i|)) ≤
          C * Real.exp (-(k * b)) := by
  let g (c : ℝ) (y : ι → ℝ) :=
    (∏ i, gaussianPDFReal 0 (v i) (y i)) * Real.exp (c * ∑ i, |y i|)
  have hg (c : ℝ) : Integrable (g c) := integrable_gaussian_product_mul_exp_sum_abs v hv c
  have hg0 (c : ℝ) (y : ι → ℝ) : 0 ≤ g c y :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
  refine ⟨∫ y, g (c + k) y, integral_nonneg (hg0 _), ?_⟩
  intro b S hS hb
  calc
    _ ≤ ∫ y in S, Real.exp (-(k * b)) * g (c + k) y := by
      apply setIntegral_mono_on (hg c).restrict ((hg (c + k)).const_mul _).restrict hS
      intro y hy
      dsimp only [g]
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left (hb y hy) hk]))
        (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)
    _ = (∫ y in S, g (c + k) y) * Real.exp (-(k * b)) := by
      rw [integral_const_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (setIntegral_le_integral (hg _) (ae_of_all _ (hg0 _))) (Real.exp_pos _).le

/-- The order-`j` term of the Taylor approximation under the shifted integral. -/
noncomputable def shiftedTaylorTerm {n : ℕ} (p : Parameters n) (j : ℕ) (z : ℂ)
    (y : Fin (n + 1) → ℝ) : ℂ :=
  let u : ℝ := incrementVariance p 0
  centeredGaussianKernel u (terminalVariance p) (fun i => incrementVariance p i.succ)
    (z - (z.re : ℂ)) y *
      (tailTaylorCoeff u (tailLinearCoefficient p z z.re y) j * (shiftedRatioSum p z.re y : ℂ)^j)

private theorem norm_shiftedTaylorTerm_le {n : ℕ} (p : Parameters n) (j : ℕ) {z : ℂ} {T : ℝ}
    (ha : 0 ≤ z.re) (hT : |z.im| ≤ T) (y : Fin (n + 1) → ℝ) :
    let u : ℝ := incrementVariance p 0
    let V := terminalVariance p
    let v (i : Fin (n + 1)) := incrementVariance p i.succ
    let L := 8 * ratioConstant p * (1 + |T| / u + V⁻¹ + u⁻¹)
    let A := Real.exp (T^2 / (2 * u)) * Real.exp (1 + 1 / (2 * u)) * L^j
    let g := (∏ i, gaussianPDFReal 0 (v i) (y i)) * Real.exp ((2 * (j : ℝ)) * ∑ i, |y i|)
    ‖shiftedTaylorTerm p j z y‖ ≤ A * (1 + z.re)^j * Real.exp (-(slowRate p * z.re) * j) * g := by
  intro u V v L A g
  let s (y : Fin (n + 1) → ℝ) := ∑ i, |y i|
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hV : 0 < V := terminalVariance_pos p
  let B := tailLinearCoefficient p z z.re y
  let x := shiftedRatioSum p z.re y
  let E := Real.exp (-(slowRate p * z.re))
  have hx : 0 ≤ x := shiftedRatioSum_nonneg p _ _
  have hr : 0 < tailTaylorRadius B := by unfold tailTaylorRadius; positivity
  have hdiv : x / tailTaylorRadius B ≤ L * (1 + z.re) * Real.exp (2 * s y) * E :=
    shiftedRatioSum_div_radius_le p ha hT y
  have hterm : ‖tailTaylorCoeff u B j * (x : ℂ)^j‖ ≤
      Real.exp (1 + 1 / (2 * u)) * (L * (1 + z.re) * Real.exp (2 * s y) * E)^j := by
    calc
      _ ≤ (Real.exp (1 + 1 / (2 * u)) / (tailTaylorRadius B)^j) * x^j := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx]
        exact mul_le_mul_of_nonneg_right (norm_tailTaylorCoeff_le hu B j) (by positivity)
      _ = Real.exp (1 + 1 / (2 * u)) * (x / tailTaylorRadius B)^j := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hx hr.le) hdiv j)
        (Real.exp_pos _).le
  rw [shiftedTaylorTerm, norm_mul]
  have hkn := norm_centeredGaussianKernel_le hu hV v (z := z - (z.re : ℂ))
    (by simp) (by simpa using hT) y
  have hgn : 0 ≤ Real.exp (T^2 / (2 * u)) * ∏ i, gaussianPDFReal 0 (v i) (y i) :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)
  refine (mul_le_mul hkn hterm (norm_nonneg _) hgn).trans_eq ?_
  dsimp only [A, E, g]
  simp only [mul_pow, ← Real.exp_nat_mul]
  rw [show (j : ℝ) * (2 * s y) = (2 * (j : ℝ)) * s y by ring,
    mul_comm (j : ℝ) (-(slowRate p * z.re))]
  ring

theorem integrable_shiftedTaylorTerm {n : ℕ} (p : Parameters n) (j : ℕ) {z : ℂ} (ha : 0 ≤ z.re) :
    Integrable (shiftedTaylorTerm p j z) := by
  let u : ℝ := incrementVariance p 0
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  let L := 8 * ratioConstant p * (1 + |z.im| / u + (terminalVariance p)⁻¹ + u⁻¹)
  let A := Real.exp (|z.im|^2 / (2 * u)) * Real.exp (1 + 1 / (2 * u)) * L^j *
    (1 + z.re)^j * Real.exp (-(slowRate p * z.re) * j)
  have hv (i : Fin (n + 1)) : 0 < (v i : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)
  have hcont : Continuous (shiftedTaylorTerm p j z) := by
    have hsum : Continuous (fun y : Fin (n + 1) → ℝ => ∑ i, y i) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    have hCsum : Continuous (fun y : Fin (n + 1) → ℝ => ∑ i, (y i : ℂ)) :=
      continuous_finsetSum _ (fun i _ => Complex.continuous_ofReal.comp (continuous_apply i))
    have hB : Continuous (tailLinearCoefficient p z z.re) := by
      unfold tailLinearCoefficient
      fun_prop
    have hx : Continuous (shiftedRatioSum p z.re) := by
      have hw : Continuous (fun y : Fin (n + 1) → ℝ => Fin.cons (α := fun _ => ℝ) 0 (fun i =>
          p.logDrift * gap p i.succ + (y i + (incrementVariance p i.succ : ℝ) * (z.re / terminalVariance p)))) := by
        refine continuous_pi fun i => Fin.cases ?_ (fun i => ?_) i
        · exact continuous_const
        · exact continuous_const.add ((continuous_apply i).add continuous_const)
      unfold shiftedRatioSum earlierRatios
      apply continuous_finsetSum
      intro i _
      exact Real.continuous_exp.comp
        (((continuous_logFixing p i.castSucc).comp hw).sub
          ((continuous_logFixing p (Fin.last (n + 1))).comp hw))
    have hCoeff : Continuous (fun y => tailTaylorCoeff u (tailLinearCoefficient p z z.re y) j) := by
      simp only [← eval_tailCoeffPolynomial]
      exact (tailCoeffPolynomial u j).continuous.comp hB
    have hpdf : Continuous (fun y : Fin (n + 1) → ℝ => ∏ i, gaussianPDFReal 0 (v i) (y i)) := by
      apply continuous_finsetProd
      intro i _
      unfold gaussianPDFReal
      fun_prop
    unfold shiftedTaylorTerm centeredGaussianKernel gaussianKernel
    change Continuous (fun y => _ * Complex.exp (-((z - (z.re : ℂ)) - ((∑ i, y i : ℝ) : ℂ))^2 /
        (2 * (u : ℂ))) * ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
      (tailTaylorCoeff u (tailLinearCoefficient p z z.re y) j * (shiftedRatioSum p z.re y : ℂ)^j))
    fun_prop
  refine ((integrable_gaussian_product_mul_exp_sum_abs v hv (2 * j)).const_mul A).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  simpa only [A, L, abs_abs] using norm_shiftedTaylorTerm_le p j ha (le_rfl (a := |z.im|)) y

/-- Each Taylor term is exponentially small on a region separated from zero
in the centered coordinates, with any chosen additional exponential rate. -/
theorem norm_integral_shifted_taylorTerm_le {n : ℕ} (p : Parameters n) (j : ℕ)
    {T k : ℝ} (hk : 0 ≤ k) :
    ∃ C ≥ 0, ∀ (z : ℂ), 0 ≤ z.re → |z.im| ≤ T →
      ∀ (b : ℝ) (S : Set (Fin (n + 1) → ℝ)), MeasurableSet S →
        (∀ y ∈ S, b ≤ ∑ i, |y i|) →
        let u : ℝ := incrementVariance p 0
        let v (i : Fin (n + 1)) := incrementVariance p i.succ
        ‖∫ y in S, centeredGaussianKernel u (terminalVariance p) v (z - (z.re : ℂ)) y *
          (tailTaylorCoeff u (tailLinearCoefficient p z z.re y) j *
            (shiftedRatioSum p z.re y : ℂ)^j)‖ ≤
          C * (1 + z.re)^j * Real.exp (-(slowRate p * z.re) * j) * Real.exp (-(k * b)) := by
  let u : ℝ := incrementVariance p 0
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  let V := terminalVariance p
  let s (y : Fin (n + 1) → ℝ) := ∑ i, |y i|
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hv (i : Fin (n + 1)) : 0 < (v i : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)
  have hV : 0 < V := terminalVariance_pos p
  let L := 8 * ratioConstant p * (1 + |T| / u + V⁻¹ + u⁻¹)
  have hL : 0 ≤ L := by
    exact mul_nonneg (mul_nonneg (by norm_num) (shiftedRatioSum_nonneg p 0 0)) (by positivity)
  let A := Real.exp (T^2 / (2 * u)) * Real.exp (1 + 1 / (2 * u)) * L^j
  have hA : 0 ≤ A := by positivity
  obtain ⟨K, hK, hKt⟩ := gaussian_product_exp_tail_le v hv (2 * j) hk
  let g (y : Fin (n + 1) → ℝ) :=
    (∏ i, gaussianPDFReal 0 (v i) (y i)) * Real.exp ((2 * (j : ℝ)) * s y)
  have hg : Integrable g := integrable_gaussian_product_mul_exp_sum_abs v hv _
  refine ⟨A * K, mul_nonneg hA hK, ?_⟩
  intro z ha hT b S hS hb
  let scale := A * (1 + z.re)^j * Real.exp (-(slowRate p * z.re) * j)
  have hs : 0 ≤ scale := by positivity
  refine (norm_integral_le_of_norm_le (g := fun y => scale * g y) (hg.const_mul scale).restrict
    (ae_of_all _ fun y => ?_)).trans ?_
  · simpa only [shiftedTaylorTerm, scale, A, g] using norm_shiftedTaylorTerm_le p j ha hT y
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hKt b S hS hb) hs).trans_eq (by dsimp only [scale]; ring)

private theorem norm_tailFactor_le_of_log_le {u r A : ℝ} (hu : 0 < u) (B : ℂ)
    (hr : 0 ≤ r) (hA : Real.log (1 + r) ≤ A) :
    ‖tailFactor u B (r : ℂ)‖ ≤ Real.exp (‖B‖ * A) := by
  have hp : 0 < 1 + r := by linarith
  have hl : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hlog : (Real.log (1 + r) : ℂ) = Complex.log (1 + (r : ℂ)) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using Complex.ofReal_log hp.le
  rw [tailFactor, ← hlog, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  rw [show (2 : ℂ) * (u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  linarith [mul_le_mul_of_nonneg_right (Complex.re_le_norm B) hl,
    mul_le_mul_of_nonneg_left hA (norm_nonneg B),
    div_nonneg (sq_nonneg (Real.log (1 + r))) (show (0 : ℝ) ≤ 2 * u by positivity)]

/-- Where the terminal fixing is largest, the true kernel differs from the
centered Gaussian by at most an exponential tilt. The same region can be
restricted to any tail in the centered increments. -/
theorem integral_norm_shifted_terminal_le {n : ℕ} (p : Parameters n) {T k : ℝ} (hk : 0 ≤ k) :
    ∃ C ≥ 0, ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ T →
      ∀ (b : ℝ) (S : Set (Fin (n + 1) → ℝ)), MeasurableSet S →
        (∀ y ∈ S, b ≤ ∑ i, |y i|) →
        (∀ y ∈ S, shiftedRatioSum p z.re y ≤ (n + 1 : ℝ)) →
        let u : ℝ := incrementVariance p 0
        let v (i : Fin (n + 1)) := incrementVariance p i.succ
        (∫ y in S, ‖centeredGaussianKernel u (terminalVariance p) v (z - (z.re : ℂ)) y *
          tailFactor u (tailLinearCoefficient p z z.re y) (shiftedRatioSum p z.re y : ℂ)‖) ≤
          C * Real.exp (Real.log (n + 2) / terminalVariance p * z.re) * Real.exp (-(k * b)) := by
  let u : ℝ := incrementVariance p 0
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  let V := terminalVariance p
  let s (y : Fin (n + 1) → ℝ) := ∑ i, |y i|
  let L := Real.log (n + 2)
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hv (i : Fin (n + 1)) : 0 < (v i : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)
  have hV : 0 < V := terminalVariance_pos p
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlog (z : ℂ) (y : Fin (n + 1) → ℝ) (hdom : shiftedRatioSum p z.re y ≤ (n + 1 : ℝ)) :
      Real.log (1 + shiftedRatioSum p z.re y) ≤ L := by
    apply Real.log_le_log (by linarith [shiftedRatioSum_nonneg p z.re y])
    linarith
  obtain ⟨K, hK, htail⟩ := gaussian_product_exp_tail_le v hv (L / u) hk
  let g (y : Fin (n + 1) → ℝ) :=
    (∏ i, gaussianPDFReal 0 (v i) (y i)) * Real.exp (L / u * s y)
  have hg : Integrable g := integrable_gaussian_product_mul_exp_sum_abs v hv _
  let A := Real.exp (T^2 / (2 * u) + L * T / u)
  refine ⟨A * K, mul_nonneg (Real.exp_pos _).le hK, ?_⟩
  intro z ha hT b S hS hb hdom
  let scale := A * Real.exp (L / V * z.re)
  have hs : 0 ≤ scale := by positivity
  refine (integral_mono_of_nonneg (g := fun y => scale * g y) (ae_of_all _ fun _ => norm_nonneg _)
    (hg.const_mul scale).restrict ?_).trans ?_
  · filter_upwards [ae_restrict_mem hS] with y hy
    let B := tailLinearCoefficient p z z.re y
    let x := shiftedRatioSum p z.re y
    have hco : ‖B‖ ≤ (T + u * (z.re / V) + s y) / u :=
      norm_tailLinearCoefficient_le p ha hT y
    have hterm : ‖tailFactor u B (x : ℂ)‖ ≤
        Real.exp (L * T / u + L / V * z.re + L / u * s y) := by
      refine (norm_tailFactor_le_of_log_le hu B (shiftedRatioSum_nonneg p _ _) (hlog z y (hdom y hy))).trans ?_
      apply Real.exp_le_exp.mpr
      refine (mul_le_mul_of_nonneg_right hco hL).trans_eq ?_
      field_simp [hu.ne', hV.ne']
    rw [norm_mul]
    have hkn := norm_centeredGaussianKernel_le hu hV v (z := z - (z.re : ℂ))
      (by simp) (by simpa using hT) y
    have hgn : 0 ≤ Real.exp (T^2 / (2 * u)) * ∏ i, gaussianPDFReal 0 (v i) (y i) :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)
    refine (mul_le_mul hkn hterm (norm_nonneg _) hgn).trans_eq ?_
    dsimp only [scale, A, g]
    simp only [Real.exp_add]
    ring
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (htail b S hS hb) hs).trans_eq (by dsimp only [scale]; ring)

end AsianOption
