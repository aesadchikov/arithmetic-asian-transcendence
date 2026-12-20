import AsianOption.ConditionalGaussian
import AsianOption.TailMonomials
import AsianOption.GaussianPolynomialMixture
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace AsianOption

theorem natDegree_tailCoeffPolynomial (u : ℝ) (j : ℕ) :
    (tailCoeffPolynomial u j).natDegree = j := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => tailCoeffPolynomial_coeff_above hk
  · rw [tailCoeffPolynomial_coeff_top]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

private theorem coeff_tailCoeffPolynomial_affine {u : ℝ} (j : ℕ) {a b : ℂ} (ha : a ≠ 0) :
    ((tailCoeffPolynomial u j).comp (C a * X + C b)).coeff j =
      (j.factorial : ℂ)⁻¹ * a^j := by
  have hd : (C a * X + C b).natDegree = 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_add_le _ _).trans (by
        have h := natDegree_mul_le (p := C a) (q := X)
        simpa using h)
    · simpa using ha
  have hlead : (C a * X + C b).leadingCoeff = a := by
    simp [Polynomial.leadingCoeff, hd]
  have h := coeff_comp_degree_mul_degree (p := tailCoeffPolynomial u j)
    (q := C a * X + C b) (by simp [hd])
  rw [hd, mul_one, natDegree_tailCoeffPolynomial, hlead,
    Polynomial.leadingCoeff, natDegree_tailCoeffPolynomial, tailCoeffPolynomial_coeff_top] at h
  exact h

/-- The coefficient of log strike in the conditional log factor is
the reciprocal of terminal variance. Its intercept contains the tilt. -/
noncomputable def tailMonomialPolynomial {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) (y : Fin (n + 1) → ℝ) : Polynomial ℂ :=
  let u : ℝ := incrementVariance p 0
  let V := terminalVariance p
  let b := -(∑ i, (y i + tailMonomialTranslation p k i)) / u
  (tailCoeffPolynomial u j).comp (C ((V⁻¹ : ℝ) : ℂ) * X + C (b : ℂ))

theorem natDegree_tailMonomialPolynomial_le {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) (y : Fin (n + 1) → ℝ) :
    (tailMonomialPolynomial p j k y).natDegree ≤ j := by
  unfold tailMonomialPolynomial
  refine natDegree_comp_le.trans ?_
  rw [natDegree_tailCoeffPolynomial]
  suffices h : (C (((terminalVariance p)⁻¹ : ℝ) : ℂ) * X +
      C ((-(∑ i, (y i + tailMonomialTranslation p k i)) / (incrementVariance p 0 : ℝ) : ℝ) : ℂ)
        : Polynomial ℂ).natDegree ≤ 1 by simpa using Nat.mul_le_mul_left j h
  exact (natDegree_add_le _ _).trans (by
    have := natDegree_mul_le (p := C (((terminalVariance p)⁻¹ : ℝ) : ℂ)) (q := X)
    simpa using this)

theorem coeff_tailMonomialPolynomial_top {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) (y : Fin (n + 1) → ℝ) :
    (tailMonomialPolynomial p j k y).coeff j =
      (j.factorial : ℂ)⁻¹ * (((terminalVariance p)⁻¹ : ℝ) : ℂ)^j := by
  exact coeff_tailCoeffPolynomial_affine j
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (terminalVariance_pos p).ne'))

/-- Integrate each polynomial coefficient against the Gaussian at zero
displacement. The Gaussian mass is absorbed by the density normalization. -/
noncomputable def integratedTailPolynomial {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) : Polynomial ℂ :=
  let u : ℝ := incrementVariance p 0
  let V := terminalVariance p
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  ∑ d ∈ Finset.range (j + 1), monomial d
    (∫ y, centeredGaussianKernel u V v 0 y * (tailMonomialPolynomial p j k y).coeff d)

theorem integratedTailPolynomial_coeff_top {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) :
    let u : ℝ := incrementVariance p 0
    let V := terminalVariance p
    (integratedTailPolynomial p j k).coeff j =
      (√u / √V : ℝ) * ((j.factorial : ℂ)⁻¹ * (((V⁻¹ : ℝ) : ℂ)^j)) := by
  intro u V
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  have hv (i : Fin (n + 1)) : 0 < (v i : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)
  have hw : 0 < ((∑ i, v i : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sum]
    exact Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have hmass := integral_centeredGaussianKernel_zero v hu
    (fun i => NNReal.coe_ne_zero.mp (hv i).ne') hw (incrementVariance_sum_eq_terminalVariance p)
  unfold integratedTailPolynomial
  simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_self, ite_true, coeff_tailMonomialPolynomial_top, integral_mul_const]
  change ((∫ y, centeredGaussianKernel u V v 0 y) *
      ((j.factorial : ℂ)⁻¹ * (((V⁻¹ : ℝ) : ℂ)^j))) = _
  rw [hmass]

private theorem coeff_affine_pow {a b : ℂ} (ha : a ≠ 0) (l d : ℕ) :
    ((C a * X + C b)^l).coeff d =
      a^l * ((b / a)^(l - d) * (l.choose d : ℂ)) := by
  have he : C a * X + C b = C a * (X + C (b / a)) := by
    rw [mul_add, ← C_mul, show a * (b / a) = b by field_simp [ha]]
  rw [he, mul_pow, ← map_pow, coeff_C_mul, coeff_X_add_C_pow]

/-- Every coefficient of the translated Taylor polynomial is integrable
against the centered conditional Gaussian. -/
theorem integrable_tailMonomialPolynomial_coeff {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) (d : ℕ) :
    Integrable (fun y => centeredGaussianKernel (incrementVariance p 0) (terminalVariance p)
        (fun i => incrementVariance p i.succ) 0 y * (tailMonomialPolynomial p j k y).coeff d) := by
  let u : ℝ := incrementVariance p 0
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  let V := terminalVariance p
  let A : ℂ := ((V⁻¹ : ℝ) : ℂ)
  let B (y : Fin (n + 1) → ℝ) : ℂ := ((-(∑ i, (y i + tailMonomialTranslation p k i)) / u : ℝ) : ℂ)
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hv (i : Fin (n + 1)) : 0 < (v i : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (terminalVariance_pos p).ne')
  let D : ℂ := -(u : ℂ)⁻¹ / A
  let E : ℂ := D * (∑ i, (tailMonomialTranslation p k i : ℂ))
  have hB (y : Fin (n + 1) → ℝ) : B y / A = E + D * ∑ i, (y i : ℂ) := by
    simp only [B, E, D, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sum,
      Finset.sum_add_distrib, Complex.ofReal_add]
    ring
  have he (y : Fin (n + 1) → ℝ) : (tailMonomialPolynomial p j k y).coeff d =
      ∑ l ∈ Finset.range (j + 1), ((tailCoeffPolynomial u j).coeff l *
        (A^l * ((E + D * ∑ i, (y i : ℂ))^(l - d) * (l.choose d : ℂ)))) := by
    change ((tailCoeffPolynomial u j).comp (C A * X + C (B y))).coeff d = _
    rw [comp_eq_sum_left, Polynomial.sum_over_range, natDegree_tailCoeffPolynomial]
    · simp only [finsetSum_coeff, coeff_C_mul, coeff_affine_pow hA, hB]
    · simp
  simp only [he, Finset.mul_sum]
  apply integrable_finsetSum
  intro l _
  have h := (integrable_gaussian_product_polynomial_pow v hv 0 hu E D (l - d) 0).mul_const
    ((tailCoeffPolynomial u j).coeff l * A^l * (l.choose d : ℂ))
  refine h.congr (ae_of_all _ fun y => ?_)
  simp only [centeredGaussianKernel, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
    Complex.exp_zero, one_mul, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
    Finset.sum_const_zero, u, v, Finset.mul_sum]
  ring

theorem integratedTailPolynomial_eval {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) (z : ℂ) :
    (integratedTailPolynomial p j k).eval z =
      ∫ y, centeredGaussianKernel (incrementVariance p 0) (terminalVariance p)
        (fun i => incrementVariance p i.succ) 0 y * (tailMonomialPolynomial p j k y).eval z := by
  have hEval (y : Fin (n + 1) → ℝ) :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr (natDegree_tailMonomialPolynomial_le p j k y)) z
  simp only [integratedTailPolynomial, eval_finsetSum, eval_monomial, hEval,
    ← integral_mul_const, Finset.mul_sum]
  rw [← integral_finsetSum _ (fun d _ => (integrable_tailMonomialPolynomial_coeff p j k d).mul_const (z^d))]
  apply integral_congr_ae
  refine ae_of_all _ fun y => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The factor left by one multinomial term after removing its
strike-dependent exponential. -/
noncomputable def tailMonomialKernel {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) (z : ℂ) (a : ℝ) (y : Fin (n + 1) → ℝ) : ℂ :=
  let u : ℝ := incrementVariance p 0
  centeredGaussianKernel u (terminalVariance p) (fun i => incrementVariance p i.succ)
    (z - (a : ℂ)) y *
    Complex.exp (∑ i, (tailMonomialTilt k i : ℂ) * (y i : ℂ)) *
    tailTaylorCoeff u (tailLinearCoefficient p z a y) j

private theorem tailLinearCoefficient_affine {n : ℕ} (p : Parameters n) (z : ℂ) (a : ℝ)
    (y : Fin (n + 1) → ℝ) :
    let u : ℝ := incrementVariance p 0
    tailLinearCoefficient p z a y =
      (z - (a : ℂ)) / (u : ℂ) + ((a / terminalVariance p : ℝ) : ℂ) -
        (∑ i, (y i : ℂ)) / (u : ℂ) := by
  intro u
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hu' : (((incrementVariance p 0 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [tailLinearCoefficient, Complex.ofReal_mul]
  dsimp only [u]
  field_simp [hu']

private theorem tailLinearCoefficient_translate {n : ℕ} (p : Parameters n) (z : ℂ) (a : ℝ)
    (y : Fin (n + 1) → ℝ) :
    let δ (i : Fin (n + 1)) := (incrementVariance p i.succ : ℝ) * (a / terminalVariance p)
    tailLinearCoefficient p z 0 (y + δ) = tailLinearCoefficient p z a y := by
  intro δ
  let V := terminalVariance p
  let u : ℝ := incrementVariance p 0
  have hV : 0 < V := terminalVariance_pos p
  have hvar : u + ∑ i : Fin (n + 1), (incrementVariance p i.succ : ℝ) = V :=
    incrementVariance_sum_eq_terminalVariance p
  have hδ : (∑ i, δ i) = a - u * (a / V) := by
    dsimp only [δ]
    rw [← Finset.sum_mul]
    change (∑ i : Fin (n + 1), (incrementVariance p i.succ : ℝ)) * (a / V) = _
    rw [show (∑ i : Fin (n + 1), (incrementVariance p i.succ : ℝ)) = V - u by linarith]
    field_simp [hV.ne']
  unfold tailLinearCoefficient
  simp only [zero_div, mul_zero, Complex.ofReal_zero, sub_zero, add_zero, Pi.add_apply,
    Complex.ofReal_add, Finset.sum_add_distrib, ← Complex.ofReal_sum (f := δ), hδ,
    Complex.ofReal_sub]
  congr 1
  ring

theorem integral_tailMonomialKernel_translate {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) (z : ℂ) (a : ℝ) :
    (∫ y, tailMonomialKernel p j k z 0 y) =
      (Real.exp (-(tailMonomialRate p k * a)) : ℂ) * ∫ y, tailMonomialKernel p j k z a y := by
  let u : ℝ := incrementVariance p 0
  let V := terminalVariance p
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  let c := tailMonomialTilt k
  let δ (i : Fin (n + 1)) := (v i : ℝ) * (a / V)
  have hu : u ≠ 0 := (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)).ne'
  have hv (i : Fin (n + 1)) : v i ≠ 0 :=
    NNReal.coe_ne_zero.mp (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)).ne'
  have hV : V ≠ 0 := (terminalVariance_pos p).ne'
  have hvar : u + ∑ i, (v i : ℝ) = V := incrementVariance_sum_eq_terminalVariance p
  rw [← integral_add_right_eq_self (tailMonomialKernel p j k z 0) δ, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have hE : ∑ i, (c i : ℂ) * ((δ i : ℝ) : ℂ) = ((-(tailMonomialRate p k * a) : ℝ) : ℂ) := by
    rw [show (∑ i, (c i : ℂ) * ((δ i : ℝ) : ℂ)) =
        ((∑ i, c i * δ i : ℝ) : ℂ) by simp only [Complex.ofReal_sum, Complex.ofReal_mul]]
    congr 1
    dsimp only [δ]
    simp_rw [← mul_assoc, mul_comm (c _), ← Finset.sum_mul]
    change (∑ i, (v i : ℝ) * c i) * (a / V) = _
    rw [show (∑ i, (v i : ℝ) * c i) * (a / V) = ((∑ i, (v i : ℝ) * c i) / V) * a by ring,
      sum_variance_mul_tailMonomialTilt p k, neg_mul]
  have hk : centeredGaussianKernel u V v z (y + δ) = centeredGaussianKernel u V v (z - (a : ℂ)) y :=
    centeredGaussianKernel_translate u V v z a y hu hV hv hvar
  simp only [tailMonomialKernel, Complex.ofReal_zero, sub_zero]
  rw [show centeredGaussianKernel (incrementVariance p 0) (terminalVariance p)
      (fun i => incrementVariance p i.succ) z (y + δ) = centeredGaussianKernel u V v (z - (a : ℂ)) y from hk,
    tailLinearCoefficient_translate p z a y]
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  rw [hE, Complex.exp_add, Complex.ofReal_exp]
  ring

private theorem differentiable_integral_tailMonomialKernel_zero {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) :
    Differentiable ℂ (fun z => ∫ y, tailMonomialKernel p j k z 0 y) := by
  let u : ℝ := incrementVariance p 0
  let V := terminalVariance p
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  let c := tailMonomialTilt k
  let P := tailCoeffPolynomial u j
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hv (i : Fin (n + 1)) : 0 < (v i : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)
  let f (z : ℂ) := ∫ y : Fin (n + 1) → ℝ,
      ((∏ i, gaussianPDFReal 0 (v i) (y i) : ℝ) : ℂ) *
        Complex.exp (∑ i, (c i : ℂ) * (y i : ℂ)) *
        gaussianKernel u (∑ i, y i) z *
        P.eval ((u : ℂ)⁻¹ * z + (0 + (-(u : ℂ)⁻¹) * ∑ i, (y i : ℂ)))
  have hf : Differentiable ℂ f :=
    differentiable_gaussian_product_polynomial v hv c hu _ _ _ P
  have he (z : ℂ) : (∫ y, tailMonomialKernel p j k z 0 y) =
      Complex.exp (z^2 / (2 * (V : ℂ))) * f z := by
    dsimp only [f]
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    have hB : tailLinearCoefficient p z 0 y = (u : ℂ)⁻¹ * z + (0 + (-(u : ℂ)⁻¹) * ∑ i, (y i : ℂ)) := by
      rw [tailLinearCoefficient_affine p z 0 y]
      simp only [Complex.ofReal_zero, sub_zero, div_eq_mul_inv, u]
      push_cast
      ring
    simp only [tailMonomialKernel, hB, ← eval_tailCoeffPolynomial, centeredGaussianKernel,
      Complex.ofReal_zero, sub_zero, c, P, u, V, v]
    ring
  simp only [he]
  fun_prop

theorem integral_tailMonomialKernel_eq {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) (z : ℂ) :
    (∫ y, tailMonomialKernel p j k z 0 y) =
      Complex.exp (-((tailMonomialRate p k : ℝ) : ℂ) * z) *
        (Real.exp (tailMonomialQuadraticExponent p k) : ℂ) *
          (integratedTailPolynomial p j k).eval z := by
  let f (z : ℂ) := ∫ y, tailMonomialKernel p j k z 0 y
  let g (z : ℂ) := Complex.exp (-((tailMonomialRate p k : ℝ) : ℂ) * z) *
    (Real.exp (tailMonomialQuadraticExponent p k) : ℂ) * (integratedTailPolynomial p j k).eval z
  have hf : Differentiable ℂ f := differentiable_integral_tailMonomialKernel_zero p j k
  have hg : Differentiable ℂ g := by
    have hc : Differentiable ℂ (fun z => Complex.exp (-((tailMonomialRate p k : ℝ) : ℂ) * z) *
        (Real.exp (tailMonomialQuadraticExponent p k) : ℂ)) := by fun_prop
    exact hc.mul (fun z => (Polynomial.hasDerivAt (integratedTailPolynomial p j k) z).differentiableAt)
  have he (a : ℝ) : f (a : ℂ) = g (a : ℂ) := by
    let u : ℝ := incrementVariance p 0
    let V := terminalVariance p
    have htest (y : Fin (n + 1) → ℝ) :
        tailTaylorCoeff u (tailLinearCoefficient p (a : ℂ) a (y + tailMonomialTranslation p k)) j =
          (tailMonomialPolynomial p j k y).eval (a : ℂ) := by
      rw [← eval_tailCoeffPolynomial, tailMonomialPolynomial, eval_comp, tailLinearCoefficient_affine]
      simp only [eval_add, eval_mul, eval_C, eval_X, sub_self, zero_div, zero_add, Pi.add_apply,
        Complex.ofReal_add, ← Complex.ofReal_sum]
      congr 1
      push_cast
      ring
    have h := integral_tailMonomialTilt p k 0 (fun y =>
      tailTaylorCoeff u (tailLinearCoefficient p (a : ℂ) a y) j)
    simp only [mul_zero, Complex.exp_zero, one_mul, htest] at h
    dsimp only [f, g]
    rw [integral_tailMonomialKernel_translate p j k (a : ℂ) a, integratedTailPolynomial_eval]
    simp only [tailMonomialKernel, sub_self]
    rw [h, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, mul_assoc]
  have hcast : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with t ht
      simpa using ht
  have hfa : AnalyticOnNhd ℂ f univ := fun w _ => hf.analyticAt w
  have hga : AnalyticOnNhd ℂ g univ := fun w _ => hg.analyticAt w
  have h := hfa.eq_of_frequently_eq hga (hcast.frequently (Eventually.of_forall he).frequently)
  exact congrFun h z

theorem integrable_tailMonomialKernel {n : ℕ} (p : Parameters n) (j : ℕ)
    (k : Fin (n + 1) → ℕ) (z : ℂ) (a : ℝ) :
    Integrable (tailMonomialKernel p j k z a) := by
  let u : ℝ := incrementVariance p 0
  let V := terminalVariance p
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  let P := tailCoeffPolynomial u j
  let b := (z - (a : ℂ)) / (u : ℂ) + ((a / V : ℝ) : ℂ)
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hv (i : Fin (n + 1)) : 0 < (v i : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p i.succ)
  have h := (integrable_gaussian_product_polynomial v hv (tailMonomialTilt k) hu b
    (-(u : ℂ)⁻¹) P (z - (a : ℂ))).const_mul (Complex.exp ((z - (a : ℂ))^2 / (2 * (V : ℂ))))
  refine h.congr (ae_of_all _ fun y => ?_)
  rw [tailMonomialKernel, ← eval_tailCoeffPolynomial, tailLinearCoefficient_affine]
  simp only [centeredGaussianKernel, u, V, v, P, b]
  have he : (z - (a : ℂ)) / ((incrementVariance p 0 : ℝ) : ℂ) +
        ((a / terminalVariance p : ℝ) : ℂ) +
        (-(((incrementVariance p 0 : ℝ) : ℂ))⁻¹) * ∑ i, (y i : ℂ) =
      (z - (a : ℂ)) / ((incrementVariance p 0 : ℝ) : ℂ) +
        ((a / terminalVariance p : ℝ) : ℂ) - (∑ i, (y i : ℂ)) / ((incrementVariance p 0 : ℝ) : ℂ) := by ring
  rw [he]
  ring

/-- The order-`j` integrated term is a finite polynomial-exponential sum. -/
theorem integral_shiftedTaylorTerm_eq {n : ℕ} (p : Parameters n) (j : ℕ) (z : ℂ) :
    (∫ y, shiftedTaylorTerm p j z y) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) j,
        (Nat.multinomial Finset.univ k : ℂ) *
          (Real.exp ((∑ i, (k i : ℝ) * fixingLogRatioAtDrift p i) +
            tailMonomialQuadraticExponent p k) : ℂ) *
          Complex.exp (-((tailMonomialRate p k : ℝ) : ℂ) * z) *
          (integratedTailPolynomial p j k).eval z := by
  classical
  let A (k : Fin (n + 1) → ℕ) : ℂ := (Nat.multinomial Finset.univ k : ℂ) *
    (Real.exp (∑ i, (k i : ℝ) * fixingLogRatioAtDrift p i) : ℂ)
  let E (k : Fin (n + 1) → ℕ) : ℂ := (Real.exp (-(tailMonomialRate p k * z.re)) : ℂ)
  have he (y : Fin (n + 1) → ℝ) : shiftedTaylorTerm p j z y =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) j,
        (A k * E k) * tailMonomialKernel p j k z z.re y := by
    simp only [shiftedTaylorTerm, ← Complex.ofReal_pow, shiftedRatioSum_pow_eq_multinomial, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_natCast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [tailMonomialKernel, A, E, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_exp]
    simp only [Complex.ofReal_mul]
    ring
  simp only [he]
  rw [integral_finsetSum _ (fun k _ => (integrable_tailMonomialKernel p j k z z.re).const_mul _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, mul_assoc]
  have h := integral_tailMonomialKernel_translate p j k z z.re
  change _ = E k * ∫ y, tailMonomialKernel p j k z z.re y at h
  rw [← h, integral_tailMonomialKernel_eq]
  simp only [A, Real.exp_add, Complex.ofReal_mul]
  ring

end AsianOption
