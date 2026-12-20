import AsianOption.GaussianShift

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace AsianOption

/-- At a largest fixing, the log of the sum differs from the fixing's log
by at most the log of the number of fixings. -/
theorem logAverageMean_sub_dominantFixing {n : ℕ} (p : Parameters n)
    (w : Fin (n + 1) → ℝ) (i : Fin (n + 2))
    (hi : ∀ j, logFixing p (Fin.cons 0 w) j ≤ logFixing p (Fin.cons 0 w) i) :
    logAverageMean p w - (p.logDrift * gap p 0 + logFixing p (Fin.cons 0 w) i) ∈
      Set.Icc 0 (Real.log (n + 2)) := by
  let l (j : Fin (n + 2)) := logFixing p (Fin.cons 0 w) j
  have ha : average p (Fin.cons 0 w) = ∑ j : Fin (n + 2), Real.exp (l j) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [l]
    rw [logFixing, Real.exp_add, Real.exp_log (mul_pos (p.positiveWeights j) p.positiveSpot)]
  have hlo : Real.exp (l i) ≤ average p (Fin.cons 0 w) := by
    rw [ha]
    exact Finset.single_le_sum (fun j _ => (Real.exp_pos (l j)).le) (Finset.mem_univ i)
  have hhi : average p (Fin.cons 0 w) ≤ (n + 2 : ℝ) * Real.exp (l i) := by
    rw [ha]
    calc
      _ ≤ ∑ _j : Fin (n + 2), Real.exp (l i) :=
        Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (hi j)
      _ = _ := by simp
  have hcount : 0 < (n + 2 : ℝ) := by positivity
  have hlo' := Real.log_le_log (Real.exp_pos (l i)) hlo
  have hhi' := Real.log_le_log (average_pos p _) hhi
  rw [Real.log_exp] at hlo'
  rw [Real.log_mul hcount.ne' (Real.exp_ne_zero _), Real.log_exp] at hhi'
  unfold logAverageMean
  change _ ≤ _ ∧ _ ≤ _
  constructor <;> linarith

/-- Conditional variance budget for a fixing after integrating the
increments on which it depends. -/
noncomputable def fixingVariance {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) : ℝ :=
  (incrementVariance p 0 : ℝ) + ∑ j : Fin (n + 1) with j.succ ≤ i, (incrementVariance p j.succ : ℝ)

theorem fixingVariance_pos {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) :
    0 < fixingVariance p i :=
  add_pos_of_pos_of_nonneg (mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0))
    (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _)

theorem fixingVariance_lt_terminalVariance {n : ℕ} (p : Parameters n)
    (i : Fin (n + 1)) : fixingVariance p i.castSucc < terminalVariance p := by
  rw [← incrementVariance_sum_eq_terminalVariance p, fixingVariance]
  apply add_lt_add_right
  apply Finset.sum_lt_sum_of_subset (i := Fin.last n)
  · exact Finset.filter_subset _ _
  · exact Finset.mem_univ _
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_last]
    exact not_le.mpr i.castSucc_lt_last
  · exact mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p (Fin.last n).succ)
  · exact fun _ _ _ => NNReal.coe_nonneg _

/-- Keeping the first increment and the increments through fixing `i`
in Cauchy–Schwarz bounds the joint exponent using that fixing's variance. -/
theorem sq_div_fixingVariance_le {n : ℕ} (p : Parameters n) (i : Fin (n + 2))
    (a : ℝ) (y : Fin (n + 1) → ℝ) :
    a^2 / fixingVariance p i ≤
      (a - ∑ j with j.succ ≤ i, y j)^2 / (incrementVariance p 0 : ℝ) +
        ∑ j : Fin (n + 1), (y j)^2 / (incrementVariance p j.succ : ℝ) := by
  let s := ∑ j with j.succ ≤ i, y j
  let f : Fin (n + 2) → ℝ :=
    Fin.cons (a - s) (fun j => if j.succ ≤ i then y j else 0)
  have hv (j : Fin (n + 2)) : 0 < (incrementVariance p j : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p j)
  have h := Finset.sq_sum_div_le_sum_sq_div (Finset.univ.filter (fun j => j ≤ i))
    f (g := fun j => (incrementVariance p j : ℝ)) (fun j _ => hv j)
  have hsum (g : Fin (n + 2) → ℝ) :
      (∑ j with j ≤ i, g j) = g 0 + ∑ j : Fin (n + 1) with j.succ ≤ i, g j.succ := by
    rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter, ite_eq_left (Fin.zero_le i)]
  have hf : (∑ j : Fin (n + 2) with j ≤ i, f j) = a := by
    rw [hsum]
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_congr rfl (fun j hj => ite_eq_left (Finset.mem_filter.mp hj).2)]
    change a - s + s = a
    ring
  rw [hf, hsum (fun j => (incrementVariance p j : ℝ)), ← fixingVariance, hsum] at h
  refine h.trans ?_
  simp only [f, Fin.cons_zero, Fin.cons_succ]
  apply add_le_add_right
  rw [Finset.sum_congr rfl (fun j hj => by rw [ite_eq_left (Finset.mem_filter.mp hj).2])]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
    div_nonneg (sq_nonneg _) (hv j.succ).le

/-- The normalized density exponent on a region with an earlier dominant
fixing loses a strictly positive quadratic in the log strike. A positive
fraction of the product Gaussian exponent remains for integration. -/
theorem dominantFixing_quadratic_le {n : ℕ} (p : Parameters n) (i : Fin (n + 1)) :
    ∃ c > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (a : ℝ), 0 ≤ a → ∀ (y : Fin (n + 1) → ℝ),
        let w (j : Fin (n + 1)) := p.logDrift * gap p j.succ + y j
        (∀ j, logFixing p (Fin.cons 0 w) j ≤ logFixing p (Fin.cons 0 w) i.castSucc) →
        let x := a + terminalMean p - logAverageMean p w
        a^2 / (2 * terminalVariance p) -
            x^2 / (2 * (incrementVariance p 0 : ℝ)) -
            (∑ j, (y j)^2 / (2 * (incrementVariance p j.succ : ℝ))) ≤
          -c * a^2 + D * a - δ * ∑ j, (y j)^2 / (incrementVariance p j.succ : ℝ) := by
  let V := terminalVariance p
  let W := fixingVariance p i.castSucc
  let u : ℝ := incrementVariance p 0
  let μ (j : Fin (n + 1)) := p.logDrift * gap p j.succ
  let m := p.logDrift * gap p 0 + logFixing p (Fin.cons 0 μ) i.castSucc
  let L := |m - terminalMean p| + Real.log (n + 2)
  let θ := (1 + W / V) / 2
  have hV : 0 < V := terminalVariance_pos p
  have hW : 0 < W := fixingVariance_pos p i.castSucc
  have hWV : W < V := fixingVariance_lt_terminalVariance p i
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hθ : W / V < θ := by dsimp [θ]; linarith [(div_lt_one hV).mpr hWV]
  have hθ1 : θ < 1 := by dsimp [θ]; linarith [(div_lt_one hV).mpr hWV]
  have hθ0 : 0 < θ := (div_pos hW hV).trans hθ
  have hθ' : (V : ℝ)⁻¹ < θ / W := by
    apply (lt_div_iff₀ hW).mpr
    simpa only [div_eq_mul_inv, mul_comm V⁻¹ W] using hθ
  refine ⟨(θ / W - V⁻¹) / 2, half_pos (sub_pos.mpr hθ'), θ * L / W, by positivity,
    (1 - θ) / 2, half_pos (sub_pos.mpr hθ1), ?_⟩
  intro a ha y w hi x
  let b := logAverageMean p w - (p.logDrift * gap p 0 + logFixing p (Fin.cons 0 w) i.castSucc)
    + m - terminalMean p
  have hb : b ≤ L := by
    have h := (logAverageMean_sub_dominantFixing p w i.castSucc hi).2
    exact (by dsimp only [b, L]; linarith [le_abs_self (m - terminalMean p)])
  have hsum (w' : Fin (n + 1) → ℝ) :
      logFixing p (Fin.cons 0 w') i.castSucc =
        Real.log (p.weights i.castSucc * p.spot) +
          ∑ j : Fin (n + 1) with j.succ ≤ i.castSucc, w' j := by
    unfold logFixing
    congr 1
    rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.zero_le, ite_true, zero_add]
  have hx : a - b - (∑ j with j.succ ≤ i.castSucc, y j) = x := by
    dsimp only [b, x, m]
    rw [hsum, hsum]
    dsimp only [w, μ]
    rw [Finset.sum_add_distrib]
    ring
  let Q := ∑ j, (y j)^2 / (incrementVariance p j.succ : ℝ)
  have hCS : (a - b)^2 / W ≤ x^2 / u + Q := by
    simpa only [hx] using sq_div_fixingVariance_le p i.castSucc (a - b) y
  have h1 : θ / 2 * ((a - b)^2 / W) ≤ θ / 2 * (x^2 / u + Q) :=
    mul_le_mul_of_nonneg_left hCS (half_pos hθ0).le
  have h2 : (θ / (2 * W)) * (a^2 - 2 * a * L) ≤ (θ / (2 * W)) * (a - b)^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hb ha, sq_nonneg b])
      (by positivity)
  have h3 : 0 ≤ (1 - θ) / 2 * (x^2 / u) :=
    mul_nonneg (half_pos (sub_pos.mpr hθ1)).le (div_nonneg (sq_nonneg _) hu.le)
  change a^2 / (2 * V) - x^2 / (2 * u) - (∑ j, (y j)^2 / (2 * (incrementVariance p j.succ : ℝ))) ≤ _
  rw [show (∑ j, (y j)^2 / (2 * (incrementVariance p j.succ : ℝ))) = Q / 2 by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div]]
  change a^2 / (2 * V) - x^2 / (2 * u) - Q / 2 ≤
    -((θ / W - V⁻¹) / 2) * a^2 + θ * L / W * a - (1 - θ) / 2 * Q
  simp only [div_eq_mul_inv, mul_inv_rev] at h1 h2 h3 ⊢
  nlinarith only [h1, h2, h3]

theorem norm_centeredLogAverageKernel_le {n : ℕ} (p : Parameters n) {z : ℂ} {T : ℝ}
    (hT : |z.im| ≤ T) (y : Fin (n + 1) → ℝ) :
    let w (j : Fin (n + 1)) := p.logDrift * gap p j.succ + y j
    let x := z.re + terminalMean p - logAverageMean p w
    let u : ℝ := incrementVariance p 0
    let v (i : Fin (n + 1)) := incrementVariance p i.succ
    ‖centeredLogAverageKernel p z y‖ ≤
      ((∏ j, (√(2 * Real.pi * (v j : ℝ)))⁻¹) * Real.exp (T^2 / (2 * u))) *
        Real.exp (z.re^2 / (2 * terminalVariance p) - x^2 / (2 * u) -
          (∑ j, (y j)^2 / (2 * (v j : ℝ)))) := by
  intro w x u v
  let V := terminalVariance p
  have hV : 0 < V := terminalVariance_pos p
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hnonneg : 0 ≤ ∏ i, gaussianPDFReal 0 (v i) (y i) :=
    Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  have hnorm :
      ‖gaussianKernel u (logAverageMean p w) (z + (terminalMean p : ℂ))‖ =
        Real.exp (-(x^2) / (2 * u)) * Real.exp (z.im^2 / (2 * u)) := by
    rw [norm_gaussianKernel]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero, x]
  have h_exp : ‖Complex.exp (z^2 / (2 * (V : ℂ)))‖ =
      Real.exp (z.re^2 / (2 * V) - z.im^2 / (2 * V)) := by
    rw [Complex.norm_exp, show (2 : ℂ) * (V : ℂ) = ((2 * V : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.div_ofReal_re, pow_two, Complex.mul_re]
    congr 1
    ring
  have hsq : z.im^2 ≤ T^2 := by rw [← sq_abs z.im]; gcongr
  have hi : z.im^2 / (2 * u) - z.im^2 / (2 * V) ≤ T^2 / (2 * u) := by
    linarith [div_nonneg (sq_nonneg z.im) (show (0 : ℝ) ≤ 2 * V by positivity),
      div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * u by positivity)]
  have he (j : Fin (n + 1)) : 0 ≤ (√(2 * Real.pi * (v j : ℝ)))⁻¹ := by positivity
  change ‖Complex.exp (z^2 / (2 * (V : ℂ))) *
    gaussianKernel u (logAverageMean p w) (z + (terminalMean p : ℂ)) *
      ((∏ j, gaussianPDFReal 0 (v j) (y j) : ℝ) : ℂ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg, hnorm, h_exp]
  simp only [gaussianPDFReal, sub_zero, Finset.prod_mul_distrib, ← Real.exp_sum,
    neg_div, Finset.sum_neg_distrib]
  calc
    _ = (∏ j, (√(2 * Real.pi * (v j : ℝ)))⁻¹) *
        (Real.exp (z.im^2 / (2 * u) - z.im^2 / (2 * V)) *
          Real.exp (z.re^2 / (2 * V) - x^2 / (2 * u) -
            (∑ j, (y j)^2 / (2 * (v j : ℝ))))) := by
      calc
        _ = (∏ j, (√(2 * Real.pi * (v j : ℝ)))⁻¹) *
            ((Real.exp (z.re^2 / (2 * V) - z.im^2 / (2 * V)) * Real.exp (-(x^2) / (2 * u))) *
              (Real.exp (z.im^2 / (2 * u)) * Real.exp (-(∑ j, (y j)^2 / (2 * (v j : ℝ)))))) := by
          ring
        _ = _ := by
          simp only [← Real.exp_add]
          congr 2
          ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hi)
        (Real.exp_pos _).le) (Finset.prod_nonneg fun j _ => he j)

set_option maxHeartbeats 600000 in
/-- The integral over a region where an earlier fixing dominates admits a
quadratic exponential bound, uniformly in a bounded horizontal strip. -/
theorem integral_norm_dominantFixing_le {n : ℕ} (p : Parameters n) (i : Fin (n + 1)) (T : ℝ) :
    ∃ c > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (z : ℂ), 0 ≤ z.re → |z.im| ≤ T →
        ∀ S : Set (Fin (n + 1) → ℝ), MeasurableSet S →
          (∀ y ∈ S, let w (j : Fin (n + 1)) := p.logDrift * gap p j.succ + y j
            ∀ j, logFixing p (Fin.cons 0 w) j ≤ logFixing p (Fin.cons 0 w) i.castSucc) →
          (∫ y in S, ‖centeredLogAverageKernel p z y‖) ≤ C * Real.exp (-c * z.re^2 + D * z.re) := by
  obtain ⟨c, hc, D, hD, δ, hδ, hq⟩ := dominantFixing_quadratic_le p i
  let u : ℝ := incrementVariance p 0
  let v (j : Fin (n + 1)) := incrementVariance p j.succ
  let A := (∏ j, (√(2 * Real.pi * (v j : ℝ)))⁻¹) * Real.exp (T^2 / (2 * u))
  have hA : 0 ≤ A := by
    dsimp only [A]
    apply mul_nonneg _ (Real.exp_pos _).le
    apply Finset.prod_nonneg
    intro j _
    positivity
  have hv (j : Fin (n + 1)) : 0 < (v j : ℝ) :=
    mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p j.succ)
  let g (y : Fin (n + 1) → ℝ) := ∏ j, Real.exp (-(δ / (v j : ℝ)) * (y j)^2)
  have hg : Integrable g := by
    simpa only [g, MeasureTheory.volume_pi] using
      Integrable.fintype_prod (fun j => integrable_exp_neg_mul_sq (div_pos hδ (hv j)))
  have hg0 (y : Fin (n + 1) → ℝ) : 0 ≤ g y :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨c, hc, D, hD, A * (∫ y, g y), mul_nonneg hA (integral_nonneg hg0), ?_⟩
  intro z ha hT S hS hdom
  let B := A * Real.exp (-c * z.re^2 + D * z.re)
  have hB : 0 ≤ B := by positivity
  refine (integral_mono_of_nonneg (g := fun y => B * g y) (ae_of_all _ fun _ => norm_nonneg _)
    (hg.const_mul B).restrict ?_).trans ?_
  · filter_upwards [ae_restrict_mem hS] with y hy
    refine (norm_centeredLogAverageKernel_le p hT y).trans ?_
    have h := hq z.re ha y (hdom y hy)
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hA).trans_eq ?_
    have hg' : g y = Real.exp ((-δ) * ∑ j, (y j)^2 / (v j : ℝ)) := by
      dsimp only [g]
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    change A * Real.exp (-c * z.re^2 + D * z.re -
        δ * ∑ j, (y j)^2 / (v j : ℝ)) = B * g y
    rw [show -c * z.re^2 + D * z.re - δ * ∑ j, (y j)^2 / (v j : ℝ) =
      (-c * z.re^2 + D * z.re) + (-δ) * ∑ j, (y j)^2 / (v j : ℝ) by ring,
      Real.exp_add, hg']
    dsimp only [B]
    ring
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (setIntegral_le_integral hg (ae_of_all _ hg0)) hB).trans_eq
      (by dsimp only [B]; ring)

end AsianOption
