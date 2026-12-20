import AsianOption.FormalSeries
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Data.NNReal.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.MvPolynomial.Equiv

open Finset
open scoped PowerSeries NNReal

namespace AsianOption

/-- A term of rate λ and log-strike degree d is recorded at outer exponent
λ / κ - d and inner exponent d. The outer exponent is nonnegative on the
terms used in the proof. -/
abbrev TailSeries := HahnSeries ℝ≥0 (PowerSeries ℂ)

private theorem pair_zero_of_mem {x y : TailSeries} {p : ℝ≥0 × ℝ≥0}
    (h : p ∈ addAntidiagonal x.isPWO_support y.isPWO_support 0) :
    p = (0, 0) := by
  have hp := (mem_addAntidiagonal.mp h).2.2
  obtain ⟨hl, hr⟩ := add_eq_zero.mp hp
  exact Prod.ext hl hr

/-- Projection onto the terms achieving equality in the rate/degree bound.
Multiplication preserves the projection because two nonnegative exponents
can sum to zero only when both are zero. -/
noncomputable def zeroSlack : TailSeries →ₐ[ℂ] PowerSeries ℂ where
  toFun x := x.coeff 0
  map_zero' := by simp
  map_one' := by simp [HahnSeries.coeff_one]
  map_add' _ _ := rfl
  map_mul' x y := by
    classical
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_single (0, 0) (fun p hp hne => (hne (pair_zero_of_mem hp)).elim) ?_
    intro h
    by_contra hprod
    exact h (mem_addAntidiagonal.mpr
      ⟨mul_ne_zero_iff.mp hprod |>.1, mul_ne_zero_iff.mp hprod |>.2, zero_add _⟩)
  commutes' r := by
    change (HahnSeries.single 0 (algebraMap ℂ (PowerSeries ℂ) r)).coeff (0 : ℝ≥0) = _
    simp

/-- The Hahn-series image of a single term \(c t^d e^{-λt}\). -/
noncomputable def expPolyTerm (rate frequency : ℝ) (d : ℕ) (c : ℂ) : TailSeries :=
  HahnSeries.single (Real.toNNReal (frequency / rate - d)) (PowerSeries.monomial d c)

theorem zeroSlack_expPolyTerm {rate frequency : ℝ} (hr : 0 < rate) (d : ℕ) (c : ℂ)
    (hdeg : rate * d ≤ frequency) :
    zeroSlack (expPolyTerm rate frequency d c) =
      if frequency = rate * d then PowerSeries.monomial d c else 0 := by
  change (HahnSeries.single (Real.toNNReal (frequency / rate - d))
    (PowerSeries.monomial d c)).coeff 0 = _
  have hdiv : (d : ℝ) ≤ frequency / rate := (le_div_iff₀ hr).mpr (by rwa [mul_comm])
  have heq : Real.toNNReal (frequency / rate - d) = 0 ↔ frequency = rate * d := by
    rw [Real.toNNReal_eq_zero]
    constructor
    · intro h
      have hh := le_antisymm (sub_nonpos.mp h) hdiv
      have hh := (div_eq_iff hr.ne').mp hh
      simpa [mul_comm] using hh
    · intro h
      rw [h, mul_comm, mul_div_cancel_right₀ _ hr.ne', sub_self]
  by_cases h : frequency = rate * d
  · rw [if_pos h, heq.mpr h, HahnSeries.coeff_single_same]
  · rw [if_neg h, HahnSeries.coeff_single_of_ne]
    exact Ne.symm (heq.not.mpr h)

/-- The lower-degree part of the derivative gains positive outer exponent
and is killed by projection. The other part becomes the Euler derivative. -/
theorem zeroSlack_expPolyDerivative {rate frequency : ℝ} (hr : 0 < rate) (d : ℕ) (c : ℂ)
    (hdeg : rate * d ≤ frequency) :
    zeroSlack (expPolyTerm rate frequency d (-(frequency : ℂ) * c) +
      (if d = 0 then 0 else expPolyTerm rate frequency (d - 1) ((d : ℂ) * c))) =
      euler rate (zeroSlack (expPolyTerm rate frequency d c)) := by
  rw [map_add, zeroSlack_expPolyTerm hr d _ hdeg, zeroSlack_expPolyTerm hr d _ hdeg]
  have hlower : zeroSlack (if d = 0 then 0 else
        expPolyTerm rate frequency (d - 1) ((d : ℂ) * c)) = 0 := by
    split_ifs with hd
    · exact map_zero _
    · have hlt : rate * ((d - 1 : ℕ) : ℝ) < rate * (d : ℝ) :=
        mul_lt_mul_of_pos_left (by exact_mod_cast (show d - 1 < d by omega)) hr
      have hh := hlt.trans_le hdeg
      rw [zeroSlack_expPolyTerm hr _ _ hh.le, if_neg hh.ne']
  rw [hlower, add_zero]
  split_ifs with h
  · ext n
    rw [coeff_euler]
    simp only [PowerSeries.coeff_monomial]
    split_ifs with hn
    · subst n
      simp only [h, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    · simp
  · simp [euler]

/-- The extra outer degree one assigned to each step below the maximum
coefficient degree of the ODE. -/
noncomputable def degreeMarker : TailSeries := HahnSeries.single 1 1

@[simp] theorem zeroSlack_degreeMarker : zeroSlack degreeMarker = 0 := by
  change (HahnSeries.single 1 (1 : PowerSeries ℂ)).coeff (0 : ℝ≥0) = 0
  simp

/-- Move the strike variable out of the jet variables, then reverse powers
of strike so the highest degree becomes the constant coefficient. -/
noncomputable def reverseODE {q : ℕ} (R : MvPolynomial (Fin (q + 2)) ℂ) :
    Polynomial (MvPolynomial (Fin (q + 1)) ℂ) :=
  (MvPolynomial.finSuccEquiv ℂ (q + 1) R).reverse

theorem reverseODE_coeff_zero_ne {q : ℕ} {R : MvPolynomial (Fin (q + 2)) ℂ} (h : R ≠ 0) :
    (reverseODE R).coeff 0 ≠ 0 := by
  rw [reverseODE, Polynomial.coeff_zero_reverse, Polynomial.leadingCoeff_ne_zero]
  exact ((MvPolynomial.finSuccEquiv ℂ (q + 1)).injective.ne h).trans_eq (map_zero _)

/-- Evaluate the ODE after reversing its polynomial coefficients in log
strike. Its constant coefficient is the original highest-degree part. -/
noncomputable def paddedEvaluation {q : ℕ}
    (R : Polynomial (MvPolynomial (Fin (q + 1)) ℂ)) (jets : Fin (q + 1) → TailSeries) :
    TailSeries :=
  R.eval₂ (MvPolynomial.aeval (R := ℂ) jets).toRingHom degreeMarker

theorem zeroSlack_paddedEvaluation {q : ℕ}
    (R : Polynomial (MvPolynomial (Fin (q + 1)) ℂ)) (jets : Fin (q + 1) → TailSeries) :
    zeroSlack (paddedEvaluation R jets) =
      (R.coeff 0).aeval (fun j => zeroSlack (jets j)) := by
  change (zeroSlack : TailSeries →+* PowerSeries ℂ)
      (R.eval₂ (MvPolynomial.aeval (R := ℂ) jets).toRingHom degreeMarker) = _
  rw [Polynomial.hom_eval₂, show (zeroSlack : TailSeries →+* PowerSeries ℂ) degreeMarker = 0
      from zeroSlack_degreeMarker, Polynomial.eval₂_at_zero]
  exact MvPolynomial.comp_aeval_apply jets zeroSlack (R.coeff 0)

/-- If the complete expansion of the padded ODE vanishes, its outer degree
zero component is the claimed ordinary formal power series equation. -/
theorem extract_euler_ode {q : ℕ}
    {R : Polynomial (MvPolynomial (Fin (q + 1)) ℂ)}
    {jets : Fin (q + 1) → TailSeries} {rate : ℝ} {S : PowerSeries ℂ}
    (hjets : ∀ j, zeroSlack (jets j) = (euler rate)^[j.val] S)
    (hz : paddedEvaluation R jets = 0) :
    (R.coeff 0).aeval (fun j => (euler rate)^[j.val] S) = 0 := by
  rw [show (fun j => (euler rate)^[j.val] S) = (fun j => zeroSlack (jets j)) from
    funext fun j => (hjets j).symm, ← zeroSlack_paddedEvaluation R jets, hz, map_zero]

end AsianOption
