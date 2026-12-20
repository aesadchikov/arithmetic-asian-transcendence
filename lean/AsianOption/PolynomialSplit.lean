import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace AsianOption

open MvPolynomial

/-- Move the distinguished time coordinate into the coefficient ring. -/
noncomputable def timeAsCoefficients (ι : Type*) :
    Polynomial (MvPolynomial ι ℂ) ≃ₐ[ℂ] MvPolynomial ι (Polynomial ℂ) :=
  (optionEquivLeft ℂ ι).symm.trans (optionEquivRight ℂ ι)

theorem eval_timeAsCoefficients {ι : Type*} (p : Polynomial (MvPolynomial ι ℂ))
    (t : ℂ) (v : ι → ℂ) :
    (timeAsCoefficients ι p).eval₂ (Polynomial.evalRingHom t) v =
      p.eval₂ (MvPolynomial.eval v) t := by
  let s := optionEquivLeft ℂ ι
  let q := s.symm p
  have hs : s q = p := s.apply_symm_apply p
  change (optionEquivRight ℂ ι q).eval₂ (Polynomial.evalRingHom t) v =
    p.eval₂ (MvPolynomial.eval v) t
  rw [← hs]
  let A := (MvPolynomial.eval₂Hom (Polynomial.evalRingHom t) v).comp
    (optionEquivRight ℂ ι).toRingHom
  let B := (Polynomial.eval₂RingHom (MvPolynomial.eval v) t).comp s.toRingHom
  have hAB : A = B := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change (optionEquivRight ℂ ι (MvPolynomial.C a)).eval₂ (Polynomial.evalRingHom t) v =
        (optionEquivLeft ℂ ι (MvPolynomial.C a)).eval₂ (MvPolynomial.eval v) t
      simp [optionEquivLeft_apply]
    · rintro (_ | i)
      · change (optionEquivRight ℂ ι (MvPolynomial.X none)).eval₂ (Polynomial.evalRingHom t) v =
          (optionEquivLeft ℂ ι (MvPolynomial.X none)).eval₂ (MvPolynomial.eval v) t
        simp [optionEquivLeft_apply]
      · change (optionEquivRight ℂ ι (MvPolynomial.X (some i))).eval₂ (Polynomial.evalRingHom t) v =
          (optionEquivLeft ℂ ι (MvPolynomial.X (some i))).eval₂ (MvPolynomial.eval v) t
        simp [optionEquivLeft_apply]
  exact congrArg (fun h : MvPolynomial (Option ι) ℂ →+* ℂ ↦ h q) hAB

/-- Separate the first coordinate of a polynomial into its time coefficients. -/
noncomputable def splitTime (m : ℕ) :
    MvPolynomial (Fin (m + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) (Polynomial ℂ) :=
  (MvPolynomial.finSuccEquiv ℂ m).trans (timeAsCoefficients (Fin m))

theorem eval_splitTime {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℂ) (t : ℂ)
    (v : Fin m → ℂ) :
    (splitTime m P).eval₂ (Polynomial.evalRingHom t) v = P.eval (Fin.cons t v) := by
  change (timeAsCoefficients (Fin m) (MvPolynomial.finSuccEquiv ℂ m P)).eval₂ _ _ = _
  rw [eval_timeAsCoefficients, ← Polynomial.eval_map, ← MvPolynomial.eval_eq_eval_mv_eval']


end AsianOption
