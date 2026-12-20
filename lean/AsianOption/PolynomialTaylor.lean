import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight

namespace AsianOption

open MvPolynomial

variable {ι R A : Type*} [CommRing R] [CommRing A]

/-- Express a polynomial in the increments about the center `x`. -/
noncomputable def translatedPolynomial (f : R →+* A) (x : ι → A) :
    MvPolynomial ι R →+* MvPolynomial ι A :=
  eval₂Hom (C.comp f) (fun i => C (x i) + X i)

theorem eval_translatedPolynomial (f : R →+* A) (x y : ι → A) (P : MvPolynomial ι R) :
    eval y (translatedPolynomial f x P) = eval₂ f (fun i => x i + y i) P := by
  unfold translatedPolynomial
  change eval y (eval₂ (C.comp f) _ P) = _
  rw [eval₂_comp_left (eval y)]
  congr 1
  · ext a
    simp
  · funext i
    simp

@[simp] theorem constantCoeff_translatedPolynomial (f : R →+* A) (x : ι → A)
    (P : MvPolynomial ι R) :
    constantCoeff (translatedPolynomial f x P) = eval₂ f x P := by
  unfold translatedPolynomial
  change constantCoeff (eval₂ (C.comp f) _ P) = _
  rw [eval₂_comp_left constantCoeff]
  congr 1
  · ext a
    simp
  · funext i
    simp

theorem coeff_single_translatedPolynomial (f : R →+* A) (x : ι → A) (P : MvPolynomial ι R)
    (i : ι) :
    (translatedPolynomial f x P).coeff (Finsupp.single i 1) = eval₂ f x (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      have h : (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 := by
        intro hz
        have := DFunLike.congr_fun hz i
        simp at this
      simp [translatedPolynomial, coeff_C, h]
  | add P Q hP hQ =>
      simp [hP, hQ, eval₂_add]
  | mul_X P j hP =>
      rw [map_mul, show translatedPolynomial f x (X j) = C (x j) + X j by
        simp [translatedPolynomial], mul_add, MvPolynomial.coeff_add, mul_comm _ (C (x j)),
        coeff_C_mul, hP, coeff_mul_X', pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]
      by_cases h : i = j
      · subst j
        simp [← constantCoeff_eq]
        ring
      · simp [Ne.symm h, pderiv_X_of_ne (Ne.symm h)]
        ring


/-- Retain the terms of total degree at least two in the increment variables. -/
noncomputable def nonlinearPart (P : MvPolynomial ι A) : MvPolynomial ι A := by
  classical
  exact ∑ d ∈ P.support.filter (fun d => 2 ≤ d.sum fun _ n => n), monomial d (P.coeff d)

theorem coeff_nonlinearPart (P : MvPolynomial ι A) (d : ι →₀ ℕ) :
    (nonlinearPart P).coeff d = if 2 ≤ d.sum (fun _ n => n) then P.coeff d else 0 := by
  classical
  rw [nonlinearPart, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  by_cases h : 2 ≤ d.sum (fun _ n => n)
  · by_cases hd : d ∈ P.support
    · simp [h, hd]
    · simp [h, hd, notMem_support_iff.mp hd]
  · simp [h]

theorem nonlinearPart_degree (P : MvPolynomial ι A) (d : ι →₀ ℕ) (hd : d ∈ (nonlinearPart P).support) :
    2 ≤ d.sum (fun _ n => n) := by
  rw [mem_support_iff, coeff_nonlinearPart] at hd
  split_ifs at hd with h
  · exact h
  · exact False.elim (hd rfl)

theorem eq_constant_add_linear_add_nonlinear [Fintype ι] (P : MvPolynomial ι A) :
    P = C (P.coeff 0) + (∑ i, monomial (Finsupp.single i 1) (P.coeff (Finsupp.single i 1))) +
      nonlinearPart P := by
  classical
  ext d
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_nonlinearPart, coeff_sum, coeff_C]
  rcases Nat.lt_trichotomy (d.sum fun _ n => n) 1 with h | h | h
  · have hd : d = 0 := by
      have hz : d.sum (fun _ n => n) = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff d).mp hz
    subst d
    have hh (i : ι) : (Finsupp.single i 1 : ι →₀ ℕ) ≠ 0 := by
      intro he
      have := DFunLike.congr_fun he i
      simp at this
    simp [coeff_monomial, hh]
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp h
    classical
    rw [Finset.sum_eq_single i]
    · have hh : (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 := by
        intro he
        have := DFunLike.congr_fun he i
        simp at this
      simp [coeff_monomial, h, hh]
    · intro j _ hj
      have hh : (Finsupp.single j 1 : ι →₀ ℕ) ≠ Finsupp.single i 1 := by
        intro he
        have := DFunLike.congr_fun he j
        simp [hj] at this
      simp [coeff_monomial, hh]
    · simp
  · have hd : (0 : ι →₀ ℕ) ≠ d := by
      intro he
      subst d
      simp at h
    have hh (j : ι) : Finsupp.single j 1 ≠ d := by
      intro he
      subst d
      simp at h
    simp [coeff_monomial, hh, hd, show 2 ≤ d.sum (fun _ n => n) by omega]

end AsianOption
