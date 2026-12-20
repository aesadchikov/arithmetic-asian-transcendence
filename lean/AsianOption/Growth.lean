import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology

namespace AsianOption

/-- A coefficient lower bound obtained by keeping one positive Gaussian term. -/
noncomputable def gaussianTerm (a c : ℝ) (n : ℕ) : ℝ :=
  Real.exp (a * n + c * (n : ℝ)^2) / ↑n.factorial

/-- The Gevrey conclusion of Maillet's theorem, with an integer order. -/
def HasGevreyBound (u : ℕ → ℝ) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∃ s : ℕ,
    ∀ n : ℕ, |u n| ≤ C * A^n * (n.factorial : ℝ)^s

theorem noGevreyBound_of_gaussian {u : ℕ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hu : ∀ n, gaussianTerm a c n ≤ u n) : ¬ HasGevreyBound u := by
  rintro ⟨C, A, hC, hA, s, hbound⟩
  have hs : 0 < (s : ℝ) + 1 := by positivity
  have hc' : 0 < c / (2 * ((s : ℝ) + 1)) := by positivity
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def hc')
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (|a| + |Real.log A| + |Real.log C| + 1) / c)
  have he : ∀ᶠ n : ℕ in atTop, N ≤ n ∧ 1 ≤ n := by
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
    exact ⟨hn, hn1⟩
  obtain ⟨n, ⟨hn, hn1⟩, hlog⟩ := (he.and hsmall).exists
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfact : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log hf
    exact_mod_cast Nat.factorial_le_pow n
  have hupper := (hu n).trans ((le_abs_self _).trans (hbound n))
  have hl := Real.log_le_log (div_pos (Real.exp_pos _) hf) hupper
  rw [Real.log_div (Real.exp_pos _).ne' hf.ne', Real.log_exp,
    Real.log_mul (mul_pos hC (pow_pos hA _)).ne' (pow_pos hf _).ne',
    Real.log_mul hC.ne' (pow_pos hA _).ne', Real.log_pow, Real.log_pow] at hl
  have hlog' : Real.log (n : ℝ) ≤ c / (2 * ((s : ℝ) + 1)) * n := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hnpos.le, abs_of_nonneg (Real.log_nonneg hnR)]
      using hlog
  have hsmall' : ((s : ℝ) + 1) * Real.log (n : ℝ) ≤ c * n / 2 := by
    have := mul_le_mul_of_nonneg_left hlog' hs.le
    convert this using 1
    field_simp
  have hlinear : |a| + |Real.log A| + |Real.log C| < c * n / 2 := by
    have hn' : 2 * (|a| + |Real.log A| + |Real.log C| + 1) / c < (n : ℝ) :=
      hN.trans_le (by exact_mod_cast hn)
    have := (div_lt_iff₀ hc).mp hn'
    linarith
  have hquad := mul_le_mul_of_nonneg_right hsmall' hnpos.le
  have hlin := mul_lt_mul_of_pos_right hlinear hnpos
  have hfact' := mul_le_mul_of_nonneg_left hfact hs.le
  have ha := mul_le_mul_of_nonneg_right (neg_abs_le a) hnpos.le
  have hA' := mul_le_mul_of_nonneg_left (le_abs_self (Real.log A)) hnpos.le
  have hC' : Real.log C ≤ |Real.log C| * n :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hnR)
  nlinarith

end AsianOption
