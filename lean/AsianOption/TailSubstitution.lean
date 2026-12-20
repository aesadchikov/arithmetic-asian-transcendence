import AsianOption.TailUniqueness
import Mathlib.Topology.Algebra.MvPolynomial

open Filter
open scoped Topology

namespace AsianOption

/-- Substitution into a constant-coefficient polynomial preserves a scaled
error tending to zero when both sets of jets have finite limits. -/
theorem tendsto_scaled_eval_sub {ι : Type*}
    (P : MvPolynomial ι ℂ) (scale : ℝ → ℂ) {f g : ι → ℝ → ℂ} {a b : ι → ℂ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (a i))) (hg : ∀ i, Tendsto (g i) atTop (𝓝 (b i)))
    (hfg : ∀ i, Tendsto (fun t => (f i t - g i t) * scale t) atTop (𝓝 0)) :
    Tendsto (fun t =>
      (P.eval (fun i => f i t) - P.eval (fun i => g i t)) * scale t) atTop (𝓝 0) := by
  have heval (Q : MvPolynomial ι ℂ) :
      Tendsto (fun t => Q.eval (fun i => g i t)) atTop (𝓝 (Q.eval b)) :=
    Q.continuous_eval.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hg)
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq =>
    convert hp.add hq using 1
    · funext t
      simp only [map_add]
      ring
    · simp
  | mul_X P i hp =>
    have h := (hp.mul (hf i)).add ((heval P).mul (hfg i))
    convert h using 1
    · funext t
      simp only [map_mul, MvPolynomial.eval_X]
      ring
    · simp

/-- When the exact jets solve the ODE, the substituted truncations give
an exponentially small evaluation at every cutoff allowed by their error. -/
theorem tendsto_scaled_eval_of_relation {ι : Type*}
    (P : MvPolynomial ι ℂ) (scale : ℝ → ℂ) {f g : ι → ℝ → ℂ} {a b : ι → ℂ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (a i))) (hg : ∀ i, Tendsto (g i) atTop (𝓝 (b i)))
    (hfg : ∀ i, Tendsto (fun t => (f i t - g i t) * scale t) atTop (𝓝 0))
    (hODE : ∀ᶠ t : ℝ in atTop, P.eval (fun i => f i t) = 0) :
    Tendsto (fun t => P.eval (fun i => g i t) * scale t) atTop (𝓝 0) := by
  have h := (tendsto_scaled_eval_sub P scale hf hg hfg).neg
  simp only [neg_zero] at h
  apply h.congr'
  filter_upwards [hODE] with t ht
  simp [ht]

end AsianOption
