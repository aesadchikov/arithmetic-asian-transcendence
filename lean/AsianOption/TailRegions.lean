import AsianOption.DominantFixing
import AsianOption.TailRemainder

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace AsianOption

private theorem integral_of_cover_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    {S : Set X} (hS : MeasurableSet S) (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i))
    (hcover : ∀ y ∈ S, ∃ i, y ∈ U i) :
    (∫ y in S, f y ∂μ) ≤ ∑ i, ∫ y in U i, f y ∂μ := by
  classical
  rw [← integral_indicator hS]
  calc
    _ ≤ ∫ y, ∑ i, (U i).indicator f y ∂μ := by
      refine integral_mono (hf.indicator hS)
        (integrable_finsetSum _ (fun i _ => hf.indicator (hU i))) ?_
      intro y
      have hnonneg (i : ι) : 0 ≤ (U i).indicator f y := indicator_nonneg (fun _ _ => hf0 _) _
      by_cases hy : y ∈ S
      · obtain ⟨i, hi⟩ := hcover y hy
        rw [indicator_of_mem hy, ← indicator_of_mem hi f]
        exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
      · rw [indicator_of_notMem hy]
        exact Finset.sum_nonneg fun j _ => hnonneg j
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hf.indicator (hU i))]
      exact Finset.sum_congr rfl fun i _ => integral_indicator (hU i)

/-- The region in the centered later increments where fixing `i` attains
the maximum, allowing ties. -/
def dominantFixingRegion {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) :
    Set (Fin (n + 1) → ℝ) :=
  {y | let w (j : Fin (n + 1)) := p.logDrift * gap p j.succ + y j
       ∀ k, logFixing p (Fin.cons 0 w) k ≤ logFixing p (Fin.cons 0 w) i}

theorem measurableSet_dominantFixingRegion {n : ℕ} (p : Parameters n) (i : Fin (n + 2)) :
    MeasurableSet (dominantFixingRegion p i) := by
  let L (k : Fin (n + 2)) (y : Fin (n + 1) → ℝ) :=
    logFixing p (Fin.cons 0 (fun j => p.logDrift * gap p j.succ + y j)) k
  have hw : Continuous (fun y : Fin (n + 1) → ℝ =>
      Fin.cons (α := fun _ => ℝ) 0 (fun j => p.logDrift * gap p j.succ + y j)) := by
    refine continuous_pi fun j => Fin.cases ?_ (fun j => ?_) j
    · exact continuous_const
    · exact continuous_const.add (continuous_apply _)
  have hc (k : Fin (n + 2)) : Continuous (L k) := (continuous_logFixing p k).comp hw
  have he : dominantFixingRegion p i = ⋂ k : Fin (n + 2), {y | L k y ≤ L i y} := by
    ext y
    simp [dominantFixingRegion, L]
  rw [he]
  exact MeasurableSet.iInter fun k => measurableSet_le (hc k).measurable (hc i).measurable

theorem mem_some_dominantFixingRegion {n : ℕ} (p : Parameters n) (y : Fin (n + 1) → ℝ) :
    ∃ i : Fin (n + 2), y ∈ dominantFixingRegion p i := by
  let w (j : Fin (n + 1)) := p.logDrift * gap p j.succ + y j
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 2)))
    (logFixing p (Fin.cons 0 w)) Finset.univ_nonempty
  exact ⟨i, fun k => hi k (Finset.mem_univ k)⟩

theorem integrable_centeredLogAverageKernel {n : ℕ} (p : Parameters n) (z : ℂ) :
    Integrable (centeredLogAverageKernel p z) := by
  let u : ℝ := incrementVariance p 0
  let v (i : Fin (n + 1)) := incrementVariance p i.succ
  let V := terminalVariance p
  let g (y : Fin (n + 1) → ℝ) := ∏ i, gaussianPDFReal 0 (v i) (y i)
  let A := ‖Complex.exp (z^2 / (2 * (V : ℂ)))‖ * Real.exp (z.im^2 / (2 * u))
  have hg : Integrable g := by
    simpa only [g, MeasureTheory.volume_pi] using
      Integrable.fintype_prod (fun i => integrable_gaussianPDFReal 0 (v i))
  have hcont : Continuous (centeredLogAverageKernel p z) := by
    have hc : Continuous (fun y : Fin (n + 1) → ℝ =>
        logAverageMean p (fun j => p.logDrift * gap p j.succ + y j)) :=
      (continuous_logAverageMean p).comp (continuous_pi fun j => continuous_const.add (continuous_apply j))
    have hg' : Continuous g := by
      unfold g
      apply continuous_finsetProd
      intro i _
      unfold gaussianPDFReal
      fun_prop
    unfold centeredLogAverageKernel gaussianKernel
    change Continuous (fun y => Complex.exp (z^2 / (2 * (V : ℂ))) *
      Complex.exp (-((z + (terminalMean p : ℂ)) -
        (logAverageMean p (fun j => p.logDrift * gap p j.succ + y j) : ℂ))^2 / (2 * (u : ℂ))) *
      (g y : ℂ))
    fun_prop
  refine (hg.const_mul A).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  let w (j : Fin (n + 1)) := p.logDrift * gap p j.succ + y j
  change ‖Complex.exp (z^2 / (2 * (V : ℂ))) *
    gaussianKernel u (logAverageMean p w) (z + (terminalMean p : ℂ)) * (g y : ℂ)‖ ≤ A * g y
  have hu : 0 < u := mul_pos (pow_pos p.positiveVolatility 2) (gap_pos p 0)
  have hgy : 0 ≤ g y := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hgy, norm_gaussianKernel,
    Complex.add_im, Complex.ofReal_im, add_zero]
  dsimp only [A]
  have hex : Real.exp (-((z + (terminalMean p : ℂ)).re - logAverageMean p w)^2 / (2 * u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  gcongr
  exact mul_le_of_le_one_left (Real.exp_pos _).le hex

theorem integral_norm_centeredEarlier_le {n : ℕ} (p : Parameters n) (T K : ℝ) :
    ∀ᶠ a : ℝ in atTop, ∀ z : ℂ, z.re = a → |z.im| ≤ T →
      ∀ S : Set (Fin (n + 1) → ℝ), MeasurableSet S →
        (∀ y ∈ S, ∃ i : Fin (n + 1), y ∈ dominantFixingRegion p i.castSucc) →
          (∫ y in S, ‖centeredLogAverageKernel p z y‖) ≤ (n + 1 : ℝ) * Real.exp (-(K * a)) := by
  have hfix (i : Fin (n + 1)) :
      ∀ᶠ a : ℝ in atTop, ∀ z : ℂ, z.re = a → |z.im| ≤ T →
        (∫ y in dominantFixingRegion p i.castSucc, ‖centeredLogAverageKernel p z y‖) ≤
          Real.exp (-(K * a)) := by
    obtain ⟨c, hc, D, _, C, hC, hbound⟩ := integral_norm_dominantFixing_le p i T
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop C,
      eventually_ge_atTop ((D + K + 1) / c)] with a ha hCa haq z hz hT
    have hq : -c * a^2 + D * a ≤ -(K * a) - a := by
      nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp haq) ha]
    have hCe : C ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h := hbound z (hz.symm ▸ ha) hT _ (measurableSet_dominantFixingRegion p _)
      (fun _ hy => hy)
    rw [hz] at h
    calc
      _ ≤ C * Real.exp (-c * a^2 + D * a) := h
      _ ≤ Real.exp a * Real.exp (-(K * a) - a) :=
        mul_le_mul hCe (Real.exp_le_exp.mpr hq) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  filter_upwards [Filter.eventually_all.mpr hfix] with a ha z hz hT S hS hS'
  refine (integral_of_cover_le (integrable_centeredLogAverageKernel p z).norm (fun _ => norm_nonneg _)
    hS (fun i : Fin (n + 1) => dominantFixingRegion p i.castSucc)
    (fun i => measurableSet_dominantFixingRegion p i.castSucc) hS').trans ?_
  calc
    _ ≤ ∑ _i : Fin (n + 1), Real.exp (-(K * a)) := Finset.sum_le_sum fun i _ => ha i z hz hT
    _ = _ := by simp

theorem integrable_shiftedLogAverageKernel {n : ℕ} (p : Parameters n) (z : ℂ) :
    Integrable (shiftedLogAverageKernel p z) := by
  let δ (i : Fin (n + 1)) := (incrementVariance p i.succ : ℝ) * (z.re / terminalVariance p)
  have he : shiftedLogAverageKernel p z = centeredLogAverageKernel p z ∘ (· + δ) :=
    funext (shiftedLogAverageKernel_eq_centered p z)
  rw [he]
  exact (measurePreserving_add_right volume δ).integrable_comp_of_integrable
    (integrable_centeredLogAverageKernel p z)

private theorem shiftedRatioSum_le_of_terminal_dominant {n : ℕ} (p : Parameters n) (a : ℝ)
    (y : Fin (n + 1) → ℝ)
    (hy : y + (fun i => (incrementVariance p i.succ : ℝ) * (a / terminalVariance p)) ∈
      dominantFixingRegion p (Fin.last (n + 1))) :
    shiftedRatioSum p a y ≤ (n + 1 : ℝ) := by
  unfold shiftedRatioSum earlierRatios
  calc
    _ ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hy i.castSucc))
    _ = _ := by simp

/-- Beyond a linearly growing region in centered coordinates, the full
integrand contributes less than any specified exponential in log strike. -/
theorem integral_norm_shifted_outer_le {n : ℕ} (p : Parameters n) (T K : ℝ) :
    ∃ C ≥ 0, ∀ᶠ a : ℝ in atTop, ∀ z : ℂ, z.re = a → |z.im| ≤ T →
      ∀ S : Set (Fin (n + 1) → ℝ), MeasurableSet S →
        (∀ y ∈ S, slowRate p / 4 * a ≤ ∑ i, |y i|) →
        (∫ y in S, ‖shiftedLogAverageKernel p z y‖) ≤ C * Real.exp (-(K * a)) := by
  let L := Real.log (n + 2)
  let V := terminalVariance p
  let k := max 0 (L / V + K) / (slowRate p / 4)
  have hr : 0 < slowRate p / 4 := by linarith [slowRate_pos p]
  have hk : 0 ≤ k := div_nonneg (le_max_left _ _) hr.le
  have hscale : L / V + K ≤ k * (slowRate p / 4) := by
    dsimp only [k]
    rw [div_mul_cancel₀ _ hr.ne']
    exact le_max_right _ _
  obtain ⟨C, hC, hterm⟩ := integral_norm_shifted_terminal_le p (T := T) hk
  refine ⟨C + (n + 1 : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), integral_norm_centeredEarlier_le p T K] with a ha hprev
    z hz hT S hS hS'
  let δ (j : Fin (n + 1)) := (incrementVariance p j.succ : ℝ) * (a / V)
  let U := (· + δ) ⁻¹' dominantFixingRegion p (Fin.last (n + 1))
  have hU : MeasurableSet U :=
    (measurableSet_dominantFixingRegion p _).preimage (measurable_add_const δ)
  let S₁ := S ∩ U
  let S₂ := S \ U
  have hS₁ : MeasurableSet S₁ := hS.inter hU
  have hS₂ : MeasurableSet S₂ := hS.diff hU
  have hsplit : S = S₁ ∪ S₂ := by ext y; simp [S₁, S₂]
  have hdis : Disjoint S₁ S₂ := by
    refine Set.disjoint_left.mpr fun y h₁ h₂ => ?_
    exact h₂.2 h₁.2
  have hint := (integrable_shiftedLogAverageKernel p z).norm
  rw [hsplit, setIntegral_union hdis hS₂ hint.integrableOn hint.integrableOn]
  have h₁ : (∫ y in S₁, ‖shiftedLogAverageKernel p z y‖) ≤ C * Real.exp (-(K * a)) := by
    have h := hterm z (hz.symm ▸ ha) hT (slowRate p / 4 * a) S₁ hS₁ (fun y hy => hS' y hy.1)
      (fun y hy => hz.symm ▸ shiftedRatioSum_le_of_terminal_dominant p a y hy.2)
    change (∫ y in S₁, ‖shiftedLogAverageKernel p z y‖) ≤
      C * Real.exp (L / V * z.re) * Real.exp (-(k * (slowRate p / 4 * a))) at h
    rw [hz, mul_assoc, ← Real.exp_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hscale ha])) hC)
  have h₂ : (∫ y in S₂, ‖shiftedLogAverageKernel p z y‖) ≤
      (n + 1 : ℝ) * Real.exp (-(K * a)) := by
    let W := (· + δ) '' S₂
    have hme : MeasurableEmbedding (· + δ) :=
      (Homeomorph.addRight δ).isClosedEmbedding.measurableEmbedding
    have hW : MeasurableSet W := hme.measurableSet_image' hS₂
    have hshift :
        (∫ y in S₂, ‖shiftedLogAverageKernel p z y‖) =
          ∫ y in W, ‖centeredLogAverageKernel p z y‖ := by
      rw [(measurePreserving_add_right volume δ).setIntegral_image_emb hme]
      apply integral_congr_ae
      exact ae_of_all _ fun y => congrArg norm (by
        rw [shiftedLogAverageKernel_eq_centered p z y, hz])
    rw [hshift]
    refine hprev z hz hT W hW ?_
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_some_dominantFixingRegion p (x + δ)
    have hlast : i ≠ Fin.last (n + 1) := by
      intro h
      subst i
      exact hx.2 hi
    refine ⟨i.castPred hlast, ?_⟩
    simpa using hi
  rw [add_mul]
  exact add_le_add h₁ h₂

/-- The order-`M` Taylor approximation can be integrated over the whole
space, with the same strip remainder as on the region of small ratios. -/
theorem norm_integral_shifted_sub_taylor_le {n : ℕ} (p : Parameters n) (M : ℕ) (T : ℝ) :
    ∃ C ≥ 0, ∀ᶠ a : ℝ in atTop, ∀ z : ℂ, z.re = a → |z.im| ≤ T →
      ‖(∫ y, shiftedLogAverageKernel p z y) -
        ∑ j ∈ Finset.range (M + 1), ∫ y, shiftedTaylorTerm p j z y‖ ≤
        C * (1 + a)^(M + 1) * Real.exp (-(slowRate p * a) * (M + 1)) := by
  let k : ℝ := 4 * (M + 1 : ℝ)
  let rate := slowRate p * (M + 1 : ℝ)
  have hk : 0 ≤ k := by positivity
  obtain ⟨Cg, hCg, hgood⟩ := norm_integral_shifted_remainder_le p M (T := T)
  obtain ⟨Co, hCo, houter⟩ := integral_norm_shifted_outer_le p T rate
  choose Ct hCt ht using
    fun j : ℕ => norm_integral_shifted_taylorTerm_le p j (T := T) hk
  let C := Cg + Co + ∑ j ∈ Finset.range (M + 1), Ct j
  have hC : 0 ≤ C :=
    add_nonneg (add_nonneg hCg hCo) (Finset.sum_nonneg fun j _ => hCt j)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_shiftedRatioSum_le_tailTaylorRadius p T, houter] with a ha hsmall ho z hz hT
  let S : Set (Fin (n + 1) → ℝ) := {y | (∑ i, |y i|) ≤ slowRate p / 4 * a}
  have hs : MeasurableSet S := by
    refine measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ =>
      (show Continuous (fun y : Fin (n + 1) → ℝ => |y i|) from
        (continuous_apply i).abs).measurable
  let E := Real.exp (-(slowRate p * a) * (M + 1))
  let B := (1 + a)^(M + 1) * E
  let f := shiftedLogAverageKernel p z
  let g (j : ℕ) := shiftedTaylorTerm p j z
  have hf : Integrable f := integrable_shiftedLogAverageKernel p z
  have hg (j : ℕ) : Integrable (g j) := integrable_shiftedTaylorTerm p j (hz.symm ▸ ha)
  have hS (y : Fin (n + 1) → ℝ) (hy : y ∈ S) :
      shiftedRatioSum p z.re y ≤ tailTaylorRadius (tailLinearCoefficient p z z.re y) := by
    rw [hz]
    exact hsmall z hz hT y hy
  have hSc (y : Fin (n + 1) → ℝ) (hy : y ∈ Sᶜ) : slowRate p / 4 * a ≤ ∑ i, |y i| :=
    le_of_lt (lt_of_not_ge hy)
  have hgsum : Integrable (fun y => ∑ j ∈ Finset.range (M + 1), g j y) :=
    integrable_finsetSum _ (fun j _ => hg j)
  have hG : ‖(∫ y in S, f y) - ∑ j ∈ Finset.range (M + 1), ∫ y in S, g j y‖ ≤ Cg * B := by
    rw [← integral_finsetSum _ (fun j _ => (hg j).restrict),
      ← integral_sub hf.restrict hgsum.restrict]
    have h := hgood z (hz.symm ▸ ha) hT S hs hS
    rw [hz] at h
    convert h using 1
    · congr 1
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      simp only [f, g, shiftedLogAverageKernel, shiftedTaylorTerm, ← Finset.mul_sum, mul_sub, hz]
    · dsimp only [B, E]
      ring
  have hO : ‖∫ y in Sᶜ, f y‖ ≤ Co * B := by
    refine (norm_integral_le_integral_norm _).trans ((ho z hz hT _ hs.compl hSc).trans ?_)
    have hE : E = Real.exp (-(rate * a)) := by dsimp only [E, rate]; congr 1; ring
    rw [← hE]
    dsimp only [B]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hCo (one_le_pow₀ (by linarith))) (Real.exp_pos _).le
  have hterm (j : ℕ) (hj : j ∈ Finset.range (M + 1)) :
      ‖∫ y in Sᶜ, g j y‖ ≤ Ct j * B := by
    have h := ht j z (hz.symm ▸ ha) hT (slowRate p / 4 * a) Sᶜ hs.compl hSc
    change ‖∫ y in Sᶜ, g j y‖ ≤
      Ct j * (1 + z.re)^j * Real.exp (-(slowRate p * z.re) * j) *
        Real.exp (-(k * (slowRate p / 4 * a))) at h
    rw [hz, show -(k * (slowRate p / 4 * a)) = -(slowRate p * a) * (M + 1) by
      dsimp only [k]; ring] at h
    have hp : (1 + a)^j ≤ (1 + a)^(M + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_of_lt (Finset.mem_range.mp hj))
    have he : Real.exp (-(slowRate p * a) * j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (slowRate_pos p).le ha)) (Nat.cast_nonneg _))
    apply h.trans
    change _ ≤ Ct j * ((1 + a)^(M + 1) * E)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (mul_le_of_le_one_right (mul_nonneg (hCt j) (by positivity)) he).trans
      (mul_le_mul_of_nonneg_left hp (hCt j))
  have hTs : ‖∑ j ∈ Finset.range (M + 1), ∫ y in Sᶜ, g j y‖ ≤
      (∑ j ∈ Finset.range (M + 1), Ct j) * B := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hf' := integral_add_compl (s := S) hs hf
  have hg' (j : ℕ) := integral_add_compl (s := S) hs (hg j)
  change ‖(∫ y, f y) - ∑ j ∈ Finset.range (M + 1), ∫ y, g j y‖ ≤ _
  rw [← hf']
  simp_rw [← hg', Finset.sum_add_distrib]
  rw [show (∫ y in S, f y) + (∫ y in Sᶜ, f y) -
      ((∑ j ∈ Finset.range (M + 1), ∫ y in S, g j y) +
        (∑ j ∈ Finset.range (M + 1), ∫ y in Sᶜ, g j y)) =
      ((∫ y in S, f y) - ∑ j ∈ Finset.range (M + 1), ∫ y in S, g j y) +
      ((∫ y in Sᶜ, f y) - ∑ j ∈ Finset.range (M + 1), ∫ y in Sᶜ, g j y) by ring]
  refine ((norm_add_le _ _).trans
    (add_le_add hG ((norm_sub_le _ _).trans (add_le_add hO hTs)))).trans_eq ?_
  dsimp only [C, B, E]
  ring

end AsianOption
