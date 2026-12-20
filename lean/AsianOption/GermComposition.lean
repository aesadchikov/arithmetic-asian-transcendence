import AmericanPut.Analysis.MeromorphicGerm

open Filter IntermediateField AmericanPut.Analysis
open AmericanPut.DifferentialAlgebra
open scoped Topology Differential

namespace AsianOption

open MeromorphicGerm

/-- Composition along an analytic map that sends a punctured neighborhood
into a punctured neighborhood. -/
noncomputable def composeGerm {z : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g z) (ht : Tendsto g (𝓝[≠] z) (𝓝[≠] g z)) :
    MeromorphicGerm (g z) →ₐ[ℂ] MeromorphicGerm z where
  toFun x := ⟨x.val.compTendsto g ht, by
    obtain ⟨f, hf, rfl⟩ := exists_ofFunction x
    exact ⟨f ∘ g, hf.comp_analyticAt hg, (Germ.coe_compTendsto f ht).symm⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    obtain ⟨f, hf, rfl⟩ := exists_ofFunction x
    obtain ⟨k, hk, rfl⟩ := exists_ofFunction y
    rfl
  map_mul' x y := by
    obtain ⟨f, hf, rfl⟩ := exists_ofFunction x
    obtain ⟨k, hk, rfl⟩ := exists_ofFunction y
    rfl
  commutes' _ := rfl

@[simp] theorem composeGerm_ofFunction {z : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g z) (ht : Tendsto g (𝓝[≠] z) (𝓝[≠] g z))
    (f : ℂ → ℂ) (hf : MeromorphicAt f (g z)) :
    composeGerm hg ht (ofFunction f hf) = ofFunction (f ∘ g) (hf.comp_analyticAt hg) := by
  apply Subtype.ext
  exact Germ.coe_compTendsto f ht

theorem diff_composeGerm {z : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g z) (ht : Tendsto g (𝓝[≠] z) (𝓝[≠] g z))
    (x : MeromorphicGerm (g z)) :
    (composeGerm hg ht x)′ =
      composeGerm hg ht x′ * (ofFunction g hg.meromorphicAt)′ := by
  obtain ⟨f, hf, rfl⟩ := exists_ofFunction x
  rw [composeGerm_ofFunction, diff_ofFunction, diff_ofFunction f, composeGerm_ofFunction,
    diff_ofFunction g]
  apply Subtype.ext
  change (↑(_root_.deriv (f ∘ g)) : Germ (𝓝[≠] z) ℂ) =
    ↑((_root_.deriv f ∘ g) * _root_.deriv g)
  apply Germ.coe_eq.mpr
  filter_upwards [ht.eventually hf.eventually_analyticAt, hg.meromorphicAt.eventually_analyticAt]
    with w hw hw'
  exact (hw.differentiableAt.hasDerivAt.comp w hw'.differentiableAt.hasDerivAt).deriv

/-- The pullback of a differential field is closed under differentiation
when the derivative of the change of variable belongs to the pullback. -/
private theorem composeGerm_stable {z : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g z) (ht : Tendsto g (𝓝[≠] z) (𝓝[≠] g z))
    (F : IntermediateField ℂ (MeromorphicGerm (g z))) (hF : DerivationStable F)
    (hDer : (ofFunction g hg.meromorphicAt)′ ∈ F.map (composeGerm hg ht)) :
    DerivationStable (F.map (composeGerm hg ht)) := by
  rintro _ ⟨a, ha, rfl⟩
  change (composeGerm hg ht a)′ ∈ _
  rw [diff_composeGerm]
  exact mul_mem ⟨a′, hF ha, rfl⟩ hDer

/-- Composition preserves differential algebraicity when the change of
variable satisfies `g' = g`, as it does for the exponential. The result is
given over the constants, since the finite generating field includes `g`. -/
theorem isDA_compose_exp_change {z : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g z) (ht : Tendsto g (𝓝[≠] z) (𝓝[≠] g z))
    (hDer : (ofFunction g hg.meromorphicAt)′ = ofFunction g hg.meromorphicAt)
    {x : MeromorphicGerm (g z)} (hx : IsDA (rationalField (g z)) x) :
    IsDA ℂ (composeGerm hg ht x) := by
  classical
  obtain ⟨F, hFG, hFstable, hxF⟩ := hx.exists_finitely_generated_stable_field
  let E := F.restrictScalars ℂ
  let ρ := composeGerm hg ht
  have hEg : coordinate (g z) ∈ E :=
    F.algebraMap_mem ⟨_, mem_adjoin_simple_self ℂ _⟩
  have hE : E.FG := by
    obtain ⟨s, hs⟩ := hFG
    change (F.restrictScalars ℂ).FG
    rw [← hs, restrictScalars_adjoin_eq_sup]
    exact fg_sup (fg_adjoin_of_finite (Set.finite_singleton _)) (fg_adjoin_finset s)
  have hmap : (E.map ρ).FG := by
    obtain ⟨s, hs⟩ := hE
    refine ⟨s.image ρ, ?_⟩
    rw [Finset.coe_image, ← adjoin_map, hs]
  apply IsDA.of_finitely_generated_stable_field hmap
  · apply composeGerm_stable hg ht E hFstable
    rw [hDer]
    exact ⟨coordinate (g z), hEg, composeGerm_ofFunction hg ht id _⟩
  · exact ⟨x, hxF, rfl⟩

end AsianOption
