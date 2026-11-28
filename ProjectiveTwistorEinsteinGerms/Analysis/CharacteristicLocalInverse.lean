module

public import ProjectiveTwistorEinsteinGerms.Analysis.CharacteristicPhasePushforward
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CharacteristicLocalInverse

open Set Filter Metric CharacteristicPhasePushforward
open scoped Topology

/-- Constructed from the actual strict derivative identity,not supplied as an inverse field. -/
def chart (a b : ℝ) (M : ℂ) : OpenPartialHomeomorph PhaseSpace PhaseSpace :=
  (hasStrictFDerivAt_psi_zero_M a b M).toOpenPartialHomeomorph
    (f' := ContinuousLinearEquiv.refl ℂ PhaseSpace) (psi a b)

def xi (a b : ℝ) (M : ℂ) : PhaseSpace → PhaseSpace := (chart a b M).symm

theorem chart_apply (a b : ℝ) (M : ℂ) (p : PhaseSpace) : chart a b M p = psi a b p := rfl

theorem chart_zero_mem_source (a b : ℝ) (M : ℂ) : (0,M) ∈ (chart a b M).source :=
  (hasStrictFDerivAt_psi_zero_M a b M).mem_toOpenPartialHomeomorph_source
    (f' := ContinuousLinearEquiv.refl ℂ PhaseSpace)

theorem chart_zero_mem_target (a b : ℝ) (M : ℂ) : (0,M) ∈ (chart a b M).target := by
  simpa only [chart_apply,psi_zero_M] using (chart a b M).map_source (chart_zero_mem_source a b M)

theorem xi_psi (a b : ℝ) (M : ℂ) (p : PhaseSpace) (hp : p ∈ (chart a b M).source) :
    xi a b M (psi a b p) = p := by
  simpa only [chart_apply,xi] using (chart a b M).left_inv hp

theorem psi_xi (a b : ℝ) (M : ℂ) (p : PhaseSpace) (hp : p ∈ (chart a b M).target) :
    psi a b (xi a b M p) = p := by
  simpa only [chart_apply,xi] using (chart a b M).right_inv hp

theorem xi_zero_M (a b : ℝ) (M : ℂ) : xi a b M (0,M) = (0,M) := by
  simpa only [psi_zero_M] using xi_psi a b M (0,M) (chart_zero_mem_source a b M)

theorem xi_analyticAt_zero_M (a b : ℝ) (M : ℂ) : AnalyticAt ℂ (xi a b M) (0,M) := by
  have h := (chart a b M).analyticAt_symm' (i := ContinuousLinearEquiv.refl ℂ PhaseSpace)
    (chart_zero_mem_source a b M) (psi_analyticAt_zero_M a b M)
    (hasFDerivAt_psi_zero_M a b M).fderiv
  simpa only [chart_apply,psi_zero_M,xi] using h

theorem xi_hasStrictFDerivAt_zero_M (a b : ℝ) (M : ℂ) :
    HasStrictFDerivAt (xi a b M) (ContinuousLinearMap.id ℂ PhaseSpace) (0,M) := by
  have h := (hasStrictFDerivAt_psi_zero_M a b M).to_localInverse
    (f' := ContinuousLinearEquiv.refl ℂ PhaseSpace)
  simpa [HasStrictFDerivAt.localInverse_def,psi_zero_M,xi,chart] using! h

/-- A genuine positive target neighborhood where the actual inverse,phase domain and field bridge coexist. -/
theorem actual_inverse_target_neighborhood (a b : ℝ) (M : ℂ) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ p ∈ ball ((0,M) : PhaseSpace) epsilon,
      p ∈ (chart a b M).target ∧ AnalyticAt ℂ (xi a b M) p ∧
      AnalyticAt ℂ (psi a b) (xi a b M p) ∧ psi a b (xi a b M p) = p ∧
      ∀ A : ℝ, fderiv ℂ (psi a b) (xi a b M p)
        (ActualScalarCharacteristicField.vectorField A a b (xi a b M p)) = (-(A : ℂ),0) := by
  obtain ⟨eta,heta,hphase⟩ := actual_phase_coordinate_domain a b
  have hc : ContinuousAt (fun p => yMap (xi a b M p)) ((0,M) : PhaseSpace) :=
    (yMap_analyticAt _).continuousAt.comp (xi_analyticAt_zero_M a b M).continuousAt
  have hy : ∀ᶠ p in 𝓝 ((0,M) : PhaseSpace), yMap (xi a b M p) ∈ ball (0 : ℂ) eta :=
    hc (by simpa [xi_zero_M,yMap] using ball_mem_nhds (0 : ℂ) heta)
  have ht : (chart a b M).target ∈ 𝓝 ((0,M) : PhaseSpace) :=
    (chart a b M).open_target.mem_nhds (chart_zero_mem_target a b M)
  have hn : ∀ᶠ p in 𝓝 ((0,M) : PhaseSpace), p ∈ (chart a b M).target ∧
      AnalyticAt ℂ (xi a b M) p ∧ yMap (xi a b M p) ∈ ball (0 : ℂ) eta := by
    filter_upwards [ht,(xi_analyticAt_zero_M a b M).eventually_analyticAt,hy] with p hp ha hd
    exact ⟨hp,ha,hd⟩
  obtain ⟨epsilon,hepsilon,hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨epsilon,hepsilon,?_⟩
  intro p hp
  rcases hsub hp with ⟨htarget,hxa,hyphase⟩
  rcases hphase (xi a b M p) hyphase with ⟨hpa,hfield⟩
  exact ⟨htarget,hxa,hpa,psi_xi a b M p htarget,hfield⟩

end ProjectiveTwistorEinsteinGerms.CharacteristicLocalInverse
