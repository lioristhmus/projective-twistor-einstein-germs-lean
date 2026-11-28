module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_moser_component_of_stored_forward_jets
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter

open scoped Topology

private theorem chartNearMarkedSky {D : GenerationDomains} (d : HasCommonSkyBuffer D)
    (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) : D.chart i ∈ 𝓝 z := by
  obtain ⟨_,hD,_,opened,⟨δ,hδ,sub⟩,_⟩ := d
  obtain ⟨⟨hz0,hz1,hz3⟩,hz2,hz4⟩ := hz
  exact (opened i).mem_nhds (sub i
    ⟨by simpa [hz0] using hδ,by simpa [hz1] using hδ,by simpa [hz3] using hδ,hz2.trans_lt hD,hz4.trans_lt hD⟩)

/-- Read the finite stored coefficient on its own chart into the exact scalar
component used by the all-orders comparison. -/
private theorem finiteMoserComponent_of_storedForwardJets (N : ℕ) (i : K5Chart)
    (D : GenerationDomains) (dom : HasCommonSkyBuffer D)
    (X : StoredRayTuple (JetAlgebra N)) (Y Z : ℂ → StoredRayTuple ℂ)
    (read : ∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x))
    (j : Fin 5) (z : P9Pt) (hz : CompactModelSky z)
    (jets : ∀ᶠ x in 𝓝 z, jetTruncVec N (fun ε => storedMoser (Y ε) i false x) =
      jetTruncVec N (fun ε => storedMoser (Z ε) i false x)) :
    X (.moser i false j) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => Z ε (.moser i false j) x) := by
  filter_upwards [jets,chartNearMarkedSky dom i z hz] with x e hx
  exact (read (.moser i false j) x (dom.2.2.2.2.2.1 i j hx)).trans (congrFun e j)

/-- The card `T_6_3_finite_moser_component_of_stored_forward_jets`. -/
theorem S_6_3_finite_moser_component_of_stored_forward_jets_v1 :
    T_6_3_finite_moser_component_of_stored_forward_jets := by
  unfold T_6_3_finite_moser_component_of_stored_forward_jets
  intro N i D dom X Y Z read j z hz jets
  exact @finiteMoserComponent_of_storedForwardJets N i D dom X Y Z read j z hz jets

end ProjectiveTwistorEinsteinGerms.Cards
