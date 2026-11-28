module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_forward_of_marked_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_constructed_physical_moser_endpoint_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_moser_component_of_stored_forward_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_moser_forward_jets_of_constructed_endpoints
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_segment_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Topology.ContinuousMap.Compact
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem storedForwardOfMarkedMetricJets_proof (constructedPhysicalMoserEndpointJets : T_holo_segment_lift → T_6_jet_trunc_ring_hom → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_multivariate_comp_vec → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_constructed_physical_moser_endpoint_jets) (finiteMoserComponent_of_storedForwardJets : T_6_3_finite_moser_component_of_stored_forward_jets) (storedMoserForwardJets_of_constructedEndpoints : T_6_3_stored_moser_forward_jets_of_constructed_endpoints) (lift : T_holo_segment_lift)
    (ringJet : T_6_jet_trunc_ring_hom) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (basic : T_5_jet_coeff_basic)
    (comp : T_6_jet_multivariate_comp_vec) (clm : T_6_jet_coeff_clm_comp)
    (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    : StoredForwardOfMarkedMetricJets := by
  intro N P present g h F G l l' ρ σ R S normal normal' hR rad hS rad' joint phys D E bufD bufE Y Z
    prescribed X read i j z hz
  obtain ⟨Φ,Ψ,m,n,paths,ends⟩ := constructedPhysicalMoserEndpointJets lift ringJet commute reads basic comp
    clm ode coeff series tail N P present i z hz g h F G normal normal' hR rad hS rad' joint phys
  apply finiteMoserComponent_of_storedForwardJets N i D bufD X Y Z read j z hz
  exact storedMoserForwardJets_of_constructedEndpoints N P i z hz _ _ _ _ D E bufD bufE Y Z
    prescribed Φ Ψ m n paths ends

/-- The card `T_6_3_stored_forward_of_marked_metric_jets`. -/
theorem S_6_3_stored_forward_of_marked_metric_jets_v1
    (card_h1 : T_6_3_constructed_physical_moser_endpoint_jets)
    (card_h2 : T_6_3_finite_moser_component_of_stored_forward_jets)
    (card_h3 : T_6_3_stored_moser_forward_jets_of_constructed_endpoints)
    (card_h4 : T_holo_segment_lift)
    (card_h5 : T_6_jet_trunc_ring_hom)
    (card_h6 : T_6_amp_coeff_spatial_deriv)
    (card_h7 : T_6_jet_coeff_trunc_formula)
    (card_h8 : T_5_jet_coeff_basic)
    (card_h9 : T_6_jet_multivariate_comp_vec)
    (card_h10 : T_6_jet_coeff_clm_comp)
    (card_h11 : T_6_jet_ode_congruent)
    (card_h12 : T_6_3_taylor_coeff_bound)
    (card_h13 : T_6_3_taylor_hasSum)
    (card_h14 : T_6_3_geometric_tail) :
    T_6_3_stored_forward_of_marked_metric_jets := by
  unfold T_6_3_stored_forward_of_marked_metric_jets
  exact @storedForwardOfMarkedMetricJets_proof (fun _ _ _ _ _ _ _ _ _ _ _ => card_h1) card_h2 card_h3 card_h4 card_h5 card_h6 card_h7 card_h8 card_h9 card_h10 card_h11 card_h12 card_h13 card_h14

end ProjectiveTwistorEinsteinGerms.Cards
