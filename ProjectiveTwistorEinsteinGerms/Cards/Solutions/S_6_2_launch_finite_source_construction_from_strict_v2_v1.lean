module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_launch_finite_source_construction_from_strict_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_launch_finite_source_normalization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_fnc_analytic_supply_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_direct_cartan_taylor_construction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_transport_bc_of_exp_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_exp_flow_supply

/-!
# Proof of `T_6_2_launch_finite_source_construction_from_strict_v2`

Applies the existing pointwise closed finite-normalization and exponential-flow cards directly to
each strict V2 transcript `E` via `hExStrict.1 : HasSec5ExecutionTranscript P a E`, keeping
`HasStrictSec5ExecutionTranscriptV2 P a E`, `HasAnalyticSec5Readouts a E`, and
`HasMarkedReadoutMetrics a E` explicitly attached to the same `E` in the conclusion.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_2_launch_finite_source_construction_from_strict_v2_v1
    (hFinite : T_6_2_launch_finite_source_normalization)
    (hAnalytic : T_6_2_fnc_analytic_supply_v2)
    (hCartanTaylor : T_6_3_direct_cartan_taylor_construction)
    (hTransportBC : T_6_2_transport_bc_of_exp_flow)
    (hExpFlow : T_6_2_exp_flow_supply) :
    T_6_2_launch_finite_source_construction_from_strict_v2 := by
  intro hStrict
  obtain ⟨P, hP, hC, hE⟩ := hStrict
  refine ⟨P, hP, hC, fun k a ha => ?_⟩
  obtain ⟨E, hExStrict, hAn, hM⟩ := hE k a ha
  obtain ⟨W, B, hW, hB, hOpt⟩ := hAnalytic P hP k a ha
  obtain ⟨J, hJet⟩ := hCartanTaylor P k a W hW
  obtain ⟨F, hF⟩ := hFinite hExStrict.1 hW hB hJet hOpt
    (hTransportBC hExpFlow P k a E W J hExStrict.1 hM hW hJet)
  exact ⟨E, F, hExStrict, hAn, hM, hF⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
