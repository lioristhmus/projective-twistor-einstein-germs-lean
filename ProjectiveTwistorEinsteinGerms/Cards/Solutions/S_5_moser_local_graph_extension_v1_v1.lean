module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_graph_extension_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_normalized_trial_all_graph_laws_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_joint_scalar_tower_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Filter Set FixedTangent
open scoped Topology

theorem S_5_moser_local_graph_extension_v1_v1
    (allCharts : T_5_moser_normalized_trial_all_graph_laws_v1)
    (trialPtRest : T_5_moser_trial_point_restriction_v1)
    (jointTower : T_5_moser_joint_scalar_tower_v1) :
    T_5_moser_local_graph_extension_v1 := by
  intro P orient n B C lowerStage stage nested newPoint oldPoint logs holLogs flatB
  obtain ⟨point, flatC⟩ := trialPtRest.2.2 n P B C lowerStage stage orient nested
    newPoint oldPoint logs flatB
  obtain ⟨δ, R₀, pos, big, next⟩ := jointTower.2.2.2 n B C lowerStage stage nested point flatB flatC
  refine ⟨δ, R₀, pos, big, ?_⟩
  intro r R hr shrinks within U openU near f hol normalized graph
  obtain ⟨g, regular, step⟩ := next r R hr shrinks within U openU near f hol normalized graph
  refine ⟨g, regular, ?_⟩
  intro x hx
  obtain ⟨scalar, four, lower⟩ := step x hx
  refine ⟨scalar, four, lower, ?_⟩
  intro σ τ p hp
  apply allCharts C stage P orient flatC
    holLogs newPoint (fun i => g i x) x r hr scalar σ τ (trialDirection p)
  simpa [trialDirection] using hp

end ProjectiveTwistorEinsteinGerms.Cards
