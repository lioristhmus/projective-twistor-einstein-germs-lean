module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_trial_graph_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_graph_extension_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_generated_stage_null_sky_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Filter Set FixedTangent
open scoped Topology

theorem S_5_moser_local_trial_graph_step_v1_v1
    (trialPtRest : T_5_moser_trial_point_restriction_v1)
    (localExt : T_5_moser_local_graph_extension_v1)
    (nullSky : T_5_moser_generated_stage_null_sky_v1) :
    T_5_moser_local_trial_graph_step_v1 := by
  intro P orient n B C lower stage nest point old logs regular flat
  have flatC : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z :=
    (trialPtRest.2.2 n P B C lower stage orient nest point old logs flat).2
  obtain ⟨δ, R₀, pos, wide, next⟩ :=
    localExt P orient n B C lower stage nest point old logs regular flat
  refine ⟨δ, R₀, pos, wide, ?_⟩
  intro r R hr small bound η hη nearby U f hol normalized graph
  obtain ⟨g, ag, step⟩ := next r R hr small bound U isOpen_ball (ball_subset_ball nearby)
    f hol normalized graph
  refine ⟨g, ag, step, ?_⟩
  let A : GenerationStage (n + 1) := { C with graph := g }
  exact nullSky P orient A stage r η hr hη flatC regular point ag
    (fun x hx => ⟨(step x hx).1.hol, (step x hx).1.action, (step x hx).1.four⟩)
    (fun x hx => (step x hx).2.2.2)

end ProjectiveTwistorEinsteinGerms.Cards
