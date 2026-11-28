module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Metric
open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback
open scoped Topology

/-- The spatial partial derivative of a jointly differentiable map. -/
def T_6_3_partial_fderiv_apply : Prop :=
  ∀ (Φ : ℂ × MPt → MPt), ∀ (ε : ℂ), ∀ (x : MPt), (DifferentiableAt ℂ Φ (ε, x)) → ∀ (v : MPt), fderiv ℂ (fun y => Φ (ε, y)) x v = fderiv ℂ Φ (ε, x) (0, v)

end ProjectiveTwistorEinsteinGerms.Cards
