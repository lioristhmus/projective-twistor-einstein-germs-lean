module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- Statement of `rechartHitAngleAnalytic`. -/
def T_6_3_rechart_hit_angle_analytic : Prop :=
  ∀ (a : Bool), ∀ (b : Bool), ∀ (s : ℂ), (a ≠ b → s ≠ 0) → AnalyticAt ℂ (rechartHitAngle a b) s

end ProjectiveTwistorEinsteinGerms.Cards
