module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Statement of `northGraphCovector_apply`. -/
def T_6_3_north_graph_covector_apply : Prop :=
  ∀ (q : K5Dir), ∀ (v : MPt), northGraphCovector q v = v (0, 0) + q 0 * v (1, 0) + q 1 * v (0, 1) + q 0 * q 1 * v (1, 1)

end ProjectiveTwistorEinsteinGerms.Cards
