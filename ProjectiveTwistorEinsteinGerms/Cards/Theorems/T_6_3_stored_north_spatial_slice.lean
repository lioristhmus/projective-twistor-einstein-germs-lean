module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- Fixing the parameters of the stored tuple leaves the same spatial analytic maps. -/
def T_6_3_stored_north_spatial_slice : Prop :=
  ∀ {k : ℕ}, ∀ {base : Set (GenerationParam k)}, ∀ {Tc : ℝ}, ∀ {D : GenerationDomains}, ∀ {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}, (∀ s, StoredRayAnalyticOn base Tc D Y s) → ∀ {p : GenerationParam k}, (p ∈ base) → ∀ {ε : ℂ}, (ε ∈ Metric.closedBall (0 : ℂ) Tc) → IsNorthStorageAnalytic D (Y p ε)

end ProjectiveTwistorEinsteinGerms.Cards
