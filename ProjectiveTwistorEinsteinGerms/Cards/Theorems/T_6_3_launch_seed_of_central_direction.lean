module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The central value of the stored direction inverse gives the seed in every chart. -/
def T_6_3_launch_seed_of_central_direction : Prop :=
  ∀ {D : GenerationDomains}, ∀ {Y : StoredRayTuple ℂ}, (HasCommonSkyBuffer D) → (CentralDirectionStorage Y) → ∀ (i : K5Chart), ∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle Y i q‖ < D.directionRadius

end ProjectiveTwistorEinsteinGerms.Cards
