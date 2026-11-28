module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- Statement of `physicalSkyOverlapBuffer_near`. -/
def T_6_3_physical_sky_overlap_buffer_near : Prop :=
  ∀ {r : ℝ}, ∀ {c : Bool × Bool}, ∀ {d : Bool × Bool}, ∀ {w : P9Pt}, (physicalSkyOverlapBuffer r c d w) → ∀ᶠ v in 𝓝 w, physicalSkyOverlapBuffer r c d v

end ProjectiveTwistorEinsteinGerms.Cards
