module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- Statement of `compactModelsInPhysicalBuffer`. -/
def T_6_3_compact_models_in_physical_buffer : Prop :=
  ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (CompactModelSkyOverlap i j z) → ∀ {r : ℝ}, (0 < r) → physicalSkyOverlapBuffer r (P.physicalChart i) (P.physicalChart j)
      (generationFlatToPhysical z)

end ProjectiveTwistorEinsteinGerms.Cards
