module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

/-- Statement of `isOpen_materialSkyDomain`. -/
def T_6_3_is_open_material_sky_domain : Prop :=
  ∀ {E : Type}, ∀ [TopologicalSpace E], ∀ {Ω : Set E}, (IsOpen Ω) → ∀ (r : ℝ), IsOpen (materialSkyDomain Ω r)

end ProjectiveTwistorEinsteinGerms.Cards
