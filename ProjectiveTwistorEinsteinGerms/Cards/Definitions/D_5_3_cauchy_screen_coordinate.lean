module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Read the screen coordinate in the same parallel null frame. -/
def cauchyScreenCoordinate (H : Matrix Index Index ℂ) (J : Point) : Fin 2 → ℂ :=
  fun i => (H⁻¹.mulVec J) (1,i)

end ProjectiveTwistorEinsteinGerms.Cards
