module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- The actual metric tidal source is symmetric on any two screen vectors. -/
def T_5_3_screen_tidal_symmetric : Prop :=
  ∀ (g : MetricField) (x k : Point) (E : Fin 2 → Point),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) →
    (opticalScreenCurvature g x k E).transpose = opticalScreenCurvature g x k E

end ProjectiveTwistorEinsteinGerms.Cards
