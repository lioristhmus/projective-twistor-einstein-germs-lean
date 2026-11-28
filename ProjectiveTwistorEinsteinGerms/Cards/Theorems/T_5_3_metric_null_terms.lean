module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- Repeated first and last curvature slots kill both nonscreen contributions
to the null Ricci contraction, already for the analytic trial metric. -/
def T_5_3_metric_null_terms : Prop :=
  ∀ (g : MetricField) (x k n : Point),
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) →
    opticalMetricRiemann g x k k k n = 0 ∧ opticalMetricRiemann g x n k k k = 0

end ProjectiveTwistorEinsteinGerms.Cards
