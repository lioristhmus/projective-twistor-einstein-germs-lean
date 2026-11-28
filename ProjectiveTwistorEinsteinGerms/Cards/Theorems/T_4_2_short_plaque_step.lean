module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp Set

/-- A single connected physical piece of a null geodesic realizes every pair of
points of the same inner graph. The witness uses the inverse times of the whole sublevel. -/
def T_4_2_short_plaque_step : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (x k : Point) (p : Index), ‖x‖ < R → ‖k‖ < K → 1/50 < ‖k p‖ →
      metricPair (g x) k k = 0 →
    ∀ (δ r : ℝ) (θ : ℂ → ℂ), r ≤ T/32 → ContinuousOn θ (ball 0 δ) →
    (∀ u ∈ ball 0 δ, ‖θ u‖ ≤ 4*‖u‖ ∧ γ x k (θ u) p = u) →
    IsPreconnected {u ∈ ball 0 δ | ‖(toLp 2 (γ x k (θ u)) : EuclideanSpace ℂ Index)‖ < r} →
    ∀ (P Q : ShortDirection g r), P ∈ shortGraphPlaque g r δ (γ x k) θ →
      Q ∈ shortGraphPlaque g r δ (γ x k) θ → shortFlowStep g γ r R K T P Q

end ProjectiveTwistorEinsteinGerms.Cards
