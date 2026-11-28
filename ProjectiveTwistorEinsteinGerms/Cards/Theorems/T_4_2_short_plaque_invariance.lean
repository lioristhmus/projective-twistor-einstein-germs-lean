module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- An inner physical geodesic chain preserves membership in a whole buffered
graph plaque. Each step uses only the geodesic, its projective velocity, and
the inner spatial ball. -/
def T_4_2_short_plaque_invariance : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (x k : Point) (p : Index), ‖x‖ < R → ‖k‖ < K → 1/50 < ‖k p‖ →
    ∀ (δ r : ℝ) (θ : ℂ → ℂ), r ≤ δ → r ≤ R →
    (∀ u ∈ ball 0 δ, ‖θ u‖ < T/2 ∧ γ x k (θ u) p = u) →
    ∀ P Q : ShortDirection g r, shortFlowRelated g γ r R K T P Q →
      (P ∈ shortGraphPlaque g r δ (γ x k) θ ↔ Q ∈ shortGraphPlaque g r δ (γ x k) θ)

end ProjectiveTwistorEinsteinGerms.Cards
