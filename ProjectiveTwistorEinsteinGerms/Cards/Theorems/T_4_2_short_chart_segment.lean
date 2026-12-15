module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp Set

/-- There is one free-coordinate radius for all transverse hits. From a point on a retained graph every chain of physical steps on the inner ball
can be replaced by one connected buffered geodesic segment. -/
def T_4_2_short_chart_segment : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧
    ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart δ c →
    let p := (p1Hat c.1,p1Hat c.2)
    let f := γ (hitBase c w) (canonDir F c w)
    ∃ θ : ℂ → ℂ, DifferentiableOn ℂ θ (ball 0 δ) ∧
      (∀ u ∈ ball 0 δ, ‖θ u‖ < T/2 ∧ f (θ u) p = u) ∧
      ∀ r : ℝ, 0 < r → r ≤ δ/5 → r ≤ T/32 →
      ∀ P ∈ shortGraphPlaque g r δ f θ, ∀ Q : ShortDirection g r,
        shortFlowRelated g γ r R K T P Q → shortFlowStep g γ r R K T P Q

end ProjectiveTwistorEinsteinGerms.Cards
