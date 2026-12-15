module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_pregeodesic_leaf

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric


/-- On every sufficiently small inner ball, two direction points are related
precisely when one connected immersed null pregeodesic in the ball joins
them. They are already joined by a single physical buffered flow step. -/
def T_4_2_short_single_arc : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ P Q : ShortDirection g r,
        (shortFlowRelated g γ r R K T P Q ↔ shortFlowStep g γ r R K T P Q) ∧
        (shortFlowRelated g γ r R K T P Q ↔ shortPregeodesicArc g r P Q)
end ProjectiveTwistorEinsteinGerms.Cards
