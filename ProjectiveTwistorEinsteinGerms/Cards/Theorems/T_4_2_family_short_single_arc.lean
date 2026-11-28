module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_pregeodesic_leaf

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric


/-- A common positive radius for all metrics with the same buffered flow
constants. In every smaller inner Euclidean ball, short-flow equivalence,
a single buffered step, and a connected immersed null pregeodesic arc agree. -/
def T_4_2_family_short_single_arc : Prop :=
  ∀ (ρ₀ R K T : ℝ), 0 < R → 3*R ≤ T → R < ρ₀ →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point), IsHitFlowData g F γ ρ₀ R K T → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ P Q : ShortDirection g r,
        (shortFlowRelated g γ r R K T P Q ↔ shortFlowStep g γ r R K T P Q) ∧
        (shortFlowRelated g γ r R K T P Q ↔ shortPregeodesicArc g r P Q)
end ProjectiveTwistorEinsteinGerms.Cards
