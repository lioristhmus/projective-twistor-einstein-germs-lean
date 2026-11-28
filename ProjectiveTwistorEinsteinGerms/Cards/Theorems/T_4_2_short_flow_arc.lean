module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_pregeodesic_leaf

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter WithLp

/-- A buffered short step lies on a genuine holomorphic null geodesic on an
open connected domain, with all points inside the original inner ball. -/
def T_4_2_short_flow_arc : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ P Q : ShortDirection g r, shortFlowStep g γ r R K T P Q → shortPregeodesicArc g r P Q
end ProjectiveTwistorEinsteinGerms.Cards
