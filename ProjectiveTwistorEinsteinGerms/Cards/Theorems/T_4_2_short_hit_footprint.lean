module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_transverse_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- Any buffered transversal whose geodesic meets the physical inner ball
has base of norm < 11r, even if it was chosen anywhere in the outer parent. -/
def T_4_2_short_hit_footprint : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (r : ℝ) (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart R c →
      ∀ A, shortChartIncidence g F γ r R K T c w A → ‖hitBase c w‖ < 11*r
end ProjectiveTwistorEinsteinGerms.Cards
