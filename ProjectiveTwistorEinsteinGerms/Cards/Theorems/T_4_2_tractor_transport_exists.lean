module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Existence of the tractor transport along the geodesic flow (manuscript 600: parallel transport
along the short ray segments; a linear ODE with holomorphic coefficients on the time disc). Under
`IsHitFlowData g F γ ρ₀ R K T` there is `P` with `IsTractorTransportOn Λ g R K T γ P`. -/
def T_4_2_tractor_transport_exists : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ₀ R K T : ℝ),
    IsHitFlowData g F γ ρ₀ R K T →
    ∃ P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ, IsTractorTransportOn Λ g R K T γ P

end ProjectiveTwistorEinsteinGerms.Cards
