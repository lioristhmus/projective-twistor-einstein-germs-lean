module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Geodesics agreeing in position and rescaled velocity at any meeting time
agree, with their affine velocities, on their entire common parent time domain. -/
def T_4_2_short_affine_meeting : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (x k y l : Point) (τ a t₀ : ℂ), ‖x‖ < R → ‖k‖ < K → ‖y‖ < R → ‖l‖ < K →
    ‖t₀‖ < T → ‖τ + a*t₀‖ < T → γ y l t₀ = γ x k (τ+a*t₀) →
    deriv (γ y l) t₀ = a • deriv (γ x k) (τ+a*t₀) →
    ∀ t : ℂ, ‖t‖ < T → ‖τ+a*t‖ < T →
      γ y l t = γ x k (τ+a*t) ∧ deriv (γ y l) t = a • deriv (γ x k) (τ+a*t)
end ProjectiveTwistorEinsteinGerms.Cards
