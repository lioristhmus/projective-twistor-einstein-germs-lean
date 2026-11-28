module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The tractor form in frame components equals the coordinate tractor form
`σρ' + ρσ' + m(μ, μ')` of the coordinate components `trFrame F u`, whenever the frame `F` is
`m`-orthonormal (`Fᵀ m F = η`). -/
def T_4_tractor_frame_form : Prop :=
  ∀ (m F : Matrix Index Index ℂ), F.transpose * m * F = FixedTangent.metric →
    ∀ u u' : Fin 6 → ℂ, trForm u u' =
      trFrame F u 0 * trFrame F u' 5 + trFrame F u 5 * trFrame F u' 0 +
        metricPair m (trMu (trFrame F u)) (trMu (trFrame F u'))

end ProjectiveTwistorEinsteinGerms.Cards
