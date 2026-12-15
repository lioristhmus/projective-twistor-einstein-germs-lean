module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators

/-- The position section of the canonical sky frame in the chart of the
unrenormalized angular label. The fixed-chart physical hit supplies its
coordinate, speed and time even across a change of the normalized label. -/
def T_h_5_physical_position_fixed_chart_v1 : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ (x : MPt) (j : ι) (z : ℂ × ℂ), ‖x‖ < r / 5 →
    ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
      let p := e j
      let O := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let Q := skyFamily F γ Tm r e x p.1 p.2 z
      let hit := skyBranch F γ Tm r x p z
      AtlasInChart O Q j ∧ atlasCoord φ Q j = hit.1 ∧
      ∑ k, trX k • skyFrame F γ P Tm r e φ x k p.1 p.2 z j =
        trX + (-(hit.2.2 * hit.2.1)) • tractorT e j hit.1

end ProjectiveTwistorEinsteinGerms.Cards
end
