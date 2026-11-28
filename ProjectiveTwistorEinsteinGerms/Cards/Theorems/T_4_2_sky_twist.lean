module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The contact line on a sky is `𝒪(1,1)` (Proposition 4.2, manuscript 596): for `‖x‖ < r/5`,
`skyTwist` is a nowhere vanishing holomorphic section of `𝓛 ⊗ 𝒪(-1,-1)` along the sky of `x`
(the contact line transitions are `hitContactScale`). -/
def T_4_2_sky_twist : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ x : MPt, ‖x‖ < r / 5 →
      IsSkyLineSection (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
        (hitContactScale F γ Tm e φ) (skyFamily F γ Tm r e x) (-1) (-1)
        (skyTwist F γ Tm r e φ x) ∧
      SkyNowhereZero (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e x)
        (skyTwist F γ Tm r e φ x)

end ProjectiveTwistorEinsteinGerms.Cards
