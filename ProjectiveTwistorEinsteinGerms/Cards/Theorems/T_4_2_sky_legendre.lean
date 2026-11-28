module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The skies are Legendrian (Proposition 4.2, manuscript 596): for `‖x‖ < r/5`, the Hilbert
form of every hit chart `j` containing the sky point vanishes on the `z`-derivative of the
chart-`j` coordinates of the sky. -/
def T_4_2_sky_legendre : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ x : MPt, ‖x‖ < r / 5 → ∀ (a b : Bool) (z : ℂ × ℂ) (j : ι),
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
        (skyFamily F γ Tm r e x a b z) j → ∀ w : ℂ × ℂ,
      hilbertForm g F e j (atlasCoord φ (skyFamily F γ Tm r e x a b z) j)
        (fderiv ℂ (fun z' => atlasCoord φ (skyFamily F γ Tm r e x a b z') j) z w) = 0

end ProjectiveTwistorEinsteinGerms.Cards
