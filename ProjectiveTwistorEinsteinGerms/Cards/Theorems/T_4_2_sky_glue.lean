module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Gluing of the sky branches (Proposition 4.2, manuscript 594, 596): two representatives
`(c, z)`, `(c', z')` of the same point of `ℙ¹ × ℙ¹` (coordinates of norm `< 5/4`) give
branch hits from `‖x‖ < r/5` that are the same point of the hit chart atlas: the first lies in
the overlap with the chart of the second and the hit transition sends it there. -/
def T_4_2_sky_glue : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ (x : Point) (c c' : Bool × Bool) (z z' : ℂ × ℂ), ‖x‖ < r / 5 →
      ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 →
      P1P1Same c.1 c.2 z c'.1 c'.2 z' →
      AtlasSame (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
        (e.symm c, (skyBranch F γ Tm r x c z).1) (e.symm c', (skyBranch F γ Tm r x c' z').1)

end ProjectiveTwistorEinsteinGerms.Cards
