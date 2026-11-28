module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The map `q (x, z) = Q x z` is a submersion, and the kernel of its derivative contains the
lift `(F(x)(λ ⊗ π), w₀)` of the null direction (Proposition 4.2, manuscript 596): for
`‖x‖ < r/5` and every hit chart `j` containing the sky point, the derivative at `(x, z)` of the
chart-`j` coordinates of `(y, z') ↦ Q y a b z'` is surjective onto `ℂ⁵`, and it kills
`(F(x)(λ ⊗ π), w₀)` for some `w₀`. -/
def T_4_2_sky_submersion : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ x : MPt, ‖x‖ < r / 5 → ∀ (a b : Bool) (z : ℂ × ℂ) (j : ι),
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
        (skyFamily F γ Tm r e x a b z) j →
      Function.Surjective (fderiv ℂ
        (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (skyFamily F γ Tm r e y.1 a b y.2) j) (x, z)) ∧
      ∃ w₀ : ℂ × ℂ, fderiv ℂ
        (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (skyFamily F γ Tm r e y.1 a b y.2) j) (x, z)
          ((F x).mulVec (nullDir (a, b) z), w₀) = 0

end ProjectiveTwistorEinsteinGerms.Cards
