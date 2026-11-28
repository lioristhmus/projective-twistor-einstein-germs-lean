module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The translation line of the affine line bundle restricts to `𝒪(-1,-1)` on the skies
(Proposition 4.2, manuscript 601; condition (D9) of Definition 2.2). Under `IsHitFlowData`,
`IsTractorTransportOn Λ g R K T γ P`, `0 < r ≤ R`, `3r ≤ Tm ≤ T` and
`IsHitTransition F γ Tm r e φ`, for every `‖x‖ < r/5` the section
`skyTransl … x = (skyTwist … x)⁻¹ • T_i(sky point)` is a holomorphic section of the bundle
`tractorTransition` along the sky `skyFamily … x` twisted by `𝒪(1,1)` (`IsSkyVecSection … 1 1`),
vanishes nowhere, and at every sky point in the chart `i` is a multiple of `tractorT e i` at the
chart-`i` coordinates of that point. -/
def T_4_2_ray_twist_section : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ x : MPt, ‖x‖ < r / 5 →
      IsSkyVecSection (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ (tractorTransition F γ P Tm e φ)
        (skyFamily F γ Tm r e x) 1 1 (skyTransl F γ Tm r e φ x) ∧
      SkyNowhereZero (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e x) (skyTransl F γ Tm r e φ x) ∧
      ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e x a b z) i →
        ∃ u : ℂ, skyTransl F γ Tm r e φ x a b z i =
          u • tractorT e i (atlasCoord φ (skyFamily F γ Tm r e x a b z) i)

end ProjectiveTwistorEinsteinGerms.Cards
