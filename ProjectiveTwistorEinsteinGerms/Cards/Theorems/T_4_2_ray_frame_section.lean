module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The canonical frame is holomorphic along the skies and in the parameter (Proposition 4.2,
manuscript 600–601). Under `IsHitFlowData`, `IsTractorTransportOn Λ g R K T γ P`, `0 < r ≤ R`,
`3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`, for `‖x‖ < r/5`: each `skyFrame … x k` is a
holomorphic section of the bundle `tractorTransition` along the sky `skyFamily … x` with trivial
twist (`IsSkyVecSection … 0 0`; at the seams `‖z_i‖ = 1` this says that the frames of the two
representatives agree), and at every sky point in the chart `i` the frame is jointly complex
differentiable in `(x, z)`. -/
def T_4_2_ray_frame_section : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ x : MPt, ‖x‖ < r / 5 →
      (∀ k : Fin 6, IsSkyVecSection (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ (tractorTransition F γ P Tm e φ)
        (skyFamily F γ Tm r e x) 0 0 (skyFrame F γ P Tm r e φ x k)) ∧
      ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e x a b z) i → ∀ k : Fin 6,
        DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => skyFrame F γ P Tm r e φ y.1 k a b y.2 i) (x, z)

end ProjectiveTwistorEinsteinGerms.Cards
