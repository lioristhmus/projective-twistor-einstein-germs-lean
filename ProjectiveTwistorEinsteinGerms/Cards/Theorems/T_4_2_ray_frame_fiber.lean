module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Along the `q`-fibers the canonical frame is parallel for the canonical tractor connection
(Proposition 4.2, manuscript 600; the last frame condition of Definition 2.2 with
`D = d + A`, `A = trConnCLM Λ g`). Under `IsHitFlowData`, `IsTractorTransportOn Λ g R K T γ P`,
`0 < r ≤ R`, `3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`, for `‖x‖ < r/5`, every sky point
`(a, b, z)` of `x` in the chart `i`, and every tangent vector `(v, w)` killed by the derivative of
`q (y, z') = skyFamily … y a b z'` read in the chart `i`: the derivative of each frame vector
`skyFrame … y k a b z' i` at `(x, z)` along `(v, w)` is `Σ_l trConnCLM Λ g x l k v • E_l`. -/
def T_4_2_ray_frame_fiber : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ x : MPt, ‖x‖ < r / 5 → ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e x a b z) i → ∀ (v : MPt) (w : ℂ × ℂ),
      fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (skyFamily F γ Tm r e y.1 a b y.2) i)
        (x, z) (v, w) = 0 →
      ∀ k : Fin 6, fderiv ℂ (fun y : MPt × (ℂ × ℂ) => skyFrame F γ P Tm r e φ y.1 k a b y.2 i) (x, z) (v, w) =
        ∑ l : Fin 6, trConnCLM Λ g x l k v • skyFrame F γ P Tm r e φ x l a b z i

end ProjectiveTwistorEinsteinGerms.Cards
