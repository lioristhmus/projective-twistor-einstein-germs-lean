module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The canonical reconstruction frame (Proposition 4.2, manuscript 600–601): under
`IsHitFlowData`, `IsTractorTransportOn Λ g R K T γ P`, `0 < r ≤ R`, `3r ≤ Tm ≤ T` and
`IsHitTransition F γ Tm r e φ`, for every `‖x‖ < r/5` the frame `skyFrame F γ P Tm r e φ`, the
connection matrix `A = trConnCLM Λ g`, `ιI = (1, 0, -Λ/6)`, `ξ = (0, 0, 1)` and
`Hm y = trFormMatAt (g y)` satisfy all the frame conditions `IsRayFrameAt` at `x` for the hit
chart atlas, the sky family `skyFamily`, the bundle `tractorTransition`, the form
`tractorChartForm` and the sections `tractorI Λ`, `tractorY`, `tractorT e`. -/
def T_4_2_ray_frame_core : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ x : MPt, ‖x‖ < r / 5 →
      IsRayFrameAt (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ (skyFamily F γ Tm r e) (tractorTransition F γ P Tm e φ)
        tractorChartForm (tractorI Λ) tractorY (tractorT e) (skyFrame F γ P Tm r e φ) (trConnCLM Λ g)
        (fun _ => trI Λ) (fun _ => trX) (fun y => trFormMatAt (g y)) x

end ProjectiveTwistorEinsteinGerms.Cards
