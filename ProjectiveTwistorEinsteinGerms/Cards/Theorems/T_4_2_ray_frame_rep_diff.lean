module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame_rep

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The canonical frame at a fixed chart `c` is holomorphic in the base point and the chart
coordinates (Proposition 4.2, manuscript 600). Under `IsHitFlowData`,
`IsTractorTransportOn Λ g R K T γ P`, `0 < r ≤ R`, `3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`,
for `‖x‖ < r/5`, `‖ζ₁‖, ‖ζ₂‖ < 5/4` and a chart `i` containing the branch hit of `(c, ζ)`,
`(y, ζ') ↦ skyFrameRep … y k c ζ' i` is complex differentiable at `(x, ζ)` for every `k`. -/
def T_4_2_ray_frame_rep_diff : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ (x : Point) (c : Bool × Bool) (ζ : ℂ × ℂ) (i : ι), ‖x‖ < r / 5 →
      ‖ζ.1‖ < 5 / 4 → ‖ζ.2‖ < 5 / 4 →
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (e.symm c, (skyBranch F γ Tm r x c ζ).1) i → ∀ k : Fin 6,
      DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => skyFrameRep F γ P Tm r e φ q.1 k c q.2 i) (x, ζ)

end ProjectiveTwistorEinsteinGerms.Cards
