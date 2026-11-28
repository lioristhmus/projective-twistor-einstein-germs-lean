module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame_rep

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Two chart representatives of the same sky point give the same canonical frame (Proposition 4.2,
manuscript 600: transport along the same short ray segment). Under `IsHitFlowData`,
`IsTractorTransportOn Λ g R K T γ P`, `0 < r ≤ R`, `3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`,
for `‖x‖ < r/5`, representatives `(c, ζ)`, `(c', ζ')` of the same point of `ℙ¹ × ℙ¹`
(`P1P1Same`) with coordinates of norm `< 5/4`, and a chart `i` containing the branch hit of
`(c', ζ')`: the branch hit of `(c, ζ)` also lies in the chart `i`, and
`skyFrameRep … x k c ζ i = skyFrameRep … x k c' ζ' i` for every `k`. -/
def T_4_2_ray_frame_glue : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ (x : Point) (c c' : Bool × Bool) (ζ ζ' : ℂ × ℂ) (i : ι), ‖x‖ < r / 5 →
      ‖ζ.1‖ < 5 / 4 → ‖ζ.2‖ < 5 / 4 → ‖ζ'.1‖ < 5 / 4 → ‖ζ'.2‖ < 5 / 4 →
      P1P1Same c.1 c.2 ζ c'.1 c'.2 ζ' →
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (e.symm c', (skyBranch F γ Tm r x c' ζ').1) i →
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (e.symm c, (skyBranch F γ Tm r x c ζ).1) i ∧
      ∀ k : Fin 6, skyFrameRep F γ P Tm r e φ x k c ζ i = skyFrameRep F γ P Tm r e φ x k c' ζ' i

end ProjectiveTwistorEinsteinGerms.Cards
