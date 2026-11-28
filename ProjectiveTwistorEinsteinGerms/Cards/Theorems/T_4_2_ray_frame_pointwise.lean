module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Pointwise algebra of the canonical frame along the skies (Proposition 4.2, manuscript 600–601).
Under `IsHitFlowData`, `IsTractorTransportOn Λ g R K T γ P`, `0 < r ≤ R`, `3r ≤ Tm ≤ T` and
`IsHitTransition F γ Tm r e φ`, for `‖x‖ < r/5` and every sky point `(a, b, z)` of `x` lying in the
chart `i`, the six vectors `skyFrame … x k a b z i` (`k : Fin 6`) are linearly independent, the
section `I = (1, 0, -Λ/6)` is `Σ_k I_k E_k`, the combination `Σ_k X_k E_k` (`X = (0,0,1)`) lies on the
affine line `Y + t T` at the chart-`i` coordinates of the point, and the Gram matrix of the `E_k`
for the chart form `tractorChartForm` is the coordinate tractor form `trFormMatAt (g x)`. -/
def T_4_2_ray_frame_pointwise : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ x : MPt, ‖x‖ < r / 5 → ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e x a b z) i →
      LinearIndependent ℂ (fun k => skyFrame F γ P Tm r e φ x k a b z i) ∧
      tractorI Λ i (atlasCoord φ (skyFamily F γ Tm r e x a b z) i) = ∑ k, trI Λ k • skyFrame F γ P Tm r e φ x k a b z i ∧
      (∃ t : ℂ, ∑ k, trX k • skyFrame F γ P Tm r e φ x k a b z i =
        tractorY i (atlasCoord φ (skyFamily F γ Tm r e x a b z) i) + t • tractorT e i (atlasCoord φ (skyFamily F γ Tm r e x a b z) i)) ∧
      ∀ k l : Fin 6, trFormMatAt (g x) k l =
        bundleForm (tractorChartForm i (atlasCoord φ (skyFamily F γ Tm r e x a b z) i)) (skyFrame F γ P Tm r e φ x k a b z i) (skyFrame F γ P Tm r e φ x l a b z i)

end ProjectiveTwistorEinsteinGerms.Cards
