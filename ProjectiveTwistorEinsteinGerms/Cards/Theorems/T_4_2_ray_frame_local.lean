module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame_rep

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Near a sky point the canonical frame is read in one fixed chart (Proposition 4.2, manuscript
600). Under `IsHitFlowData`, `IsTractorTransportOn Λ g R K T γ P`, `0 < r ≤ R`, `3r ≤ Tm ≤ T` and
`IsHitTransition F γ Tm r e φ`, for `‖x‖ < r/5` and a sky point `(a, b, z)` of `x` in the chart
`i`, with `c₀ = skyChart a b z` and `ψ(z') = (z'₁ or z'₁⁻¹, z'₂ or z'₂⁻¹)` the coordinates of
`(a, b, z')` in the chart `c₀`: `ψ(z) = skyCoord a b z`, and for `(y, z')` near `(x, z)` one has
`‖y‖ < r/5`, `‖ψ(z')_i‖ < 5/4`, the branch hit of `(c₀, ψ(z'))` from `y` lies in the chart `i`, and
`skyFrame … y k a b z' i = skyFrameRep … y k c₀ ψ(z') i` for every `k`. -/
def T_4_2_ray_frame_local : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (i : ι), ‖x‖ < r / 5 →
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e x a b z) i →
      ((if (skyChart a b z).1 = a then z.1 else z.1⁻¹),
        (if (skyChart a b z).2 = b then z.2 else z.2⁻¹)) = skyCoord a b z ∧
      ∀ᶠ y in 𝓝 ((x, z) : MPt × (ℂ × ℂ)),
        ‖y.1‖ < r / 5 ∧ ‖(((if (skyChart a b z).1 = a then y.2.1 else y.2.1⁻¹), (if (skyChart a b z).2 = b then y.2.2 else y.2.2⁻¹))).1‖ < 5 / 4 ∧ ‖(((if (skyChart a b z).1 = a then y.2.1 else y.2.1⁻¹), (if (skyChart a b z).2 = b then y.2.2 else y.2.2⁻¹))).2‖ < 5 / 4 ∧
        AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (e.symm (skyChart a b z),
          (skyBranch F γ Tm r y.1 (skyChart a b z) ((if (skyChart a b z).1 = a then y.2.1 else y.2.1⁻¹), (if (skyChart a b z).2 = b then y.2.2 else y.2.2⁻¹))).1) i ∧
        ∀ k : Fin 6, skyFrame F γ P Tm r e φ y.1 k a b y.2 i =
          skyFrameRep F γ P Tm r e φ y.1 k (skyChart a b z) ((if (skyChart a b z).1 = a then y.2.1 else y.2.1⁻¹), (if (skyChart a b z).2 = b then y.2.2 else y.2.2⁻¹)) i

end ProjectiveTwistorEinsteinGerms.Cards
