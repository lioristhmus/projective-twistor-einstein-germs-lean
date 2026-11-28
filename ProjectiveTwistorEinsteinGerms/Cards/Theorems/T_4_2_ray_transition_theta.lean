module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The bundle transition maps the translation generator to the translation generator times the
velocity factor of the hit (Proposition 4.2, manuscript 600–601: `θ(γ')` is parallel along a null
geodesic). Under `IsHitFlowData`, `IsTractorTransportOn Λ g R K T γ P`, `0 < r ≤ R`,
`3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`: for every overlap point `w` of the charts
`i, j`, `G_ij(w) · T_i(w) = (c_ij(w))⁻¹ • T_j(φ_ij w)`, where `G = tractorTransition`,
`T = tractorT e` (the frame components `θ(λ ⊗ π)` of the chart direction) and
`c = hitContactScale` (so `(c_ij)⁻¹` is the velocity factor `hitSpeed`). -/
def T_4_2_ray_transition_theta : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ (i j : ι), ∀ w ∈ hitOverlap F γ Tm r (e i) (e j),
      (tractorTransition F γ P Tm e φ i j w).mulVec (tractorT e i w) =
        (hitContactScale F γ Tm e φ i j w)⁻¹ • tractorT e j (φ i j w)

end ProjectiveTwistorEinsteinGerms.Cards
