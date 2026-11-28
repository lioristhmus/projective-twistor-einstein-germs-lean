module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Hits are unique (manuscript 581: "The hit on `b(x) = 0` is therefore unique"). Under
`IsHitFlowData g F γ ρ₀ R K T`, `r ≤ R`, `Tm ≤ T`: two hits of the null geodesic of a point `w`
of the hit chart `c` (radius `r`) on points of the hit chart `d` (radius `r`) within the buffer
`Tm` have the same chart point, velocity factor and time. -/
def T_4_2_hit_unique : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ), IsHitFlowData g F γ ρ₀ R K T → r ≤ R → Tm ≤ T →
    ∀ (c d : Bool × Bool) (w w₁ w₂ : Fin 5 → ℂ) (s₁ s₂ τ₁ τ₂ : ℂ),
      w ∈ canonChart r c → w₁ ∈ canonChart r d → w₂ ∈ canonChart r d →
      canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w₁ s₁ τ₁ →
      canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w₂ s₂ τ₂ →
      w₁ = w₂ ∧ s₁ = s₂ ∧ τ₁ = τ₂

end ProjectiveTwistorEinsteinGerms.Cards
