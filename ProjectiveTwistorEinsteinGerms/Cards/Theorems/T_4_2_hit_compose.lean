module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Two consecutive hits compose (manuscript 594, the same short ray). Under
`IsHitFlowData g F γ ρ₀ R K T`, `0 < r ≤ R`, `3r ≤ Tm ≤ T`: if the null geodesic of `w ∈ U_c` hits
`w₁ ∈ U_d` at time `τ₁` with velocity factor `s₁`, and that of `w₁` hits `w₂ ∈ U_l` at time `τ₂`
with velocity factor `s₂`, then the null geodesic of `w` hits `w₂` at time `τ₁ + s₁⁻¹ τ₂` (inside
the buffer `‖·‖ < Tm`) with velocity factor `s₁ s₂`. -/
def T_4_2_hit_compose : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ), IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    ∀ (c d l : Bool × Bool) (w w1 w2 : Fin 5 → ℂ) (s₁ s₂ τ₁ τ₂ : ℂ),
      w ∈ canonChart r c → w1 ∈ canonChart r d → w2 ∈ canonChart r l →
      canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w1 s₁ τ₁ →
      canonHitAt F γ Tm (hitBase d w1) (canonDir F d w1) l w2 s₂ τ₂ →
      canonHitAt F γ Tm (hitBase c w) (canonDir F c w) l w2 (s₁ * s₂) (τ₁ + s₁⁻¹ * τ₂)

end ProjectiveTwistorEinsteinGerms.Cards
