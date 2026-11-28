module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Overlaps are open and transitions holomorphic (manuscript 581: the hit is unique and
holomorphic; 594: the hit maps are holomorphic charts). Under `IsHitFlowData g F γ ρ₀ R K T`,
`0 < r ≤ R`, `3r ≤ Tm ≤ T`, for transitions `φ` with `IsHitTransition`: each overlap `O i j` is
open and `φ i j` is holomorphic on it. -/
def T_4_2_hit_open_holo : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ i j, IsOpen (hitOverlap F γ Tm r (e i) (e j)) ∧
      DifferentiableOn ℂ (φ i j) (hitOverlap F γ Tm r (e i) (e j))

end ProjectiveTwistorEinsteinGerms.Cards
