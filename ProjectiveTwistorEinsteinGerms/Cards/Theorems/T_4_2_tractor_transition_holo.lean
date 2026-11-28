module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The tractor transitions are holomorphic on the overlaps (manuscript 600: holomorphic rank-six
transitions). Under `IsHitFlowData g F γ ρ₀ R K T`, a tractor transport `P` on `(R, K, T)`,
`0 < r ≤ R`, `3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`, every entry of
`tractorTransition F γ P Tm e φ i j` is holomorphic (`DifferentiableOn ℂ`) on the overlap
`hitOverlap F γ Tm r (e i) (e j)`. -/
def T_4_2_tractor_transition_holo : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ (i j : ι) (a b : Fin 6), DifferentiableOn ℂ
      (fun w => tractorTransition F γ P Tm e φ i j w a b) (hitOverlap F γ Tm r (e i) (e j))

end ProjectiveTwistorEinsteinGerms.Cards
