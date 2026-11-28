module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The cocycle condition of the hit atlas (manuscript 594: "exact cocycles"). Under
`IsHitFlowData g F γ ρ₀ R K T`, `0 < r ≤ R`, `3r ≤ Tm ≤ T`, for transitions `φ` with
`IsHitTransition`: if `w ∈ O i j` and `φ i j w ∈ O j l`, then `w ∈ O i l` and
`φ j l (φ i j w) = φ i l w`. -/
def T_4_2_hit_cocycle : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ i j l, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j),
      φ i j w ∈ hitOverlap F γ Tm r (e j) (e l) →
      w ∈ hitOverlap F γ Tm r (e i) (e l) ∧ φ j l (φ i j w) = φ i l w

end ProjectiveTwistorEinsteinGerms.Cards
