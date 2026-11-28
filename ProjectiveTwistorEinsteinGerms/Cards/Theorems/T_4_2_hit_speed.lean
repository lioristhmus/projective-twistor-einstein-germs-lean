module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The velocity factors of the hits (manuscript 581, 594). Under `IsHitFlowData g F γ ρ₀ R K T`,
`0 < r ≤ R`, `3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`: on each overlap the factor
`hitSpeed F γ Tm e φ i j w` is nonzero and the null geodesic of `w` hits `φ i j w` with that
velocity factor; on each chart `hitSpeed … i i w = 1`; and on triple overlaps
`hitSpeed … i l w = hitSpeed … i j w * hitSpeed … j l (φ i j w)`. -/
def T_4_2_hit_speed : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    (∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j), hitSpeed F γ Tm e φ i j w ≠ 0 ∧
      ∃ τ : ℂ, canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
        (hitSpeed F γ Tm e φ i j w) τ) ∧
    (∀ i, ∀ w ∈ canonChart r (e i), hitSpeed F γ Tm e φ i i w = 1) ∧
    (∀ i j l, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j),
      φ i j w ∈ hitOverlap F γ Tm r (e j) (e l) →
      hitSpeed F γ Tm e φ i l w = hitSpeed F γ Tm e φ i j w * hitSpeed F γ Tm e φ j l (φ i j w))

end ProjectiveTwistorEinsteinGerms.Cards
