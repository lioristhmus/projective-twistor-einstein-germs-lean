module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Hit time and velocity factor near a point of an overlap, complex differentiable at that point
(manuscript 581, 594).
Under `IsHitFlowData g F γ ρ₀ R K T`, `0 < r ≤ R`, `3r ≤ Tm ≤ T` and
`IsHitTransition F γ Tm r e φ`, for every `w₀` in the overlap
`hitOverlap F γ Tm r (e i) (e j)` there are functions `τ`, `s` on `ℂ⁵`, complex
differentiable at `w₀`, such that every `w` near `w₀` lies in the overlap and the null
geodesic of `w` hits `φ i j w` at time `τ w` with velocity factor `s w`. -/
def T_4_2_hit_local_time : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ i j, ∀ w₀ ∈ hitOverlap F γ Tm r (e i) (e j), ∃ τ s : (Fin 5 → ℂ) → ℂ,
      DifferentiableAt ℂ τ w₀ ∧ DifferentiableAt ℂ s w₀ ∧
      ∀ᶠ w in nhds w₀, w ∈ hitOverlap F γ Tm r (e i) (e j) ∧
        canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) (s w) (τ w)

end ProjectiveTwistorEinsteinGerms.Cards
