module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The transition law of the Hilbert form (manuscript 559–579, 594). Under
`IsHitFlowData g F γ ρ₀ R K T`, `0 < r ≤ R`, `3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`,
on each overlap `O i j = hitOverlap F γ Tm r (e i) (e j)` the contact line transition
`c = hitContactScale F γ Tm e φ i j` is holomorphic, and for `w ∈ O i j` and every `v`:
`α_j(φ i j w)(Dφ_{ij}(w) v) = c(w) · α_i(w)(v)` with `α = hilbertForm g F e`. -/
def T_4_2_hilbert_transition : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ i j, DifferentiableOn ℂ (hitContactScale F γ Tm e φ i j) (hitOverlap F γ Tm r (e i) (e j)) ∧
      ∀ w ∈ hitOverlap F γ Tm r (e i) (e j), ∀ v : Fin 5 → ℂ,
        hilbertForm g F e j (φ i j w) (fderiv ℂ (φ i j) w v) =
          hitContactScale F γ Tm e φ i j w * hilbertForm g F e i w v

end ProjectiveTwistorEinsteinGerms.Cards
