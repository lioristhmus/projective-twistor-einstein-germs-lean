module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The Hilbert form on the hit charts (manuscript 559, 596): `hilbertForm g F e i w δ` is
`g_y(k̂, hitBase δ)` with `y = hitBase (e i) w`, `k̂ = canonDir F (e i) w` (for all `w`, `δ`;
the same formula as the conjunct on `α` of `IsCanonicalRayOf`), and under
`IsHitFlowData g F γ ρ₀ R K T` and `r ≤ R` it is holomorphic on each hit chart
`canonChart r (e i)`. -/
def T_4_2_hilbert_form_holo : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r : ℝ) (ι : Type) (e : ι ≃ Bool × Bool),
    IsHitFlowData g F γ ρ₀ R K T → r ≤ R →
    (∀ i (w δ : Fin 5 → ℂ), hilbertForm g F e i w δ =
      metricPair (g (hitBase (e i) w)) (canonDir F (e i) w) (hitBase (e i) δ)) ∧
    ∀ i, DifferentiableOn ℂ (hilbertForm g F e i) (canonChart r (e i))

end ProjectiveTwistorEinsteinGerms.Cards
