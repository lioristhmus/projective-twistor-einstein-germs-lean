module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The graph of each hit transition is relatively closed (manuscript 587–594: the short ray
relation is relatively closed, so the quotient is Hausdorff). Under
`IsHitFlowData g F γ ρ₀ R K T`, `0 < r ≤ R`, `3r ≤ Tm ≤ T`, for transitions `φ` with
`IsHitTransition`: if `x ∈ U i`, `y ∈ U j` and a sequence of the overlap `O i j` tends to `x`
while its images under `φ i j` tend to `y`, then `x ∈ O i j` and `φ i j x = y`. -/
def T_4_2_hit_closed : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ i j, ∀ x ∈ canonChart r (e i), ∀ y ∈ canonChart r (e j),
      (∃ s : ℕ → Fin 5 → ℂ, (∀ m, s m ∈ hitOverlap F γ Tm r (e i) (e j)) ∧
        Filter.Tendsto s Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun m => φ i j (s m)) Filter.atTop (nhds y)) →
      x ∈ hitOverlap F γ Tm r (e i) (e j) ∧ φ i j x = y

end ProjectiveTwistorEinsteinGerms.Cards
