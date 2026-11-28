module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Identity and inverse transitions of the hit atlas (manuscript 594: "Uniqueness gives inverse
maps"). Under `IsHitFlowData g F γ ρ₀ R K T`, `0 < r ≤ R`, `3r ≤ Tm ≤ T`, for transitions `φ`
with `IsHitTransition`: the self-overlap of a chart is the whole chart and `φ i i` is the
identity there; `φ i j` maps the overlap `O i j` into `O j i`, and `φ j i ∘ φ i j` is the
identity on `O i j`. -/
def T_4_2_hit_inverse : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    (∀ i, hitOverlap F γ Tm r (e i) (e i) = canonChart r (e i) ∧
      ∀ w ∈ canonChart r (e i), φ i i w = w) ∧
    (∀ i j, Set.MapsTo (φ i j) (hitOverlap F γ Tm r (e i) (e j))
      (hitOverlap F γ Tm r (e j) (e i))) ∧
    (∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j), φ j i (φ i j w) = w)

end ProjectiveTwistorEinsteinGerms.Cards
