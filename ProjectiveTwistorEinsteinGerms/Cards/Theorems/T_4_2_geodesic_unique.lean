module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Uniqueness of holomorphic geodesics (manuscript 581, 594: hits along the same ray are
unique). Let `g` be analytic with nonzero determinant on the ball of radius `ρ₀`, `D ⊆ ℂ` open
and preconnected, `t₀ ∈ D`, and let `f₁ f₂ : ℂ → Point` be holomorphic on `D`, with values in
the ball of radius `ρ₀`, solving the geodesic equation `f'' = -Γ(f)(f', f')` there. If
`f₁ t₀ = f₂ t₀` and `f₁' t₀ = f₂' t₀`, then `f₁ = f₂` on `D`. -/
def T_4_2_geodesic_unique : Prop :=
  ∀ (g : MetricField) (ρ₀ : ℝ) (D : Set ℂ) (f₁ f₂ : ℂ → Point) (t₀ : ℂ),
    (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0) →
    IsOpen D → IsPreconnected D → t₀ ∈ D →
    DifferentiableOn ℂ f₁ D → DifferentiableOn ℂ f₂ D →
    (∀ t ∈ D, ‖f₁ t‖ < ρ₀ ∧
      HasDerivAt (deriv f₁) (-christoffelAction g (f₁ t) (deriv f₁ t) (deriv f₁ t)) t) →
    (∀ t ∈ D, ‖f₂ t‖ < ρ₀ ∧
      HasDerivAt (deriv f₂) (-christoffelAction g (f₂ t) (deriv f₂ t) (deriv f₂ t)) t) →
    f₁ t₀ = f₂ t₀ → deriv f₁ t₀ = deriv f₂ t₀ → Set.EqOn f₁ f₂ D

end ProjectiveTwistorEinsteinGerms.Cards
