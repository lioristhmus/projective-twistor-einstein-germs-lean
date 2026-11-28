module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_flat_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Partial derivatives of holomorphic functions on `ℂ^4`: if `f` is complex
differentiable on an open set `U ⊆ ℂ^4`, then every coordinate partial derivative
`∂_a f` is complex differentiable on `U`, and mixed partial derivatives commute on `U`:
`∂_a ∂_b f = ∂_b ∂_a f`. -/
def T_c_1_partial_calculus : Prop :=
  ∀ (U : Set C1Pt) (f : C1Pt → ℂ), IsOpen U → DifferentiableOn ℂ f U →
    (∀ a, DifferentiableOn ℂ (c1D a f) U) ∧
      ∀ a b, ∀ x ∈ U, c1D a (c1D b f) x = c1D b (c1D a f) x

end ProjectiveTwistorEinsteinGerms.Cards
