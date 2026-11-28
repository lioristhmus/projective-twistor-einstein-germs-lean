module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The trace-free linearized Schouten tensor of a conformal variation: for every polynomial
`g`, `𝖯(g η)° = −½ Hess₀ g`. -/
def T_5_poly_schouten_eta : Prop :=
  ∀ g : D5Poly, d5SchoutenTF (d5EtaMul g) = (-(1 / 2) : ℂ) • d5Hess0 g

end ProjectiveTwistorEinsteinGerms.Cards
