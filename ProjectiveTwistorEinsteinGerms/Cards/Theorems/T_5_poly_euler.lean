module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Euler's identity for homogeneous polynomials: if `p` is homogeneous of degree `k`, then
`Σ_i x^i ∂_i p = k p`. -/
def T_5_poly_euler : Prop :=
  ∀ (k : ℕ) (p : D5Poly), p ∈ d5Hom k →
    ∑ i, (MvPolynomial.X i : D5Poly) * d5PD i p = (k : ℂ) • p

end ProjectiveTwistorEinsteinGerms.Cards
