module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The flat Laplacian is onto between homogeneous polynomials: every homogeneous polynomial
`p` of degree `k` is `Δu` for some homogeneous `u` of degree `k + 2`. -/
def T_5_poly_lap_onto : Prop :=
  ∀ (k : ℕ) (p : D5Poly), p ∈ d5Hom k → ∃ u ∈ d5Hom (k + 2), d5Lap u = p

end ProjectiveTwistorEinsteinGerms.Cards
