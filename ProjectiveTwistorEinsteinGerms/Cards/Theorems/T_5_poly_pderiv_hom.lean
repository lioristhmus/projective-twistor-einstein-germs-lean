module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A coordinate derivative lowers the degree of a homogeneous polynomial by one: if `p` is
homogeneous of degree `k`, then `∂_i p` is homogeneous of degree `k − 1` (natural
subtraction), and `∂_i p = 0` when `k = 0`. -/
def T_5_poly_pderiv_hom : Prop :=
  ∀ (k : ℕ) (i : FixedTangent.Index) (p : D5Poly), p ∈ d5Hom k →
    d5PD i p ∈ d5Hom (k - 1) ∧ (k = 0 → d5PD i p = 0)

end ProjectiveTwistorEinsteinGerms.Cards
