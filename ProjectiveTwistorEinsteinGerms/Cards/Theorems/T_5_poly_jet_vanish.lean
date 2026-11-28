module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A homogeneous polynomial of degree `r` on `V = ℂ⁴` whose `r`-th order derivatives
`∂_{v_1} ⋯ ∂_{v_r} P` all vanish at the origin is zero (Taylor's formula for homogeneous
polynomials). -/
def T_5_poly_jet_vanish : Prop :=
  ∀ (r : ℕ) (P : D5Poly), P ∈ d5Hom r →
    (∀ v : Fin r → FixedTangent.Index,
      MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) P) = 0) → P = 0

end ProjectiveTwistorEinsteinGerms.Cards
