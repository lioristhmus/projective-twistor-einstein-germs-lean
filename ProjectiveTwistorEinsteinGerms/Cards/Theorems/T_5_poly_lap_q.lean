module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The flat Laplacian of `q h`, where `q = Σ_a x^a Σ_b η_ab x^b` is the quadratic form of the
flat metric: if `h` is homogeneous of degree `d`, then `Δ(q h) = q Δh + (4d + 8) h`. -/
def T_5_poly_lap_q : Prop :=
  ∀ (d : ℕ) (h : D5Poly), h ∈ d5Hom d →
    d5Lap ((∑ a, MvPolynomial.X a * ∑ b, FixedTangent.metric a b • MvPolynomial.X b) * h) =
      (∑ a, MvPolynomial.X a * ∑ b, FixedTangent.metric a b • MvPolynomial.X b) * d5Lap h +
        ((4 * d + 8 : ℕ) : ℂ) • h

end ProjectiveTwistorEinsteinGerms.Cards
