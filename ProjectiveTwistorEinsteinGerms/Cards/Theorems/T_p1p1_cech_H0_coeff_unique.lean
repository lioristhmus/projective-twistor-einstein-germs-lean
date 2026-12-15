module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The coefficients of a polynomial section are unique: if `p1p1PolyChart a b C` vanishes on
the bidisc `|p.1|, |p.2| < R` (`R > 0`) of the chart `(north, north)`, then `C m n = 0` for
`0 ≤ m ≤ a`, `0 ≤ n ≤ b`. With `T_p1p1_cech_H0` and `T_p1p1_cech_H0_poly_section`, the monomials
`ϱ^m ζ^n` (`m ≤ a`, `n ≤ b`) form a basis of `H⁰(𝒪(a,b))`; for `(1,1)` the basis is
`1, ϱ, ζ, ϱζ`, and `dim H⁰(𝒪(2,2)) = 9`. -/
def T_p1p1_cech_H0_coeff_unique : Prop :=
  ∀ (a b : ℤ) (R : ℝ) (C : ℕ → ℕ → ℂ), 0 < R →
    (∀ p ∈ p1p1ChartDomain R, p1p1PolyChart a b C (false, false) p = 0) →
      ∀ m n : ℕ, m < (a + 1).toNat → n < (b + 1).toNat → C m n = 0

end ProjectiveTwistorEinsteinGerms.Cards
