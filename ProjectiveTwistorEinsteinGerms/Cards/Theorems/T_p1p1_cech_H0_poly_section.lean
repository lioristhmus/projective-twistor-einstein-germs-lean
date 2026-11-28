module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Conversely, every polynomial array gives a section: for all `a, b`, coefficients `C` and
`R > 1`, the polynomial section `p1p1PolyChart a b C` is a holomorphic `0`-cocycle of `𝒪(a,b)` on
the four-chart product cover of radius `R`. -/
def T_p1p1_cech_H0_poly_section : Prop :=
  ∀ (a b : ℤ) (R : ℝ) (C : ℕ → ℕ → ℂ), 1 < R →
    IsP1P1Cochain0 R (p1p1PolyChart a b C) ∧ IsP1P1Cocycle0 a b R (p1p1PolyChart a b C)

end ProjectiveTwistorEinsteinGerms.Cards
