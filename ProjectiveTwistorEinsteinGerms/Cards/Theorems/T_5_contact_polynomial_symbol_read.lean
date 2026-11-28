module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_polynomial_symbol
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Internal auxiliary card (moser-field, Checks.ContactRepairPolynomialSymbol.contactPolynomialSymbol_read): the polynomial symbol transforms with weight (2,2) when its argument is rescaled by the (1,1) multiplier. -/
def T_5_contact_polynomial_symbol_read : Prop :=
  ∀ (n : ℕ) (i j : P1P1Chart) (z : ℂ × ℂ),
    (i.1 ≠ j.1 → z.1 ≠ 0) →
    (i.2 ≠ j.2 → z.2 ≠ 0) →
    ∀ (f : D5Poly),
    (contactPolynomialSymbol n i z (p1p1Mult 1 1 i j z • f) =
    p1p1Mult 2 2 i j z • contactPolynomialSymbol n j (p1p1Coord i j z) f)

end ProjectiveTwistorEinsteinGerms.Cards
