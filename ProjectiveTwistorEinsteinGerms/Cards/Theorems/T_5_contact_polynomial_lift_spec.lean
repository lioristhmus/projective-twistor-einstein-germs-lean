module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_polynomial_symbol

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Internal auxiliary card (moser-field, Checks.ContactRepairPolynomialSymbol.contactPolynomialLift_spec): the polynomial lift of a degree-n datum has degree n+1 and its symbol is the datum. -/
def T_5_contact_polynomial_lift_spec : Prop :=
  ∀ (n : ℕ) (b : P1P1Chart → ℂ × ℂ → D5Poly) (i : P1P1Chart) (z : ℂ × ℂ),
    (b i z ∈ d5Hom n) →
    (contactPolynomialLift n b i z ∈ d5Hom (n+1) ∧
    contactPolynomialSymbol n i z (contactPolynomialLift n b i z) = b i z)

end ProjectiveTwistorEinsteinGerms.Cards
