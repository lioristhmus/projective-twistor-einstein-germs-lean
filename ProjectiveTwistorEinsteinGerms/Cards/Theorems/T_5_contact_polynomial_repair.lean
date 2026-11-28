module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_polynomial_symbol
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Internal auxiliary card (moser-field, Checks.ContactRepairPolynomialSymbol.contactPolynomialRepair): subtracting the coboundary of the polynomial lift removes the symbol of a polynomial cochain without changing its coboundary. -/
def T_5_contact_polynomial_repair : Prop :=
  ∀ (n : ℕ) (R : ℝ),
    (1 < R) →
    ∀ (a : P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly) (b : P1P1Chart → ℂ × ℂ → D5Poly) (c : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly),
    (∀ i j z, z ∈ p1p1Overlap R i j → a i j z ∈ d5Hom (n+1)) →
    (∀ i z, z ∈ p1p1ChartDomain R → b i z ∈ d5Hom n) →
    (∀ i j k z, z ∈ p1p1Overlap3 R i j k →
      p1p1Mult 1 1 i j z • a j k (p1p1Coord i j z) - a i k z + a i j z = c i j k z) →
    (∀ i j z, z ∈ p1p1Overlap R i j →
      contactPolynomialSymbol n i z (a i j z) = p1p1Mult 2 2 i j z • b j (p1p1Coord i j z) - b i z) →
    (let u := contactPolynomialLift n b
    let S := fun i j z => a i j z - (p1p1Mult 1 1 i j z • u j (p1p1Coord i j z) - u i z)
    (∀ i j z, z ∈ p1p1Overlap R i j →
      S i j z ∈ d5Hom (n+1) ∧ contactPolynomialSymbol n i z (S i j z) = 0) ∧
    ∀ i j k z, z ∈ p1p1Overlap3 R i j k →
      p1p1Mult 1 1 i j z • S j k (p1p1Coord i j z) - S i k z + S i j z = c i j k z)

end ProjectiveTwistorEinsteinGerms.Cards
