module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_polynomial_second

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Internal auxiliary card (moser-field, Checks.ContactRepairPolynomialSecond.contactRepairPolynomialSecond_spec): for a homogeneous polynomial 1-cochain whose coboundary is killed by the null-frame ray derivative, the second contraction is a degree-n scalar 0-cochain whose weight-(2,2) coboundary is the polynomial symbol of the cochain. -/
def T_5_contact_repair_polynomial_second_spec : Prop :=
  ∀ (n : ℕ) (R r : ℝ),
    (1 < r) →
    (r < R) →
    ∀ (a : WChart1),
    (∀ e, IsP1P1Cochain1 R (fun i j z => (a i j z).coeff e)) →
    (∀ i j z, z ∈ p1p1Overlap R i j → a i j z ∈ d5Hom (n+1)) →
    (∀ i j k z, z ∈ p1p1Overlap3 R i j k → wRayD (wNullFrame i z)
      (p1p1Mult 1 1 i j z • a j k (p1p1Coord i j z) - a i k z + a i j z) = 0) →
    (WScalar0 r n (contactRepairPolynomialSecond n R r a) ∧
    ∀ i j z, z ∈ p1p1Overlap r i j →
      contactPolynomialSymbol n i z (a i j z) =
        p1p1Mult 2 2 i j z • contactRepairPolynomialSecond n R r a j (p1p1Coord i j z) -
          contactRepairPolynomialSecond n R r a i z)

end ProjectiveTwistorEinsteinGerms.Cards
