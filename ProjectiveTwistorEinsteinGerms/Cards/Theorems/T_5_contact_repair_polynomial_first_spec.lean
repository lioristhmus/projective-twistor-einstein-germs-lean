module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_polynomial_first

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Internal auxiliary card (moser-field, Checks.ContactRepairPolynomialFirst.contactRepairPolynomialFirst_spec): the coefficientwise first contour contraction of a closed homogeneous polynomial 2-cochain is a homogeneous polynomial 1-cochain whose weight-(1,1) coboundary is the given cochain. -/
def T_5_contact_repair_polynomial_first_spec : Prop :=
  ∀ (m : ℕ) (r R : ℝ),
    (1 < r) →
    (r < R) →
    ∀ (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly),
    (∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e)) →
    (∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e)) →
    (∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom m) →
    (let a := contactRepairPolynomialFirst m r D
    (∀ e, IsP1P1Cochain1 r (fun i j z => (a i j z).coeff e)) ∧
    (∀ i j z, a i j z ∈ d5Hom m) ∧
    ∀ i j k z, z ∈ p1p1Overlap3 r i j k →
      D i j k z = p1p1Mult 1 1 i j z • a j k (p1p1Coord i j z) - a i k z + a i j z)

end ProjectiveTwistorEinsteinGerms.Cards
