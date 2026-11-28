module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_polynomial_first
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_polynomial_second

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Internal auxiliary card (moser-field, Checks.ContactKernelRepairFromDefect.contactKernelRepairFromDefect): starting from a closed homogeneous triple defect killed by the ray derivative, the two contour contractions and the polynomial lift give a 1-cochain with zero polynomial symbol whose coboundary is the defect. -/
def T_5_contact_kernel_repair_from_defect : Prop :=
  ∀ (n : ℕ) (r s R : ℝ),
    (1 < r) →
    (r < s) →
    (s < R) →
    ∀ (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly),
    (∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e)) →
    (∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e)) →
    (∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom (n+1)) →
    (∀ i j k z, z ∈ p1p1Overlap3 R i j k → wRayD (wNullFrame i z) (D i j k z) = 0) →
    (let a := contactRepairPolynomialFirst (n+1) s D
    let b := contactRepairPolynomialSecond n s r a
    let u := contactPolynomialLift n b
    let S := fun i j z => a i j z - (p1p1Mult 1 1 i j z • u j (p1p1Coord i j z) - u i z)
    (∀ i j z, z ∈ p1p1Overlap r i j →
      S i j z ∈ d5Hom (n+1) ∧ contactPolynomialSymbol n i z (S i j z) = 0) ∧
    ∀ i j k z, z ∈ p1p1Overlap3 r i j k →
      p1p1Mult 1 1 i j z • S j k (p1p1Coord i j z) - S i k z + S i j z = D i j k z)

end ProjectiveTwistorEinsteinGerms.Cards
