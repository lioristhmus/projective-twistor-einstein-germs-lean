module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_polynomial_symbol
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_primitives
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- For a polynomial edge in A, solve the second splitting by two fixed
Laurent contractions in B. Only homogeneous monomials of degree n occur. -/
def contactRepairPolynomialSecond (n : ℕ) (R r : ℝ) (a : WChart1) : WChart0 :=
  fun s z => ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) n).toFinset,
    monomial e (contactRepairLinePrimitive 2 2 R r (fun i j (_ : ℂ) p =>
      (contactPolynomialSymbol n i p (a i j p)).coeff e) s 0 z)

end ProjectiveTwistorEinsteinGerms.Cards
