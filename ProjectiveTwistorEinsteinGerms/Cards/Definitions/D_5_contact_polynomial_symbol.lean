module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_ray_charts

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- C.1's first spatial derivative on polynomials of degree n+1. -/
def contactPolynomialSymbol (n : ℕ) (i : P1P1Chart) (z : ℂ × ℂ) (f : D5Poly) : D5Poly :=
  ((n : ℂ) + 1)⁻¹ • wRayD (wNullFrame i z) f

/-- The prescribed pivot slice in each of the four flat direction charts. -/
def contactPolynomialLift (n : ℕ) (b : P1P1Chart → ℂ × ℂ → D5Poly)
    (i : P1P1Chart) (z : ℂ × ℂ) : D5Poly :=
  c1FixedPrimitive n (wPivot i) (wNullFrame i z) (X (wPivot i)) (b i z)

end ProjectiveTwistorEinsteinGerms.Cards
