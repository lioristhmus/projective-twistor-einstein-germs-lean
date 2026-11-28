module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials
public import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Differentiation along the (unnormalized) flat tangent vector k. -/
def wRayD (k : Index → ℂ) : Derivation ℂ D5Poly D5Poly :=
  ∑ i, k i • pderiv i

/-- The linear change from adapted ray coordinates to ambient coordinates, as a
polynomial pullback. The pivot coordinate is t; every other coordinate is b_i+k_i t.
Negating k reverses the pullback. -/
def wShear (a : Index) (k : Index → ℂ) : D5Poly →ₐ[ℂ] D5Poly :=
  aeval fun i => if i = a then X a else X i + C (k i) * X a

/-- Zero-constant integration in the single variable t = x_a. The coefficient
of t^j is divided by j+1 and moved to t^(j+1). -/
def wSliceI (a : Index) : D5Poly →ₗ[ℂ] D5Poly :=
  (Finsupp.lsum ℂ fun e : Index →₀ ℕ =>
    (((e a : ℂ) + 1)⁻¹) • monomial (e + Finsupp.single a 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The twice-integrated polynomial in ambient coordinates on the chart k_a=1. -/
def wRayI2 (a : Index) (k : Index → ℂ) (q : D5Poly) : D5Poly :=
  wShear a (-k) (wSliceI a (wSliceI a (wShear a k q)))

end ProjectiveTwistorEinsteinGerms.Cards
