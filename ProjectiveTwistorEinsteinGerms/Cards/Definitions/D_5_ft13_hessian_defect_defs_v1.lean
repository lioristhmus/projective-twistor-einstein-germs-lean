module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_spaces
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Definitions for `FT13HessianPrimitive` and `FT13DefectAndConstant`

Pure definition card (zero `C_*` imports) providing:
* `HPt`, `ft13Hess0LapPoly`, `ft13Hess0PrimitivePoly`, `ft13AnalyticHess`,
  `ft13AnalyticLap`, `ft13AnalyticHess0`,
* `ft13EtaQuadPoly`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter
open scoped Topology BigOperators

/-- Marked coordinates on `ℂ⁴` (same abbrev as `MPt` in `D_2_sky_incidence`). -/
abbrev HPt := FixedTangent.Index → ℂ

/-- Reconstructed Laplacian polynomial of degree `r` from `A` (`0` at `r = 0`). -/
def ft13Hess0LapPoly (r : ℕ) (A : D5Tensor) : D5Poly :=
  if r = 0 then 0
  else ((4 : ℂ) / (3 * (r : ℂ))) • ∑ b : Index, MvPolynomial.X b * d5Div A b

/-- Explicit linear polynomial primitive of degree `r + 2` for `d5Hess0`. -/
def ft13Hess0PrimitivePoly (r : ℕ) (A : D5Tensor) : D5Poly :=
  (((r + 1 : ℂ) * (r + 2 : ℂ))⁻¹) •
    ∑ a : Index, ∑ b : Index,
      MvPolynomial.X a * MvPolynomial.X b *
        (A a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r A))

/-- Analytic second coordinate partial derivative `∂_a ∂_b f(x)`. -/
def ft13AnalyticHess (f : HPt → ℂ) (x : HPt) (a b : Index) : ℂ :=
  fderiv ℂ (fun y => fderiv ℂ f y (Pi.single b 1)) x (Pi.single a 1)

/-- Analytic flat Laplacian `Δ f(x) = η^{ab} ∂_a ∂_b f(x)`. -/
def ft13AnalyticLap (f : HPt → ℂ) (x : HPt) : ℂ :=
  ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * ft13AnalyticHess f x a b

/-- Analytic trace-free Hessian `Hess₀ f(x)`. -/
def ft13AnalyticHess0 (f : HPt → ℂ) (x : HPt) (a b : Index) : ℂ :=
  ft13AnalyticHess f x a b - (1 / 4 : ℂ) * ft13AnalyticLap f x * FixedTangent.metric a b

/-- The quadratic polynomial `η(x, x) = ∑ a b, η_{ab} x^a x^b` in `D5Poly`. -/
def ft13EtaQuadPoly : D5Poly :=
  ∑ a : Index, ∑ b : Index,
    MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a * MvPolynomial.X b

end ProjectiveTwistorEinsteinGerms.Cards

end
