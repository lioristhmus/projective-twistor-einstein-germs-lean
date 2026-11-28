module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The one-variable Laurent splitting operators on a circle pair

For a radius `r > 1` and a function `F` on the annulus `r⁻¹ ≤ |w| ≤ r`:

* north part `p1LaurentNorth r F ζ = -(2πi)⁻¹ ∮_{|w|=r} F(w)/(w-ζ) dw`, holomorphic for `|ζ| < r`;
* south part `p1LaurentSouth r F ξ = (2πi)⁻¹ ∮_{|w|=r⁻¹} F(w)/(1-wξ) dw`, holomorphic for
  `|ξ| < r` (in the south coordinate `ξ = ζ⁻¹`).

By the Cauchy formula on the annulus, `F(ζ) = ζ⁻¹ · p1LaurentSouth r F ζ⁻¹ - p1LaurentNorth r F ζ`
for `r⁻¹ < |ζ| < r`: the Čech splitting of an `𝒪(-1)` cochain in the source orientation
`ζ^m a_S(ζ⁻¹) - a_N(ζ)` of `D_cech_chart`. Multiplying the south part by `ξ^(k+1)` splits an
`𝒪(k)` cochain for every `k ≥ -1`. These are definitions only; the splitting identity, the
holomorphy (with parameters) and the bounds are separate cards.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- North part of the Laurent splitting on the circle pair of radius `r`. -/
def p1LaurentNorth (r : ℝ) (F : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  -((2 * Real.pi * Complex.I)⁻¹ * circleIntegral (fun w : ℂ => (w - ζ)⁻¹ * F w) 0 r)

/-- South part of the Laurent splitting on the circle pair of radius `r`, in the south
coordinate `ξ`. -/
def p1LaurentSouth (r : ℝ) (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * circleIntegral (fun w : ℂ => (1 - w * ξ)⁻¹ * F w) 0 r⁻¹

end ProjectiveTwistorEinsteinGerms.Cards
