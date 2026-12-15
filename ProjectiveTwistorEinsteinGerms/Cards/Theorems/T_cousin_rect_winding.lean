module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The winding number of the boundary of a rectangle: if `z` and `w` are the lower-left and
upper-right corners and `ζ` lies strictly inside, the integral of `(t - ζ)⁻¹` over the
counterclockwise boundary (written as in Mathlib's Cauchy–Goursat theorem: bottom side,
minus top side, plus `I` times the right side, minus `I` times the left side) is `2πi`. -/
def T_cousin_rect_winding : Prop :=
  ∀ z w ζ : ℂ, z.re < ζ.re → ζ.re < w.re → z.im < ζ.im → ζ.im < w.im →
    (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * Complex.I - ζ)⁻¹) -
        (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * Complex.I - ζ)⁻¹) +
        Complex.I * (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * Complex.I - ζ)⁻¹) -
        Complex.I * (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * Complex.I - ζ)⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I

end ProjectiveTwistorEinsteinGerms.Cards
