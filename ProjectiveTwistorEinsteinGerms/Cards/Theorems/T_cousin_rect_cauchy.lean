module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cauchy's integral formula for a rectangle: let `z` and `w` be the lower-left and
upper-right corners of a closed rectangle `R = {t | z.re ≤ t.re ≤ w.re, z.im ≤ t.im ≤ w.im}`
and let `f : ℂ → ℂ` be complex differentiable on `R`. For every `ζ` strictly inside `R`, the
integral of `(t - ζ)⁻¹ f(t)` over the counterclockwise boundary of `R` (bottom side, minus top
side, plus `I` times the right side, minus `I` times the left side) equals `2πi f(ζ)`. -/
def T_cousin_rect_cauchy : Prop :=
  ∀ (f : ℂ → ℂ) (z w ζ : ℂ), z.re < ζ.re → ζ.re < w.re → z.im < ζ.im → ζ.im < w.im →
    DifferentiableOn ℂ f {t : ℂ | t.re ∈ Set.Icc z.re w.re ∧ t.im ∈ Set.Icc z.im w.im} →
    (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * Complex.I - ζ)⁻¹ *
          f ((x : ℂ) + (z.im : ℂ) * Complex.I)) -
        (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * Complex.I - ζ)⁻¹ *
          f ((x : ℂ) + (w.im : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * Complex.I - ζ)⁻¹ *
          f ((w.re : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * Complex.I - ζ)⁻¹ *
          f ((z.re : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * f ζ

end ProjectiveTwistorEinsteinGerms.Cards
