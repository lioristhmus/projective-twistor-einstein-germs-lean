module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Rotation invariance of circle integrals centered at zero: for `|z| = 1`, the
substitution `w = z v` gives `∮_{|w|=R} f(w) dw = z ∮_{|v|=R} f(z v) dv`. -/
def T_circle_integral_rotate : Prop :=
  ∀ (f : ℂ → ℂ) (R : ℝ) (z : ℂ), ‖z‖ = 1 →
    circleIntegral f 0 R = z * circleIntegral (fun v => f (z * v)) 0 R

end ProjectiveTwistorEinsteinGerms.Cards
