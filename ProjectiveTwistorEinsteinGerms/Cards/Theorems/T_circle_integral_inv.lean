module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Inversion on the unit circle: the substitution `ξ = 1/z` (which reverses the
orientation, and `dz = -ξ⁻² dξ`) gives
`∮_{|z|=1} z^e g(1/z) dz = ∮_{|ξ|=1} ξ^(-e-2) g(ξ) dξ`. -/
def T_circle_integral_inv : Prop :=
  ∀ (g : ℂ → ℂ) (e : ℤ),
    circleIntegral (fun z => z ^ e * g z⁻¹) 0 1 =
      circleIntegral (fun ξ => ξ ^ (-e - 2) * g ξ) 0 1

end ProjectiveTwistorEinsteinGerms.Cards
