module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Fubini for two circle integrals centered at zero: if `Φ` is jointly continuous
along the torus `(θ₁, θ₂) ↦ (R₁ e^{iθ₁}, R₂ e^{iθ₂})`, the order of the two circle
integrals can be exchanged. -/
def T_circle_integral_swap : Prop :=
  ∀ (Φ : ℂ → ℂ → ℂ) (R₁ R₂ : ℝ),
    Continuous (fun q : ℝ × ℝ => Φ (circleMap 0 R₁ q.1) (circleMap 0 R₂ q.2)) →
      circleIntegral (fun z => circleIntegral (fun w => Φ w z) 0 R₁) 0 R₂ =
        circleIntegral (fun w => circleIntegral (fun z => Φ w z) 0 R₂) 0 R₁

end ProjectiveTwistorEinsteinGerms.Cards
