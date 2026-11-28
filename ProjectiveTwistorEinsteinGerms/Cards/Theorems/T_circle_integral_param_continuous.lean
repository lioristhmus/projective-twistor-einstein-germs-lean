module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Continuity of a circle integral in a parameter: if `(x, θ) ↦ Φ x (R e^{iθ})` is
continuous, then `x ↦ ∮_{|w|=R} Φ x w dw` is continuous. -/
def T_circle_integral_param_continuous : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (Φ : X → ℂ → ℂ) (R : ℝ),
    Continuous (fun q : X × ℝ => Φ q.1 (circleMap 0 R q.2)) →
      Continuous (fun x => circleIntegral (Φ x) 0 R)

end ProjectiveTwistorEinsteinGerms.Cards
