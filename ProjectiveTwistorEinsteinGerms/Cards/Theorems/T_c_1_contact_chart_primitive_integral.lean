module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_trial_ray_jet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set MeasureTheory
open scoped Interval

/-- Internal auxiliary card (moser-field, Checks.ContactChartPrimitiveIntegral.contactChartPrimitiveIntegral): the fixed primitive with the coordinate covector X_a is (n+1) x_a times the integral of q along the hit segment. -/
def T_c_1_contact_chart_primitive_integral : Prop :=
  ∀ (n : ℕ) (a : Index) (k x : (Index → ℂ)),
    (k a = 1) →
    ∀ (q : D5Poly),
    (q ∈ d5Hom n) →
    (eval x (c1FixedPrimitive n a k (X a) q) = ((n:ℂ)+1) * x a *
    ∫ t : ℝ in 0..1, eval (wHitPoint x k (((t:ℂ)-1)*x a)) q)

end ProjectiveTwistorEinsteinGerms.Cards
