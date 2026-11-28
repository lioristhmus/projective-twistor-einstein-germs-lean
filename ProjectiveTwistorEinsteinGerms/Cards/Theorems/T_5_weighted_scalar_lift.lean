module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Every S_m cocycle on the cover of radius R has an ordinary homogeneous
scalar lift with the positive sign on every strictly smaller cover R'>1. -/
def T_5_weighted_scalar_lift : Prop :=
  ∀ (R R' : ℝ) (m : ℕ) (r : WChart1), 1 < R' → R' < R → WKernelZ1 R m r →
    ∃ u, WScalar0 R' m u ∧ WLifts R' u r

end ProjectiveTwistorEinsteinGerms.Cards
