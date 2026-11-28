module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On the original open cover of radius R, every kernel-valued cocycle has a
homogeneous holomorphic scalar primitive. No loss of radius is present in the conclusion. -/
def T_5_weighted_full_radius_lift : Prop :=
  ∀ (R : ℝ) (m : ℕ) (r : WChart1), 1 < R → WKernelZ1 R m r →
    ∃ u, WScalar0 R m u ∧ WLifts R u r

end ProjectiveTwistorEinsteinGerms.Cards
