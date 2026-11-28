module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Group 5: affine transitions under the metric comparison: the interface proposition `TZAffineGroupSlices` of `D_6_3_launch_group_interfaces_v1`. -/
def T_6_3_launch_affine_group : Prop :=
  TZAffineGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ => True)

end ProjectiveTwistorEinsteinGerms.Cards
