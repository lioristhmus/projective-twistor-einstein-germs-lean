module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Group 5: optical matrices under the metric comparison: the interface proposition `TZOpticalGroupSlices` of `D_6_3_launch_group_interfaces_v1`. -/
def T_6_3_launch_optical_group : Prop :=
  TZOpticalGroupSlices (fun _ _ _ _ _ _ _ _ _ _ _ => True)

end ProjectiveTwistorEinsteinGerms.Cards
