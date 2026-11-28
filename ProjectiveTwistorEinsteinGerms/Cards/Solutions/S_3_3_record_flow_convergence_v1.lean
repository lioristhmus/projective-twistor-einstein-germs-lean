module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_3_record_flow_convergence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_3_record_flow_convergence_v1 : T_3_3_record_flow_convergence := by
  unfold T_3_3_record_flow_convergence
  exact fun R hR S hS => OriginalTheorem33.theorem3_3.{0} R hR S hS

end ProjectiveTwistorEinsteinGerms.Cards
