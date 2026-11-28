module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_1_flow_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_1_flow_uniqueness

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_1_flow_analytic : T_4_1_flow_analytic := S_4_1_flow_analytic_v1 C_4_1_flow_uniqueness

end ProjectiveTwistorEinsteinGerms.Cards
