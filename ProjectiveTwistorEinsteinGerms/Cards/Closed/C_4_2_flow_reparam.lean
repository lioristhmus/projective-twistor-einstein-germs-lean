module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_2_flow_reparam_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_2_geodesic_unique

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_2_flow_reparam : T_4_2_flow_reparam := S_4_2_flow_reparam_v1 C_4_2_geodesic_unique

end ProjectiveTwistorEinsteinGerms.Cards
