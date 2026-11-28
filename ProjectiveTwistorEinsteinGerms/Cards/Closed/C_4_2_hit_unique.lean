module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_2_hit_unique_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_2_hit_estimates

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_2_hit_unique : T_4_2_hit_unique := S_4_2_hit_unique_v1 C_4_2_hit_estimates

end ProjectiveTwistorEinsteinGerms.Cards
