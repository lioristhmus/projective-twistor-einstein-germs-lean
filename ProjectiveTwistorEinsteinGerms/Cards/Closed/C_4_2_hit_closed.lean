module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_2_hit_closed_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_2_hit_estimates

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_2_hit_closed : T_4_2_hit_closed := S_4_2_hit_closed_v1 C_4_2_hit_estimates

end ProjectiveTwistorEinsteinGerms.Cards
