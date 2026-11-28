module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_2_sky_branch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_2_null_readout

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_2_sky_branch : T_4_2_sky_branch := S_4_2_sky_branch_v1 C_4_2_hit_implicit C_4_2_null_readout

end ProjectiveTwistorEinsteinGerms.Cards
