module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_2_sky_local_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_2_sky_glue

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_2_sky_local : T_4_2_sky_local := S_4_2_sky_local_v1 C_4_2_sky_glue

end ProjectiveTwistorEinsteinGerms.Cards
