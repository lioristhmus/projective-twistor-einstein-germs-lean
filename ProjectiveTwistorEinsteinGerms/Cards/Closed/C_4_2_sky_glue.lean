module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_2_sky_glue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_2_sky_glue_speed

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_2_sky_glue : T_4_2_sky_glue := S_4_2_sky_glue_v1 C_4_2_sky_glue_speed

end ProjectiveTwistorEinsteinGerms.Cards
