module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_3_sky_coord_smooth_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_holo_contDiffOn

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_3_sky_coord_smooth : T_4_3_sky_coord_smooth := S_4_3_sky_coord_smooth_v1 C_holo_contDiffOn

end ProjectiveTwistorEinsteinGerms.Cards
