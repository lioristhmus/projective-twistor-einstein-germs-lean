module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_2_sky_canonical_conj_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_2_sky_branch

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_2_sky_canonical_conj : T_4_2_sky_canonical_conj := S_4_2_sky_canonical_conj_v1 C_4_2_sky_branch

end ProjectiveTwistorEinsteinGerms.Cards
