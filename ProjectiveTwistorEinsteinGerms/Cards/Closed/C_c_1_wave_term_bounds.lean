module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_c_1_wave_term_bounds_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_c_1_iterate_bounds

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_c_1_wave_term_bounds : T_c_1_wave_term_bounds := S_c_1_wave_term_bounds_v1 C_c_1_iterate_bounds

end ProjectiveTwistorEinsteinGerms.Cards
