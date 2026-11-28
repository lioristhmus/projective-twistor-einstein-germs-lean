module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_5_poly_closed_two_exact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_5_poly_euler

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_5_poly_closed_two_exact : T_5_poly_closed_two_exact := S_5_poly_closed_two_exact_v1 C_5_poly_euler

end ProjectiveTwistorEinsteinGerms.Cards
