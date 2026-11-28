module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_5_poly_lap_onto_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_5_poly_lap_q
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_5_poly_pderiv_hom

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_5_poly_lap_onto : T_5_poly_lap_onto := S_5_poly_lap_onto_v1 C_5_poly_lap_q C_5_poly_pderiv_hom

end ProjectiveTwistorEinsteinGerms.Cards
