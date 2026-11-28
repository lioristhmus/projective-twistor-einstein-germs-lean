module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_5_double_primitive_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_5_poly_pderiv_hom

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_5_double_primitive : T_5_double_primitive := S_5_double_primitive_v1 C_5_poly_pderiv_hom

end ProjectiveTwistorEinsteinGerms.Cards
