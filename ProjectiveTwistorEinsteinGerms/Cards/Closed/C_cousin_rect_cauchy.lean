module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_cousin_rect_cauchy_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_cousin_rect_winding

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_cousin_rect_cauchy : T_cousin_rect_cauchy := S_cousin_rect_cauchy_v1 C_cousin_rect_winding

end ProjectiveTwistorEinsteinGerms.Cards
