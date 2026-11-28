module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_6_jet_trunc_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_6_jet_trunc_of_remainder

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_6_jet_trunc_lift : T_6_jet_trunc_lift := S_6_jet_trunc_lift_v1 C_6_jet_trunc_of_remainder

end ProjectiveTwistorEinsteinGerms.Cards
