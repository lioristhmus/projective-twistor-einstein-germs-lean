module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_5_ideal_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_5_ideal_calculus

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_5_ideal_pullback : T_5_ideal_pullback := S_5_ideal_pullback_v1 C_5_ideal_calculus

end ProjectiveTwistorEinsteinGerms.Cards
