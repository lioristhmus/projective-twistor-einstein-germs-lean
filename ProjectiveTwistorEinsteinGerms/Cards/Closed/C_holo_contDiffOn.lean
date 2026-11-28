module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_holo_contDiffOn_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_holo_partial_differentiable

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_holo_contDiffOn : T_holo_contDiffOn := S_holo_contDiffOn_v1 C_holo_partial_differentiable

end ProjectiveTwistorEinsteinGerms.Cards
