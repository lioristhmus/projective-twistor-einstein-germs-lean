module

public import ProjectiveTwistorEinsteinGerms.Cards.Solutions.S_4_3_frame_einstein_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Closed.C_4_ricci_trace

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem C_4_3_frame_einstein : T_4_3_frame_einstein := S_4_3_frame_einstein_v1 C_4_ricci_trace

end ProjectiveTwistorEinsteinGerms.Cards
