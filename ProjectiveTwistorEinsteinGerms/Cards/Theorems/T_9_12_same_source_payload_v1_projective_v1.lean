module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_projective_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_v1_payload_at_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- All clauses of the first Theorem 9.12 statement hold for one presentation
and the selection obtained from its shared rooted clock and sky source. -/
def T_9_12_same_source_payload_v1_projective_v1 : Prop :=
  ∃ (P : GenerationPresentation) (src : TracedRootedClockSkySource P),
    D_9_12_v1_payload_at_v1_projective_v1 P (tracedRootedSourceSelection src)

end ProjectiveTwistorEinsteinGerms.Cards

end
