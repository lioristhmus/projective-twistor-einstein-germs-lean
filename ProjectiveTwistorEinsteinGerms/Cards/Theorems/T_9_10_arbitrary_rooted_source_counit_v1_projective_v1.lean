module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The selected regeneration and original-side unit of a fixed independently
admitted H.1 object using the supplied §5.9 source. -/
def T_9_10_arbitrary_rooted_source_counit_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P),
    IsGenerationPresentation P →
    HasSameRootedIndependentCounit P (tracedRootedSourceSelection src)

end ProjectiveTwistorEinsteinGerms.Cards

end
