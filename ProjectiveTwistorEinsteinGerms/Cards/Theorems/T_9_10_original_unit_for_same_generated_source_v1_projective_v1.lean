module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Decode every valid original input using the rooted operator picked by the
supplied shared generation. This assertion refers to the same source, including
when that source is used on a decoded independent input. -/
def T_9_10_original_unit_for_same_generated_source_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P (tracedRootedSourceSelection src) a ha

end ProjectiveTwistorEinsteinGerms.Cards

end
