module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_retained_paths_v2

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Specialize the same comparison assignment to the retained H.1 fibres.
Use the designated images themselves for the positive parent tests. -/
def T_9_12_retained_paths_v2_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β → J6eDesignatedPathNaturalityAt Can β →
      Thm912RetainedPathsAtV2Projective Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
