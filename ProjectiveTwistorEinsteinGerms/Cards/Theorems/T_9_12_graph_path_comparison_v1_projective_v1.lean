module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_graph_path_comparison_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The same global assignments and retained comparison give common
point-coordinate graph neighbourhoods and exact rooted base maps. -/
def T_9_12_graph_path_comparison_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β → Thm912RetainedPathsAtV2Projective Can β →
      Thm912GraphPathComparisonAtV1Projective Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
