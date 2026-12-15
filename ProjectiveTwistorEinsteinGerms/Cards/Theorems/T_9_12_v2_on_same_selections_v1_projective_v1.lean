module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_common_regeneration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_fixed_geometric_root_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_graph_path_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_conditioned_retained_paths_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_v2_payload_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For any fixed presentation and source selection satisfying version 1,
and any fixed canonical models and rooted comparisons satisfying J.6,
all the conclusions of version 2 hold with those same four choices. -/
def T_9_12_v2_on_same_selections_v1_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    D_9_12_v1_payload_at_v1_projective_v1 P pick →
    J6eSharedBetaNaturalityAt Can β →
    D_9_12_v2_payload_at_v1_projective_v1 P pick Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
