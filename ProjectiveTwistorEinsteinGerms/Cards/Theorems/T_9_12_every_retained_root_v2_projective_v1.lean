module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_every_retained_root_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Use the fixed choices of Theorem 9.12 and J.6 for every retained
endpoint, including both specified original roots of each paired lift. -/
def T_9_12_every_retained_root_v2_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    D_9_12_v1_payload_at_v1_projective_v1 P pick →
    J6eSharedBetaNaturalityAt Can β →
    Thm912EveryRetainedRootAtV2Projective P pick Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
