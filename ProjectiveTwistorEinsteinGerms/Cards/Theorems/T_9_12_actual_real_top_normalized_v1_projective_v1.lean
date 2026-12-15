module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_real_beta_on_paired_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_real_top_normalized_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Theorem 9.12, G.5, H.4 and J.6–7. Every given fine real lift is
compatible on the retained fibres with the preassigned beta comparisons
at arbitrary retained roots, via the actual normalized operator and
module isomorphism on a common refinement. -/
def T_9_12_actual_real_top_normalized_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β → Thm912ActualRealTopNormalizedAtV1Projective Can β

end ProjectiveTwistorEinsteinGerms.Cards

end
