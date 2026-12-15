module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_metric_representatives_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Theorem 9.12 and J.6, complex metric and normal-coordinate part.
Keep P, pick, Can and β fixed. Use one jointly analytic representative
over all retained parameters, with actual Taylor restrictions and
fibrewise identification at every original root. -/
def T_9_12_complex_metric_representatives_v1_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    D_9_12_v1_payload_at_v1_projective_v1 P pick →
    J6eSharedBetaNaturalityAt Can β →
    Thm912ComplexMetricRepresentativesAtV1Projective P pick Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
