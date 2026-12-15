module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_separated_representative_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_genuine_mixed_relative_contact_read_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_spin_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_supplied_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- The original short physical diagram supplies all marked path
squares and all sky readings in fixed finite quantized windows.
Both use the same reindexed roots and the given comparison. -/
def T_9_12_physical_diagram_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β → Thm912PhysicalDiagramAtV1Projective Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
