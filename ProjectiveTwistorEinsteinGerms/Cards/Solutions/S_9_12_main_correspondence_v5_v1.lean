module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_main_correspondence_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_main_correspondence_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_analytic_physical_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_registered_comparison_and_leaves_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_actual_ray_components_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_bounded_input_registration_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_registered_filtration_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_integrable_separated_quotient_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_calibrated_projective_pencil_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_shared_ray_pencils_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_inverse_defect_jets_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_same_ordinary_atlas_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_uniform_family_bound_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_nested_standard_comparison_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_joint_axis_comparison_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_incident_density_transport_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_uniform_reverse_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_physical_intertwiners_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_uniform_subtiles_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_calibrated_anchor_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_conditioned_initial_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_conditioned_extension_v5

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology TopologicalSpace
open scoped BigOperators Matrix

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem S_9_12_main_correspondence_v5_v1
    (previous : T_9_12_main_correspondence_v4)
    (relative : T_h_3_analytic_physical_family_v5)
    (ordinary : T_7_4_registered_comparison_and_leaves_v5)
    (ray : T_2_4_actual_ray_components_v5)
    (input : T_7_3_bounded_input_registration_v5)
    (registered : T_7_3_registered_filtration_v5)
    (quotient : T_e_2_integrable_separated_quotient_v5)
    (pencil : T_8_1_calibrated_projective_pencil_v5)
    (pencils : T_8_1_shared_ray_pencils_v5)
    (defect : T_e_5_inverse_defect_jets_v5)
    (atlas : T_7_4_same_ordinary_atlas_v5)
    (estimator : T_e_1_uniform_family_bound_v5)
    (framed : T_h_3_nested_standard_comparison_v5)
    (axis : T_h_3_joint_axis_comparison_v5)
    (density : T_8_1_incident_density_transport_v5)
    (reversal : T_e_1_uniform_reverse_v5)
    (intertwiners : T_h_3_relative_physical_intertwiners_v5)
    (refinement : T_h_3_uniform_subtiles_v5)
    (anchor : T_h_3_calibrated_anchor_v5)
    (diagrams : T_h_3_conditioned_initial_family_v5)
    (completion : T_h_3_conditioned_extension_v5) :
    T_9_12_main_correspondence_v5 := by
  obtain ⟨P,src,Can,β,h⟩ := previous
  let pick := tracedRootedSourceSelection src
  have h₂ : D_9_12_v2_payload_at_v1_projective_v1 P pick Can β :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁ := h₂.1
  have unit : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha := h₁.2.2.2.2.1.1.2.1
  have ret : HasGeneratedProjectiveReturnV4 src := h.1
  exact ⟨P,src,Can,β, @relative P src (@unit) (@ret), @ordinary P,
    @ray P src, @input P, @registered, @quotient,
    @pencil, @pencils, @defect, @atlas, @estimator, @framed,
    @axis, @density, @reversal, @intertwiners, @refinement, @anchor, @diagrams P src (@unit) (@ret), @completion P src (@unit) (@ret), h⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
