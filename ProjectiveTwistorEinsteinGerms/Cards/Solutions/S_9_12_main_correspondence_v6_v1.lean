module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_main_correspondence_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_main_correspondence_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_framed_return_on_open_base_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_uniform_mixed_associator_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_joint_associator_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_origin_associators_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_moving_rho_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_joint_mixed_transition_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_moving_affine_identification_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_origin_return_square_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_moving_real_charts_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_paired_origin_square_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_atlas_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_traced_connected_optics_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_shared_optical_pencils_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_frame_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_selected_descent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_theta_selected_bundle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_same_finite_registration_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_edge_and_comparison_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology TopologicalSpace
open scoped BigOperators Matrix Classical

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem S_9_12_main_correspondence_v6_v1
    (prior : T_9_12_main_correspondence_v5)
    (moving : T_h_4_framed_return_on_open_base_v6)
    (triangle : T_h_4_uniform_mixed_associator_v6)
    (jointC : T_h_4_origin_joint_associator_v6)
    (paths : T_h_4_mixed_origin_associators_v6)
    (factor : T_j_6e_moving_rho_v6)
    (moduleJet : T_h_4_joint_mixed_transition_v6)
    (anchored : T_h_4_moving_affine_identification_v6)
    (returnSq : T_j_6e_origin_return_square_v6)
    (realSquare : T_h_4_moving_real_charts_v6)
    (paired : T_h_4_paired_origin_square_v6)
    (atlas : T_h_3_origin_atlas_v6)
    (optics : T_8_1_traced_connected_optics_v6)
    (pencils : T_8_1_shared_optical_pencils_v6)
    (rawRay : T_4_3_raw_ray_frame_v6)
    (descent : T_j_2_regular_selected_descent_v6)
    (bundle : T_j_6_theta_selected_bundle_v6)
    (registered : T_7_3_same_finite_registration_v6)
    (finite : T_9_7_prescribed_edge_and_comparison_v6) :
    T_9_12_main_correspondence_v6 := by
  obtain ⟨P,src,Can,β,all₅⟩ := prior
  let pick := tracedRootedSourceSelection src
  have fixed : D_9_12_v5_at_same_choices_v6 P src Can β := all₅
  have h : D_9_12_v4_at_same_choices_v5 P src Can β :=
    fixed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h₂ : D_9_12_v2_payload_at_v1_projective_v1 P pick Can β :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁ := h₂.1
  have unit : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha := h₁.2.2.2.2.1.1.2.1
  have ret : HasGeneratedProjectiveReturnV4 src := h.1
  have shared := h₂.2.2.1
  exact ⟨P,src,Can,β,
    @moving Can β P src h₂ ret,
    @triangle,
    @jointC,
    @paths,
    (fun {Λ ι α} [_] {O root} hO => factor (β Λ O root hO) (shared.1.2.2 Λ O root hO) (shared.1.1 _ _ _)),
    @moduleJet,
    @anchored,
    @returnSq Can β shared.1.1 (@shared.1.2.2),
    @realSquare P pick Can β h₂,
    @paired,
    @atlas P src (@unit) ret,
    @optics P src,
    @pencils,
    @rawRay,
    @descent,
    (fun Λ {_ _} [_] O root hO => bundle Λ O root Can (β Λ O root hO) (shared.1.2.2 Λ O root hO) (shared.1.1 _ _ _)),
    @registered P,
    @finite P src Can β h₂,
    fixed⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
