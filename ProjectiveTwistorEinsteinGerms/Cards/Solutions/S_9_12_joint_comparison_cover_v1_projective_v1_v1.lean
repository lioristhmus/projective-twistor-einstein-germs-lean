module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_comparison_cover_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_beta_cover_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_intersections_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_overlap_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_triangle_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_edge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_triangle_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_window_v1_projective_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

set_option maxHeartbeats 1800000 in
/-- Use the validity projections for existence. Apply all six local
statements directly to the supplied cover, keeping its quantizers
and the original comparison assignments throughout. -/
theorem S_9_12_joint_comparison_cover_v1_projective_v1_v1
    (windows : T_9_12_quantized_beta_cover_v1_projective_v1)
    (intersections : T_9_12_quantized_intersections_v1_projective_v1)
    (overlap : T_9_12_quantized_module_overlap_v1_projective_v1)
    (triangle : T_9_12_quantized_module_triangle_v1_projective_v1)
    (gauge : T_9_12_quantized_gauged_edge_v1_projective_v1)
    (gaugedTriangle : T_9_12_quantized_gauged_triangle_v1_projective_v1)
    (realize : T_9_12_realized_window_v1_projective_v1) : T_9_12_joint_comparison_cover_v1_projective_v1 := by
  intro Can β shared k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F
  refine ⟨windows Can β shared.1.1 shared.1.2.2 F, ?_⟩
  intro N W cover
  exact ⟨intersections cover, overlap cover, triangle cover, gauge cover,
    gaugedTriangle cover, realize Can β shared cover⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
