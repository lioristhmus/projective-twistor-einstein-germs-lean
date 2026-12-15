module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_i_reconstruction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_identification
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_induced_isometry
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_mark_isometry_lifts_ray_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_mark_ray_faithfulness

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_ray_recognition_v1
    (reconstruct : T_4_3_i_reconstruction)
    (identify : T_4_3_ray_identification)
    (induce : T_4_3_ray_comparison_induced_isometry)
    (liftIsometry : T_4_3_fixed_mark_isometry_lifts_ray_comparison)
    (faithful : T_4_3_fixed_mark_ray_faithfulness) : T_4_3_ray_recognition := by
  intro Λ ι hι S hS
  refine ⟨reconstruct Λ ι hι S hS, identify Λ ι hι S hS, ?_⟩
  intro κ hκ S' hS' g g' hg hg'
  exact ⟨induce Λ ι hι S hS κ hκ S' hS' g g' hg hg',
    liftIsometry Λ ι hι S hS κ hκ S' hS' g g' hg hg',
    faithful Λ ι hι S hS κ hκ S' hS' g g' hg hg'⟩

end ProjectiveTwistorEinsteinGerms.Cards
