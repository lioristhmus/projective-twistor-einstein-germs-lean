module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_marked_atlas_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_original_family_and_framing_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_joint_original_atlas_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

theorem S_h_3_complete_marked_atlas_v5_v1
    (original : T_h_3_original_family_and_framing_v5)
    (joint : T_h_3_joint_original_atlas_v5) :
    T_h_3_complete_marked_atlas_v5 := by
  classical
  intro P src pick unit ret Extension Descent Original
  have old := @original P src (@unit) ret
  refine ⟨old.1, @old.2.1, ?_, @old.2.2.2⟩
  intro D ι _ _ _ seed init admissible
  obtain ⟨Q,geom,cl,d,orig⟩ := old.2.2.1 seed init admissible
  exact ⟨Q,geom,cl,d,joint seed Q geom,orig⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
