module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recovered_output_alpha_at_specified_same_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recovered_output_same_pick_beta_alpha_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_endpoint_root_same_keeper_atlas_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_12_recovered_output_alpha_at_specified_same_root_v1_v2
    (hRoot : T_9_12_original_endpoint_root_same_keeper_atlas_v1)
    (hα : T_9_12_recovered_output_same_pick_beta_alpha_v1) :
    T_9_12_recovered_output_alpha_at_specified_same_root_v1 := by
  intro Can β hCan hGerm hβ P pick hP hTrip hUnit hCount k a ha u v p hp gA hgA hRec
  dsimp only
  intro hInd root hPin
  obtain ⟨_hInd',root',hPin',h⟩ :=
    hα Can β hCan hGerm hβ P pick hP hTrip hUnit hCount a ha u v p hp gA hgA hRec
  have hEq := hRoot root' root (pick.operator a ha u v p hp).root hPin' hPin
  subst root'
  exact h

end ProjectiveTwistorEinsteinGerms.Cards
end
