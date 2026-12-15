module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recovered_output_same_pick_beta_alpha_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4b_pick_and_counit_wiring_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_selected_output_source_records_v1
@[expose] public section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_12_recovered_output_same_pick_beta_alpha_v1_v1
    (hWire : T_j_6e_h4b_pick_and_counit_wiring_v1) (hRec : T_9_12_selected_output_source_records_v1) : T_9_12_recovered_output_same_pick_beta_alpha_v1 := by
  intro Can β hCan hGerm hβ P pick hP hTrip hUnit hCount k a ha u v p hp g_A hg_A hGenerated
  obtain ⟨hPlus,hMinus⟩ := hRec P pick a ha (hUnit a ha) u v p hp g_A hGenerated
  exact (hWire Can β hCan hGerm hβ P pick hP hTrip hUnit hCount).1 a ha u v p hp g_A hg_A hPlus hMinus

end ProjectiveTwistorEinsteinGerms.Cards
end
