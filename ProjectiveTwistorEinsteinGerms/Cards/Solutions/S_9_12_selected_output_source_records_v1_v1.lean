module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_selected_output_source_records_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_12_selected_output_source_records_v1_v1 :
    T_9_12_selected_output_source_records_v1 := by
  intro P pick k a ha hU u v p hp g_A hRec
  have h8 := hU.2.2.2.2.2.2.2 u
  rcases h8 with ⟨_, _, _, _, _, _, _, _, hV⟩
  have hv := hV v
  rcases hv with ⟨_, _, _, _, _, _, _, _, hPp⟩
  have hpp := hPp p hp
  rcases hpp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRecs⟩
  exact ⟨(hRecs g_A hRec).1, (hRecs g_A hRec).2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
