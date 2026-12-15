module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_12_s4_source_inputs_on_same_pick_v2_projective_v1_v1 :
    T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1 := by
  intro P pick h
  have h1 := h.2.1
  have h4 := h.2.2.2.2.1
  exact ⟨h.1, h1.2.2.1.1, h4.1.2.1, h4.1.2.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
