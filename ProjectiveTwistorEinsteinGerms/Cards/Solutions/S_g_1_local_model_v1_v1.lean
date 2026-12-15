module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1a_weyl_and_action_basics_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1b_elem_assoc_and_pres_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1c_action_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1d_division_and_end_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1

/-!
# Proof of Appendix G.1 Local Order-Zero Module (`S_g_1_local_model_v1_v1`)

Stage-1 assembly proof of `T_g_1_local_model_v1` (Lemma G.1, Paper v1.1, L4230–4319) from its
four Stage-1 sub-theorems `T_g_1a`, `T_g_1b`, `T_g_1c`, and `T_g_1d`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Constructive Stage-1 assembly proof of `T_g_1_local_model_v1` (Lemma G.1). -/
theorem S_g_1_local_model_v1_v1
    (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (hG1b : T_g_1b_elem_assoc_and_pres_v1)
    (hG1c : T_g_1c_action_assoc_v1)
    (hG1d : T_g_1d_division_and_end_v1) :
    T_g_1_local_model_v1 := by
  refine ⟨⟨hG1a.1, hG1b.2, hG1a.2.1⟩, hG1a.2.2.1, hG1d.1, ?_, hG1d.2⟩
  intro V rZ rTheta hV hrZ hrTheta
  have ha := hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta
  exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
    hG1c V rZ rTheta hV hrZ hrTheta, ha.2.2.2.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
