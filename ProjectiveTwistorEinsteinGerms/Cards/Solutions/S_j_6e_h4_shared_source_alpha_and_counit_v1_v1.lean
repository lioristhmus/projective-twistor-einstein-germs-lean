module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4_shared_source_alpha_and_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4a_source_alpha_factorization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4c_source_alpha_moving_nat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4d_source_alpha_finite_diagram_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4b_pick_and_counit_wiring_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- S4 Helper H4: Clause (4) of the target is the conjunction of the four helper clauses
(4a.1), (4a.2), (4a.3), (4b), each stated verbatim under the same three hypotheses. -/
theorem S_j_6e_h4_shared_source_alpha_and_counit_v1_v1
    (h4a : T_j_6e_h4a_source_alpha_factorization_v1)
    (h4c : T_j_6e_h4c_source_alpha_moving_nat_v1)
    (h4d : T_j_6e_h4d_source_alpha_finite_diagram_v1)
    (h4b : T_j_6e_h4b_pick_and_counit_wiring_v1) :
    T_j_6e_h4_shared_source_alpha_and_counit_v1 := by
  intro Can β hCan hGerm hBeta
  exact ⟨⟨h4a Can β hCan hGerm hBeta, h4c Can β hCan hGerm hBeta, h4d Can β hCan hGerm hBeta⟩,
    h4b Can β hCan hGerm hBeta⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
