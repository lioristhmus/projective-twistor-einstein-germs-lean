module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_torsion_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_curvature_commutator

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_frame_torsion_identity_v1 (h₁ : T_4_3_frame_curvature_commutator) :
    T_4_3_frame_torsion_identity := by
  intro A ξ x hξ hA v w
  exact h₁ A ξ x hξ hA v w

end ProjectiveTwistorEinsteinGerms.Cards
