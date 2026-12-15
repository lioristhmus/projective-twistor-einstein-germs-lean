module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_literal_tau_postcomp_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_j_6e_h3c3_literal_tau_postcomp_v1_v1
    (h57 : T_5_7_affine_recognition_v1)
    (h3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1) :
    T_j_6e_h3c3_literal_tau_postcomp_v1 := by
  intro Λ ι κ C D τ g hN ρ E φ ψ hC hD hτ hBase hAdmC hAdmD
  obtain ⟨τInv, hInv, _, _, hInvBase, hInvDom, _, _, _, _⟩ :=
    h57.2.1.2.2 Λ ι κ C D hC hD τ hτ
  exact h3a1.1.1 hτ hBase hInv (hInvBase hBase) hInvDom hAdmC hAdmD

end ProjectiveTwistorEinsteinGerms.Cards
end
