module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_vertical_germ_rigidity_radius_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_refinement_vertical_uniqueness_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

theorem S_j_6e_h4e_refinement_vertical_uniqueness_v1_v1
    (hRigid : T_j_6e_h4e_vertical_germ_rigidity_radius_v1)
    (hTransfer : T_j_6e_h3b2_moving_ref_germ_helpers_v1) :
    T_j_6e_h4e_refinement_vertical_uniqueness_v1 := by
  intro Λ κ _ Q g hN ρ E φ ψ hQ hRec hg hAdm
  rcases hRigid hQ hRec hg hAdm with ⟨ρQ, hρQ, hFin⟩
  refine ⟨ρQ, hρQ, ?_⟩
  intro ι O gO hO hgO hRecO ρ' hρ' hρ'le s b m O_b h_from h₁ h₂ hO_b hCmp hb hP₁ hP₂ hb₁ hb₂
  have hRec_b : CalibratedAffineRecovers (opToCalibratedAffine O_b) gO :=
    hTransfer.2.1 (Λ := Λ) (h := h_from)
      hO_b.2.2.2.2.2.2.2.2.2.2.2.2.1 hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hRecO hCmp hb
  exact (hFin O_b gO hO_b hRec_b hgO ρ' hρ' hρ'le h₁ h₂ s s hP₁ hP₂
    (Eventually.of_forall fun x => congrFun (hb₁.trans hb₂.symm) x) rfl).1

end ProjectiveTwistorEinsteinGerms.Cards

end
