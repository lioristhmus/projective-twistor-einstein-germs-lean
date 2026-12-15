module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_refined_normal_chart_admissibility_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_refinement_vertical_uniqueness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_h4c_bottom_connection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_h4c_rooted_upper_path_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_h4c_guarded_square_assembly_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4c_source_alpha_moving_nat_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h2_recovers_germ {ι : Type} {C : CalibratedAffineTuple ι} {g₁ g₂ : MetricField}
    (hRec : CalibratedAffineRecovers C g₁) (hEq : g₂ =ᶠ[𝓝 (0 : Point)] g₁) :
    CalibratedAffineRecovers C g₂ := by
  refine ⟨fun p q => (hRec.1 p q).congr (hEq.mono fun x hx => by simp [hx]), ?_⟩
  filter_upwards [hEq, hRec.2] with x hx hR
  simpa [hx] using hR



set_option maxHeartbeats 500000 in
theorem S_j_6e_h4c_source_alpha_moving_nat_v1_v1
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hRefAdm : T_j_6e_h4e_refined_normal_chart_admissibility_v1)
    (hRestrAdm : T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1)
    (hUnique : T_j_6e_h4e_refinement_vertical_uniqueness_v1)
    (hBottom : T_j_6e_h4e_h4c_bottom_connection_v1)
    (hUpper : T_j_6e_h4e_h4c_rooted_upper_path_v1)
    (hAssemble : T_j_6e_h4e_h4c_guarded_square_assembly_v1) :
    T_j_6e_h4c_source_alpha_moving_nat_v1 := by
  intro Can β hCan hCanGerm hβ Λ ι₂ α₂₀ _ _ O₂ root₂ hO₂ g_B hg_B η_B
    h_CanEta_B h_leg₂ h_leg₂Inv L₂ B_B M_readB M_gB
    hηB hCanEtaB hEtaB hAlBeq hAlBC hAlInvBC hLegB
  rcases hLegB with ⟨h0B, hL₂⟩
  let Q₂ := M_gB.Q_can
  let E₂ := M_gB.E_can
  let φ₂ := M_gB.φ_can
  let ψ₂ := M_gB.ψ_can
  let E_read := M_readB.E_can
  let φ_read := M_readB.φ_can
  let ψ_read := M_readB.ψ_can
  have hMgB := hCan Λ g_B hg_B
  have hMrB := hCan Λ B_B.gE B_B.hgE
  have hQ₂ : IsIndependentOperatorObjectV2 Λ Q₂ := hMgB.2.2.1.2.2.2.2.2.2.1
  have hAdmQ₂ := hMgB.2.2.2.2.2.1
  have hLocalQ₂ := hMgB.2.2.2.2.2.2.2.2.1
  have hL₂_srcO := hL₂.1
  have hL₂_tgtO := hL₂.2.1
  have hL₂_srcRef := hL₂.2.2.1
  have hL₂_tgtRef := hL₂.2.2.2.1
  have hL₂_tail1 := hL₂.2.2.2.2.2.2.2.2.2.2
  have hL₂_tail2 := hL₂_tail1.2.2.2.2.2.2.2.2.2
  have hReadRec := h2_recovers_germ (hβ Λ O₂ root₂ hO₂).1 hMrB.1
  have hRecQ₂ := hh3b2.2.2.1 hAdmQ₂.1.1.1 hAdmQ₂
  rcases hRefAdm M_readB O₂ L₂.srcObj L₂.h_from_src hMrB hO₂ hL₂_srcO hReadRec
      hL₂_tail1.2.2.2.1 hL₂_tail1.1 with
    ⟨ρ_read, _, _, hRecSrc, _, hAdmSrc⟩
  rcases hRefAdm M_gB Q₂ L₂.tgtObj L₂.h_from_tgt hMgB hQ₂ hL₂_tgtO hRecQ₂
      hL₂_tail2.2.2.2.1 hL₂_tail2.1 with
    ⟨ρ_tgt, hρt, _, hRecTgt, hAdmQcap, hAdmTgtCap⟩
  rcases hUnique hL₂_tgtO hRecTgt hMgB.2.1 hAdmTgtCap with ⟨ρ_uni, hρu, hUniqTgt⟩
  rcases hBottom Can β hCan hCanGerm hβ Λ O₂ root₂ hO₂ g_B hg_B η_B
      h_CanEta_B h_leg₂ h_leg₂Inv L₂ hηB hCanEtaB hEtaB hAlBeq hAlBC hAlInvBC ⟨h0B, hL₂⟩
      (min ρ_tgt ρ_uni) (lt_min hρt hρu) with
    ⟨ρ₂, δ_bottom, hρ₂_pos, hρ_can, hcap, hδ_bottom, hδ_O, hδ_bottom_ρ, hBottomAt⟩
  have hρ_le_tgt : ρ₂ ≤ ρ_tgt := hcap.trans (min_le_left _ _)
  have hρ_le_uni : ρ₂ ≤ ρ_uni := hcap.trans (min_le_right _ _)
  have hAdmTgt₂ := hRestrAdm hAdmTgtCap hρ₂_pos hρ_le_tgt
  have hAdmQsmall := hRestrAdm hAdmQcap hρ₂_pos hρ_le_tgt
  rcases hUpper Λ O₂ Q₂ root₂ (M_gB.oldQ_can 0 h0B) h_leg₂ h_leg₂Inv L₂
      M_readB.g_can M_readB.hN_can ρ_read E_read φ_read ψ_read
      M_gB.g_can M_gB.hN_can ρ₂ E₂ φ₂ ψ₂ M_gB.W_can
      hO₂ hQ₂ hAlBC hL₂ hMgB.2.2.2.2.2.2.1 h0B (fun y hy => ⟨(hLocalQ₂ y hy).1, (hLocalQ₂ y hy).2.1⟩)
      hRecSrc hRecTgt hAdmSrc hAdmQsmall hAdmTgt₂
      (fun {_} {_} {_} hO hgO hRec s b {m} O_b h_from h₁ h₂ hO_b hFrom hFromB hP₁ hP₂ hB₁ hB₂ =>
        hUniqTgt hO hgO hRec ρ₂ hρ₂_pos hρ_le_uni s b
          (m := m) O_b h_from h₁ h₂ hO_b hFrom hFromB hP₁ hP₂ hB₁ hB₂) with
    ⟨δ_upper, hδ_upper, hUpperAt⟩
  let δ := min δ_bottom δ_upper
  have hδ_le_bottom : δ ≤ δ_bottom := min_le_left _ _
  have hδ_le_upper : δ ≤ δ_upper := min_le_right _ _
  refine ⟨ρ₂, δ, hρ₂_pos, hρ_can, lt_min hδ_bottom hδ_upper, hδ_le_bottom.trans hδ_O, ?_⟩
  intro ι₁ α₁ γ₁ γ₂ α₂' _ _ _ _ _ O₁ root₁ hO₁ g_A hg_A η_A h_CanEta_A h_CanEtaInv_A
    h_leg₁ h_leg₁Inv L₁ f oldO₂_x2 r1 r2 C1_f C2_f B_A M_readA M_gA
    hηA hEtaAC hEtaInvAC hEtaA hInvComp hInvGerm hAlAeq hAlAC hAlInvAC hLegA hb hAnc1f hAnc2f hfRoot
  rcases hBottomAt O₁ root₁ hO₁ g_A hg_A η_A h_CanEta_A h_CanEtaInv_A h_leg₁ h_leg₁Inv L₁ f oldO₂_x2
      C1_f C2_f hηA hEtaAC hEtaInvAC hEtaA hInvComp hInvGerm hAlAeq hAlAC hAlInvAC hLegA
      (Metric.ball_subset_ball hδ_le_bottom hb) hAnc1f hAnc2f hfRoot with
    ⟨hRf, h_can, h0A, hy2W, hRfb, hCanFb, hCanG, hψ, hhCan, hhTopO, hhBotO, hGermSq, hBotData⟩
  refine ⟨hRf, h_can, h0A, hy2W, hRfb, hCanFb, hCanG, ?_⟩
  let x₂ := f.affHom.base 0
  let y₂ := h_leg₂.base x₂
  let oldQ₂_y2 := M_gB.oldQ_can y₂ hy2W
  have hTopData := hUpperAt O₁ root₁ f oldO₂_x2 oldQ₂_y2 C1_f C2_f B_B.data.ρ_O B_A.gE
    hO₁ B_A.hgE (hβ Λ O₁ root₁ hO₁).1 (Metric.ball_subset_ball hδ_le_upper hb) hAnc1f hAnc2f hfRoot hψ hhTopO
  exact hAssemble Λ O₁ O₂ M_gA.Q_can Q₂ f root₁ oldO₂_x2 (M_gA.oldQ_can 0 h0A)
    ρ₂ E₂ φ₂ ψ₂ h_leg₁ h_leg₂ oldQ₂_y2 L₁ L₂ h_can hO₁ hQ₂
    (hLocalQ₂ y₂ hy2W).1 (hLocalQ₂ y₂ hy2W).2.1 hhCan hhTopO hhBotO hGermSq hTopData hBotData

end ProjectiveTwistorEinsteinGerms.Cards

end
